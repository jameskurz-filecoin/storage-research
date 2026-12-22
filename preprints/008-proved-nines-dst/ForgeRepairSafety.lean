/-!
# Proved Nines Half 1A: Machine-Checked Forge Repair State Machine Safety

Pure-kernel Lean 4.20.0 formalization (zero `sorry`, zero custom axioms, zero `native_decide`,
zero Mathlib dependencies).

Models Forge's erasure-coded `[n, k]` (`r = n - k` parities) stripe repair state machine,
inspired by AWS ShardStore and Oracle drive-manager TLA+ specifications:

- **State**: `acked` client durability commitment, monotonic coordinator `epoch`,
  per-slot shard states (`clean e`, `repairing e`, `failed`, `staleEpoch e`, `gcd`),
  and tracked counters (`staleDropped`, `crashCount`).
- **Transitions**:
  1. `writeShard` (pre-ack shard placement)
  2. `putAndAck` (requires all `k + r` slots intact and verified at current `epoch`)
  3. `driveFail` (bounded by fault budget: total non-intact slots stay `<= r`)
  4. `startRepair` (fences stale operations by incrementing `epoch`, moves non-clean slot to `repairing`)
  5. `commitRepairShard` (epoch-fenced `msgEpoch = s.epoch`, requires `>= k` intact helpers)
  6. `gcOldShard` (epoch-fenced `msgEpoch = s.epoch` AND guarded by `intactCount > k`)
  7. `markStale` (marks a slot `staleEpoch` only when `intactCount > k` or already non-clean)
  8. `staleMessageDeliver` (delayed `msgEpoch < s.epoch` RPC rejected by epoch fence)
  9. `crashRestart` (power-loss wipes volatile `repairing` shards to `failed` and bumps `epoch`)

- **Machine-Checked Safety Theorems**:
  - `init_safe`, `step_preserves_safe`, `reachable_safe`: under any finite interleaving of
    transitions, every acknowledged object retains at least `k` intact, verified, non-stale
    shards (`intactCount >= k`) and active failed drives never exceed `r`.
  - `repair_recovers_margin`, `crash_preserves_intact`, `stale_message_preserves_intact`.
  - Specializations to Forge's production stripes: `[12, 9]`, `[14, 10]`, `[20, 16]`.

- **Machine-Checked Necessity / Counterexample Theorems**:
  - `counterexample_unguarded_gc_violates_safety`: counting `repairing` shards toward the
    GC durability guard (`intact + repairing > k`) admits a concrete reachable trace ending
    in `acked = true` with `intactCount < k` after a crash.
  - `counterexample_unfenced_stale_gc_violates_safety`: executing a delayed stale-epoch GC
    RPC without checking `msgEpoch = s.epoch` and live intact quorum admits a concrete
    reachable trace ending in `acked = true` with `intactCount < k`.
  - `counterexample_underquorum_ack_violates_safety`: acknowledging a write with only
    `k + r - 1` clean shards allows `r` drive failures to drop `intactCount` below `k`.
-/

namespace ForgeRepairSafety

/-! ## 1. Stripe Configuration and Per-Slot Shard State -/

/-- Erasure-coded stripe parameters `[n, k]` with `r = n - k` parities. -/
structure StripeCfg where
  k : Nat
  r : Nat
  hk : 0 < k
  hr : 0 < r

/-- Total stripe width `n = k + r`. -/
def StripeCfg.n (cfg : StripeCfg) : Nat := cfg.k + cfg.r

/-- Concrete Forge stripe geometries. -/
def cfg_12_9 : StripeCfg := ⟨9, 3, by omega, by omega⟩
def cfg_14_10 : StripeCfg := ⟨10, 4, by omega, by omega⟩
def cfg_20_16 : StripeCfg := ⟨16, 4, by omega, by omega⟩
def cfg_4_2 : StripeCfg := ⟨2, 2, by omega, by omega⟩

/-- Per-slot durable/volatile shard status. -/
inductive ShardState where
  | clean (e : Nat)       -- Durable, fsynced, checksum-verified shard committed at epoch `e`
  | repairing (e : Nat)   -- In-flight volatile rebuild targeting epoch `e` (lost on crash)
  | failed                -- Unavailable or failed drive
  | staleEpoch (e : Nat)  -- Superseded shard from older epoch `e`
  | gcd                   -- Reclaimed / garbage-collected slot
  deriving DecidableEq, Repr

/-- Whether a slot holds an intact, verified, non-stale shard at or before `curEpoch`. -/
def isIntact (curEpoch : Nat) : ShardState → Bool
  | .clean e => decide (e ≤ curEpoch)
  | _ => false

/-- Whether a slot is currently in the `failed` state. -/
def isFailed : ShardState → Bool
  | .failed => true
  | _ => false

/-- Whether a slot is currently in-flight `repairing`. -/
def isRepairing : ShardState → Bool
  | .repairing _ => true
  | _ => false

/-- Whether a slot is NOT intact at `curEpoch` (degraded / unavailable / unverified). -/
def isNonIntact (curEpoch : Nat) (st : ShardState) : Bool :=
  !(isIntact curEpoch st)

/-- Whether every epoch tag stored in a shard respects `curEpoch`. -/
def shardEpochOk (curEpoch : Nat) : ShardState → Prop
  | .clean e => e ≤ curEpoch
  | .repairing e => e ≤ curEpoch
  | .failed => True
  | .staleEpoch e => e ≤ curEpoch
  | .gcd => True

/-- Count elements in a list satisfying predicate `p`. -/
def countP {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

/-- Pointwise list update at index `i`. -/
def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAt xs i v

/-- Safe list lookup returning `Option α`. -/
def getAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => getAt xs i

/-- Wipe volatile in-flight `repairing` shards to `failed` during power-loss crash. -/
def wipeVolatile : ShardState → ShardState
  | .repairing _ => .failed
  | other => other

/-- Predicate holding for every element of a list. -/
def AllSlots (P : ShardState → Prop) : List ShardState → Prop
  | [] => True
  | x :: xs => P x ∧ AllSlots P xs

/-! ## 2. Basic List and Counting Lemmas -/

theorem countP_replicate_true {α : Type} (p : α → Bool) (x : α) (hx : p x = true) :
    ∀ m, countP p (List.replicate m x) = m
  | 0 => rfl
  | m + 1 => by
      simp only [List.replicate, countP, hx, ↓reduceIte]
      rw [countP_replicate_true p x hx m]
      omega

theorem countP_replicate_false {α : Type} (p : α → Bool) (x : α) (hx : p x = false) :
    ∀ m, countP p (List.replicate m x) = 0
  | 0 => rfl
  | m + 1 => by
      simp [List.replicate, countP, hx, countP_replicate_false p x hx m]

theorem countP_le_length {α : Type} (p : α → Bool) : ∀ (xs : List α), countP p xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := countP_le_length p xs
      simp only [countP, List.length]
      cases p x <;> simp <;> omega

theorem countP_complement {α : Type} (p : α → Bool) :
    ∀ (xs : List α), countP p xs + countP (fun x => !p x) xs = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := countP_complement p xs
      simp only [countP, List.length]
      have h : p x = true ∨ p x = false := by cases p x <;> simp
      cases h with
      | inl ht => simp [ht]; omega
      | inr hf => simp [hf]; omega

theorem countP_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), countP p xs ≤ countP q xs
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := countP_mono p q h xs
      simp only [countP]
      cases hp : p x with
      | false =>
        cases q x <;> simp <;> omega
      | true =>
        have hq := h x hp
        simp [hq]
        omega

theorem length_setAt {α : Type} : ∀ (xs : List α) (i : Nat) (v : α), (setAt xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: xs, 0, _ => rfl
  | _ :: xs, i + 1, v => by
      simp only [setAt, List.length]
      rw [length_setAt xs i v]

theorem length_map_wipe (xs : List ShardState) : (xs.map wipeVolatile).length = xs.length := by
  simp

theorem getAt_some_lt {α : Type} : ∀ (xs : List α) (i : Nat) (a : α), getAt xs i = some a → i < xs.length
  | [], _, _, h => by simp [getAt] at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, a, h => by
      simp only [getAt] at h
      exact Nat.succ_lt_succ (getAt_some_lt xs i a h)

/-- Exact change in `countP p` when updating index `i` from `old` to `v`. -/
theorem countP_setAt {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) (old v : α),
      getAt xs i = some old →
      countP p (setAt xs i v) + (if p old then 1 else 0) =
      countP p xs + (if p v then 1 else 0)
  | [], _, _, _, h => by simp [getAt] at h
  | x :: xs, 0, old, v, h => by
      simp only [getAt, Option.some.injEq] at h
      subst h
      simp only [setAt, countP]
      omega
  | x :: xs, i + 1, old, v, h => by
      simp only [getAt] at h
      have ih := countP_setAt p xs i old v h
      simp only [setAt, countP]
      omega

theorem allSlots_replicate (P : ShardState → Prop) (x : ShardState) (hx : P x) :
    ∀ m, AllSlots P (List.replicate m x)
  | 0 => trivial
  | m + 1 => ⟨hx, allSlots_replicate P x hx m⟩

theorem allSlots_setAt (P : ShardState → Prop) :
    ∀ (xs : List ShardState) (i : Nat) (v : ShardState),
      AllSlots P xs → P v → AllSlots P (setAt xs i v)
  | [], _, _, _, _ => trivial
  | _ :: _, 0, _, ⟨_, hxs⟩, hv => ⟨hv, hxs⟩
  | _ :: xs, i + 1, v, ⟨hx, hxs⟩, hv => ⟨hx, allSlots_setAt P xs i v hxs hv⟩

theorem allSlots_getAt (P : ShardState → Prop) :
    ∀ (xs : List ShardState) (i : Nat) (a : ShardState),
      AllSlots P xs → getAt xs i = some a → P a
  | [], _, _, _, h => by simp [getAt] at h
  | _ :: _, 0, _, ⟨hx, _⟩, h => by
      simp only [getAt, Option.some.injEq] at h
      subst h
      exact hx
  | _ :: xs, i + 1, a, ⟨_, hxs⟩, h => allSlots_getAt P xs i a hxs h

theorem allSlots_mono (P Q : ShardState → Prop) (h : ∀ x, P x → Q x) :
    ∀ (xs : List ShardState), AllSlots P xs → AllSlots Q xs
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => ⟨h x hx, allSlots_mono P Q h xs hxs⟩

theorem allSlots_map (P Q : ShardState → Prop) (f : ShardState → ShardState)
    (h : ∀ x, P x → Q (f x)) :
    ∀ (xs : List ShardState), AllSlots P xs → AllSlots Q (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => ⟨h x hx, allSlots_map P Q f h xs hxs⟩

theorem isIntact_mono_epoch (e1 e2 : Nat) (hle : e1 ≤ e2) :
    ∀ (st : ShardState), isIntact e1 st = true → isIntact e2 st = true
  | .clean e, h => by
      simp only [isIntact, decide_eq_true_eq] at h ⊢
      omega
  | .repairing _, h => by simp [isIntact] at h
  | .failed, h => by simp [isIntact] at h
  | .staleEpoch _, h => by simp [isIntact] at h
  | .gcd, h => by simp [isIntact] at h

theorem isIntact_eq_of_epochOk (e1 e2 : Nat) (hle : e1 ≤ e2) :
    ∀ (st : ShardState), shardEpochOk e1 st → isIntact e2 st = isIntact e1 st
  | .clean e, h => by
      simp only [shardEpochOk] at h
      have h2 : e ≤ e2 := Nat.le_trans h hle
      simp [isIntact, h, h2]
  | .repairing _, _ => rfl
  | .failed, _ => rfl
  | .staleEpoch _, _ => rfl
  | .gcd, _ => rfl

theorem countP_isIntact_epoch_bump (e1 e2 : Nat) (hle : e1 ≤ e2) :
    ∀ (xs : List ShardState), AllSlots (shardEpochOk e1) xs →
      countP (isIntact e2) xs = countP (isIntact e1) xs
  | [], _ => rfl
  | x :: xs, ⟨hx, hxs⟩ => by
      simp only [countP]
      rw [isIntact_eq_of_epochOk e1 e2 hle x hx]
      rw [countP_isIntact_epoch_bump e1 e2 hle xs hxs]

theorem isIntact_wipeVolatile (e : Nat) :
    ∀ (st : ShardState), isIntact e (wipeVolatile st) = isIntact e st
  | .clean _ => rfl
  | .repairing _ => rfl
  | .failed => rfl
  | .staleEpoch _ => rfl
  | .gcd => rfl

theorem countP_isIntact_wipeVolatile (e : Nat) :
    ∀ (xs : List ShardState), countP (isIntact e) (xs.map wipeVolatile) = countP (isIntact e) xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map, countP, isIntact_wipeVolatile]
      rw [countP_isIntact_wipeVolatile e xs]

theorem failed_implies_nonIntact (e : Nat) :
    ∀ (st : ShardState), isFailed st = true → isNonIntact e st = true
  | .failed, _ => rfl
  | .clean _, h => by simp [isFailed] at h
  | .repairing _, h => by simp [isFailed] at h
  | .staleEpoch _, h => by simp [isFailed] at h
  | .gcd, h => by simp [isFailed] at h

theorem wipeVolatile_nonIntact_preserving (e : Nat) :
    ∀ (st : ShardState), isFailed (wipeVolatile st) = true → isNonIntact e st = true
  | .failed, _ => rfl
  | .repairing _, _ => rfl
  | .clean _, h => by simp [wipeVolatile, isFailed] at h
  | .staleEpoch _, h => by simp [wipeVolatile, isFailed] at h
  | .gcd, h => by simp [wipeVolatile, isFailed] at h

theorem countP_failed_wipe_le_nonIntact (e : Nat) :
    ∀ (xs : List ShardState), countP isFailed (xs.map wipeVolatile) ≤ countP (isNonIntact e) xs
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := countP_failed_wipe_le_nonIntact e xs
      simp only [List.map, countP]
      cases hf : isFailed (wipeVolatile x) with
      | false =>
        cases isNonIntact e x <;> simp <;> omega
      | true =>
        have hni := wipeVolatile_nonIntact_preserving e x hf
        simp [hni]
        omega

/-! ## 3. Forge Stripe Repair State Machine -/

/-- State of an erasure-coded stripe under Forge's drive manager. -/
structure StripeState where
  acked : Bool
  epoch : Nat
  slots : List ShardState
  staleDropped : Nat
  crashCount : Nat
  deriving DecidableEq, Repr

/-- Number of intact, verified, non-stale shards at the stripe's current epoch. -/
def intactCount (s : StripeState) : Nat :=
  countP (isIntact s.epoch) s.slots

/-- Number of slots currently in the `failed` state. -/
def failedCount (s : StripeState) : Nat :=
  countP isFailed s.slots

/-- Number of slots currently in-flight `repairing`. -/
def repairingCount (s : StripeState) : Nat :=
  countP isRepairing s.slots

/-- Number of non-intact (degraded) slots at current epoch. -/
def nonIntactCount (s : StripeState) : Nat :=
  countP (isNonIntact s.epoch) s.slots

/-- Initial unacknowledged empty stripe of width `n = k + r`. -/
def initState (cfg : StripeCfg) : StripeState :=
  { acked := false
    epoch := 0
    slots := List.replicate cfg.n ShardState.gcd
    staleDropped := 0
    crashCount := 0 }

/-- Master safety invariant for Forge's erasure-coded stripe state machine. -/
structure SafeInvariant (cfg : StripeCfg) (s : StripeState) : Prop where
  len_eq : s.slots.length = cfg.n
  epochs_ok : AllSlots (shardEpochOk s.epoch) s.slots
  acked_durable : s.acked = true → cfg.k ≤ intactCount s
  fault_budget : s.acked = true → failedCount s ≤ cfg.r

/-- Helper: intact + nonIntact always equals `slots.length`. -/
theorem intact_add_nonIntact (s : StripeState) :
    intactCount s + nonIntactCount s = s.slots.length :=
  countP_complement (isIntact s.epoch) s.slots

/-- Helper: `failedCount s ≤ nonIntactCount s` always holds. -/
theorem failedCount_le_nonIntact (s : StripeState) :
    failedCount s ≤ nonIntactCount s :=
  countP_mono isFailed (isNonIntact s.epoch) (failed_implies_nonIntact s.epoch) s.slots

/-- Key equivalence: if `slots.length = k + r` and `k ≤ intactCount s`, then `failedCount s ≤ r`. -/
theorem failed_le_r_of_intact_ge_k (cfg : StripeCfg) (s : StripeState)
    (hlen : s.slots.length = cfg.n) (hint : cfg.k ≤ intactCount s) :
    failedCount s ≤ cfg.r := by
  have hsum := intact_add_nonIntact s
  have hfl := failedCount_le_nonIntact s
  unfold StripeCfg.n at hlen
  omega

/-- Hardened Forge state machine transitions. -/
inductive Step (cfg : StripeCfg) : StripeState → StripeState → Prop where
  /-- Pre-ack shard placement into slot `idx`. -/
  | writeShard (s : StripeState) (idx : Nat) (old : ShardState)
      (hunacked : s.acked = false)
      (hget : getAt s.slots idx = some old) :
      Step cfg s { s with slots := setAt s.slots idx (.clean s.epoch) }

  /-- Client write acknowledgment: requires full durable stripe (`>= k + r` intact shards). -/
  | putAndAck (s : StripeState)
      (hunacked : s.acked = false)
      (hquorum : cfg.k + cfg.r ≤ intactCount s) :
      Step cfg s { s with acked := true }

  /-- Drive failure within the stripe's fault-tolerance envelope:
      either the slot was already non-intact (double-fault on degraded slot)
      or total degraded slots remain `<= r` (equivalently `intactCount > k` if acked). -/
  | driveFail (s : StripeState) (idx : Nat) (old : ShardState)
      (hget : getAt s.slots idx = some old)
      (hbudget : s.acked = true → isIntact s.epoch old = true → cfg.k < intactCount s) :
      Step cfg s { s with slots := setAt s.slots idx .failed }

  /-- Start repair on a non-intact slot: bumps `epoch` to fence stale RPCs and marks slot `repairing`. -/
  | startRepair (s : StripeState) (idx : Nat) (old : ShardState)
      (hget : getAt s.slots idx = some old)
      (hnonintact : isIntact s.epoch old = false)
      (hhelpers : cfg.k ≤ intactCount s) :
      Step cfg s
        { s with
          epoch := s.epoch + 1
          slots := setAt s.slots idx (.repairing (s.epoch + 1)) }

  /-- Epoch-fenced commit of a verified repaired shard after fsync. -/
  | commitRepairShard (s : StripeState) (idx : Nat) (msgEpoch : Nat)
      (hfence : msgEpoch = s.epoch)
      (hget : getAt s.slots idx = some (.repairing msgEpoch))
      (hhelpers : cfg.k ≤ intactCount s) :
      Step cfg s { s with slots := setAt s.slots idx (.clean s.epoch) }

  /-- Epoch-fenced, durability-guarded garbage collection of an old/redundant shard.
      Requires `msgEpoch = s.epoch` AND strictly more than `k` intact verified shards
      if the target slot is currently intact (never counts `repairing` as intact). -/
  | gcOldShard (s : StripeState) (idx : Nat) (msgEpoch : Nat) (old : ShardState)
      (hfence : msgEpoch = s.epoch)
      (hget : getAt s.slots idx = some old)
      (hguard : s.acked = true → isIntact s.epoch old = true → cfg.k < intactCount s) :
      Step cfg s { s with slots := setAt s.slots idx .gcd }

  /-- Mark a slot as superseded `staleEpoch` (guarded if intact). -/
  | markStale (s : StripeState) (idx : Nat) (old : ShardState)
      (hget : getAt s.slots idx = some old)
      (hguard : s.acked = true → isIntact s.epoch old = true → cfg.k < intactCount s) :
      Step cfg s { s with slots := setAt s.slots idx (.staleEpoch s.epoch) }

  /-- Delayed stale-epoch message (`msgEpoch < s.epoch`) delivered by network: rejected by epoch fence. -/
  | staleMessageDeliver (s : StripeState) (msgEpoch : Nat)
      (hstale : msgEpoch < s.epoch) :
      Step cfg s { s with staleDropped := s.staleDropped + 1 }

  /-- Power-loss crash and coordinator restart: wipes all volatile `repairing` shards to `failed`
      and bumps coordinator `epoch` to fence any pre-crash in-flight RPCs. -/
  | crashRestart (s : StripeState) :
      Step cfg s
        { s with
          epoch := s.epoch + 1
          slots := s.slots.map wipeVolatile
          crashCount := s.crashCount + 1 }

/-- Reflexive-transitive closure of `Step`: multi-step reachable executions. -/
inductive StepStar (cfg : StripeCfg) : StripeState → StripeState → Prop where
  | refl (s : StripeState) : StepStar cfg s s
  | tail {s1 s2 s3 : StripeState} : StepStar cfg s1 s2 → Step cfg s2 s3 → StepStar cfg s1 s3

/-! ## 4. Main Machine-Checked Safety Theorems -/

/-- Theorem 1: The initial state satisfies the full safety invariant. -/
theorem init_safe (cfg : StripeCfg) : SafeInvariant cfg (initState cfg) where
  len_eq := by simp [initState]
  epochs_ok := allSlots_replicate (shardEpochOk 0) .gcd trivial cfg.n
  acked_durable := by intro h; simp [initState] at h
  fault_budget := by intro h; simp [initState] at h

/-- Theorem 2: `crashRestart` preserves `intactCount` identically (zero durable shard loss). -/
theorem crash_preserves_intact (s : StripeState) (hok : AllSlots (shardEpochOk s.epoch) s.slots) :
    intactCount { s with epoch := s.epoch + 1, slots := s.slots.map wipeVolatile, crashCount := s.crashCount + 1 } =
    intactCount s := by
  unfold intactCount
  dsimp only
  rw [countP_isIntact_wipeVolatile (s.epoch + 1) s.slots]
  exact countP_isIntact_epoch_bump s.epoch (s.epoch + 1) (Nat.le_succ s.epoch) s.slots hok

/-- Theorem 3: `staleMessageDeliver` leaves `intactCount` and `slots` unchanged. -/
theorem stale_message_preserves_intact (s : StripeState) :
    intactCount { s with staleDropped := s.staleDropped + 1 } = intactCount s := rfl

/-- Theorem 4: `commitRepairShard` strictly increases `intactCount` by 1 (restoring durability margin). -/
theorem repair_recovers_margin (s : StripeState) (idx : Nat) (msgEpoch : Nat)
    (hget : getAt s.slots idx = some (.repairing msgEpoch)) :
    intactCount { s with slots := setAt s.slots idx (.clean s.epoch) } = intactCount s + 1 := by
  unfold intactCount
  dsimp only
  have h := countP_setAt (isIntact s.epoch) s.slots idx (.repairing msgEpoch) (.clean s.epoch) hget
  simp only [isIntact, Nat.le_refl, decide_true, ↓reduceIte, Bool.false_eq_true] at h
  omega

/-- Theorem 5: Every single transition of the hardened Forge state machine preserves `SafeInvariant`. -/
theorem step_preserves_safe (cfg : StripeCfg) {s s' : StripeState}
    (hinv : SafeInvariant cfg s) (hstep : Step cfg s s') :
    SafeInvariant cfg s' := by
  cases hstep with
  | writeShard idx old hunacked hget =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [length_setAt, hinv.len_eq]
    · exact allSlots_setAt (shardEpochOk s.epoch) s.slots idx (.clean s.epoch) hinv.epochs_ok (Nat.le_refl s.epoch)
    · intro hack; simp [hunacked] at hack
    · intro hack; simp [hunacked] at hack

  | putAndAck hunacked hquorum =>
    have hlen : s.slots.length = cfg.n := hinv.len_eq
    have hint : cfg.k ≤ intactCount s := by omega
    refine ⟨hlen, hinv.epochs_ok, ?_, ?_⟩
    · intro _; exact hint
    · intro _; exact failed_le_r_of_intact_ge_k cfg s hlen hint

  | driveFail idx old hget hbudget =>
    have hlen' : (setAt s.slots idx .failed).length = cfg.n := by
      rw [length_setAt, hinv.len_eq]
    have hcnt := countP_setAt (isIntact s.epoch) s.slots idx old .failed hget
    have hint' : s.acked = true → cfg.k ≤ countP (isIntact s.epoch) (setAt s.slots idx .failed) := by
      intro hack
      have hcur := hinv.acked_durable hack
      unfold intactCount at hcur
      cases hold : isIntact s.epoch old with
      | false =>
        rw [hold] at hcnt
        simp only [isIntact, Bool.false_eq_true, ↓reduceIte] at hcnt
        omega
      | true =>
        have hlt := hbudget hack hold
        unfold intactCount at hlt
        rw [hold] at hcnt
        simp only [isIntact, Bool.false_eq_true, ↓reduceIte] at hcnt
        omega
    refine ⟨hlen', ?_, hint', ?_⟩
    · exact allSlots_setAt (shardEpochOk s.epoch) s.slots idx .failed hinv.epochs_ok trivial
    · intro hack
      exact failed_le_r_of_intact_ge_k cfg { s with slots := setAt s.slots idx .failed } hlen' (hint' hack)

  | startRepair idx old hget hnonintact hhelpers =>
    have hlen' : (setAt s.slots idx (.repairing (s.epoch + 1))).length = cfg.n := by
      rw [length_setAt, hinv.len_eq]
    have hok_bump : AllSlots (shardEpochOk (s.epoch + 1)) s.slots :=
      allSlots_mono (shardEpochOk s.epoch) (shardEpochOk (s.epoch + 1))
        (fun st hst => by
          cases st with
          | clean e => exact Nat.le_trans hst (Nat.le_succ _)
          | repairing e => exact Nat.le_trans hst (Nat.le_succ _)
          | failed => trivial
          | staleEpoch e => exact Nat.le_trans hst (Nat.le_succ _)
          | gcd => trivial)
        s.slots hinv.epochs_ok
    have hok' : AllSlots (shardEpochOk (s.epoch + 1)) (setAt s.slots idx (.repairing (s.epoch + 1))) :=
      allSlots_setAt (shardEpochOk (s.epoch + 1)) s.slots idx (.repairing (s.epoch + 1))
        hok_bump (Nat.le_refl _)
    have hold_bump : isIntact (s.epoch + 1) old = false := by
      have hget_ok : shardEpochOk s.epoch old :=
        allSlots_getAt (shardEpochOk s.epoch) s.slots idx old hinv.epochs_ok hget
      rw [isIntact_eq_of_epochOk s.epoch (s.epoch + 1) (Nat.le_succ _) old hget_ok]
      exact hnonintact
    have hcnt := countP_setAt (isIntact (s.epoch + 1)) s.slots idx old (.repairing (s.epoch + 1)) hget
    have hbump := countP_isIntact_epoch_bump s.epoch (s.epoch + 1) (Nat.le_succ _) s.slots hinv.epochs_ok
    have hint' : cfg.k ≤ countP (isIntact (s.epoch + 1)) (setAt s.slots idx (.repairing (s.epoch + 1))) := by
      rw [hold_bump] at hcnt
      simp only [isIntact, Bool.false_eq_true, ↓reduceIte] at hcnt
      unfold intactCount at hhelpers
      omega
    refine ⟨hlen', hok', ?_, ?_⟩
    · intro _; exact hint'
    · intro _
      exact failed_le_r_of_intact_ge_k cfg
        { s with epoch := s.epoch + 1, slots := setAt s.slots idx (.repairing (s.epoch + 1)) }
        hlen' hint'

  | commitRepairShard idx msgEpoch hfence hget hhelpers =>
    have hlen' : (setAt s.slots idx (.clean s.epoch)).length = cfg.n := by
      rw [length_setAt, hinv.len_eq]
    have hinc := repair_recovers_margin s idx msgEpoch hget
    have hint' : cfg.k ≤ intactCount { s with slots := setAt s.slots idx (.clean s.epoch) } := by
      omega
    refine ⟨hlen', ?_, ?_, ?_⟩
    · exact allSlots_setAt (shardEpochOk s.epoch) s.slots idx (.clean s.epoch) hinv.epochs_ok (Nat.le_refl _)
    · intro _; exact hint'
    · intro _; exact failed_le_r_of_intact_ge_k cfg { s with slots := setAt s.slots idx (.clean s.epoch) } hlen' hint'

  | gcOldShard idx msgEpoch old hfence hget hguard =>
    have hlen' : (setAt s.slots idx .gcd).length = cfg.n := by
      rw [length_setAt, hinv.len_eq]
    have hcnt := countP_setAt (isIntact s.epoch) s.slots idx old .gcd hget
    have hint' : s.acked = true → cfg.k ≤ countP (isIntact s.epoch) (setAt s.slots idx .gcd) := by
      intro hack
      have hcur := hinv.acked_durable hack
      unfold intactCount at hcur
      cases hold : isIntact s.epoch old with
      | false =>
        rw [hold] at hcnt
        simp only [isIntact, Bool.false_eq_true, ↓reduceIte] at hcnt
        omega
      | true =>
        have hlt := hguard hack hold
        unfold intactCount at hlt
        rw [hold] at hcnt
        simp only [isIntact, Bool.false_eq_true, ↓reduceIte] at hcnt
        omega
    refine ⟨hlen', ?_, hint', ?_⟩
    · exact allSlots_setAt (shardEpochOk s.epoch) s.slots idx .gcd hinv.epochs_ok trivial
    · intro hack
      exact failed_le_r_of_intact_ge_k cfg { s with slots := setAt s.slots idx .gcd } hlen' (hint' hack)

  | markStale idx old hget hguard =>
    have hlen' : (setAt s.slots idx (.staleEpoch s.epoch)).length = cfg.n := by
      rw [length_setAt, hinv.len_eq]
    have hcnt := countP_setAt (isIntact s.epoch) s.slots idx old (.staleEpoch s.epoch) hget
    have hint' : s.acked = true → cfg.k ≤ countP (isIntact s.epoch) (setAt s.slots idx (.staleEpoch s.epoch)) := by
      intro hack
      have hcur := hinv.acked_durable hack
      unfold intactCount at hcur
      cases hold : isIntact s.epoch old with
      | false =>
        rw [hold] at hcnt
        simp only [isIntact, Bool.false_eq_true, ↓reduceIte] at hcnt
        omega
      | true =>
        have hlt := hguard hack hold
        unfold intactCount at hlt
        rw [hold] at hcnt
        simp only [isIntact, Bool.false_eq_true, ↓reduceIte] at hcnt
        omega
    refine ⟨hlen', ?_, hint', ?_⟩
    · exact allSlots_setAt (shardEpochOk s.epoch) s.slots idx (.staleEpoch s.epoch) hinv.epochs_ok (Nat.le_refl _)
    · intro hack
      exact failed_le_r_of_intact_ge_k cfg { s with slots := setAt s.slots idx (.staleEpoch s.epoch) } hlen' (hint' hack)

  | staleMessageDeliver msgEpoch hstale =>
    refine ⟨hinv.len_eq, hinv.epochs_ok, hinv.acked_durable, hinv.fault_budget⟩

  | crashRestart =>
    have hlen' : (s.slots.map wipeVolatile).length = cfg.n := by
      rw [length_map_wipe, hinv.len_eq]
    have hok' : AllSlots (shardEpochOk (s.epoch + 1)) (s.slots.map wipeVolatile) :=
      allSlots_map (shardEpochOk s.epoch) (shardEpochOk (s.epoch + 1)) wipeVolatile
        (fun st hst => by
          cases st with
          | clean e => exact Nat.le_trans hst (Nat.le_succ _)
          | repairing _ => trivial
          | failed => trivial
          | staleEpoch e => exact Nat.le_trans hst (Nat.le_succ _)
          | gcd => trivial)
        s.slots hinv.epochs_ok
    have hint_eq := crash_preserves_intact s hinv.epochs_ok
    have hint' : s.acked = true →
        cfg.k ≤ intactCount { s with epoch := s.epoch + 1, slots := s.slots.map wipeVolatile, crashCount := s.crashCount + 1 } := by
      intro hack
      rw [hint_eq]
      exact hinv.acked_durable hack
    refine ⟨hlen', hok', hint', ?_⟩
    · intro hack
      exact failed_le_r_of_intact_ge_k cfg
        { s with epoch := s.epoch + 1, slots := s.slots.map wipeVolatile, crashCount := s.crashCount + 1 }
        hlen' (hint' hack)

/-- Theorem 6: Multi-step induction: every reachable state from any safe state stays safe. -/
theorem stepStar_preserves_safe (cfg : StripeCfg) {s s' : StripeState}
    (hinv : SafeInvariant cfg s) (hstar : StepStar cfg s s') :
    SafeInvariant cfg s' := by
  induction hstar with
  | refl => exact hinv
  | tail _ hstep ih => exact step_preserves_safe cfg ih hstep

/-- Theorem 7 (Master Reachability Safety): No acknowledged object in any reachable state
    can ever drop below `k` intact, verified, non-stale shards, nor exceed `r` failed drives. -/
theorem reachable_safe (cfg : StripeCfg) {s : StripeState}
    (hreach : StepStar cfg (initState cfg) s) :
    (s.acked = true → cfg.k ≤ intactCount s) ∧
    (s.acked = true → failedCount s ≤ cfg.r) := by
  have h := stepStar_preserves_safe cfg (init_safe cfg) hreach
  exact ⟨h.acked_durable, h.fault_budget⟩

/-- Theorem 8: Concrete Forge `[12, 9]` stripe (`r = 3`) reachability durability guarantee. -/
theorem forge_12_9_reachable_durable {s : StripeState}
    (hreach : StepStar cfg_12_9 (initState cfg_12_9) s) (hack : s.acked = true) :
    9 ≤ intactCount s ∧ failedCount s ≤ 3 :=
  ⟨(reachable_safe cfg_12_9 hreach).1 hack, (reachable_safe cfg_12_9 hreach).2 hack⟩

/-- Theorem 9: Concrete Forge `[14, 10]` stripe (`r = 4`) reachability durability guarantee. -/
theorem forge_14_10_reachable_durable {s : StripeState}
    (hreach : StepStar cfg_14_10 (initState cfg_14_10) s) (hack : s.acked = true) :
    10 ≤ intactCount s ∧ failedCount s ≤ 4 :=
  ⟨(reachable_safe cfg_14_10 hreach).1 hack, (reachable_safe cfg_14_10 hreach).2 hack⟩

/-- Theorem 10: Concrete Forge `[20, 16]` stripe (`r = 4`) reachability durability guarantee. -/
theorem forge_20_16_reachable_durable {s : StripeState}
    (hreach : StepStar cfg_20_16 (initState cfg_20_16) s) (hack : s.acked = true) :
    16 ≤ intactCount s ∧ failedCount s ≤ 4 :=
  ⟨(reachable_safe cfg_20_16 hreach).1 hack, (reachable_safe cfg_20_16 hreach).2 hack⟩

/-! ## 5. Machine-Checked Necessity / Counterexample Theorems -/

/-- Buggy transition relation 1: GC counts in-flight `repairing` shards as durable `clean`. -/
inductive BuggyStep_UnguardedGC (cfg : StripeCfg) : StripeState → StripeState → Prop where
  | normal {s s' : StripeState} : Step cfg s s' → BuggyStep_UnguardedGC cfg s s'
  | unsafeGcCountingRepairing (s : StripeState) (idx : Nat) (old : ShardState)
      (hget : getAt s.slots idx = some old)
      (hbuggyGuard : cfg.k < intactCount s + repairingCount s) :
      BuggyStep_UnguardedGC cfg s { s with slots := setAt s.slots idx .gcd }

inductive BuggyStar_UnguardedGC (cfg : StripeCfg) : StripeState → StripeState → Prop where
  | refl (s : StripeState) : BuggyStar_UnguardedGC cfg s s
  | tail {s1 s2 s3 : StripeState} :
      BuggyStar_UnguardedGC cfg s1 s2 → BuggyStep_UnguardedGC cfg s2 s3 → BuggyStar_UnguardedGC cfg s1 s3

/-- Theorem 11 (Necessity Counterexample 1): Allowing GC to count `repairing` shards as clean
    admits a concrete reachable execution on `[4, 2]` (`r = 2`) where an acknowledged object
    drops to `1 < 2 = k` intact shards after a mid-repair crash. -/
theorem counterexample_unguarded_gc_violates_safety :
    ∃ s : StripeState,
      BuggyStar_UnguardedGC cfg_4_2 (initState cfg_4_2) s ∧
      s.acked = true ∧
      intactCount s < cfg_4_2.k := by
  let s0 : StripeState := initState cfg_4_2
  let s1 : StripeState := { s0 with slots := setAt s0.slots 0 (.clean 0) }
  let s2 : StripeState := { s1 with slots := setAt s1.slots 1 (.clean 0) }
  let s3 : StripeState := { s2 with slots := setAt s2.slots 2 (.clean 0) }
  let s4 : StripeState := { s3 with slots := setAt s3.slots 3 (.clean 0) }
  let s5 : StripeState := { s4 with acked := true }
  let s6 : StripeState := { s5 with slots := setAt s5.slots 0 .failed }
  let s7 : StripeState := { s6 with slots := setAt s6.slots 1 .failed }
  let s8 : StripeState := { s7 with epoch := 1, slots := setAt s7.slots 0 (.repairing 1) }
  let s9 : StripeState := { s8 with slots := setAt s8.slots 2 .gcd }
  let s10 : StripeState :=
    { s9 with epoch := 2, slots := s9.slots.map wipeVolatile, crashCount := 1 }
  refine ⟨s10, ?_, rfl, ?_⟩
  · have t1 : Step cfg_4_2 s0 s1 := Step.writeShard s0 0 .gcd rfl rfl
    have t2 : Step cfg_4_2 s1 s2 := Step.writeShard s1 1 .gcd rfl rfl
    have t3 : Step cfg_4_2 s2 s3 := Step.writeShard s2 2 .gcd rfl rfl
    have t4 : Step cfg_4_2 s3 s4 := Step.writeShard s3 3 .gcd rfl rfl
    have t5 : Step cfg_4_2 s4 s5 := Step.putAndAck s4 rfl (by decide)
    have t6 : Step cfg_4_2 s5 s6 := Step.driveFail s5 0 (.clean 0) rfl (by intro _ _; decide)
    have t7 : Step cfg_4_2 s6 s7 := Step.driveFail s6 1 (.clean 0) rfl (by intro _ _; decide)
    have t8 : Step cfg_4_2 s7 s8 := Step.startRepair s7 0 .failed rfl rfl (by decide)
    have t9 : BuggyStep_UnguardedGC cfg_4_2 s8 s9 :=
      BuggyStep_UnguardedGC.unsafeGcCountingRepairing s8 2 (.clean 0) rfl (by decide)
    have t10 : Step cfg_4_2 s9 s10 := Step.crashRestart s9
    exact BuggyStar_UnguardedGC.tail
      (BuggyStar_UnguardedGC.tail
        (BuggyStar_UnguardedGC.tail
          (BuggyStar_UnguardedGC.tail
            (BuggyStar_UnguardedGC.tail
              (BuggyStar_UnguardedGC.tail
                (BuggyStar_UnguardedGC.tail
                  (BuggyStar_UnguardedGC.tail
                    (BuggyStar_UnguardedGC.tail
                      (BuggyStar_UnguardedGC.tail (BuggyStar_UnguardedGC.refl s0) (.normal t1))
                      (.normal t2))
                    (.normal t3))
                  (.normal t4))
                (.normal t5))
              (.normal t6))
            (.normal t7))
          (.normal t8))
        t9)
      (.normal t10)
  · decide

/-- Buggy transition relation 2: Missing epoch fence on delayed GC RPC.
    An old-epoch GC command (`msgEpoch < s.epoch`), authorized earlier when excess clean shards
    existed, executes without verifying `msgEpoch = s.epoch` or current live quorum. -/
inductive BuggyStep_UnfencedStaleGC (cfg : StripeCfg) : StripeState → StripeState → Prop where
  | normal {s s' : StripeState} : Step cfg s s' → BuggyStep_UnfencedStaleGC cfg s s'
  | unsafeDeliverStaleGC (s : StripeState) (idx : Nat) (msgEpoch : Nat) (old : ShardState)
      (hstale : msgEpoch < s.epoch)
      (hget : getAt s.slots idx = some old) :
      BuggyStep_UnfencedStaleGC cfg s { s with slots := setAt s.slots idx .gcd }

inductive BuggyStar_UnfencedStaleGC (cfg : StripeCfg) : StripeState → StripeState → Prop where
  | refl (s : StripeState) : BuggyStar_UnfencedStaleGC cfg s s
  | tail {s1 s2 s3 : StripeState} :
      BuggyStar_UnfencedStaleGC cfg s1 s2 → BuggyStep_UnfencedStaleGC cfg s2 s3 → BuggyStar_UnfencedStaleGC cfg s1 s3

/-- Theorem 12 (Necessity Counterexample 2): Dropping epoch fencing on stale-epoch GC RPCs
    admits a concrete reachable trace on `[4, 2]` (`r = 2`) violating durability (`1 < 2 = k`). -/
theorem counterexample_unfenced_stale_gc_violates_safety :
    ∃ s : StripeState,
      BuggyStar_UnfencedStaleGC cfg_4_2 (initState cfg_4_2) s ∧
      s.acked = true ∧
      intactCount s < cfg_4_2.k := by
  let s0 : StripeState := initState cfg_4_2
  let s1 : StripeState := { s0 with slots := setAt s0.slots 0 (.clean 0) }
  let s2 : StripeState := { s1 with slots := setAt s1.slots 1 (.clean 0) }
  let s3 : StripeState := { s2 with slots := setAt s2.slots 2 (.clean 0) }
  let s4 : StripeState := { s3 with slots := setAt s3.slots 3 (.clean 0) }
  let s5 : StripeState := { s4 with acked := true }
  let s6 : StripeState := { s5 with slots := setAt s5.slots 0 .failed }
  let s7 : StripeState := { s6 with slots := setAt s6.slots 1 .failed }
  let s8 : StripeState := { s7 with epoch := 1, slots := setAt s7.slots 0 (.repairing 1) }
  let s9 : StripeState := { s8 with slots := setAt s8.slots 2 .gcd }
  refine ⟨s9, ?_, rfl, ?_⟩
  · have t1 : Step cfg_4_2 s0 s1 := Step.writeShard s0 0 .gcd rfl rfl
    have t2 : Step cfg_4_2 s1 s2 := Step.writeShard s1 1 .gcd rfl rfl
    have t3 : Step cfg_4_2 s2 s3 := Step.writeShard s2 2 .gcd rfl rfl
    have t4 : Step cfg_4_2 s3 s4 := Step.writeShard s3 3 .gcd rfl rfl
    have t5 : Step cfg_4_2 s4 s5 := Step.putAndAck s4 rfl (by decide)
    have t6 : Step cfg_4_2 s5 s6 := Step.driveFail s5 0 (.clean 0) rfl (by intro _ _; decide)
    have t7 : Step cfg_4_2 s6 s7 := Step.driveFail s6 1 (.clean 0) rfl (by intro _ _; decide)
    have t8 : Step cfg_4_2 s7 s8 := Step.startRepair s7 0 .failed rfl rfl (by decide)
    have t9 : BuggyStep_UnfencedStaleGC cfg_4_2 s8 s9 :=
      BuggyStep_UnfencedStaleGC.unsafeDeliverStaleGC s8 2 0 (.clean 0) (by decide) rfl
    exact BuggyStar_UnfencedStaleGC.tail
      (BuggyStar_UnfencedStaleGC.tail
        (BuggyStar_UnfencedStaleGC.tail
          (BuggyStar_UnfencedStaleGC.tail
            (BuggyStar_UnfencedStaleGC.tail
              (BuggyStar_UnfencedStaleGC.tail
                (BuggyStar_UnfencedStaleGC.tail
                  (BuggyStar_UnfencedStaleGC.tail
                    (BuggyStar_UnfencedStaleGC.tail (BuggyStar_UnfencedStaleGC.refl s0) (.normal t1))
                    (.normal t2))
                  (.normal t3))
                (.normal t4))
              (.normal t5))
            (.normal t6))
          (.normal t7))
        (.normal t8))
      t9
  · decide

/-- Buggy transition relation 3: Under-quorum acknowledgment (`k + r - 1` clean shards)
    followed by `r` concurrent drive failures (the advertised fault budget). -/
inductive BuggyStep_UnderQuorumAck (cfg : StripeCfg) : StripeState → StripeState → Prop where
  | normal {s s' : StripeState} : Step cfg s s' → BuggyStep_UnderQuorumAck cfg s s'
  | unsafeUnderQuorumAck (s : StripeState)
      (hunacked : s.acked = false)
      (hweak : cfg.k + cfg.r - 1 ≤ intactCount s) :
      BuggyStep_UnderQuorumAck cfg s { s with acked := true }
  | driveFailWithinR (s : StripeState) (idx : Nat) (old : ShardState)
      (hget : getAt s.slots idx = some old)
      (hwithinR : failedCount s < cfg.r) :
      BuggyStep_UnderQuorumAck cfg s { s with slots := setAt s.slots idx .failed }

inductive BuggyStar_UnderQuorumAck (cfg : StripeCfg) : StripeState → StripeState → Prop where
  | refl (s : StripeState) : BuggyStar_UnderQuorumAck cfg s s
  | tail {s1 s2 s3 : StripeState} :
      BuggyStar_UnderQuorumAck cfg s1 s2 → BuggyStep_UnderQuorumAck cfg s2 s3 → BuggyStar_UnderQuorumAck cfg s1 s3

/-- Theorem 13 (Necessity Counterexample 3): Acknowledging with only `k + r - 1` clean shards
    allows `r` drive failures (within the advertised `r`-fault budget) to lose the object. -/
theorem counterexample_underquorum_ack_violates_safety :
    ∃ s : StripeState,
      BuggyStar_UnderQuorumAck cfg_4_2 (initState cfg_4_2) s ∧
      s.acked = true ∧
      failedCount s ≤ cfg_4_2.r ∧
      intactCount s < cfg_4_2.k := by
  let s0 : StripeState := initState cfg_4_2
  let s1 : StripeState := { s0 with slots := setAt s0.slots 0 (.clean 0) }
  let s2 : StripeState := { s1 with slots := setAt s1.slots 1 (.clean 0) }
  let s3 : StripeState := { s2 with slots := setAt s2.slots 2 (.clean 0) }
  let s4 : StripeState := { s3 with acked := true }
  let s5 : StripeState := { s4 with slots := setAt s4.slots 0 .failed }
  let s6 : StripeState := { s5 with slots := setAt s5.slots 1 .failed }
  refine ⟨s6, ?_, rfl, by decide, by decide⟩
  · have t1 : Step cfg_4_2 s0 s1 := Step.writeShard s0 0 .gcd rfl rfl
    have t2 : Step cfg_4_2 s1 s2 := Step.writeShard s1 1 .gcd rfl rfl
    have t3 : Step cfg_4_2 s2 s3 := Step.writeShard s2 2 .gcd rfl rfl
    have t4 : BuggyStep_UnderQuorumAck cfg_4_2 s3 s4 :=
      BuggyStep_UnderQuorumAck.unsafeUnderQuorumAck s3 rfl (by decide)
    have t5 : BuggyStep_UnderQuorumAck cfg_4_2 s4 s5 :=
      BuggyStep_UnderQuorumAck.driveFailWithinR s4 0 (.clean 0) rfl (by decide)
    have t6 : BuggyStep_UnderQuorumAck cfg_4_2 s5 s6 :=
      BuggyStep_UnderQuorumAck.driveFailWithinR s5 1 (.clean 0) rfl (by decide)
    exact BuggyStar_UnderQuorumAck.tail
      (BuggyStar_UnderQuorumAck.tail
        (BuggyStar_UnderQuorumAck.tail
          (BuggyStar_UnderQuorumAck.tail
            (BuggyStar_UnderQuorumAck.tail
              (BuggyStar_UnderQuorumAck.tail (BuggyStar_UnderQuorumAck.refl s0) (.normal t1))
              (.normal t2))
            (.normal t3))
          t4)
        t5)
      t6

end ForgeRepairSafety

-- Kernel axiom audit: verify zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms
#print axioms ForgeRepairSafety.init_safe
#print axioms ForgeRepairSafety.crash_preserves_intact
#print axioms ForgeRepairSafety.stale_message_preserves_intact
#print axioms ForgeRepairSafety.repair_recovers_margin
#print axioms ForgeRepairSafety.step_preserves_safe
#print axioms ForgeRepairSafety.stepStar_preserves_safe
#print axioms ForgeRepairSafety.reachable_safe
#print axioms ForgeRepairSafety.forge_12_9_reachable_durable
#print axioms ForgeRepairSafety.forge_14_10_reachable_durable
#print axioms ForgeRepairSafety.forge_20_16_reachable_durable
#print axioms ForgeRepairSafety.counterexample_unguarded_gc_violates_safety
#print axioms ForgeRepairSafety.counterexample_unfenced_stale_gc_violates_safety
#print axioms ForgeRepairSafety.counterexample_underquorum_ack_violates_safety
