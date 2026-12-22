/-
  Campaign 1 (`Mosaic Codes`) — Sprint 3 Complete Pure-Kernel Lean 4.20.0 Formalization
  File: ZeroSkipObstruction.lean

  ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO external dependencies (pure Lean 4 core `Init`).
  Verified via `lean ZeroSkipObstruction.lean` on Lean 4.20.0.

  Closes the Sprint-2 MDS-to-double-counting formalization gap AND formalizes Astra's
  `D = 8, u = (6, 6, 6, 6)` matching-deletion repair directly from an explicit `MDSCutSetCode` model:

    - Explicit `MDSCutSetCode n` structure (support indicator `supp : Fin n → Fin n → Fin 16 → Bool`,
      subspace intersection dimension `D : Fin n → Fin n → Nat`, and the 4 MDS cut-set rank axioms:
      single-node recovery `mds_single`, self-intersection `mds_pair_cap_self`, pair-intersection
      `mds_pair_cap`, and pair-union `mds_pair_cup`).
    - Proves from `MDSCutSetCode` with ZERO opaque hypotheses:
        1. `s_min_four_of_code`             : `P_max` forces `|S_{ij}| ≥ 4` for all `i ≠ j`
        2. `pair_cutset_feasible`           : MDS cut-set axioms force `pairFeasible = true`
                                              (including the `at most 3 helpers have o_j < ceil(D/4)`
                                              lemma and the disjoint `P_lt / R_set` bound)
        3. `zero_skip_20_16_a16_p90`        : `[20, 16], α = 16`, 1-run/helper, `P_max ≤ 90` → `False`
                                              (Sprint-2 Boundary-Arch, margin `+120` in ×10;
                                               derives BOTH `hLHS` and `hRHS` from `MDSCutSetCode 20`)
        4. `zero_skip_20_16_a16_p88`        : `[20, 16], α = 16`, 1-run/helper, `P_max ≤ 88` → `False`
        5. `zero_skip_32_28_a16_p149`       : `[32, 28], α = 16`, 1-run/helper, `P_max ≤ 149` → `False`
        6. `zero_skip_14_10_a16_p57`        : `[14, 10], α = 16`, 1-run/helper, `P_max ≤ 57` → `False`
        7. `two_run_20_16_a16_mean_lb`      : `[20, 16], α = 16`, `≤ 2`-run/helper, `P_max ≤ 81`
                                              → `1557 ≤ T` (`E_tot ≥ 37`, `P_mean ≥ 77.85` pages),
                                              formally proving Astra's `D = 8` matching-deletion repair
                                              for ALL matching sizes `m ≥ 0` directly from `MDSCutSetCode 20`!
        8. `two_run_20_16_a16_p77`          : `[20, 16], α = 16`, `≤ 2`-run/helper, `P_max ≤ 77` → `False`
-/

namespace MosaicObstruction

/-! ## Section 1: Pure-Core Elementary Helpers (`binom2`, convexity, `s_min` forcing) -/

/-- Exact integer `C(m, 2) = m * (m - 1) / 2`. -/
def binom2 (m : Nat) : Nat := m * (m - 1) / 2

/-- Pure-core parity lemma: `m * (m - 1)` is always even. -/
theorem mul_pred_even (m : Nat) : m * (m - 1) % 2 = 0 := by
  induction m with
  | zero => simp
  | succ m' ih =>
    cases m' with
    | zero => simp
    | succ m'' =>
      have h : (m'' + 2) * (m'' + 1) = (m'' + 1) * m'' + 2 * (m'' + 1) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [show m'' + 1 + 1 = m'' + 2 from rfl, h]
      omega

/-- Pure-core parity lemma: `k * (k + 1)` is always even. -/
theorem mul_succ_even (k : Nat) : k * (k + 1) % 2 = 0 := by
  have h := mul_pred_even (k + 1)
  have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
  simp only [Nat.add_sub_cancel] at h
  rw [hcomm] at h
  exact h

/-- Pascal recurrence for `binom2`: `binom2 (m + 1) = binom2 m + m`. -/
theorem binom2_succ (m : Nat) : binom2 (m + 1) = binom2 m + m := by
  unfold binom2
  have h1 : (m + 1) * m = m * (m - 1) + 2 * m := by
    cases m with
    | zero => simp
    | succ m' =>
      simp [Nat.add_mul, Nat.mul_add]
      omega
  have hm := mul_pred_even m
  simp only [Nat.add_sub_cancel]
  rw [h1]
  omega

/-- Exact tangent convexity for `binom2`: for all `m, k : Nat`,
    `k * m ≤ binom2 m + k * (k + 1) / 2`. -/
theorem binom2_tangent (m k : Nat) : k * m ≤ binom2 m + k * (k + 1) / 2 := by
  unfold binom2
  have h2 : 2 * (k * m) ≤ m * (m - 1) + k * (k + 1) := by
    by_cases hmk : m ≤ k
    · cases m with
      | zero => simp
      | succ m' =>
        have hdiff : ∃ d, k = m' + 1 + d := ⟨k - (m' + 1), by omega⟩
        rcases hdiff with ⟨d, rfl⟩
        have h1 : (m' + 1 + d) * (m' + 1 + d + 1)
                  = (m' + 1) * (m' + 1) + 2 * (d * (m' + 1)) + (m' + 1) + d * d + d := by
          simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm d m']
          omega
        have h2' : (m' + 1) * m' + (m' + 1) = (m' + 1) * (m' + 1) := by
          simp [Nat.mul_add]
        have h3 : 2 * ((m' + 1 + d) * (m' + 1))
                  = 2 * ((m' + 1) * (m' + 1)) + 2 * (d * (m' + 1)) := by
          simp [Nat.add_mul, Nat.mul_add]
          omega
        simp only [Nat.add_sub_cancel]
        omega
    · have hdiff : ∃ d, m = k + 1 + d := ⟨m - (k + 1), by omega⟩
      rcases hdiff with ⟨d, rfl⟩
      have h1 : (k + 1 + d) * (k + d) = k * k + k + 2 * (d * k) + d * d + d := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm d k]
        omega
      have h2' : k * (k + 1) = k * k + k := by
        simp [Nat.mul_add]
      have h3 : 2 * (k * (k + 1 + d)) = 2 * (k * k) + 2 * k + 2 * (d * k) := by
        simp [Nat.mul_add, Nat.mul_comm]
        omega
      have hsub : k + 1 + d - 1 = k + d := by omega
      rw [hsub]
      omega
  have hm := mul_pred_even m
  have hk := mul_succ_even k
  omega

/-- Scaled tangent convexity for the Sprint-2 Boundary-Arch theorem. -/
theorem arch_tangent_21 (m : Nat) : 21 * m ≤ 10 * binom2 m + 33 := by
  have h2 : 2 * m ≤ binom2 m + 3 := by simpa using binom2_tangent m 2
  have h3 : 3 * m ≤ binom2 m + 6 := by simpa using binom2_tangent m 3
  omega

theorem arch_tangent_30 (m : Nat) : 30 * m ≤ 10 * binom2 m + 60 := by
  have h3 : 3 * m ≤ binom2 m + 6 := by simpa using binom2_tangent m 3
  omega

theorem arch_tangent_39 (m : Nat) : 39 * m ≤ 10 * binom2 m + 96 := by
  have h3 : 3 * m ≤ binom2 m + 6 := by simpa using binom2_tangent m 3
  have h4 : 4 * m ≤ binom2 m + 10 := by simpa using binom2_tangent m 4
  omega

/-- Elementary `s_min = 4` forcing lemma for `r = 4, α = 16`. -/
theorem s_min_forcing_r4_a16 (s1 s2 s3 s4 m_rest : Nat)
    (hord : s1 ≤ s2 ∧ s2 ≤ s3 ∧ s3 ≤ s4)
    (hmds : s1 + s2 + s3 + s4 ≥ 16)
    (hlt : s1 ≤ 3) :
    s4 ≥ 5 ∧ s1 + s2 + s3 + s4 + m_rest * s4 ≥ 16 + m_rest * 5 := by
  have hs4 : s4 ≥ 5 := by omega
  constructor
  · exact hs4
  · have hmul : m_rest * 5 ≤ m_rest * s4 := Nat.mul_le_mul_left m_rest hs4
    omega

theorem s_min_20_16 (s1 s2 s3 s4 : Nat) (hord : s1 ≤ s2 ∧ s2 ≤ s3 ∧ s3 ≤ s4)
    (hmds : s1 + s2 + s3 + s4 ≥ 16) (hP : s1 + s2 + s3 + s4 + 15 * s4 ≤ 90) : s1 ≥ 4 := by
  by_cases h : s1 ≥ 4
  · exact h
  · have ⟨_, hge⟩ := s_min_forcing_r4_a16 s1 s2 s3 s4 15 hord hmds (by omega)
    omega

theorem s_min_32_28 (s1 s2 s3 s4 : Nat) (hord : s1 ≤ s2 ∧ s2 ≤ s3 ∧ s3 ≤ s4)
    (hmds : s1 + s2 + s3 + s4 ≥ 16) (hP : s1 + s2 + s3 + s4 + 27 * s4 ≤ 150) : s1 ≥ 4 := by
  by_cases h : s1 ≥ 4
  · exact h
  · have ⟨_, hge⟩ := s_min_forcing_r4_a16 s1 s2 s3 s4 27 hord hmds (by omega)
    omega

theorem s_min_14_10 (s1 s2 s3 s4 : Nat) (hord : s1 ≤ s2 ∧ s2 ≤ s3 ∧ s3 ≤ s4)
    (hmds : s1 + s2 + s3 + s4 ≥ 16) (hP : s1 + s2 + s3 + s4 + 9 * s4 ≤ 60) : s1 ≥ 4 := by
  by_cases h : s1 ≥ 4
  · exact h
  · have ⟨_, hge⟩ := s_min_forcing_r4_a16 s1 s2 s3 s4 9 hord hmds (by omega)
    omega


/-! ## Section 2: Pure-Core List Summation, Sorting, and Unordered-Pair Double Counting -/

def sumList {α : Type} (L : List α) (f : α → Nat) : Nat :=
  L.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl
@[simp] theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    sumList (L1 ++ L2) f = sumList L1 f + sumList L2 f := by
  induction L1 with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem sumList_add {α : Type} (L : List α) (f g : α → Nat) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sumList_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : sumList L f ≤ sumList L g := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp; omega

theorem sumList_congr {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [hx, hxs]

theorem sumList_const {α : Type} (L : List α) (c : Nat) :
    sumList L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem sumList_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem sumList_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    sumList L1 (fun x => sumList L2 (fun y => f x y)) =
    sumList L2 (fun y => sumList L1 (fun x => f x y)) := by
  induction L1 with
  | nil =>
    simp only [sumList_nil]
    induction L2 with
    | nil => rfl
    | cons y ys ih => rw [sumList_cons, Nat.zero_add, ← ih]
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    rw [← sumList_add]

theorem sumList_perm {α : Type} {L1 L2 : List α} (hp : L1.Perm L2) (f : α → Nat) :
    sumList L1 f = sumList L2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y L => simp; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem sumList_filter_split {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    sumList L f = sumList (L.filter p) f + sumList (L.filter (fun x => !p x)) f := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp [List.filter, hpx, ih] <;> omega

theorem length_filter_split {α : Type} (L : List α) (p : α → Bool) :
    L.length = (L.filter p).length + (L.filter (fun x => !p x)).length := by
  have h := sumList_filter_split L p (fun _ => 1)
  simp only [sumList_const, Nat.mul_one] at h
  exact h

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem sumList_ite_bool {α : Type} (L : List α) (p : α → Bool) (c : Nat) :
    sumList L (fun x => if p x then c else 0) = (L.filter p).length * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp [List.filter, hpx, ih, Nat.succ_mul] <;> omega

theorem sumList_filter_le {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    sumList (L.filter p) f ≤ sumList L f := by
  have h := sumList_filter_split L p f
  omega

/-- Insertion sort by a `Nat` key (pure `Init`, preserves `List.Perm` and `List.Nodup`). -/
def insertBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

def sortBy {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortBy key xs)

theorem insertBy_perm {α : Type} (key : α → Nat) (x : α) (L : List α) :
    (insertBy key x L).Perm (x :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertBy
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α : Type} (key : α → Nat) (L : List α) :
    (sortBy key L).Perm L := by
  induction L with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    exact (insertBy_perm key x (sortBy key xs)).trans (List.Perm.cons x ih)

theorem insertBy_sorted {α : Type} (key : α → Nat) (x : α) (L : List α)
    (hL : L.Pairwise (fun a b => key a ≤ key b)) :
    (insertBy key x L).Pairwise (fun a b => key a ≤ key b) := by
  induction L with
  | nil => simp [insertBy]
  | cons y ys ih =>
    unfold insertBy
    split
    · rename_i hxy
      rw [List.pairwise_cons] at hL ⊢
      refine ⟨?_, List.pairwise_cons.mpr hL⟩
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h => subst h; exact hxy
      | inr h => exact Nat.le_trans hxy (hL.1 z h)
    · rename_i hxy
      rw [List.pairwise_cons] at hL ⊢
      refine ⟨?_, ih hL.2⟩
      intro z hz
      have hmem := (insertBy_perm key x ys).mem_iff.mp hz
      cases List.mem_cons.mp hmem with
      | inl h => subst h; omega
      | inr h => exact hL.1 z h

theorem sortBy_sorted {α : Type} (key : α → Nat) (L : List α) :
    (sortBy key L).Pairwise (fun a b => key a ≤ key b) := by
  induction L with
  | nil => simp [sortBy]
  | cons x xs ih => exact insertBy_sorted key x (sortBy key xs) ih

/-- All unordered pairs `(x, y)` from a list `L` preserving order (`x` precedes `y` in `L`). -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ pairsOf xs

theorem pairsOf_length {α : Type} (L : List α) :
    (pairsOf L).length = binom2 L.length := by
  induction L with
  | nil => simp [pairsOf, binom2]
  | cons x xs ih =>
    simp [pairsOf, ih, binom2_succ, Nat.add_comm]

theorem pairsOf_mem_imp {α : Type} {L : List α} {p : α × α} (h : p ∈ pairsOf L) :
    p.1 ∈ L ∧ p.2 ∈ L := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
    simp only [pairsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | hrest
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem x hy⟩
    · have ⟨h1, h2⟩ := ih hrest
      exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2⟩

theorem pairsOf_nodup_ne {α : Type} {L : List α} (hnd : L.Nodup) {p : α × α}
    (h : p ∈ pairsOf L) : p.1 ≠ p.2 := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [pairsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | hrest
    · intro heq
      have hxy : x = y := heq
      exact hnd.1 (hxy ▸ hy)
    · exact ih hnd.2 hrest

/-- Exact pair-counting identity:
    `binom2 (L.filter p).length = ((pairsOf L).filter (fun xy => p xy.1 && p xy.2)).length`. -/
theorem binom2_filter_eq_pairsOf {α : Type} (L : List α) (p : α → Bool) :
    binom2 (L.filter p).length =
    ((pairsOf L).filter (fun xy => p xy.1 && p xy.2)).length := by
  induction L with
  | nil => simp [pairsOf, binom2]
  | cons x xs ih =>
    simp only [pairsOf, List.filter_append, List.length_append]
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      have hzero : ((xs.map fun y => (x, y)).filter (fun xy => p xy.1 && p xy.2)).length = 0 := by
        clear ih
        induction xs with
        | nil => rfl
        | cons y ys iys => simp [hpx, iys]
      rw [hzero, Nat.zero_add]
      exact ih
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons, binom2_succ]
      have hmap : ((xs.map fun y => (x, y)).filter (fun xy => p xy.1 && p xy.2)).length =
                  (xs.filter p).length := by
        clear ih
        induction xs with
        | nil => rfl
        | cons y ys iys =>
          cases hpy : p y <;> simp [List.filter_cons, hpx, hpy, iys]
      rw [hmap, ih, Nat.add_comm]

/-- Sum of `g ik.1 + g ik.2` over all unordered pairs in `L` equals `(L.length - 1) * sumList L g`. -/
theorem sumList_pairsOf_add {α : Type} (L : List α) (g : α → Nat) :
    sumList (pairsOf L) (fun ik => g ik.1 + g ik.2) = (L.length - 1) * sumList L g := by
  induction L with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    simp only [pairsOf, sumList_append, sumList_map, ih, List.length_cons, sumList_cons,
               Nat.add_sub_cancel]
    have h1 : sumList xs (fun y => g x + g y) = xs.length * g x + sumList xs g := by
      rw [sumList_add, sumList_const]
    rw [h1]
    cases xs with
    | nil => simp
    | cons z zs =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      have h2 : (zs.length + 1) * (g x + sumList (z :: zs) g)
                = (zs.length + 1) * g x + (zs.length + 1) * sumList (z :: zs) g :=
        Nat.mul_add _ _ _
      have h3 : (zs.length + 1) * sumList (z :: zs) g
                = sumList (z :: zs) g + zs.length * sumList (z :: zs) g := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

/-- Sum of `f ik.1 ik.2 + f ik.2 ik.1` over unordered pairs equals the off-diagonal double sum. -/
theorem sumList_pairsOf_symm {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f : α → α → Nat) :
    sumList (pairsOf L) (fun ik => f ik.1 ik.2 + f ik.2 ik.1) =
    sumList L (fun x => sumList L (fun y => if y = x then 0 else f x y)) := by
  induction L with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [pairsOf, sumList_append, sumList_map, ih hnd.2, sumList_cons, ↓reduceIte, Nat.zero_add]
    have hfirst : sumList xs (fun y => if y = x then 0 else f x y) = sumList xs (fun y => f x y) := by
      apply sumList_congr
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      simp [hne]
    have hrest : sumList xs (fun z => (if x = z then 0 else f z x) + sumList xs (fun y => if y = z then 0 else f z y))
                 = sumList xs (fun z => f z x) + sumList xs (fun z => sumList xs (fun y => if y = z then 0 else f z y)) := by
      rw [sumList_add]
      congr 1
      apply sumList_congr
      intro z hz
      have hne : x ≠ z := fun h => hnd.1 (h ▸ hz)
      simp [hne]
    rw [hfirst, hrest, sumList_add]
    simp only [Nat.add_assoc]

/-- Injective map from a `Nodup` list `M` into a `Nodup` list `K` preserves length bound. -/
theorem length_le_of_inj_mem {α : Type} [DecidableEq α] (M K : List α) (f : α → α)
    (hndM : M.Nodup)
    (hmem : ∀ x ∈ M, f x ∈ K)
    (hinj : ∀ x ∈ M, ∀ y ∈ M, f x = f y → x = y) :
    M.length ≤ K.length := by
  have hndMap : (M.map f).Nodup := by
    induction M with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hndM
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hndM.2 (fun y hy => hmem y (List.mem_cons_of_mem x hy))
        (fun a ha b hb hab => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)⟩
      intro hfx
      rw [List.mem_map] at hfx
      rcases hfx with ⟨y, hy, hfy⟩
      have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
      subst hxy
      exact hndM.1 hy
  have hsub : ∀ z ∈ M.map f, z ∈ K := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hmem x hx
  have hlen : (M.map f).length ≤ K.length := by
    generalize hL : M.map f = L at hndMap hsub ⊢
    clear hL hndM hmem hinj M f
    induction L generalizing K with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hndMap
      have hxK : x ∈ K := hsub x (List.mem_cons_self ..)
      have hperm : K.Perm (x :: K.erase x) := List.perm_cons_erase hxK
      have hKlen : K.length = (K.erase x).length + 1 := by
        rw [hperm.length_eq, List.length_cons]
      have hsub' : ∀ z ∈ xs, z ∈ K.erase x := by
        intro z hz
        have hne : z ≠ x := fun h => hndMap.1 (h ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem x hz))
      have hle := ih (K.erase x) hndMap.2 hsub'
      simp [hKlen]; omega
  simpa using hlen

/-- Sum over `K` of `E` is at least `c * M.length` whenever `f : M → K` is injective and `E (f x) ≥ c`. -/
theorem sumList_ge_of_inj_mem {α : Type} [DecidableEq α] (M K : List α) (f : α → α)
    (E : α → Nat) (c : Nat)
    (hndM : M.Nodup)
    (hmem : ∀ x ∈ M, f x ∈ K)
    (hinj : ∀ x ∈ M, ∀ y ∈ M, f x = f y → x = y)
    (hEc : ∀ x ∈ M, c ≤ E (f x)) :
    M.length * c ≤ sumList K E := by
  let p : α → Bool := fun z => decide (c ≤ E z)
  have hsubM : ∀ x ∈ M, f x ∈ K.filter p := by
    intro x hx
    rw [List.mem_filter]
    exact ⟨hmem x hx, decide_eq_true (hEc x hx)⟩
  have hlen : M.length ≤ (K.filter p).length :=
    length_le_of_inj_mem M (K.filter p) f hndM hsubM hinj
  have hmul : M.length * c ≤ (K.filter p).length * c := Nat.mul_le_mul_right c hlen
  have hsumF : (K.filter p).length * c ≤ sumList (K.filter p) E := by
    rw [← sumList_const]
    apply sumList_le
    intro z hz
    rw [List.mem_filter] at hz
    exact of_decide_eq_true hz.2
  have hsplit := sumList_filter_le K p E
  omega

/-- Pure-core membership, strict ordering, and `Nodup` for `List.finRange n`. -/
theorem mem_finRange_all {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n' ih =>
    rw [List.finRange_succ]
    cases x using Fin.cases with
    | zero => exact List.mem_cons_self ..
    | succ x' =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x', ih x', rfl⟩)

theorem finRange_pairwise_lt (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [List.finRange_succ, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [List.mem_map] at hb; rcases hb with ⟨x, _, rfl⟩; simp
    · rw [List.pairwise_map]
      exact ih.imp (fun {a b} h => Nat.succ_lt_succ h)

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup :=
  (finRange_pairwise_lt n).imp (fun {a b} h heq => by subst heq; exact Nat.lt_irrefl _ h)

/-- Irreducible wrapper around `List.finRange n` so kernel `whnf` never unfolds `n = 20, 32` lists. -/
@[irreducible] def finAll (n : Nat) : List (Fin n) := List.finRange n

theorem finAll_length (n : Nat) : (finAll n).length = n := by
  unfold finAll; exact List.length_finRange

theorem mem_finAll {n : Nat} (x : Fin n) : x ∈ finAll n := by
  unfold finAll; exact mem_finRange_all x

theorem finAll_nodup (n : Nat) : (finAll n).Nodup := by
  unfold finAll; exact finRange_nodup n

theorem finAll_pairwise_lt (n : Nat) :
    (finAll n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  unfold finAll; exact finRange_pairwise_lt n

/-- Remove one element from `finAll n` and verify length `n - 1` and `Nodup`. -/
def helpersOf (n : Nat) (i : Fin n) : List (Fin n) :=
  (finAll n).filter (fun j => decide (j ≠ i))

def commonHelpers (n : Nat) (i k : Fin n) : List (Fin n) :=
  (finAll n).filter (fun j => decide (j ≠ i) && decide (j ≠ k))

theorem helpersOf_nodup (n : Nat) (i : Fin n) : (helpersOf n i).Nodup :=
  (finAll_nodup n).filter _

theorem commonHelpers_nodup (n : Nat) (i k : Fin n) : (commonHelpers n i k).Nodup :=
  (finAll_nodup n).filter _

theorem helpersOf_length (n : Nat) (i : Fin n) : (helpersOf n i).length = n - 1 := by
  unfold helpersOf
  have h1 := length_filter_split (finAll n) (fun j => decide (j ≠ i))
  rw [finAll_length] at h1
  have h2 : ((finAll n).filter (fun j => !decide (j ≠ i))).length = 1 := by
    have hperm : (finAll n).Perm (i :: (finAll n).erase i) :=
      List.perm_cons_erase (mem_finAll i)
    have hf : ((finAll n).filter (fun j => !decide (j ≠ i))).Perm
              ((i :: (finAll n).erase i).filter (fun j => !decide (j ≠ i))) :=
      hperm.filter _
    rw [hf.length_eq]
    have hni : i ∉ (finAll n).erase i := by
      have hnd := hperm.nodup_iff.mp (finAll_nodup n)
      exact (List.nodup_cons.mp hnd).1
    have hempty : ((finAll n).erase i).filter (fun j => !decide (j ≠ i)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      have hne : j ≠ i := fun h => hni (h ▸ hj)
      simp [hne]
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte,
               hempty, List.length_singleton]
  omega

theorem commonHelpers_length (n : Nat) (i k : Fin n) (hik : i ≠ k) :
    (commonHelpers n i k).length = n - 2 := by
  have hperm1 : (finAll n).Perm (i :: (finAll n).erase i) :=
    List.perm_cons_erase (mem_finAll i)
  have hk_mem : k ∈ (finAll n).erase i :=
    (List.mem_erase_of_ne hik.symm).mpr (mem_finAll k)
  have hperm2 : ((finAll n).erase i).Perm (k :: ((finAll n).erase i).erase k) :=
    List.perm_cons_erase hk_mem
  have hperm : (finAll n).Perm (i :: k :: ((finAll n).erase i).erase k) :=
    hperm1.trans (List.Perm.cons i hperm2)
  have hnd := hperm.nodup_iff.mp (finAll_nodup n)
  rw [List.nodup_cons] at hnd
  have hnd2 := List.nodup_cons.mp hnd.2
  let R := ((finAll n).erase i).erase k
  have hiR : i ∉ R := fun h => hnd.1 (List.mem_cons_of_mem k h)
  have hkR : k ∉ R := hnd2.1
  have hlenR : n = R.length + 2 := by
    have := hperm.length_eq
    rw [finAll_length, List.length_cons, List.length_cons] at this
    exact this
  unfold commonHelpers
  have hf := (hperm.filter (fun j => decide (j ≠ i) && decide (j ≠ k))).length_eq
  rw [hf]
  have hall : R.filter (fun j => decide (j ≠ i) && decide (j ≠ k)) = R := by
    rw [List.filter_eq_self]
    intro j hj
    have hji : j ≠ i := fun h => hiR (h ▸ hj)
    have hjk : j ≠ k := fun h => hkR (h ▸ hj)
    simp [hji, hjk]
  have hdrop : (i :: k :: R).filter (fun j => decide (j ≠ i) && decide (j ≠ k)) = R := by
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_and,
               Bool.and_false, Bool.false_eq_true, ↓reduceIte, hall]
  rw [hdrop]
  omega

/-- Extract 4 distinct elements from a `Nodup` list of length ≥ 4. -/
theorem nodup_take4 {α : Type} {a b c d : α} {rest : List α}
    (hnd : (a :: b :: c :: d :: rest).Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rw [List.nodup_cons] at hnd
  have h1 := hnd.1
  have hnd2 := List.nodup_cons.mp hnd.2
  have h2 := hnd2.1
  have hnd3 := List.nodup_cons.mp hnd2.2
  have h3 := hnd3.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; exact h1 (List.mem_cons_self ..)
  · intro h; subst h; exact h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro h; subst h; exact h1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · intro h; subst h; exact h2 (List.mem_cons_self ..)
  · intro h; subst h; exact h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro h; subst h; exact h3 (List.mem_cons_self ..)


/-! ## Section 3: Explicit Linear MDS Cut-Set Array Code Model (`r = 4, α = 16`) -/

/-- Cardinality of a boolean support on `Fin 16` (backed by irreducible `finAll 16` so `isDefEq` stays O(1)). -/
def count16 (f : Fin 16 → Bool) : Nat :=
  ((finAll 16).filter f).length

theorem count16_le_16 (f : Fin 16 → Bool) : count16 f ≤ 16 := by
  unfold count16
  have h := length_filter_split (finAll 16) f
  rw [finAll_length] at h
  omega

theorem count16_union_add_inter (f g : Fin 16 → Bool) :
    count16 (fun c => f c || g c) + count16 (fun c => f c && g c) =
    count16 f + count16 g := by
  unfold count16
  have h : ∀ L : List (Fin 16),
      (L.filter (fun c => f c || g c)).length + (L.filter (fun c => f c && g c)).length =
      (L.filter f).length + (L.filter g).length := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      cases hfx : f x <;> cases hgx : g x <;> simp [List.filter, hfx, hgx] <;> omega
  exact h (finAll 16)

theorem count16_le_union_left (f g : Fin 16 → Bool) :
    count16 f ≤ count16 (fun c => f c || g c) := by
  unfold count16
  have h : ∀ L : List (Fin 16),
      (L.filter f).length ≤ (L.filter (fun c => f c || g c)).length := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      cases hfx : f x <;> cases hgx : g x <;> simp [List.filter, hfx, hgx] <;> omega
  exact h (finAll 16)

/-- Explicit MDS cut-set model for ANY linear `[n, n-4], α = 16` MDS array code
    over any finite field with any immutable helper-private bases.

    Every single field below is an immediate consequence of MDS parity-check invertibility
    (for any 4-subset `R`, `v ↦ (v H_j)_{j ∈ R}` is injective on `F^{64}`):
      - `mds_single`        : `dim(U_i H_R) = 16 ≤ ∑_{j ∈ R} |S_{ij}|`
      - `mds_pair_cap_self` : `D_{ik} = dim(U_i ∩ U_k) = dim((U_i ∩ U_k) H_k) ≤ |S_{ik}|`
      - `mds_pair_cap`      : `D_{ik} = dim((U_i ∩ U_k) H_R) ≤ ∑_{j ∈ R} |S_{ij} ∩ S_{kj}|`
      - `mds_pair_cup`      : `32 - D_{ik} = dim((U_i + U_k) H_R) ≤ ∑_{j ∈ R} |S_{ij} ∪ S_{kj}|` -/
structure MDSCutSetCode (n : Nat) where
  supp : Fin n → Fin n → Fin 16 → Bool
  D : Fin n → Fin n → Nat
  D_symm : ∀ i k, D i k = D k i
  D_le : ∀ i k, D i k ≤ 16
  mds_single : ∀ i j1 j2 j3 j4 : Fin n,
    j1 ≠ i → j2 ≠ i → j3 ≠ i → j4 ≠ i →
    j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
    16 ≤ count16 (supp i j1) + count16 (supp i j2) + count16 (supp i j3) + count16 (supp i j4)
  mds_pair_cap_self : ∀ i k : Fin n, i ≠ k → D i k ≤ count16 (supp i k)
  mds_pair_cap : ∀ i k j1 j2 j3 j4 : Fin n,
    i ≠ k →
    j1 ≠ i → j1 ≠ k → j2 ≠ i → j2 ≠ k → j3 ≠ i → j3 ≠ k → j4 ≠ i → j4 ≠ k →
    j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
    D i k ≤ count16 (fun c => supp i j1 c && supp k j1 c)
          + count16 (fun c => supp i j2 c && supp k j2 c)
          + count16 (fun c => supp i j3 c && supp k j3 c)
          + count16 (fun c => supp i j4 c && supp k j4 c)
  mds_pair_cup : ∀ i k j1 j2 j3 j4 : Fin n,
    i ≠ k →
    j1 ≠ i → j1 ≠ k → j2 ≠ i → j2 ≠ k → j3 ≠ i → j3 ≠ k → j4 ≠ i → j4 ≠ k →
    j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
    32 ≤ count16 (fun c => supp i j1 c || supp k j1 c)
       + count16 (fun c => supp i j2 c || supp k j2 c)
       + count16 (fun c => supp i j3 c || supp k j3 c)
       + count16 (fun c => supp i j4 c || supp k j4 c)
       + D i k

namespace MDSCutSetCode

def s {n : Nat} (C : MDSCutSetCode n) (i j : Fin n) : Nat :=
  count16 (C.supp i j)

theorem mds_single_s {n : Nat} (C : MDSCutSetCode n) (i j1 j2 j3 j4 : Fin n)
    (h1 : j1 ≠ i) (h2 : j2 ≠ i) (h3 : j3 ≠ i) (h4 : j4 ≠ i)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h14 : j1 ≠ j4)
    (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4) :
    16 ≤ C.s i j1 + C.s i j2 + C.s i j3 + C.s i j4 :=
  C.mds_single i j1 j2 j3 j4 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34

theorem mds_pair_cap_self_s {n : Nat} (C : MDSCutSetCode n) (i k : Fin n) (hik : i ≠ k) :
    C.D i k ≤ C.s i k :=
  C.mds_pair_cap_self i k hik

def u {n : Nat} (C : MDSCutSetCode n) (i k j : Fin n) : Nat :=
  count16 (fun c => C.supp i j c || C.supp k j c)

theorem mds_pair_cup_u {n : Nat} (C : MDSCutSetCode n) (i k j1 j2 j3 j4 : Fin n)
    (hik : i ≠ k)
    (h1i : j1 ≠ i) (h1k : j1 ≠ k) (h2i : j2 ≠ i) (h2k : j2 ≠ k)
    (h3i : j3 ≠ i) (h3k : j3 ≠ k) (h4i : j4 ≠ i) (h4k : j4 ≠ k)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h14 : j1 ≠ j4)
    (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4) :
    32 ≤ C.u i k j1 + C.u i k j2 + C.u i k j3 + C.u i k j4 + C.D i k :=
  C.mds_pair_cup i k j1 j2 j3 j4 hik h1i h1k h2i h2k h3i h3k h4i h4k h12 h13 h14 h23 h24 h34

def o {n : Nat} (C : MDSCutSetCode n) (i k j : Fin n) : Nat :=
  count16 (fun c => C.supp i j c && C.supp k j c)

def P {n : Nat} (C : MDSCutSetCode n) (i : Fin n) : Nat :=
  sumList (helpersOf n i) (fun j => C.s i j)

def T {n : Nat} (C : MDSCutSetCode n) : Nat :=
  sumList (finAll n) (fun i => C.P i)

def L5 {n : Nat} (C : MDSCutSetCode n) : Nat :=
  sumList (finAll n) (fun i => sumList (helpersOf n i) (fun j => C.s i j - 6))

def L6 {n : Nat} (C : MDSCutSetCode n) : Nat :=
  sumList (finAll n) (fun i => sumList (helpersOf n i) (fun j => C.s i j - 7))

theorem u_add_o {n : Nat} (C : MDSCutSetCode n) (i k j : Fin n) :
    C.u i k j + C.o i k j = C.s i j + C.s k j :=
  count16_union_add_inter (C.supp i j) (C.supp k j)

theorem s_le_u {n : Nat} (C : MDSCutSetCode n) (i k j : Fin n) :
    C.s i j ≤ C.u i k j :=
  count16_le_union_left (C.supp i j) (C.supp k j)

theorem u_le_16 {n : Nat} (C : MDSCutSetCode n) (i k j : Fin n) :
    C.u i k j ≤ 16 :=
  count16_le_16 _

theorem P_eq_ite {n : Nat} (C : MDSCutSetCode n) (i : Fin n) :
    C.P i = sumList (finAll n) (fun j => if j = i then 0 else C.s i j) := by
  unfold P helpersOf
  have h : ∀ L : List (Fin n),
      sumList (L.filter (fun j => decide (j ≠ i))) (fun j => C.s i j) =
      sumList L (fun j => if j = i then 0 else C.s i j) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      by_cases hxi : x = i
      · subst hxi
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                   Bool.false_eq_true, ↓reduceIte, sumList_cons, Nat.zero_add, ih]
      · simp only [List.filter_cons, ne_eq, hxi, not_false_eq_true, decide_true,
                   ↓reduceIte, sumList_cons, ih]
  exact h (finAll n)

theorem P_split_k {n : Nat} (C : MDSCutSetCode n) (i k : Fin n) (hik : i ≠ k) :
    C.P i = C.s i k + sumList (commonHelpers n i k) (fun j => C.s i j) := by
  unfold P helpersOf commonHelpers
  have hmem : k ∈ (finAll n).filter (fun j => decide (j ≠ i)) := by
    rw [List.mem_filter]
    exact ⟨mem_finAll k, decide_eq_true hik.symm⟩
  have hperm := List.perm_cons_erase hmem
  rw [sumList_perm hperm, sumList_cons]
  congr 1
  have hfilt : ((finAll n).filter (fun j => decide (j ≠ i))).erase k =
               (finAll n).filter (fun j => decide (j ≠ i) && decide (j ≠ k)) := by
    have hstep : ∀ L : List (Fin n), L.Nodup →
        (L.filter (fun j => decide (j ≠ i))).erase k =
        L.filter (fun j => decide (j ≠ i) && decide (j ≠ k)) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.nodup_cons] at hL
        by_cases hxi : x = i
        · subst hxi
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                     Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih hL.2]
        · by_cases hxk : x = k
          · subst hxk
            simp only [List.filter_cons, ne_eq, hxi, not_false_eq_true, decide_true,
                       not_true_eq_false, decide_false, Bool.and_false, ↓reduceIte,
                       Bool.false_eq_true, List.erase_cons_head]
            have hxk_nmem : x ∉ xs.filter (fun j => decide (j ≠ i)) := by
              intro hm; exact hL.1 (List.mem_filter.mp hm).1
            have heq : (xs.filter (fun j => decide (j ≠ i))).erase x =
                       xs.filter (fun j => decide (j ≠ i)) := List.erase_of_not_mem hxk_nmem
            rw [← heq, ih hL.2]
          · simp only [List.filter_cons, ne_eq, hxi, hxk, not_false_eq_true, decide_true,
                       Bool.and_true, ↓reduceIte]
            rw [List.erase_cons_tail (by simp [hxk])]
            rw [ih hL.2]
    exact hstep (finAll n) (finAll_nodup n)
  rw [hfilt]

/-- PROVED `s_min = 4` forcing directly from `MDSCutSetCode`! -/
theorem s_min_four_of_code {n pMax : Nat} (C : MDSCutSetCode n)
    (hn : 5 ≤ n)
    (hpMax : pMax < 16 + (n - 5) * 5)
    (hP : ∀ i, C.P i ≤ pMax) :
    ∀ i j : Fin n, i ≠ j → 4 ≤ C.s i j := by
  intro i j0 hij0
  have hperm : (sortBy (fun j => C.s i j) (helpersOf n i)).Perm (helpersOf n i) := sortBy_perm _ _
  have hnd : (sortBy (fun j => C.s i j) (helpersOf n i)).Nodup := hperm.nodup_iff.mpr (helpersOf_nodup n i)
  have hsorted : (sortBy (fun j => C.s i j) (helpersOf n i)).Pairwise (fun a b => C.s i a ≤ C.s i b) := sortBy_sorted _ _
  have hlen : (sortBy (fun j => C.s i j) (helpersOf n i)).length = n - 1 := by rw [hperm.length_eq, helpersOf_length]
  generalize hL : sortBy (fun j => C.s i j) (helpersOf n i) = L at hperm hnd hsorted hlen
  clear hL
  match L with
  | [] => simp at hlen; omega
  | [_] => simp at hlen; omega
  | [_, _] => simp at hlen; omega
  | [_, _, _] => simp at hlen; omega
  | h1 :: h2 :: h3 :: h4 :: rest =>
    have hrest_len : rest.length = n - 5 := by simp at hlen; omega
    have hmem_all : ∀ x ∈ (h1 :: h2 :: h3 :: h4 :: rest), x ≠ i := by
      intro x hx
      have hm := hperm.mem_iff.mp hx
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_take4 hnd
    have hmds : 16 ≤ C.s i h1 + C.s i h2 + C.s i h3 + C.s i h4 :=
      C.mds_single i h1 h2 h3 h4
        (hmem_all h1 (by simp)) (hmem_all h2 (by simp))
        (hmem_all h3 (by simp)) (hmem_all h4 (by simp))
        h12 h13 h14 h23 h24 h34
    rw [List.pairwise_cons] at hsorted
    have h1_le_all := hsorted.1
    have hsorted2 := List.pairwise_cons.mp hsorted.2
    have hsorted3 := List.pairwise_cons.mp hsorted2.2
    have hsorted4 := List.pairwise_cons.mp hsorted3.2
    have hs12 : C.s i h1 ≤ C.s i h2 := h1_le_all h2 (by simp)
    have hs23 : C.s i h2 ≤ C.s i h3 := hsorted2.1 h3 (by simp)
    have hs34 : C.s i h3 ≤ C.s i h4 := hsorted3.1 h4 (by simp)
    have hrest_ge : rest.length * C.s i h4 ≤ sumList rest (fun j => C.s i j) := by
      rw [← sumList_const]
      exact sumList_le rest _ _ (fun x hx => hsorted4.1 x hx)
    have hPi : C.P i = C.s i h1 + C.s i h2 + C.s i h3 + C.s i h4 + sumList rest (fun j => C.s i j) := by
      unfold P
      rw [← sumList_perm hperm]
      simp [Nat.add_assoc]
    have hPub := hP i
    have hs1_ge4 : 4 ≤ C.s i h1 := by
      by_cases hge4 : 4 ≤ C.s i h1
      · exact hge4
      · have ⟨_, hge⟩ := s_min_forcing_r4_a16 (C.s i h1) (C.s i h2) (C.s i h3) (C.s i h4) (n - 5)
          ⟨hs12, hs23, hs34⟩ hmds (by omega)
        rw [hrest_len] at hrest_ge
        omega
    have hj0_mem : j0 ∈ (h1 :: h2 :: h3 :: h4 :: rest) := by
      rw [hperm.mem_iff]
      unfold helpersOf
      rw [List.mem_filter]
      exact ⟨mem_finAll j0, decide_eq_true hij0.symm⟩
    cases List.mem_cons.mp hj0_mem with
    | inl h => subst h; exact hs1_ge4
    | inr h => exact Nat.le_trans hs1_ge4 (h1_le_all j0 h)

/-- Helper: `T ≥ 4 * n * (n - 1)` when `∀ i ≠ j, 4 ≤ s i j`. -/
theorem T_lb_of_smin4 {n : Nat} (C : MDSCutSetCode n)
    (hsmin : ∀ i j : Fin n, i ≠ j → 4 ≤ C.s i j) :
    4 * n * (n - 1) ≤ C.T := by
  have hP_lb : ∀ i : Fin n, (n - 1) * 4 ≤ C.P i := by
    intro i
    unfold P
    have hle := sumList_le (helpersOf n i) (fun _ => 4) (fun j => C.s i j)
      (fun j hj => hsmin i j (of_decide_eq_true (List.mem_filter.mp hj).2).symm)
    rw [sumList_const, helpersOf_length] at hle
    exact hle
  unfold T
  have h1 := sumList_le (finAll n) (fun _ => (n - 1) * 4) (fun i => C.P i) (fun i _ => hP_lb i)
  rw [sumList_const, finAll_length] at h1
  have h2 : 4 * n * (n - 1) = n * ((n - 1) * 4) := by
    rw [Nat.mul_comm 4 n, Nat.mul_assoc, Nat.mul_comm 4 (n - 1)]
  omega

/-- Helper: `T ≤ n * pMax` when `∀ i, P i ≤ pMax`. -/
theorem T_ub_of_Pmax {n pMax : Nat} (C : MDSCutSetCode n)
    (hP : ∀ i, C.P i ≤ pMax) : C.T ≤ n * pMax := by
  unfold T
  have h1 := sumList_le (finAll n) (fun i => C.P i) (fun _ => pMax) (fun i _ => hP i)
  rw [sumList_const, finAll_length] at h1
  exact h1

/-- Helper: `2 * ∑_{i < k} (D i k - c) ≤ ∑_{i ≠ j} (s i j - c)` directly from `mds_pair_cap_self`! -/
theorem sum_D_sub_le_L {n : Nat} (C : MDSCutSetCode n) (c : Nat) :
    2 * sumList (pairsOf (finAll n)) (fun ik => C.D ik.1 ik.2 - c) ≤
    sumList (finAll n) (fun i => sumList (helpersOf n i) (fun j => C.s i j - c)) := by
  have h1 : 2 * sumList (pairsOf (finAll n)) (fun ik => C.D ik.1 ik.2 - c)
            ≤ sumList (pairsOf (finAll n)) (fun ik => (C.s ik.1 ik.2 - c) + (C.s ik.2 ik.1 - c)) := by
    rw [← sumList_mul_left]
    apply sumList_le
    intro ik hik
    have hne : ik.1 ≠ ik.2 := pairsOf_nodup_ne (finAll_nodup n) hik
    have h12 : C.D ik.1 ik.2 ≤ C.s ik.1 ik.2 := C.mds_pair_cap_self ik.1 ik.2 hne
    have h21 : C.D ik.2 ik.1 ≤ C.s ik.2 ik.1 := C.mds_pair_cap_self ik.2 ik.1 hne.symm
    have hsym := C.D_symm ik.1 ik.2
    omega
  have h2 := sumList_pairsOf_symm (finAll n) (finAll_nodup n) (fun a b => C.s a b - c)
  have h3 : sumList (finAll n) (fun i => sumList (finAll n) (fun j => if j = i then 0 else C.s i j - c))
          = sumList (finAll n) (fun i => sumList (helpersOf n i) (fun j => C.s i j - c)) := by
    apply sumList_congr
    intro i _
    unfold helpersOf
    have hl : ∀ L : List (Fin n),
        sumList L (fun j => if j = i then 0 else C.s i j - c) =
        sumList (L.filter (fun j => decide (j ≠ i))) (fun j => C.s i j - c) := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        by_cases hxi : x = i
        · subst hxi; simp [List.filter_cons, ih]
        · simp [List.filter_cons, hxi, ih]
    exact hl (finAll n)
  omega

end MDSCutSetCode


/-! ## Section 4: Pair-MDS Cut-Set Lemma (PROVED `pairFeasible` from `MDSCutSetCode`!) -/

/-- Exact integer `ceil(D / 4)` for `Nat`. -/
def ceilDiv4 (D : Nat) : Nat := (D + 3) / 4

/-- Exact feasibility predicate for a sorted 4-tuple of smallest common-helper union sizes
    `(u1, u2, u3, u4)` on a pair `{i, k}` with `D = dim(U_i ∩ U_k) ∈ [0..16]`. -/
def pairFeasible (n pMax D u1 u2 u3 u4 : Nat) : Bool :=
  let q := ceilDiv4 D
  let nA := n - 5
  let nBoth := n - 8
  let sMax := 2 * pMax - 2 * max D 4
  let sAMax := 2 * pMax - 2 * max 16 (max D 4 + 12)
  let baseA := max 8 u4
  let deltaA := max 8 (u4 + q) - baseA
  let lhsA := nA * baseA + nBoth * deltaA
  let minSumO := D + (n - 6) * q
  let nLt := (if u1 < 8 then 1 else 0) + (if u2 < 8 then 1 else 0) + (if u3 < 8 then 1 else 0)
  let sumGe := (if u1 ≥ 8 then u1 else 0) + (if u2 ≥ 8 then u2 else 0) + (if u3 ≥ 8 then u3 else 0)
  let nR := (3 - nLt) + nA
  let nqR := nR - 3
  let nqA := min nA nqR
  let nqP := nqR - nA
  let lhsPR := nLt * 8 + sumGe + nA * baseA + nqA * deltaA + nqP * q
  decide (4 ≤ u1 ∧ u1 ≤ u2 ∧ u2 ≤ u3 ∧ u3 ≤ u4 ∧ u4 ≤ 16) &&
  decide (u1 + u2 + u3 + u4 + D ≥ 32) &&
  decide (lhsA ≤ sAMax) &&
  decide (u1 + u2 + u3 + nA * u4 + minSumO ≤ sMax) &&
  decide (lhsPR ≤ sMax)

/-- Key MDS Cut-Set Lemma 1: For any pair `i ≠ k`, AT MOST 3 common helpers have `o i k j < ceilDiv4 (D i k)`. -/
theorem at_most_three_small_overlap {n : Nat} (C : MDSCutSetCode n) (i k : Fin n) (hik : i ≠ k)
    (L : List (Fin n)) (hnd : L.Nodup) (hsub : ∀ j ∈ L, j ≠ i ∧ j ≠ k) :
    (L.filter (fun j => decide (C.o i k j < ceilDiv4 (C.D i k)))).length ≤ 3 := by
  let q := ceilDiv4 (C.D i k)
  have hndF : (L.filter (fun j => decide (C.o i k j < q))).Nodup := hnd.filter _
  have hF_prop : ∀ j ∈ L.filter (fun j => decide (C.o i k j < q)), (j ≠ i ∧ j ≠ k) ∧ C.o i k j < q := by
    intro j hj
    rw [List.mem_filter] at hj
    exact ⟨hsub j hj.1, of_decide_eq_true hj.2⟩
  generalize hF : L.filter (fun j => decide (C.o i k j < q)) = F at hndF hF_prop ⊢
  clear hF
  match F with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | [_, _, _] => simp
  | j1 :: j2 :: j3 :: j4 :: rest =>
    exfalso
    have ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_take4 hndF
    have p1 := hF_prop j1 (by simp)
    have p2 := hF_prop j2 (by simp)
    have p3 := hF_prop j3 (by simp)
    have p4 := hF_prop j4 (by simp)
    have hmds : C.D i k ≤ C.o i k j1 + C.o i k j2 + C.o i k j3 + C.o i k j4 :=
      C.mds_pair_cap i k j1 j2 j3 j4 hik
        p1.1.1 p1.1.2 p2.1.1 p2.1.2 p3.1.1 p3.1.2 p4.1.1 p4.1.2
        h12 h13 h14 h23 h24 h34
    have hq : q = (C.D i k + 3) / 4 := rfl
    omega

/-- Key MDS Cut-Set Lemma 2: Sum of overlaps across all `n - 2` common helpers is at least
    `D + (n - 6) * ceilDiv4 D`. -/
theorem sum_overlap_lb {n : Nat} (C : MDSCutSetCode n) (i k : Fin n) (hik : i ≠ k) (hn : 6 ≤ n) :
    C.D i k + (n - 6) * ceilDiv4 (C.D i k) ≤ sumList (commonHelpers n i k) (fun j => C.o i k j) := by
  have hperm : (sortBy (fun j => C.o i k j) (commonHelpers n i k)).Perm (commonHelpers n i k) := sortBy_perm _ _
  have hnd : (sortBy (fun j => C.o i k j) (commonHelpers n i k)).Nodup := hperm.nodup_iff.mpr (commonHelpers_nodup n i k)
  have hsorted : (sortBy (fun j => C.o i k j) (commonHelpers n i k)).Pairwise (fun a b => C.o i k a ≤ C.o i k b) := sortBy_sorted _ _
  have hlen : (sortBy (fun j => C.o i k j) (commonHelpers n i k)).length = n - 2 := by rw [hperm.length_eq, commonHelpers_length n i k hik]
  generalize hL : sortBy (fun j => C.o i k j) (commonHelpers n i k) = L at hperm hnd hsorted hlen
  clear hL
  match L with
  | [] => simp at hlen; omega
  | [_] => simp at hlen; omega
  | [_, _] => simp at hlen; omega
  | [_, _, _] => simp at hlen; omega
  | j1 :: j2 :: j3 :: j4 :: rest =>
    have hrest_len : rest.length = n - 6 := by simp at hlen; omega
    have hsub : ∀ j ∈ (j1 :: j2 :: j3 :: j4 :: rest), j ≠ i ∧ j ≠ k := by
      intro j hj
      have hm := hperm.mem_iff.mp hj
      unfold commonHelpers at hm
      rw [List.mem_filter, Bool.and_eq_true] at hm
      exact ⟨of_decide_eq_true hm.2.1, of_decide_eq_true hm.2.2⟩
    have ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_take4 hnd
    have h1 := hsub j1 (by simp); have h2 := hsub j2 (by simp)
    have h3 := hsub j3 (by simp); have h4 := hsub j4 (by simp)
    have hmds : C.D i k ≤ C.o i k j1 + C.o i k j2 + C.o i k j3 + C.o i k j4 :=
      C.mds_pair_cap i k j1 j2 j3 j4 hik
        h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h12 h13 h14 h23 h24 h34
    rw [List.pairwise_cons] at hsorted
    have hsorted2 := List.pairwise_cons.mp hsorted.2
    have hsorted3 := List.pairwise_cons.mp hsorted2.2
    have hsorted4 := List.pairwise_cons.mp hsorted3.2
    have ho14 : C.o i k j1 ≤ C.o i k j4 := hsorted.1 j4 (by simp)
    have ho24 : C.o i k j2 ≤ C.o i k j4 := hsorted2.1 j4 (by simp)
    have ho34 : C.o i k j3 ≤ C.o i k j4 := hsorted3.1 j4 (by simp)
    have ho4_q : ceilDiv4 (C.D i k) ≤ C.o i k j4 := by unfold ceilDiv4; omega
    have hrest_ge : rest.length * ceilDiv4 (C.D i k) ≤ sumList rest (fun j => C.o i k j) := by
      rw [← sumList_const]
      exact sumList_le rest _ _ (fun x hx => Nat.le_trans ho4_q (hsorted4.1 x hx))
    have hsum : sumList (commonHelpers n i k) (fun j => C.o i k j)
              = C.o i k j1 + C.o i k j2 + C.o i k j3 + C.o i k j4 + sumList rest (fun j => C.o i k j) := by
      rw [← sumList_perm hperm]; simp [Nat.add_assoc]
    rw [hrest_len] at hrest_ge
    omega

private theorem lin_pair_sum_ub (a b c d e f g pM : Nat)
    (h1 : a = b + c) (h2 : d = e + f) (h3 : g ≤ b) (h4 : g ≤ e) (h5 : a ≤ pM) (h6 : d ≤ pM) :
    c + f ≤ 2 * pM - 2 * g := by
  omega

private theorem lin_prefix_lb (d s0 s1 s2 s3 : Nat)
    (hmds : 16 ≤ s0 + s1 + s2 + s3) (h0 : d ≤ s0) (h1 : 4 ≤ s1) (h2 : 4 ≤ s2) (h3 : 4 ≤ s3) :
    max 16 (d + 12) ≤ s0 + s1 + s2 + s3 := by
  omega

private theorem lin_pair_A_ub (Pi Pk si0 si1 si2 si3 sk0 sk1 sk2 sk3 uo1 uo2 uo3 sA rem_i rem_k bound pM : Nat)
    (hPi : Pi = si0 + rem_i) (hPk : Pk = sk0 + rem_k)
    (hsum : uo1 + (uo2 + (uo3 + sA)) = rem_i + rem_k)
    (huo1 : uo1 = si1 + sk1) (huo2 : uo2 = si2 + sk2) (huo3 : uo3 = si3 + sk3)
    (hbi : bound ≤ si0 + si1 + si2 + si3) (hbk : bound ≤ sk0 + sk1 + sk2 + sk3)
    (hPiM : Pi ≤ pM) (hPkM : Pk ≤ pM) :
    sA ≤ 2 * pM - 2 * bound := by
  omega

private theorem nodup_append_of_disj {α : Type} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hdisj : ∀ x ∈ L1, x ∉ L2) :
    (L1 ++ L2).Nodup := by
  induction L1 with
  | nil => exact h2
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hm
    rcases List.mem_append.mp hm with hxs | hL2
    · exact h1.1 hxs
    · exact hdisj x (List.mem_cons_self ..) hL2

/-- Helper lemma for Conjunct 5 of `pairFeasible` (disjoint `P_lt / R_set` MDS overlap bound). -/
private theorem pair_cutset_conj5 {n pMax : Nat} (C : MDSCutSetCode n)
    (i k j1 j2 j3 j4 : Fin n) (rest : List (Fin n)) (hik : i ≠ k)
    (hnd : (j1 :: j2 :: j3 :: j4 :: rest).Nodup)
    (hsub : ∀ j ∈ (j1 :: j2 :: j3 :: j4 :: rest), j ≠ i ∧ j ≠ k)
    (hAlen : (j4 :: rest).length = n - 5)
    (hA_u : ∀ x ∈ j4 :: rest, C.u i k j4 ≤ C.u i k x)
    (huo_ge8 : ∀ j ∈ (j1 :: j2 :: j3 :: j4 :: rest), 8 ≤ C.u i k j + C.o i k j)
    (hsumC_ub : sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j + C.o i k j) ≤ 2 * pMax - 2 * max (C.D i k) 4) :
    let u1 := C.u i k j1; let u2 := C.u i k j2; let u3 := C.u i k j3; let u4 := C.u i k j4
    let q := ceilDiv4 (C.D i k)
    let nLt := (if u1 < 8 then 1 else 0) + (if u2 < 8 then 1 else 0) + (if u3 < 8 then 1 else 0)
    let sumGe := (if u1 ≥ 8 then u1 else 0) + (if u2 ≥ 8 then u2 else 0) + (if u3 ≥ 8 then u3 else 0)
    let nR := (3 - nLt) + (n - 5)
    let nqR := nR - 3
    let nqA := min (n - 5) nqR
    let nqP := nqR - (n - 5)
    let baseA := max 8 u4
    let deltaA := max 8 (u4 + q) - baseA
    nLt * 8 + sumGe + (n - 5) * baseA + nqA * deltaA + nqP * q ≤ 2 * pMax - 2 * max (C.D i k) 4 := by
  dsimp only
  let P_ge := [j1, j2, j3].filter (fun j => decide (8 ≤ C.u i k j))
  let P_lt := [j1, j2, j3].filter (fun j => !decide (8 ≤ C.u i k j))
  let Rset := P_ge ++ (j4 :: rest)
  have ⟨h12, h13, _, h23, _, _⟩ := nodup_take4 hnd
  have hndA : (j4 :: rest).Nodup := ((List.nodup_cons.mp ((List.nodup_cons.mp ((List.nodup_cons.mp hnd).2)).2)).2)
  have hndP : [j1, j2, j3].Nodup := by simp [List.nodup_cons, h12, h13, h23]
  have hdisjPA : ∀ x ∈ ([j1, j2, j3] : List (Fin n)), x ∉ (j4 :: rest) := by
    intro x hx hxA
    have hnd3 := hnd
    rw [List.nodup_cons] at hnd3
    have hnd2 := List.nodup_cons.mp hnd3.2
    have hnd1 := List.nodup_cons.mp hnd2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hnd3.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxA))
    · exact hnd2.1 (List.mem_cons_of_mem _ hxA)
    · exact hnd1.1 hxA
  have hndR : Rset.Nodup :=
    nodup_append_of_disj (hndP.filter _) hndA (fun x hx => hdisjPA x (List.mem_filter.mp hx).1)
  have hR_small : (Rset.filter (fun j => decide (C.o i k j < ceilDiv4 (C.D i k)))).length ≤ 3 :=
    at_most_three_small_overlap C i k hik Rset hndR (fun j hj => by
      rcases List.mem_append.mp hj with hP' | hA'
      · have hm := (List.mem_filter.mp hP').1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> exact hsub _ (by simp)
      · exact hsub j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA'))))
  have hR_big : Rset.length - 3 ≤ (Rset.filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length := by
    have hsp := length_filter_split Rset (fun j => decide (C.o i k j < ceilDiv4 (C.D i k)))
    omega
  have hR_big_ab : (Rset.filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length
                 = (P_ge.filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length
                 + ((j4 :: rest).filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length := by
    simp [Rset, List.filter_append]
  have ha_le : ((j4 :: rest).filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length ≤ n - 5 := by
    have hsp := length_filter_split (j4 :: rest) (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))
    omega
  have hPlt_len : P_lt.length = (if C.u i k j1 < 8 then 1 else 0) + (if C.u i k j2 < 8 then 1 else 0) + (if C.u i k j3 < 8 then 1 else 0) := by
    have h1 : ∀ x : Nat, (!decide (8 ≤ x)) = decide (x < 8) := fun x => by by_cases hx : x < 8 <;> simp [hx, show 8 ≤ x ↔ ¬(x < 8) from by omega]
    simp only [P_lt, List.filter_cons, List.filter_nil, h1]
    by_cases h1lt : C.u i k j1 < 8 <;> by_cases h2lt : C.u i k j2 < 8 <;> by_cases h3lt : C.u i k j3 < 8 <;>
      simp [h1lt, h2lt, h3lt]
  have hPge_len : P_ge.length = 3 - P_lt.length := by
    have hsp := length_filter_split [j1, j2, j3] (fun j => decide (8 ≤ C.u i k j))
    simp only [List.length_cons, List.length_nil] at hsp
    dsimp only [P_ge, P_lt]
    omega
  have hR_len : Rset.length = (3 - P_lt.length) + (n - 5) := by
    simp [Rset, hPge_len, hAlen]
  have hsum_Plt : P_lt.length * 8 ≤ sumList P_lt (fun j => C.u i k j + C.o i k j) := by
    rw [← sumList_const]
    apply sumList_le
    intro j hj
    have hm := (List.mem_filter.mp hj).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact huo_ge8 _ (by simp)
  have hsum_Pge : ((if C.u i k j1 ≥ 8 then C.u i k j1 else 0) + (if C.u i k j2 ≥ 8 then C.u i k j2 else 0) + (if C.u i k j3 ≥ 8 then C.u i k j3 else 0))
                  + (P_ge.filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length * ceilDiv4 (C.D i k)
                  ≤ sumList P_ge (fun j => C.u i k j + C.o i k j) := by
    have h1 : sumList P_ge (fun j => C.u i k j)
              + (P_ge.filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length * ceilDiv4 (C.D i k)
              ≤ sumList P_ge (fun j => C.u i k j + C.o i k j) := by
      rw [sumList_add]
      have ho : (P_ge.filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length * ceilDiv4 (C.D i k)
                ≤ sumList P_ge (fun j => C.o i k j) := by
        rw [← sumList_ite_bool P_ge (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k))) (ceilDiv4 (C.D i k))]
        apply sumList_le; intro j _
        by_cases hq' : C.o i k j < ceilDiv4 (C.D i k) <;> simp [hq'] <;> omega
      exact Nat.add_le_add (Nat.le_refl _) ho
    have h2 : sumList P_ge (fun j => C.u i k j)
            = (if C.u i k j1 ≥ 8 then C.u i k j1 else 0) + (if C.u i k j2 ≥ 8 then C.u i k j2 else 0) + (if C.u i k j3 ≥ 8 then C.u i k j3 else 0) := by
      simp only [P_ge, List.filter_cons, List.filter_nil]
      by_cases h1ge : 8 ≤ C.u i k j1 <;> by_cases h2ge : 8 ≤ C.u i k j2 <;> by_cases h3ge : 8 ≤ C.u i k j3 <;>
        simp [h1ge, h2ge, h3ge] <;> omega
    omega
  have hsum_A : (n - 5) * max 8 (C.u i k j4)
                + ((j4 :: rest).filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length * (max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4))
                ≤ sumList (j4 :: rest) (fun j => C.u i k j + C.o i k j) := by
    have hpt : ∀ j ∈ j4 :: rest,
        max 8 (C.u i k j4) + (if !decide (C.o i k j < ceilDiv4 (C.D i k)) then max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4) else 0)
        ≤ C.u i k j + C.o i k j := by
      intro j hj
      have h8 := huo_ge8 j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
      have hu4j := hA_u j hj
      by_cases hq' : C.o i k j < ceilDiv4 (C.D i k) <;> simp [hq'] <;> omega
    have hsum := sumList_le (j4 :: rest) _ _ hpt
    rw [sumList_add, sumList_const, sumList_ite_bool, hAlen] at hsum
    exact hsum
  have hsum_split : sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j + C.o i k j)
                  = sumList P_lt (fun j => C.u i k j + C.o i k j)
                  + sumList P_ge (fun j => C.u i k j + C.o i k j)
                  + sumList (j4 :: rest) (fun j => C.u i k j + C.o i k j) := by
    have hPsp := sumList_filter_split [j1, j2, j3] (fun j => decide (8 ≤ C.u i k j)) (fun j => C.u i k j + C.o i k j)
    simp only [sumList_cons, sumList_nil, Nat.add_zero] at hPsp ⊢
    dsimp only [P_ge, P_lt]
    omega
  have hmarg_gen : ∀ nA nqR a b dA q : Nat,
      dA ≤ q → a ≤ nA → nqR ≤ b + a →
      min nA nqR * dA + (nqR - nA) * q ≤ a * dA + b * q := by
    intro nA nqR a b dA q hdq ha hab
    by_cases hcmp : nqR ≤ nA
    · have h1 : min nA nqR = nqR := by omega
      have h2 : nqR - nA = 0 := by omega
      rw [h1, h2, Nat.zero_mul, Nat.add_zero]
      have h3 : nqR * dA ≤ (a + b) * dA := Nat.mul_le_mul_right dA (by omega)
      have h4 : (a + b) * dA = a * dA + b * dA := Nat.add_mul a b dA
      have h5 : b * dA ≤ b * q := Nat.mul_le_mul_left b hdq
      omega
    · have h1 : min nA nqR = nA := by omega
      rw [h1]
      have hba : (nA - a) + (nqR - nA) ≤ b := by omega
      have h2 : (nA - a) * dA ≤ (nA - a) * q := Nat.mul_le_mul_left _ hdq
      have h3 : nA * dA = a * dA + (nA - a) * dA := by rw [← Nat.add_mul]; congr 1; omega
      have h4 : ((nA - a) + (nqR - nA)) * q ≤ b * q := Nat.mul_le_mul_right q hba
      rw [Nat.add_mul] at h4
      omega
  have hmarg := hmarg_gen (n - 5) (Rset.length - 3)
    ((j4 :: rest).filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length
    (P_ge.filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length
    (max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4))
    (ceilDiv4 (C.D i k))
    (by omega) ha_le (by omega)
  rw [hR_len, hPlt_len] at hmarg
  rw [hPlt_len] at hsum_Plt
  omega

private theorem lin_sub3 (n a b c : Nat) (h1 : a = n - 5) (h2 : a = b + c) (h3 : b ≤ 3) :
    n - 8 ≤ c := by
  omega

private theorem lin_pt_A (u4 q u o : Nat) (h8 : 8 ≤ u + o) (hu : u4 ≤ u) :
    max 8 u4 + (if !decide (o < q) then max 8 (u4 + q) - max 8 u4 else 0) ≤ u + o := by
  by_cases hq : o < q <;> simp [hq] <;> omega

private theorem lin_add3 (a b c d e : Nat) (h : d ≤ e) :
    a + b + c + d ≤ a + (b + (c + e)) := by
  omega

/-- Helper lemma for Conjunct 3 of `pairFeasible` (`lhsA ≤ sAMax`). -/
private theorem pair_cutset_conj3 {n pMax : Nat} (C : MDSCutSetCode n)
    (i k j1 j2 j3 j4 : Fin n) (rest : List (Fin n)) (hik : i ≠ k)
    (hP : ∀ i, C.P i ≤ pMax)
    (hsmin : ∀ i j : Fin n, i ≠ j → 4 ≤ C.s i j)
    (hnd : (j1 :: j2 :: j3 :: j4 :: rest).Nodup)
    (hsub : ∀ j ∈ (j1 :: j2 :: j3 :: j4 :: rest), j ≠ i ∧ j ≠ k)
    (hAlen : (j4 :: rest).length = n - 5)
    (hA_u : ∀ x ∈ j4 :: rest, C.u i k j4 ≤ C.u i k x)
    (huo_ge8 : ∀ j ∈ (j1 :: j2 :: j3 :: j4 :: rest), 8 ≤ C.u i k j + C.o i k j)
    (hsik_ge : max (C.D i k) 4 ≤ C.s i k)
    (hski_ge : max (C.D i k) 4 ≤ C.s k i)
    (hsumC_eq : sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j + C.o i k j)
              = sumList (commonHelpers n i k) (fun j => C.s i j)
              + sumList (commonHelpers n k i) (fun j => C.s k j)) :
    (n - 5) * max 8 (C.u i k j4)
    + (n - 8) * (max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4))
    ≤ 2 * pMax - 2 * max 16 (max (C.D i k) 4 + 12) := by
  have ⟨h12, h13, _, h23, _, _⟩ := nodup_take4 hnd
  have h1 := hsub j1 (by simp); have h2 := hsub j2 (by simp); have h3 := hsub j3 (by simp)
  have hP_prefix_i : max 16 (max (C.D i k) 4 + 12) ≤ C.s i k + C.s i j1 + C.s i j2 + C.s i j3 :=
    lin_prefix_lb (max (C.D i k) 4) (C.s i k) (C.s i j1) (C.s i j2) (C.s i j3)
      (C.mds_single_s i k j1 j2 j3 hik.symm h1.1 h2.1 h3.1 h1.2.symm h2.2.symm h3.2.symm h12 h13 h23)
      hsik_ge (hsmin i j1 h1.1.symm) (hsmin i j2 h2.1.symm) (hsmin i j3 h3.1.symm)
  have hP_prefix_k : max 16 (max (C.D i k) 4 + 12) ≤ C.s k i + C.s k j1 + C.s k j2 + C.s k j3 :=
    lin_prefix_lb (max (C.D i k) 4) (C.s k i) (C.s k j1) (C.s k j2) (C.s k j3)
      (C.mds_single_s k i j1 j2 j3 hik h1.2 h2.2 h3.2 h1.1.symm h2.1.symm h3.1.symm h12 h13 h23)
      hski_ge (hsmin k j1 h1.2.symm) (hsmin k j2 h2.2.symm) (hsmin k j3 h3.2.symm)
  have hsumC_cons : (C.u i k j1 + C.o i k j1) + ((C.u i k j2 + C.o i k j2) + ((C.u i k j3 + C.o i k j3) + sumList (j4 :: rest) (fun j => C.u i k j + C.o i k j)))
                  = sumList (commonHelpers n i k) (fun j => C.s i j)
                  + sumList (commonHelpers n k i) (fun j => C.s k j) := by
    rw [sumList_cons, sumList_cons, sumList_cons] at hsumC_eq; exact hsumC_eq
  have hsumA_ub : sumList (j4 :: rest) (fun j => C.u i k j + C.o i k j) ≤ 2 * pMax - 2 * max 16 (max (C.D i k) 4 + 12) :=
    lin_pair_A_ub (C.P i) (C.P k) (C.s i k) (C.s i j1) (C.s i j2) (C.s i j3)
      (C.s k i) (C.s k j1) (C.s k j2) (C.s k j3)
      (C.u i k j1 + C.o i k j1) (C.u i k j2 + C.o i k j2) (C.u i k j3 + C.o i k j3)
      (sumList (j4 :: rest) (fun j => C.u i k j + C.o i k j))
      (sumList (commonHelpers n i k) (fun j => C.s i j))
      (sumList (commonHelpers n k i) (fun j => C.s k j))
      (max 16 (max (C.D i k) 4 + 12)) pMax
      (C.P_split_k i k hik) (C.P_split_k k i hik.symm) hsumC_cons
      (C.u_add_o i k j1) (C.u_add_o i k j2) (C.u_add_o i k j3)
      hP_prefix_i hP_prefix_k (hP i) (hP k)
  have hndA : (j4 :: rest).Nodup := ((List.nodup_cons.mp ((List.nodup_cons.mp ((List.nodup_cons.mp hnd).2)).2)).2)
  have hA_small_o : ((j4 :: rest).filter (fun j => decide (C.o i k j < ceilDiv4 (C.D i k)))).length ≤ 3 :=
    at_most_three_small_overlap C i k hik (j4 :: rest) hndA (fun j hj =>
      hsub j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hA_big_o : n - 8 ≤ ((j4 :: rest).filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length :=
    lin_sub3 n (j4 :: rest).length _ _ hAlen
      (length_filter_split (j4 :: rest) (fun j => decide (C.o i k j < ceilDiv4 (C.D i k)))) hA_small_o
  have hlhsA : (n - 5) * max 8 (C.u i k j4) + (n - 8) * (max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4))
               ≤ sumList (j4 :: rest) (fun j => C.u i k j + C.o i k j) := by
    have hpt : ∀ j ∈ j4 :: rest,
        max 8 (C.u i k j4) + (if !decide (C.o i k j < ceilDiv4 (C.D i k)) then max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4) else 0)
        ≤ C.u i k j + C.o i k j := fun j hj =>
      lin_pt_A (C.u i k j4) (ceilDiv4 (C.D i k)) (C.u i k j) (C.o i k j)
        (huo_ge8 j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
        (hA_u j hj)
    have hsum := sumList_le (j4 :: rest) _ _ hpt
    rw [sumList_add, sumList_const, sumList_ite_bool, hAlen] at hsum
    have hmul : (n - 8) * (max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4))
                ≤ ((j4 :: rest).filter (fun j => !decide (C.o i k j < ceilDiv4 (C.D i k)))).length * (max 8 (C.u i k j4 + ceilDiv4 (C.D i k)) - max 8 (C.u i k j4)) :=
      Nat.mul_le_mul_right _ hA_big_o
    exact Nat.le_trans (Nat.add_le_add_left hmul _) hsum
  exact Nat.le_trans hlhsA hsumA_ub

/-- Helper lemma for Conjunct 4 of `pairFeasible`. -/
private theorem pair_cutset_conj4 {n pMax : Nat} (C : MDSCutSetCode n) (hn : 8 ≤ n)
    (i k j1 j2 j3 j4 : Fin n) (rest : List (Fin n)) (hik : i ≠ k)
    (hperm : (j1 :: j2 :: j3 :: j4 :: rest).Perm (commonHelpers n i k))
    (hAlen : (j4 :: rest).length = n - 5)
    (hA_u : ∀ x ∈ j4 :: rest, C.u i k j4 ≤ C.u i k x)
    (hsumC_ub : sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j + C.o i k j) ≤ 2 * pMax - 2 * max (C.D i k) 4) :
    C.u i k j1 + C.u i k j2 + C.u i k j3 + (n - 5) * C.u i k j4 + (C.D i k + (n - 6) * ceilDiv4 (C.D i k))
    ≤ 2 * pMax - 2 * max (C.D i k) 4 := by
  have hu_lb : C.u i k j1 + C.u i k j2 + C.u i k j3 + (n - 5) * C.u i k j4
             ≤ sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j) := by
    simp only [sumList_cons]
    have hAu : (n - 5) * C.u i k j4 ≤ sumList (j4 :: rest) (fun j => C.u i k j) := by
      rw [← hAlen, ← sumList_const]
      exact sumList_le (j4 :: rest) _ _ hA_u
    exact lin_add3 (C.u i k j1) (C.u i k j2) (C.u i k j3) ((n - 5) * C.u i k j4)
      (sumList (j4 :: rest) (fun j => C.u i k j)) hAu
  have ho_lb : C.D i k + (n - 6) * ceilDiv4 (C.D i k)
             ≤ sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.o i k j) := by
    rw [sumList_perm hperm]
    exact sum_overlap_lb C i k hik (Nat.le_trans (by decide : 6 ≤ 8) hn)
  rw [sumList_add] at hsumC_ub
  exact Nat.le_trans (Nat.add_le_add hu_lb ho_lb) hsumC_ub

/-- **THE CUT-SET PAIR THEOREM** (closes Fable 5.2 & Astra 6.3's central formalization objection!):
    For ANY `MDSCutSetCode n` (`n ≥ 8`) with `P_i ≤ pMax` and `s_min = 4`, and ANY pair `i ≠ k`,
    sorting the `n - 2` common helpers by `u i k j` gives `(j1, j2, j3, j4, rest)` such that:
      1. `pairFeasible n pMax (C.D i k) (C.u i k j1) (C.u i k j2) (C.u i k j3) (C.u i k j4) = true`
      2. Every helper in `A = j4 :: rest` (length `n - 5`) has `u i k j ≥ u i k j4`. -/
theorem pair_cutset_feasible {n pMax : Nat} (C : MDSCutSetCode n)
    (hn : 8 ≤ n)
    (hP : ∀ i, C.P i ≤ pMax)
    (hsmin : ∀ i j : Fin n, i ≠ j → 4 ≤ C.s i j)
    (i k : Fin n) (hik : i ≠ k) :
    ∃ j1 j2 j3 j4 : Fin n, ∃ rest : List (Fin n),
      (j1 :: j2 :: j3 :: j4 :: rest).Perm (commonHelpers n i k) ∧
      rest.length = n - 6 ∧
      (∀ x ∈ j4 :: rest, C.u i k j4 ≤ C.u i k x) ∧
      pairFeasible n pMax (C.D i k) (C.u i k j1) (C.u i k j2) (C.u i k j3) (C.u i k j4) = true := by
  have hperm : (sortBy (fun j => C.u i k j) (commonHelpers n i k)).Perm (commonHelpers n i k) := sortBy_perm _ _
  have hnd : (sortBy (fun j => C.u i k j) (commonHelpers n i k)).Nodup := hperm.nodup_iff.mpr (commonHelpers_nodup n i k)
  have hsorted : (sortBy (fun j => C.u i k j) (commonHelpers n i k)).Pairwise (fun a b => C.u i k a ≤ C.u i k b) := sortBy_sorted _ _
  have hlen : (sortBy (fun j => C.u i k j) (commonHelpers n i k)).length = n - 2 := by rw [hperm.length_eq, commonHelpers_length n i k hik]
  generalize hL : sortBy (fun j => C.u i k j) (commonHelpers n i k) = L at hperm hnd hsorted hlen
  clear hL
  match L with
  | [] => simp at hlen; omega
  | [_] => simp at hlen; omega
  | [_, _] => simp at hlen; omega
  | [_, _, _] => simp at hlen; omega
  | j1 :: j2 :: j3 :: j4 :: rest =>
    have hrest_len : rest.length = n - 6 := by simp at hlen; omega
    have hsub : ∀ j ∈ (j1 :: j2 :: j3 :: j4 :: rest), j ≠ i ∧ j ≠ k := by
      intro j hj
      have hm := hperm.mem_iff.mp hj
      unfold commonHelpers at hm
      rw [List.mem_filter, Bool.and_eq_true] at hm
      exact ⟨of_decide_eq_true hm.2.1, of_decide_eq_true hm.2.2⟩
    have ⟨h12, h13, h14, h23, h24, h34⟩ := nodup_take4 hnd
    have h1 := hsub j1 (by simp); have h2 := hsub j2 (by simp)
    have h3 := hsub j3 (by simp); have h4 := hsub j4 (by simp)
    rw [List.pairwise_cons] at hsorted
    have hsorted2 := List.pairwise_cons.mp hsorted.2
    have hsorted3 := List.pairwise_cons.mp hsorted2.2
    have hsorted4 := List.pairwise_cons.mp hsorted3.2
    let u1 := C.u i k j1; let u2 := C.u i k j2; let u3 := C.u i k j3; let u4 := C.u i k j4
    let D := C.D i k; let q := ceilDiv4 D
    let A := j4 :: rest
    have hAlen : A.length = n - 5 := by simp [A, hrest_len]; omega
    have hA_u : ∀ x ∈ A, u4 ≤ C.u i k x := by
      intro x hx
      cases List.mem_cons.mp hx with
      | inl h => subst h; exact Nat.le_refl _
      | inr h => exact hsorted4.1 x h
    refine ⟨j1, j2, j3, j4, rest, hperm, hrest_len, hA_u, ?_⟩
    -- Conjunct 1: 4 ≤ u1 ≤ u2 ≤ u3 ≤ u4 ≤ 16
    have hu_ord : 4 ≤ u1 ∧ u1 ≤ u2 ∧ u2 ≤ u3 ∧ u3 ≤ u4 ∧ u4 ≤ 16 := by
      refine ⟨Nat.le_trans (hsmin i j1 h1.1.symm) (C.s_le_u i k j1),
              hsorted.1 j2 (by simp), hsorted2.1 j3 (by simp), hsorted3.1 j4 (by simp),
              C.u_le_16 i k j4⟩
    -- Conjunct 2: u1 + u2 + u3 + u4 + D ≥ 32
    have hu_mds : u1 + u2 + u3 + u4 + D ≥ 32 :=
      C.mds_pair_cup_u i k j1 j2 j3 j4 hik h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2
        h12 h13 h14 h23 h24 h34
    -- Total sum over common helpers: ∑_{j ∈ C} (u + o) ≤ 2*pMax - 2*max D 4
    have hsik_ge : max D 4 ≤ C.s i k :=
      Nat.max_le.mpr ⟨C.mds_pair_cap_self_s i k hik, hsmin i k hik⟩
    have hski_ge : max D 4 ≤ C.s k i :=
      Nat.max_le.mpr ⟨by show C.D i k ≤ C.s k i; rw [C.D_symm i k]; exact C.mds_pair_cap_self_s k i hik.symm,
                      hsmin k i hik.symm⟩
    have hPi := C.P_split_k i k hik
    have hPk := C.P_split_k k i hik.symm
    have hcomm_eq : commonHelpers n k i = commonHelpers n i k := by
      unfold commonHelpers
      congr 1; funext j; exact Bool.and_comm _ _
    have hsumC_eq : sumList (j1 :: j2 :: j3 :: A) (fun j => C.u i k j + C.o i k j)
                  = sumList (commonHelpers n i k) (fun j => C.s i j)
                  + sumList (commonHelpers n k i) (fun j => C.s k j) := by
      rw [sumList_perm hperm, hcomm_eq, ← sumList_add]
      apply sumList_congr
      intro j _
      exact C.u_add_o i k j
    have hPi_ub := hP i; have hPk_ub := hP k
    have hsumC_ub : sumList (j1 :: j2 :: j3 :: A) (fun j => C.u i k j + C.o i k j) ≤ 2 * pMax - 2 * max D 4 := by
      rw [hsumC_eq]
      exact lin_pair_sum_ub (C.P i) (C.s i k) (sumList (commonHelpers n i k) (fun j => C.s i j))
        (C.P k) (C.s k i) (sumList (commonHelpers n k i) (fun j => C.s k j))
        (max D 4) pMax hPi hPk hsik_ge hski_ge hPi_ub hPk_ub
    -- Every common helper j has u + o ≥ 8:
    have huo_ge8 : ∀ j ∈ (j1 :: j2 :: j3 :: A), 8 ≤ C.u i k j + C.o i k j := by
      intro j hj
      have hjne := hsub j hj
      rw [C.u_add_o i k j]
      exact Nat.add_le_add (hsmin i j hjne.1.symm) (hsmin k j hjne.2.symm)
    -- Conjunct 3: lhsA ≤ sAMax
    have hC3 := pair_cutset_conj3 C i k j1 j2 j3 j4 rest hik hP hsmin hnd hsub hAlen hA_u huo_ge8 hsik_ge hski_ge hsumC_eq
    -- Conjunct 4: u1 + u2 + u3 + (n - 5) * u4 + (D + (n - 6) * q) ≤ sMax
    have hC4 := pair_cutset_conj4 C hn i k j1 j2 j3 j4 rest hik hperm hAlen hA_u hsumC_ub
    -- Conjunct 5: Disjoint P_lt / R_set bound (lhsPR ≤ sMax)
    have hC5 := pair_cutset_conj5 C i k j1 j2 j3 j4 rest hik hnd hsub hAlen hA_u huo_ge8 hsumC_ub
    -- Assemble all 5 conjuncts of `pairFeasible`!
    unfold pairFeasible
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hu_ord, hu_mds⟩, hC3⟩, hC4⟩, hC5⟩


/-! ## Section 5: Pure-Kernel Pair Certificates & Soundness Lift (`decide`, ZERO `native_decide`) -/

/-- Fast universal verifier over ALL `D ∈ 0..16` and `4 ≤ u1 ≤ u2 ≤ u3 ≤ u4 ≤ 16`. -/
def checkAllFeasible (n pMax : Nat) (prop : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  (List.range 17).all fun D =>
    let q := ceilDiv4 D
    let nA := n - 5
    let nBoth := n - 8
    let sAMax := 2 * pMax - 2 * max 16 (max D 4 + 12)
    (List.range 13).all fun d4 =>
      let u4 := d4 + 4
      let baseA := max 8 u4
      let deltaA := max 8 (u4 + q) - baseA
      let lhsA := nA * baseA + nBoth * deltaA
      if 4 * u4 + D < 32 || lhsA > sAMax then true
      else
        (List.range (u4 - 3)).all fun d1 =>
          let u1 := d1 + 4
          (List.range (u4 + 1 - u1)).all fun d2 =>
            let u2 := u1 + d2
            (List.range (u4 + 1 - u2)).all fun d3 =>
              let u3 := u2 + d3
              !(pairFeasible n pMax D u1 u2 u3 u4) || prop D u1 u2 u3 u4

/-- Soundness lift of `checkAllFeasible`: if `checkAllFeasible n pMax prop = true`, then
    EVERY `(D, u1, u2, u3, u4)` with `D ≤ 16` and `pairFeasible = true` satisfies `prop = true`! -/
theorem checkAllFeasible_sound (n pMax : Nat) (prop : Nat → Nat → Nat → Nat → Nat → Bool)
    (hcheck : checkAllFeasible n pMax prop = true)
    (D u1 u2 u3 u4 : Nat) (hD : D ≤ 16)
    (hfeas : pairFeasible n pMax D u1 u2 u3 u4 = true) :
    prop D u1 u2 u3 u4 = true := by
  have hfeas' := hfeas
  unfold pairFeasible at hfeas'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfeas'
  rcases hfeas' with ⟨⟨⟨⟨⟨hu1, hu12, hu23, hu34, hu4⟩, hmds⟩, hlhsA⟩, _⟩, _⟩
  unfold checkAllFeasible at hcheck
  have h1 := List.all_eq_true.mp hcheck D (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (u4 - 4) (List.mem_range.mpr (by omega))
  have hu4_eq : u4 - 4 + 4 = u4 := by omega
  simp only [hu4_eq] at h2
  have hcond : (4 * u4 + D < 32 ||
      (n - 5) * max 8 u4 + (n - 8) * (max 8 (u4 + ceilDiv4 D) - max 8 u4) >
        2 * pMax - 2 * max 16 (max D 4 + 12)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  rw [hcond] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 (u1 - 4) (List.mem_range.mpr (by omega))
  have hu1_eq : u1 - 4 + 4 = u1 := by omega
  simp only [hu1_eq] at h3
  have h4 := List.all_eq_true.mp h3 (u2 - u1) (List.mem_range.mpr (by omega))
  have hu2_eq : u1 + (u2 - u1) = u2 := by omega
  simp only [hu2_eq] at h4
  have h5 := List.all_eq_true.mp h4 (u3 - u2) (List.mem_range.mpr (by omega))
  have hu3_eq : u2 + (u3 - u2) = u3 := by omega
  simp only [hu3_eq, hfeas, Bool.not_true, Bool.false_or] at h5
  exact h5

/-- Exact `W = 6` pair window-containment upper bound `F_6 = ∑ (7 - u_j)_+`. -/
def F6 (n u1 u2 u3 u4 : Nat) : Nat :=
  (7 - u1) + (7 - u2) + (7 - u3) + (n - 5) * (7 - u4)

/-- Exact `W = 5` pair window-containment upper bound `F_5 = ∑ (6 - u_j)_+`. -/
def F5 (n u1 u2 u3 u4 : Nat) : Nat :=
  (6 - u1) + (6 - u2) + (6 - u3) + (n - 5) * (6 - u4)

/-- Certificate 1: `[20, 16], α = 16, P_max ≤ 88, W = 6, k = 3` (scaled ×4: `c0=12, c1=9, c2=24`). -/
theorem cert_pair_20_16_p88 :
    checkAllFeasible 20 88 (fun D u1 u2 u3 u4 =>
      decide (4 * F6 20 u1 u2 u3 u4 ≤ 12 + 9 * (D - 4) + 24 * (D - 7))) = true := by
  decide

/-- Certificate 2 (Sprint-2 Breakthrough): `[20, 16], α = 16, P_max ≤ 90`, Boundary-Arch `(10*W6 + 9*W5)`. -/
theorem cert_pair_20_16_p90 :
    checkAllFeasible 20 90 (fun D u1 u2 u3 u4 =>
      decide (10 * F6 20 u1 u2 u3 u4 + 9 * F5 20 u1 u2 u3 u4 ≤ 48 + 36 * (D - 6) + 60 * (D - 7))) = true := by
  decide

/-- Certificate 3: `[32, 28], α = 16, P_max ≤ 149, W = 6, k = 4` (scaled ×4: `c0=12, c1=19, c2=32`). -/
theorem cert_pair_32_28_p149 :
    checkAllFeasible 32 149 (fun D u1 u2 u3 u4 =>
      decide (4 * F6 32 u1 u2 u3 u4 ≤ 12 + 19 * (D - 4) + 32 * (D - 7))) = true := by
  decide

/-- Certificate 4: `[14, 10], α = 16, P_max ≤ 57, W = 6, k = 2` (scaled ×4: `c0=12, c1=5, c2=16`). -/
theorem cert_pair_14_10_p57 :
    checkAllFeasible 14 57 (fun D u1 u2 u3 u4 =>
      decide (4 * F6 14 u1 u2 u3 u4 ≤ 12 + 5 * (D - 4) + 16 * (D - 7))) = true := by
  decide

/-- Certificate 5 (for Astra's `D = 8` Matching-Deletion Repair at `P_max ≤ 81`):
    EVERY feasible pair at `[20, 16], α = 16, P_max ≤ 81` with `D ≤ 7` satisfies
    `slack = (7 - u1) + (7 - u2) + (7 - u3) + 15 * (7 - u4) ≤ 2 * (D - 4)`! -/
theorem cert_pair_20_16_p81_non_exc :
    checkAllFeasible 20 81 (fun D u1 u2 u3 u4 =>
      decide (D ≥ 8 ∨ F6 20 u1 u2 u3 u4 ≤ 2 * (D - 4))) = true := by
  decide


/-! ## Section 6: Window Geometry & Interval Coverage (Zero-Skip / 1-Run) -/

/-- A code has 1-run (zero-skip) helper supports if every off-diagonal support is a contiguous interval. -/
def IsOneRun {n : Nat} (C : MDSCutSetCode n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    ∃ a b : Nat, a ≤ b ∧ b < 16 ∧
      ∀ c : Fin 16, C.supp i j c = decide (a ≤ c.val ∧ c.val ≤ b)

/-- A boolean support `f : Fin 16 → Bool` fits inside window `[L, R]` iff every `1` lies in `[L, R]`. -/
def fitsWindow (L R : Nat) (f : Fin 16 → Bool) : Bool :=
  (List.finRange 16).all (fun c => !f c || decide (L ≤ c.val ∧ c.val ≤ R))

theorem fitsWindow_both (L R : Nat) (f g : Fin 16 → Bool) :
    (fitsWindow L R f && fitsWindow L R g) = fitsWindow L R (fun c => f c || g c) := by
  unfold fitsWindow
  cases h : ((List.finRange 16).all (fun c => !f c || decide (L ≤ c.val ∧ c.val ≤ R)) &&
             (List.finRange 16).all (fun c => !g c || decide (L ≤ c.val ∧ c.val ≤ R)))
  · symm
    rw [Bool.eq_false_iff]
    intro hall
    have h1 : (List.finRange 16).all (fun c => !f c || decide (L ≤ c.val ∧ c.val ≤ R)) = true := by
      rw [List.all_eq_true] at hall ⊢
      intro c hc; have := hall c hc; cases hfc : f c <;> simp [hfc] at this ⊢; exact this
    have h2 : (List.finRange 16).all (fun c => !g c || decide (L ≤ c.val ∧ c.val ≤ R)) = true := by
      rw [List.all_eq_true] at hall ⊢
      intro c hc; have := hall c hc; cases hgc : g c <;> simp [hgc] at this ⊢; exact this
    rw [h1, h2] at h; cases h
  · symm
    rw [Bool.and_eq_true] at h
    rw [List.all_eq_true]
    intro c hc
    have h1 := List.all_eq_true.mp h.1 c hc
    have h2 := List.all_eq_true.mp h.2 c hc
    cases hfc : f c <;> cases hgc : g c <;> simp [hfc, hgc] at h1 h2 ⊢
    · exact h2
    · exact h1
    · exact h1

/-- Exact size of an interval indicator on `Fin 16`. -/
theorem count16_interval (a b : Nat) (hab : a ≤ b) (hb : b < 16) :
    count16 (fun c : Fin 16 => decide (a ≤ c.val ∧ c.val ≤ b)) = b - a + 1 := by
  unfold count16 finAll
  have hdec : (List.range 16).all (fun a =>
      (List.range (16 - a)).all (fun lenM1 =>
        let b := a + lenM1
        decide (((List.finRange 16).filter (fun c : Fin 16 => decide (a ≤ c.val ∧ c.val ≤ b))).length = lenM1 + 1))) = true := by
    decide
  have h1 := List.all_eq_true.mp hdec a (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (b - a) (List.mem_range.mpr (by omega))
  have hba : a + (b - a) = b := by omega
  simp only [hba, decide_eq_true_eq] at h2
  exact h2

/-- Interval indicator fits in `[L, R]` iff `L ≤ a ∧ b ≤ R`. -/
theorem fitsWindow_interval (L R a b : Nat) (hab : a ≤ b) (hb : b < 16) :
    fitsWindow L R (fun c : Fin 16 => decide (a ≤ c.val ∧ c.val ≤ b)) = decide (L ≤ a ∧ b ≤ R) := by
  unfold fitsWindow
  by_cases hLR : L ≤ a ∧ b ≤ R
  · simp only [hLR, and_self, decide_true]
    rw [List.all_eq_true]
    intro c _
    by_cases hc : a ≤ c.val ∧ c.val ≤ b
    · simp only [hc, and_self, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
      omega
    · simp [hc]
  · simp only [hLR, decide_false]
    rw [Bool.eq_false_iff]
    intro hall
    have ha := List.all_eq_true.mp hall ⟨a, by omega⟩ (mem_finRange_all _)
    have hbf := List.all_eq_true.mp hall ⟨b, by omega⟩ (mem_finRange_all _)
    simp only [Nat.le_refl, hab, and_self, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ha hbf
    exact hLR ⟨ha.1, hbf.2⟩

/-- The 15 clipped `W = 6` windows `(L, R, mu6)` in ×10 units. -/
def archWindows6 : List (Nat × Nat × Nat) :=
  [(0, 3, 21), (0, 4, 30), (0, 5, 39), (1, 6, 30), (2, 7, 30),
   (3, 8, 30), (4, 9, 30), (5, 10, 30), (6, 11, 30), (7, 12, 30),
   (8, 13, 30), (9, 14, 30), (10, 15, 39), (11, 15, 30), (12, 15, 21)]

/-- The 14 clipped `W = 5` windows `(L, R, 9*mu5)` in ×10 units. -/
def archWindows5 : List (Nat × Nat × Nat) :=
  [(0, 3, 18), (0, 4, 18), (1, 5, 9), (2, 6, 18), (3, 7, 18),
   (4, 8, 18), (5, 9, 18), (6, 10, 18), (7, 11, 18), (8, 12, 18),
   (9, 13, 18), (10, 14, 9), (11, 15, 18), (12, 15, 18)]

/-- Pure list of the 15 `W = 6` window bounds `(L, R)`. -/
def wins6 : List (Nat × Nat) := archWindows6.map (fun w => (w.1, w.2.1))
/-- Pure list of the 14 `W = 5` window bounds `(L, R)`. -/
def wins5 : List (Nat × Nat) := archWindows5.map (fun w => (w.1, w.2.1))

/-- Helper: any nonempty support `f : Fin 16 → Bool` has a bounding box `[mn, mx]`
    with `f mn = true`, `f mx = true`, `count16 f ≤ mx - mn + 1`, and `fitsWindow L R f → L ≤ mn ∧ mx ≤ R`. -/
theorem support_bbox (f : Fin 16 → Bool) (hf_pos : 1 ≤ count16 f) :
    ∃ mn mx : Nat, mn ≤ mx ∧ mx < 16 ∧ count16 f ≤ mx - mn + 1 ∧
      ∀ L R : Nat, fitsWindow L R f = true → L ≤ mn ∧ mx ≤ R := by
  let S := (finAll 16).filter f
  have hS_ne : S ≠ [] := by
    intro h; unfold count16 at hf_pos; simp [S, h] at hf_pos
  have hminmax : ∀ L : List (Fin 16), L ≠ [] →
      ∃ cmn cmx : Fin 16, cmn ∈ L ∧ cmx ∈ L ∧ ∀ c ∈ L, cmn.val ≤ c.val ∧ c.val ≤ cmx.val := by
    intro L hL
    induction L with
    | nil => exact absurd rfl hL
    | cons y ys ih =>
      cases ys with
      | nil =>
        refine ⟨y, y, List.mem_cons_self .., List.mem_cons_self .., ?_⟩
        intro c hc; simp at hc; subst hc; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons z zs =>
        rcases ih (by simp) with ⟨a, b, ha, hb, hab⟩
        let cmn := if y.val ≤ a.val then y else a
        let cmx := if b.val ≤ y.val then y else b
        have hcmn_mem : cmn ∈ y :: z :: zs := by
          dsimp only [cmn]; split
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem y ha
        have hcmx_mem : cmx ∈ y :: z :: zs := by
          dsimp only [cmx]; split
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem y hb
        refine ⟨cmn, cmx, hcmn_mem, hcmx_mem, ?_⟩
        intro c hc
        cases List.mem_cons.mp hc with
        | inl h =>
          subst h
          have ha_le_b := (hab a ha).2
          constructor
          · dsimp only [cmn]; split <;> omega
          · dsimp only [cmx]; split <;> omega
        | inr h =>
          have ⟨h1, h2⟩ := hab c h
          constructor
          · dsimp only [cmn]; split <;> omega
          · dsimp only [cmx]; split <;> omega
  rcases hminmax S hS_ne with ⟨cmn, cmx, hcmn, hcmx, hbound⟩
  have hmn_le_mx : cmn.val ≤ cmx.val := (hbound cmn hcmn).2
  have hmx_lt : cmx.val < 16 := cmx.isLt
  have hcard_le : count16 f ≤ cmx.val - cmn.val + 1 := by
    rw [← count16_interval cmn.val cmx.val hmn_le_mx hmx_lt]
    unfold count16
    have hsub : ∀ L : List (Fin 16),
        (∀ c ∈ L, f c = true → cmn.val ≤ c.val ∧ c.val ≤ cmx.val) →
        (L.filter f).length ≤ (L.filter (fun c => decide (cmn.val ≤ c.val ∧ c.val ≤ cmx.val))).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        have hxs := ih (fun c hc => hL c (List.mem_cons_of_mem x hc))
        cases hfx : f x
        · simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte]
          by_cases hbx : cmn.val ≤ x.val ∧ x.val ≤ cmx.val
          · simp only [hbx, and_self, decide_true, ↓reduceIte, List.length_cons]; omega
          · simp only [hbx, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hxs
        · have hx := hL x (List.mem_cons_self ..) hfx
          simp only [List.filter_cons, hfx, ↓reduceIte, hx, and_self, decide_true, List.length_cons]
          omega
    exact hsub (finAll 16) (fun c _ hfc =>
      hbound c (List.mem_filter.mpr ⟨mem_finAll c, hfc⟩))
  refine ⟨cmn.val, cmx.val, hmn_le_mx, hmx_lt, hcard_le, ?_⟩
  intro L R hw
  unfold fitsWindow at hw
  have h1 := List.all_eq_true.mp hw cmn (mem_finRange_all _)
  have h2 := List.all_eq_true.mp hw cmx (mem_finRange_all _)
  have hf1 : f cmn = true := (List.mem_filter.mp hcmn).2
  have hf2 : f cmx = true := (List.mem_filter.mp hcmx).2
  simp only [hf1, hf2, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1 h2
  exact ⟨h1.1, h2.2⟩

theorem count_wins_filter_le (W : List (Nat × Nat)) (f : Fin 16 → Bool) (mn mx : Nat)
    (himp : ∀ L R : Nat, fitsWindow L R f = true → L ≤ mn ∧ mx ≤ R) :
    (W.filter (fun w => fitsWindow w.1 w.2 f)).length ≤
    (W.filter (fun w => decide (w.1 ≤ mn ∧ mx ≤ w.2))).length := by
  induction W with
  | nil => simp
  | cons w ws ih =>
    cases hfw : fitsWindow w.1 w.2 f
    · simp only [List.filter_cons, hfw, Bool.false_eq_true, ↓reduceIte]
      by_cases hbw : w.1 ≤ mn ∧ mx ≤ w.2
      · simp only [hbw, and_self, decide_true, ↓reduceIte, List.length_cons]; omega
      · simp only [hbw, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih
    · have hok := himp w.1 w.2 hfw
      simp only [List.filter_cons, hfw, ↓reduceIte, hok, and_self, decide_true, List.length_cons]
      omega

/-- Key Geometric Lemma: ANY support `f : Fin 16 → Bool` of size `u ≥ 1` fits in AT MOST `7 - u`
    windows of `wins6` and AT MOST `6 - u` windows of `wins5`! -/
theorem count_wins6_le (f : Fin 16 → Bool) (hf_pos : 1 ≤ count16 f) :
    (wins6.filter (fun w => fitsWindow w.1 w.2 f)).length ≤ 7 - count16 f := by
  rcases support_bbox f hf_pos with ⟨mn, mx, hmn_le_mx, hmx_lt, hcard_le, himp⟩
  have hfilt_le := count_wins_filter_le wins6 f mn mx himp
  have hdec6 : (List.range 16).all (fun a =>
      (List.range (16 - a)).all (fun d =>
        let b := a + d
        decide ((wins6.filter (fun w => decide (w.1 ≤ a ∧ b ≤ w.2))).length ≤ 7 - (d + 1)))) = true := by
    decide
  have hd1 := List.all_eq_true.mp hdec6 mn (List.mem_range.mpr (by omega))
  have hd2 := List.all_eq_true.mp hd1 (mx - mn) (List.mem_range.mpr (by omega))
  have hba : mn + (mx - mn) = mx := by omega
  simp only [hba, decide_eq_true_eq] at hd2
  omega

/-- Analogous geometric bound for `wins5`: AT MOST `6 - count16 f` windows contain `f`. -/
theorem count_wins5_le (f : Fin 16 → Bool) (hf_pos : 1 ≤ count16 f) :
    (wins5.filter (fun w => fitsWindow w.1 w.2 f)).length ≤ 6 - count16 f := by
  rcases support_bbox f hf_pos with ⟨mn, mx, hmn_le_mx, hmx_lt, hcard_le, himp⟩
  have hfilt_le := count_wins_filter_le wins5 f mn mx himp
  have hdec5 : (List.range 16).all (fun a =>
      (List.range (16 - a)).all (fun d =>
        let b := a + d
        decide ((wins5.filter (fun w => decide (w.1 ≤ a ∧ b ≤ w.2))).length ≤ 6 - (d + 1)))) = true := by
    decide
  have hd1 := List.all_eq_true.mp hdec5 mn (List.mem_range.mpr (by omega))
  have hd2 := List.all_eq_true.mp hd1 (mx - mn) (List.mem_range.mpr (by omega))
  have hba : mn + (mx - mn) = mx := by omega
  simp only [hba, decide_eq_true_eq] at hd2
  omega

/-- Weighted window coverage of interval `[a, b] ⊆ [0..15]` under Boundary-Arch slopes. -/
def archCov (a b : Nat) : Nat :=
  sumList archWindows6 (fun w => if w.1 ≤ a ∧ b ≤ w.2.1 then w.2.2 else 0) +
  sumList archWindows5 (fun w => if w.1 ≤ a ∧ b ≤ w.2.1 then w.2.2 else 0)

/-- Pure-kernel check of the Boundary-Arch interval minorant across ALL 91 intervals of length 4..16. -/
theorem cert_arch_interval_coverage :
    (List.range 16).all (fun a =>
      (List.range (16 - a)).all (fun lenM1 =>
        let b := a + lenM1
        let s := lenM1 + 1
        if s < 4 then true
        else decide (318 + 18 * (s - 6) + 30 * (s - 7) ≤ archCov a b + 48 * s))) = true := by
  decide

theorem arch_interval_coverage_sound (a b : Nat) (hab : a ≤ b) (hb : b < 16) (hs : 4 ≤ b - a + 1) :
    318 + 18 * ((b - a + 1) - 6) + 30 * ((b - a + 1) - 7) ≤ archCov a b + 48 * (b - a + 1) := by
  have h1 := List.all_eq_true.mp cert_arch_interval_coverage a (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (b - a) (List.mem_range.mpr (by omega))
  have hba : a + (b - a) = b := by omega
  have hnotlt : ¬ (b - a + 1 < 4) := by omega
  simp only [hba, hnotlt, ↓reduceIte, decide_eq_true_eq] at h2
  exact h2

/-- Pure-kernel check that EVERY interval `[a, b] ⊆ [0..15]` of length `s ∈ 4..16` fits in
    AT LEAST `7 + (s - 7) - s` (i.e. `7 - s` when `s ≤ 7`) windows of `wins6`! -/
theorem cert_wins6_interval_coverage :
    (List.range 16).all (fun a =>
      (List.range (16 - a)).all (fun lenM1 =>
        let b := a + lenM1
        let s := lenM1 + 1
        if s < 4 then true
        else decide (7 + (s - 7) ≤ (wins6.filter (fun w => decide (w.1 ≤ a ∧ b ≤ w.2))).length + s))) = true := by
  decide

theorem wins6_interval_coverage_sound (a b : Nat) (hab : a ≤ b) (hb : b < 16) (hs : 4 ≤ b - a + 1) :
    7 + ((b - a + 1) - 7) ≤ (wins6.filter (fun w => decide (w.1 ≤ a ∧ b ≤ w.2))).length + (b - a + 1) := by
  have h1 := List.all_eq_true.mp cert_wins6_interval_coverage a (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (b - a) (List.mem_range.mpr (by omega))
  have hba : a + (b - a) = b := by omega
  have hnotlt : ¬ (b - a + 1 < 4) := by omega
  simp only [hba, hnotlt, ↓reduceIte, decide_eq_true_eq] at h2
  exact h2

/-- Exact global collision count over a window list `W` for code `C`:
    `windowCollisions C W = ∑_{j} ∑_{w ∈ W} binom2 (#{i ≠ j | S_{ij} ⊆ w})`. -/
def windowCollisions {n : Nat} (C : MDSCutSetCode n) (W : List (Nat × Nat)) : Nat :=
  sumList (finAll n) (fun j =>
    sumList W (fun w =>
      binom2 ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length))

/-- **Exact Double-Counting Identity**:
    `windowCollisions C W` equals the sum over all unordered pairs `(i, k)` (`i < k`) and all common
    helpers `j ∉ {i, k}` of the number of windows `w ∈ W` containing BOTH `S_{ij}` and `S_{kj}`! -/
theorem windowCollisions_eq_pair_sum {n : Nat} (C : MDSCutSetCode n) (W : List (Nat × Nat)) :
    windowCollisions C W =
    sumList (pairsOf (finAll n)) (fun ik =>
      sumList (commonHelpers n ik.1 ik.2) (fun j =>
        (W.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length)) := by
  unfold windowCollisions
  have hstep1 : ∀ j : Fin n, ∀ w : Nat × Nat,
      binom2 ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length =
      sumList (pairsOf (finAll n)) (fun ik =>
        if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true
        then 1 else 0) := by
    intro j w
    let p : Fin n → Bool := fun i => decide (i ≠ j) && fitsWindow w.1 w.2 (C.supp i j)
    have hfilt_eq : (helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))
                  = (finAll n).filter p := by
      unfold helpersOf
      rw [List.filter_filter]
      congr 1; funext i; simp [p, Bool.and_comm]
    rw [hfilt_eq, binom2_filter_eq_pairsOf]
    rw [← Nat.mul_one ((pairsOf (finAll n)).filter _).length, ← sumList_ite_bool]
    apply sumList_congr
    intro ik _
    have hboth := fitsWindow_both w.1 w.2 (C.supp ik.1 j) (C.supp ik.2 j)
    by_cases h1 : ik.1 ≠ j <;> by_cases h2 : ik.2 ≠ j <;>
      cases hf1 : fitsWindow w.1 w.2 (C.supp ik.1 j) <;>
      cases hf2 : fitsWindow w.1 w.2 (C.supp ik.2 j) <;>
      simp [p, h1, h2, hf1, hf2] at hboth ⊢
    all_goals simp [hboth]
  have h1 : sumList (finAll n) (fun j =>
      sumList W (fun w => binom2 ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length))
    = sumList (finAll n) (fun j =>
      sumList W (fun w => sumList (pairsOf (finAll n)) (fun ik =>
        if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true
        then 1 else 0))) := by
    apply sumList_congr; intro j _; apply sumList_congr; intro w _; exact hstep1 j w
  rw [h1]
  have h2 : sumList (finAll n) (fun j =>
      sumList W (fun w => sumList (pairsOf (finAll n)) (fun ik =>
        if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true
        then 1 else 0)))
    = sumList (pairsOf (finAll n)) (fun ik =>
      sumList (finAll n) (fun j =>
        sumList W (fun w =>
          if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true
          then 1 else 0))) := by
    have ha : sumList (finAll n) (fun j =>
        sumList W (fun w => sumList (pairsOf (finAll n)) (fun ik =>
          if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true
          then 1 else 0)))
      = sumList (finAll n) (fun j =>
        sumList (pairsOf (finAll n)) (fun ik => sumList W (fun w =>
          if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true
          then 1 else 0))) :=
      sumList_congr _ _ _ (fun j _ => sumList_swap W (pairsOf (finAll n)) _)
    rw [ha, sumList_swap]
  rw [h2]
  apply sumList_congr
  intro ik _
  unfold commonHelpers
  have hinner : ∀ L : List (Fin n),
      sumList L (fun j => sumList W (fun w =>
        if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true
        then 1 else 0))
    = sumList (L.filter (fun j => decide (j ≠ ik.1) && decide (j ≠ ik.2))) (fun j =>
        (W.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length) := by
    intro L
    induction L with
    | nil => rfl
    | cons j js ih =>
      by_cases hj1 : j = ik.1
      · have hz : sumList W (fun w => if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true then 1 else 0) = 0 := by
          subst hj1; simp [sumList_const]
        have hf : (decide (j ≠ ik.1) && decide (j ≠ ik.2)) = false := by simp [hj1]
        rw [sumList_cons, List.filter_cons, hf, hz, Nat.zero_add]
        exact ih
      · by_cases hj2 : j = ik.2
        · have hz : sumList W (fun w => if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true then 1 else 0) = 0 := by
            subst hj2; simp [sumList_const]
          have hf : (decide (j ≠ ik.1) && decide (j ≠ ik.2)) = false := by simp [hj2]
          rw [sumList_cons, List.filter_cons, hf, hz, Nat.zero_add]
          exact ih
        · have hne1 : ik.1 ≠ j := fun h => hj1 h.symm
          have hne2 : ik.2 ≠ j := fun h => hj2 h.symm
          have hw : sumList W (fun w => if ik.1 ≠ j ∧ ik.2 ≠ j ∧ fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c) = true then 1 else 0)
                  = (W.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length := by
            rw [← Nat.mul_one (W.filter _).length, ← sumList_ite_bool]
            apply sumList_congr; intro w _; simp [hne1, hne2]
          have hf : (decide (j ≠ ik.1) && decide (j ≠ ik.2)) = true := by simp [hj1, hj2]
          rw [sumList_cons, List.filter_cons, hf]; simp only [↓reduceIte, sumList_cons, hw, ih]
  exact hinner (finAll n)


/-! ## Section 7: UNCONDITIONAL 1-Run / Zero-Skip Impossibility Theorems (Zero Opaque Hypotheses!) -/

/-- Abstract per-helper Boundary-Arch `W = 6` tangent sum (zero `whnf` unfolding!). -/
theorem arch6_tan_sum (m : Nat → Nat → Nat) :
    sumList archWindows6 (fun w => w.2.2 * m w.1 w.2.1)
    ≤ 10 * sumList wins6 (fun w => binom2 (m w.1 w.2)) + 918 := by
  unfold wins6 archWindows6
  simp only [List.map, sumList_cons, sumList_nil, Nat.add_zero]
  have t0 := arch_tangent_21 (m 0 3)
  have t1 := arch_tangent_30 (m 0 4)
  have t2 := arch_tangent_39 (m 0 5)
  have t3 := arch_tangent_30 (m 1 6)
  have t4 := arch_tangent_30 (m 2 7)
  have t5 := arch_tangent_30 (m 3 8)
  have t6 := arch_tangent_30 (m 4 9)
  have t7 := arch_tangent_30 (m 5 10)
  have t8 := arch_tangent_30 (m 6 11)
  have t9 := arch_tangent_30 (m 7 12)
  have t10 := arch_tangent_30 (m 8 13)
  have t11 := arch_tangent_30 (m 9 14)
  have t12 := arch_tangent_39 (m 10 15)
  have t13 := arch_tangent_30 (m 11 15)
  have t14 := arch_tangent_21 (m 12 15)
  omega

/-- Abstract per-helper Boundary-Arch `W = 5` tangent sum (zero `whnf` unfolding!). -/
theorem arch5_tan_sum (m : Nat → Nat → Nat) :
    sumList archWindows5 (fun w => w.2.2 * m w.1 w.2.1)
    ≤ 9 * sumList wins5 (fun w => binom2 (m w.1 w.2)) + 342 := by
  unfold wins5 archWindows5
  simp only [List.map, sumList_cons, sumList_nil, Nat.add_zero]
  have b1 : ∀ x, 9 * x ≤ 9 * binom2 x + 9 := fun x => by have := binom2_tangent x 1; omega
  have b2 : ∀ x, 18 * x ≤ 9 * binom2 x + 27 := fun x => by have := binom2_tangent x 2; omega
  have t0 := b2 (m 0 3)
  have t1 := b2 (m 0 4)
  have t2 := b1 (m 1 5)
  have t3 := b2 (m 2 6)
  have t4 := b2 (m 3 7)
  have t5 := b2 (m 4 8)
  have t6 := b2 (m 5 9)
  have t7 := b2 (m 6 10)
  have t8 := b2 (m 7 11)
  have t9 := b2 (m 8 12)
  have t10 := b2 (m 9 13)
  have t11 := b1 (m 10 14)
  have t12 := b2 (m 11 15)
  have t13 := b2 (m 12 15)
  omega

/-- **THEOREM 1 (Sprint-2 Boundary-Arch Breakthrough — 100% UNCONDITIONAL FROM `MDSCutSetCode 20`!)**:
    NO linear `[20, 16], α = 16` MDS array code (over any field, any helper-private bases) with
    1-run (zero-skip) helper supports can achieve `P_max ≤ 90` (`5.6250` shards)!
    Derives BOTH `hLHS` and `hRHS` directly from `C : MDSCutSetCode 20` and `IsOneRun C`! -/
theorem zero_skip_20_16_a16_p90 (C : MDSCutSetCode 20)
    (h1run : IsOneRun C)
    (hP : ∀ i : Fin 20, C.P i ≤ 90) : False := by
  have hsmin : ∀ i j : Fin 20, i ≠ j → 4 ≤ C.s i j :=
    C.s_min_four_of_code (by omega) (by omega) hP
  let C6 := windowCollisions C wins6
  let C5 := windowCollisions C wins5
  -- Part 1: PROVE `hLHS` directly from `arch_tangent_21/30/39` + `cert_arch_interval_coverage`!
  have hLHS : 380 * 318 + 18 * C.L5 + 30 * C.L6 ≤ 10 * C6 + 9 * C5 + 48 * C.T + 20 * 1260 := by
    -- Per-helper tangent inequality on `archWindows6` and `archWindows5`:
    have hhelper : ∀ j : Fin 20,
        sumList (helpersOf 20 j) (fun i =>
          318 + 18 * (C.s i j - 6) + 30 * (C.s i j - 7))
        ≤ 10 * sumList wins6 (fun w => binom2 ((helpersOf 20 j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length)
        + 9 * sumList wins5 (fun w => binom2 ((helpersOf 20 j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length)
        + 48 * sumList (helpersOf 20 j) (fun i => C.s i j) + 1260 := by
      intro j
      have ht6 := arch6_tan_sum (fun L R => ((helpersOf 20 j).filter (fun i => fitsWindow L R (C.supp i j))).length)
      have ht5 := arch5_tan_sum (fun L R => ((helpersOf 20 j).filter (fun i => fitsWindow L R (C.supp i j))).length)
      -- Step 1c: Swap ∑_w and ∑_{i ≠ j}, then apply `arch_interval_coverage_sound` to each interval S_{ij}!
      have hswap : ∀ W : List (Nat × Nat × Nat),
          sumList W (fun w => w.2.2 * ((helpersOf 20 j).filter (fun i => fitsWindow w.1 w.2.1 (C.supp i j))).length)
          = sumList (helpersOf 20 j) (fun i => sumList W (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)) := by
        intro W
        rw [sumList_swap]
        apply sumList_congr; intro w _
        rw [Nat.mul_comm, ← sumList_ite_bool]
      have hcov : sumList (helpersOf 20 j) (fun i => 318 + 18 * (C.s i j - 6) + 30 * (C.s i j - 7))
                ≤ sumList (helpersOf 20 j) (fun i =>
                    sumList archWindows6 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
                  + sumList archWindows5 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
                  + 48 * C.s i j) := by
        apply sumList_le
        intro i hi
        have hij : i ≠ j := of_decide_eq_true (List.mem_filter.mp hi).2
        rcases h1run i j hij with ⟨a, b, hab, hb, hsupp⟩
        have hsupp_eq : C.supp i j = (fun c : Fin 16 => decide (a ≤ c.val ∧ c.val ≤ b)) := funext hsupp
        have hs_eq : C.s i j = b - a + 1 := by
          unfold MDSCutSetCode.s; rw [hsupp_eq]; exact count16_interval a b hab hb
        have hs4 : 4 ≤ b - a + 1 := hs_eq ▸ hsmin i j hij
        have hfits_eq : ∀ L R, fitsWindow L R (C.supp i j) = decide (L ≤ a ∧ b ≤ R) := fun L R => by
          rw [hsupp_eq]; exact fitsWindow_interval L R a b hab hb
        have hcov_eq : sumList archWindows6 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
                     + sumList archWindows5 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
                     = archCov a b := by
          unfold archCov
          have h1 : sumList archWindows6 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
                  = sumList archWindows6 (fun w => if w.1 ≤ a ∧ b ≤ w.2.1 then w.2.2 else 0) :=
            sumList_congr archWindows6 _ _ (fun w _ => by rw [hfits_eq w.1 w.2.1]; simp)
          have h2 : sumList archWindows5 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
                  = sumList archWindows5 (fun w => if w.1 ≤ a ∧ b ≤ w.2.1 then w.2.2 else 0) :=
            sumList_congr archWindows5 _ _ (fun w _ => by rw [hfits_eq w.1 w.2.1]; simp)
          rw [h1, h2]
        rw [hcov_eq, hs_eq]
        exact arch_interval_coverage_sound a b hab hb hs4
      rw [hswap archWindows6] at ht6
      rw [hswap archWindows5] at ht5
      have hrhs_exp : sumList (helpersOf 20 j) (fun i =>
            sumList archWindows6 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
          + sumList archWindows5 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0)
          + 48 * C.s i j)
        = sumList (helpersOf 20 j) (fun i => sumList archWindows6 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0))
        + sumList (helpersOf 20 j) (fun i => sumList archWindows5 (fun w => if fitsWindow w.1 w.2.1 (C.supp i j) then w.2.2 else 0))
        + 48 * sumList (helpersOf 20 j) (fun i => C.s i j) := by
        rw [sumList_add, sumList_add, sumList_mul_left]
      rw [hrhs_exp] at hcov
      omega
    -- Sum `hhelper` over all `j : Fin 20` and swap `(i, j)` sums!
    have hsum_j := sumList_le (finAll 20) _ _ (fun j _ => hhelper j)
    -- Rewrite ∑_j ∑_{i ≠ j} f i j = ∑_i ∑_{j ≠ i} f i j:
    have hswap_offdiag : ∀ f : Fin 20 → Fin 20 → Nat,
        sumList (finAll 20) (fun j => sumList (helpersOf 20 j) (fun i => f i j))
        = sumList (finAll 20) (fun i => sumList (helpersOf 20 i) (fun j => f i j)) := by
      intro f
      have hite : ∀ a : Fin 20, ∀ g : Fin 20 → Nat,
          sumList (helpersOf 20 a) g = sumList (finAll 20) (fun x => if x = a then 0 else g x) := by
        intro a g; unfold helpersOf
        have hl : ∀ L : List (Fin 20),
            sumList (L.filter (fun x => decide (x ≠ a))) g = sumList L (fun x => if x = a then 0 else g x) := by
          intro L; induction L with
          | nil => rfl
          | cons x xs ih =>
            by_cases h : x = a
            · subst h
              simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                         Bool.false_eq_true, ↓reduceIte, sumList_cons, Nat.zero_add, ih]
            · simp only [List.filter_cons, ne_eq, h, not_false_eq_true, decide_true,
                         ↓reduceIte, sumList_cons, ih]
        exact hl (finAll 20)
      have hL : sumList (finAll 20) (fun j => sumList (helpersOf 20 j) (fun i => f i j))
              = sumList (finAll 20) (fun j => sumList (finAll 20) (fun i => if i = j then 0 else f i j)) := by
        apply sumList_congr; intro j _; exact hite j (fun i => f i j)
      have hR : sumList (finAll 20) (fun i => sumList (helpersOf 20 i) (fun j => f i j))
              = sumList (finAll 20) (fun i => sumList (finAll 20) (fun j => if j = i then 0 else f i j)) := by
        apply sumList_congr; intro i _; exact hite i (fun j => f i j)
      rw [hL, hR, sumList_swap]
      apply sumList_congr; intro i _
      apply sumList_congr; intro j _
      by_cases h : i = j <;> simp [h, eq_comm]
    -- Expand LHS and RHS sums:
    have hL_exp : sumList (finAll 20) (fun j => sumList (helpersOf 20 j) (fun i => 318 + 18 * (C.s i j - 6) + 30 * (C.s i j - 7)))
                = 380 * 318 + 18 * C.L5 + 30 * C.L6 := by
      rw [hswap_offdiag (fun i j => 318 + 18 * (C.s i j - 6) + 30 * (C.s i j - 7))]
      have hinner : ∀ i : Fin 20,
          sumList (helpersOf 20 i) (fun j => 318 + 18 * (C.s i j - 6) + 30 * (C.s i j - 7))
          = 19 * 318 + 18 * sumList (helpersOf 20 i) (fun j => C.s i j - 6) + 30 * sumList (helpersOf 20 i) (fun j => C.s i j - 7) := by
        intro i
        rw [sumList_add, sumList_add, sumList_const, helpersOf_length, sumList_mul_left, sumList_mul_left]
      rw [sumList_congr _ _ _ (fun i _ => hinner i), sumList_add, sumList_add, sumList_const,
          finAll_length, sumList_mul_left, sumList_mul_left]
      rfl
    have hT_eq : sumList (finAll 20) (fun j => sumList (helpersOf 20 j) (fun i => C.s i j)) = C.T := by
      rw [hswap_offdiag (fun i j => C.s i j)]; rfl
    rw [hL_exp, sumList_add, sumList_add, sumList_add,
        sumList_mul_left, sumList_mul_left, sumList_mul_left, sumList_const,
        finAll_length, hT_eq] at hsum_j
    exact hsum_j
  -- Part 2: PROVE `hRHS` directly from `windowCollisions_eq_pair_sum` + `pair_cutset_feasible` + `cert_pair_20_16_p90`!
  have hRHS : 10 * C6 + 9 * C5 ≤ 190 * 48 + 18 * C.L5 + 30 * C.L6 := by
    have hpair : ∀ ik ∈ pairsOf (finAll 20),
        10 * sumList (commonHelpers 20 ik.1 ik.2) (fun j => (wins6.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length)
      + 9 * sumList (commonHelpers 20 ik.1 ik.2) (fun j => (wins5.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length)
      ≤ 48 + 36 * (C.D ik.1 ik.2 - 6) + 60 * (C.D ik.1 ik.2 - 7) := by
      intro ik hik
      have hne : ik.1 ≠ ik.2 := pairsOf_nodup_ne (finAll_nodup 20) hik
      rcases pair_cutset_feasible C (by omega) hP hsmin ik.1 ik.2 hne with
        ⟨j1, j2, j3, j4, rest, hperm, hrest_len, hA_u, hfeas⟩
      have hcert := of_decide_eq_true (checkAllFeasible_sound 20 90 _ cert_pair_20_16_p90
        (C.D ik.1 ik.2) (C.u ik.1 ik.2 j1) (C.u ik.1 ik.2 j2) (C.u ik.1 ik.2 j3) (C.u ik.1 ik.2 j4)
        (C.D_le ik.1 ik.2) hfeas)
      have h6_le : sumList (commonHelpers 20 ik.1 ik.2) (fun j => (wins6.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length)
                 ≤ F6 20 (C.u ik.1 ik.2 j1) (C.u ik.1 ik.2 j2) (C.u ik.1 ik.2 j3) (C.u ik.1 ik.2 j4) := by
        rw [← sumList_perm hperm]
        have hstep := sumList_le (j1 :: j2 :: j3 :: j4 :: rest) _ (fun j => 7 - C.u ik.1 ik.2 j) (fun j hj => by
          have hm := hperm.mem_iff.mp hj
          have hji : j ≠ ik.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).1
          have hpos : 1 ≤ C.u ik.1 ik.2 j := Nat.le_trans (by omega) (Nat.le_trans (hsmin ik.1 j hji.symm) (C.s_le_u ik.1 ik.2 j))
          exact count_wins6_le _ hpos)
        have hA6 : sumList (j4 :: rest) (fun j => 7 - C.u ik.1 ik.2 j) ≤ 15 * (7 - C.u ik.1 ik.2 j4) := by
          have hlen15 : (j4 :: rest).length = 15 := by simp [hrest_len]
          rw [← hlen15, ← sumList_const]
          exact sumList_le _ _ _ (fun x hx => by have := hA_u x hx; omega)
        unfold F6
        simp only [sumList_cons] at hstep hA6 ⊢
        omega
      have h5_le : sumList (commonHelpers 20 ik.1 ik.2) (fun j => (wins5.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length)
                 ≤ F5 20 (C.u ik.1 ik.2 j1) (C.u ik.1 ik.2 j2) (C.u ik.1 ik.2 j3) (C.u ik.1 ik.2 j4) := by
        rw [← sumList_perm hperm]
        have hstep := sumList_le (j1 :: j2 :: j3 :: j4 :: rest) _ (fun j => 6 - C.u ik.1 ik.2 j) (fun j hj => by
          have hm := hperm.mem_iff.mp hj
          have hji : j ≠ ik.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).1
          have hpos : 1 ≤ C.u ik.1 ik.2 j := Nat.le_trans (by omega) (Nat.le_trans (hsmin ik.1 j hji.symm) (C.s_le_u ik.1 ik.2 j))
          exact count_wins5_le _ hpos)
        have hA5 : sumList (j4 :: rest) (fun j => 6 - C.u ik.1 ik.2 j) ≤ 15 * (6 - C.u ik.1 ik.2 j4) := by
          have hlen15 : (j4 :: rest).length = 15 := by simp [hrest_len]
          rw [← hlen15, ← sumList_const]
          exact sumList_le _ _ _ (fun x hx => by have := hA_u x hx; omega)
        unfold F5
        simp only [sumList_cons] at hstep hA5 ⊢
        omega
      omega
    have hsumP := sumList_le (pairsOf (finAll 20)) _ _ hpair
    rw [sumList_add, sumList_mul_left, sumList_mul_left, ← windowCollisions_eq_pair_sum C wins6,
        ← windowCollisions_eq_pair_sum C wins5, sumList_add, sumList_add, sumList_const,
        pairsOf_length, finAll_length, sumList_mul_left, sumList_mul_left] at hsumP
    have hL5 := C.sum_D_sub_le_L 6
    have hL6 := C.sum_D_sub_le_L 7
    have h190 : binom2 20 = 190 := rfl
    rw [h190] at hsumP
    unfold MDSCutSetCode.L5 MDSCutSetCode.L6
    omega
  -- Part 3: Final integer contradiction (`9240 ≤ 9120`, margin `+120` in ×10)!
  have hT := C.T_ub_of_Pmax hP
  omega

/-- **Generic Uniform `W = 6` Zero-Skip Impossibility Engine** (proves `hLHS` & `hRHS` directly from
    `MDSCutSetCode n` + `IsOneRun C` for ANY `(n, pMax, kTan, c0, c1, c2)`!). -/
theorem zero_skip_uniform_W6 {n pMax kTan c0 c1 c2 : Nat} (C : MDSCutSetCode n)
    (hn : 8 ≤ n)
    (h1run : IsOneRun C)
    (hP : ∀ i : Fin n, C.P i ≤ pMax)
    (hsmin : ∀ i j : Fin n, i ≠ j → 4 ≤ C.s i j)
    (hcert : checkAllFeasible n pMax (fun D u1 u2 u3 u4 =>
      decide (4 * F6 n u1 u2 u3 u4 ≤ c0 + c1 * (D - 4) + c2 * (D - 7))) = true)
    (hcontra : ∀ T L6 C6 : Nat,
      4 * n * (n - 1) ≤ T → T ≤ n * pMax →
      kTan * (n * (n - 1) * 7 + L6) ≤ C6 + kTan * T + n * 15 * (kTan * (kTan + 1) / 2) →
      8 * C6 ≤ 2 * (binom2 n * c0) + c1 * (T - 4 * n * (n - 1)) + c2 * L6 → False) : False := by
  let C6 := windowCollisions C wins6
  -- 1. Derive hLHS from binom2_tangent(kTan) + wins6_interval_coverage_sound:
  have hLHS : kTan * (n * (n - 1) * 7 + C.L6) ≤ C6 + kTan * C.T + n * 15 * (kTan * (kTan + 1) / 2) := by
    have hhelper : ∀ j : Fin n,
        kTan * sumList (helpersOf n j) (fun i => 7 + (C.s i j - 7))
        ≤ sumList wins6 (fun w => binom2 ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length)
        + kTan * sumList (helpersOf n j) (fun i => C.s i j) + 15 * (kTan * (kTan + 1) / 2) := by
      intro j
      have htan : sumList wins6 (fun w => kTan * ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length)
                ≤ sumList wins6 (fun w => binom2 ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length)
                + 15 * (kTan * (kTan + 1) / 2) := by
        have hle := sumList_le wins6 _ (fun w => binom2 ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length + kTan * (kTan + 1) / 2)
          (fun w _ => binom2_tangent _ kTan)
        rw [sumList_add, sumList_const] at hle
        exact hle
      have hswap : sumList wins6 (fun w => ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length)
                 = sumList (helpersOf n j) (fun i => (wins6.filter (fun w => fitsWindow w.1 w.2 (C.supp i j))).length) := by
        have h1 : ∀ w : Nat × Nat,
            ((helpersOf n j).filter (fun i => fitsWindow w.1 w.2 (C.supp i j))).length
            = sumList (helpersOf n j) (fun i => if fitsWindow w.1 w.2 (C.supp i j) then 1 else 0) := by
          intro w; rw [sumList_ite_bool, Nat.mul_one]
        have h2 : ∀ i : Fin n,
            (wins6.filter (fun w => fitsWindow w.1 w.2 (C.supp i j))).length
            = sumList wins6 (fun w => if fitsWindow w.1 w.2 (C.supp i j) then 1 else 0) := by
          intro i; rw [sumList_ite_bool, Nat.mul_one]
        rw [sumList_congr wins6 _ _ (fun w _ => h1 w), sumList_swap]
        exact sumList_congr _ _ _ (fun i _ => (h2 i).symm)
      have hcov : sumList (helpersOf n j) (fun i => 7 + (C.s i j - 7))
                ≤ sumList (helpersOf n j) (fun i => (wins6.filter (fun w => fitsWindow w.1 w.2 (C.supp i j))).length + C.s i j) := by
        apply sumList_le
        intro i hi
        have hij : i ≠ j := of_decide_eq_true (List.mem_filter.mp hi).2
        rcases h1run i j hij with ⟨a, b, hab, hb, hsupp⟩
        have hsupp_eq : C.supp i j = (fun c : Fin 16 => decide (a ≤ c.val ∧ c.val ≤ b)) := funext hsupp
        have hs_eq : C.s i j = b - a + 1 := by
          unfold MDSCutSetCode.s; rw [hsupp_eq]; exact count16_interval a b hab hb
        have hs4 : 4 ≤ b - a + 1 := hs_eq ▸ hsmin i j hij
        have hfits_eq : (wins6.filter (fun w => fitsWindow w.1 w.2 (C.supp i j)))
                      = (wins6.filter (fun w => decide (w.1 ≤ a ∧ b ≤ w.2))) := by
          congr 1; funext w; rw [hsupp_eq]; exact fitsWindow_interval w.1 w.2 a b hab hb
        rw [hfits_eq, hs_eq]
        exact wins6_interval_coverage_sound a b hab hb hs4
      rw [sumList_mul_left, hswap] at htan
      have hrhs_cov : sumList (helpersOf n j) (fun i => (wins6.filter (fun w => fitsWindow w.1 w.2 (C.supp i j))).length + C.s i j)
                    = sumList (helpersOf n j) (fun i => (wins6.filter (fun w => fitsWindow w.1 w.2 (C.supp i j))).length)
                    + sumList (helpersOf n j) (fun i => C.s i j) := sumList_add _ _ _
      rw [hrhs_cov] at hcov
      have hmul := Nat.mul_le_mul_left kTan hcov
      rw [Nat.mul_add] at hmul
      omega
    have hsum_j := sumList_le (finAll n) _ _ (fun j _ => hhelper j)
    have hswap_offdiag : ∀ f : Fin n → Fin n → Nat,
        sumList (finAll n) (fun j => sumList (helpersOf n j) (fun i => f i j))
        = sumList (finAll n) (fun i => sumList (helpersOf n i) (fun j => f i j)) := by
      intro f
      have hite : ∀ a : Fin n, ∀ g : Fin n → Nat,
          sumList (helpersOf n a) g = sumList (finAll n) (fun x => if x = a then 0 else g x) := by
        intro a g; unfold helpersOf
        have hl : ∀ L : List (Fin n),
            sumList (L.filter (fun x => decide (x ≠ a))) g = sumList L (fun x => if x = a then 0 else g x) := by
          intro L; induction L with
          | nil => rfl
          | cons x xs ih =>
            by_cases h : x = a
            · subst h
              simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                         Bool.false_eq_true, ↓reduceIte, sumList_cons, Nat.zero_add, ih]
            · simp only [List.filter_cons, ne_eq, h, not_false_eq_true, decide_true,
                         ↓reduceIte, sumList_cons, ih]
        exact hl (finAll n)
      have hL : sumList (finAll n) (fun j => sumList (helpersOf n j) (fun i => f i j))
              = sumList (finAll n) (fun j => sumList (finAll n) (fun i => if i = j then 0 else f i j)) :=
        sumList_congr _ _ _ (fun j _ => hite j _)
      have hR : sumList (finAll n) (fun i => sumList (helpersOf n i) (fun j => f i j))
              = sumList (finAll n) (fun i => sumList (finAll n) (fun j => if j = i then 0 else f i j)) :=
        sumList_congr _ _ _ (fun i _ => hite i _)
      rw [hL, hR, sumList_swap]
      apply sumList_congr; intro i _; apply sumList_congr; intro j _
      by_cases h : i = j <;> simp [h, eq_comm]
    have hL_exp : sumList (finAll n) (fun j => kTan * sumList (helpersOf n j) (fun i => 7 + (C.s i j - 7)))
                = kTan * (n * (n - 1) * 7 + C.L6) := by
      rw [sumList_mul_left, hswap_offdiag (fun i j => 7 + (C.s i j - 7))]
      congr 1
      have hinner : ∀ i : Fin n,
          sumList (helpersOf n i) (fun j => 7 + (C.s i j - 7))
          = (n - 1) * 7 + sumList (helpersOf n i) (fun j => C.s i j - 7) := by
        intro i; rw [sumList_add, sumList_const, helpersOf_length]
      rw [sumList_congr _ _ _ (fun i _ => hinner i), sumList_add, sumList_const, finAll_length,
          ← Nat.mul_assoc]
      rfl
    have hT_eq : sumList (finAll n) (fun j => sumList (helpersOf n j) (fun i => C.s i j)) = C.T := by
      rw [hswap_offdiag (fun i j => C.s i j)]; rfl
    rw [hL_exp, sumList_add, sumList_add, sumList_mul_left, sumList_const, finAll_length,
        hT_eq, ← Nat.mul_assoc] at hsum_j
    exact hsum_j
  -- 2. Derive hRHS from pair_cutset_feasible + hcert + sum_D_sub_le_L:
  have hRHS : 8 * C6 ≤ 2 * (binom2 n * c0) + c1 * (C.T - 4 * n * (n - 1)) + c2 * C.L6 := by
    have hpair : ∀ ik ∈ pairsOf (finAll n),
        4 * sumList (commonHelpers n ik.1 ik.2) (fun j => (wins6.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length)
        ≤ c0 + c1 * (C.D ik.1 ik.2 - 4) + c2 * (C.D ik.1 ik.2 - 7) := by
      intro ik hik
      have hne : ik.1 ≠ ik.2 := pairsOf_nodup_ne (finAll_nodup n) hik
      rcases pair_cutset_feasible C hn hP hsmin ik.1 ik.2 hne with
        ⟨j1, j2, j3, j4, rest, hperm, hrest_len, hA_u, hfeas⟩
      have hc := of_decide_eq_true (checkAllFeasible_sound n pMax _ hcert
        (C.D ik.1 ik.2) (C.u ik.1 ik.2 j1) (C.u ik.1 ik.2 j2) (C.u ik.1 ik.2 j3) (C.u ik.1 ik.2 j4)
        (C.D_le ik.1 ik.2) hfeas)
      have h6_le : sumList (commonHelpers n ik.1 ik.2) (fun j => (wins6.filter (fun w => fitsWindow w.1 w.2 (fun c => C.supp ik.1 j c || C.supp ik.2 j c))).length)
                 ≤ F6 n (C.u ik.1 ik.2 j1) (C.u ik.1 ik.2 j2) (C.u ik.1 ik.2 j3) (C.u ik.1 ik.2 j4) := by
        rw [← sumList_perm hperm]
        have hstep := sumList_le (j1 :: j2 :: j3 :: j4 :: rest) _ (fun j => 7 - C.u ik.1 ik.2 j) (fun j hj => by
          have hm := hperm.mem_iff.mp hj
          have hji : j ≠ ik.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).1
          have hpos : 1 ≤ C.u ik.1 ik.2 j := Nat.le_trans (by omega) (Nat.le_trans (hsmin ik.1 j hji.symm) (C.s_le_u ik.1 ik.2 j))
          exact count_wins6_le _ hpos)
        have hA6 : sumList (j4 :: rest) (fun j => 7 - C.u ik.1 ik.2 j) ≤ (n - 5) * (7 - C.u ik.1 ik.2 j4) := by
          have hlenA : (j4 :: rest).length = n - 5 := by simp [hrest_len]; omega
          rw [← hlenA, ← sumList_const]
          exact sumList_le _ _ _ (fun x hx => by have := hA_u x hx; omega)
        unfold F6; simp only [sumList_cons] at hstep hA6 ⊢; omega
      omega
    have hsumP := sumList_le (pairsOf (finAll n)) _ _ hpair
    rw [sumList_mul_left, ← windowCollisions_eq_pair_sum C wins6, sumList_add, sumList_add,
        sumList_const, pairsOf_length, finAll_length, sumList_mul_left, sumList_mul_left] at hsumP
    have hL4 : 2 * sumList (pairsOf (finAll n)) (fun ik => C.D ik.1 ik.2 - 4) ≤ C.T - 4 * n * (n - 1) := by
      have h1 := C.sum_D_sub_le_L 4
      have h2 : sumList (finAll n) (fun i => sumList (helpersOf n i) (fun j => C.s i j - 4))
                + 4 * n * (n - 1) = C.T := by
        have hinner : ∀ i : Fin n,
            sumList (helpersOf n i) (fun j => C.s i j - 4) + (n - 1) * 4 = C.P i := by
          intro i; unfold MDSCutSetCode.P
          rw [← helpersOf_length n i, ← sumList_const, ← sumList_add]
          apply sumList_congr; intro j hj
          have h4 := hsmin i j (of_decide_eq_true (List.mem_filter.mp hj).2).symm
          omega
        have hsum := sumList_congr (finAll n)
          (fun i => sumList (helpersOf n i) (fun j => C.s i j - 4) + (n - 1) * 4)
          (fun i => C.P i) (fun i _ => hinner i)
        rw [sumList_add, sumList_const, finAll_length] at hsum
        have hcomm : 4 * n * (n - 1) = n * ((n - 1) * 4) := by
          rw [Nat.mul_comm 4 n, Nat.mul_assoc, Nat.mul_comm 4 (n - 1)]
        unfold MDSCutSetCode.T; omega
      omega
    have hL6 := C.sum_D_sub_le_L 7
    have hmul2 := Nat.mul_le_mul_left 2 hsumP
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 4, ← Nat.mul_assoc 2 c1, ← Nat.mul_assoc 2 c2] at hmul2
    have h2c1 : 2 * c1 * sumList (pairsOf (finAll n)) (fun ik => C.D ik.1 ik.2 - 4)
              ≤ c1 * (C.T - 4 * n * (n - 1)) := by
      rw [Nat.mul_comm 2 c1, Nat.mul_assoc]; exact Nat.mul_le_mul_left c1 hL4
    have h2c2 : 2 * c2 * sumList (pairsOf (finAll n)) (fun ik => C.D ik.1 ik.2 - 7)
              ≤ c2 * C.L6 := by
      rw [Nat.mul_comm 2 c2, Nat.mul_assoc]; exact Nat.mul_le_mul_left c2 hL6
    have h24 : 2 * 4 = 8 := rfl
    rw [h24] at hmul2
    exact Nat.le_trans hmul2 (by omega)
  exact hcontra C.T C.L6 C6 (C.T_lb_of_smin4 hsmin) (C.T_ub_of_Pmax hP) hLHS hRHS

/-- **THEOREM 2 (Astra Baseline, UNCONDITIONAL)**: `[20, 16], α = 16`, 1-run, `P_max ≤ 88` → `False`. -/
theorem zero_skip_20_16_a16_p88 (C : MDSCutSetCode 20)
    (h1run : IsOneRun C) (hP : ∀ i : Fin 20, C.P i ≤ 88) : False :=
  @zero_skip_uniform_W6 20 88 3 12 9 24 C (by omega) h1run hP
    (C.s_min_four_of_code (by omega) (by omega) hP)
    cert_pair_20_16_p88 (fun _ _ _ h1 h2 h3 h4 => by
      have : binom2 20 = 190 := rfl; rw [this] at h4; omega)

/-- **THEOREM 3 (UNCONDITIONAL)**: `[32, 28], α = 16`, 1-run, `P_max ≤ 149` → `False`. -/
theorem zero_skip_32_28_a16_p149 (C : MDSCutSetCode 32)
    (h1run : IsOneRun C) (hP : ∀ i : Fin 32, C.P i ≤ 149) : False :=
  @zero_skip_uniform_W6 32 149 4 12 19 32 C (by omega) h1run hP
    (C.s_min_four_of_code (by omega) (by omega) hP)
    cert_pair_32_28_p149 (fun _ _ _ h1 h2 h3 h4 => by
      have : binom2 32 = 496 := rfl; rw [this] at h4; omega)

/-- **THEOREM 4 (UNCONDITIONAL)**: `[14, 10], α = 16`, 1-run, `P_max ≤ 57` → `False`. -/
theorem zero_skip_14_10_a16_p57 (C : MDSCutSetCode 14)
    (h1run : IsOneRun C) (hP : ∀ i : Fin 14, C.P i ≤ 57) : False :=
  @zero_skip_uniform_W6 14 57 2 12 5 16 C (by omega) h1run hP
    (C.s_min_four_of_code (by omega) (by omega) hP)
    cert_pair_14_10_p57 (fun _ _ _ h1 h2 h3 h4 => by
      have : binom2 14 = 91 := rfl; rw [this] at h4; omega)


/-! ## Section 8: Universal `≤ 2`-Run Obstruction & Astra's `D = 8` Matching-Deletion Repair -/

/-- Number of consecutive pairs `{p, p+1}` (`p ∈ 0..14`) inside a support `f : Fin 16 → Bool`. -/
def consecPairs (f : Fin 16 → Bool) : Nat :=
  ((finAll 15).filter (fun p => f ⟨p.val, by omega⟩ && f ⟨p.val + 1, by omega⟩)).length

/-- Number of maximal contiguous `true`-runs inside `f : Fin 16 → Bool`. -/
def numRuns (f : Fin 16 → Bool) : Nat :=
  (if f ⟨0, by omega⟩ then 1 else 0) +
  ((finAll 15).filter (fun p => !f ⟨p.val, by omega⟩ && f ⟨p.val + 1, by omega⟩)).length

/-- Exact combinatorial identity on ANY boolean sequence `f : Fin 16 → Bool`:
    `count16 f = consecPairs f + numRuns f`. -/
theorem count16_eq_consecPairs_add_numRuns (f : Fin 16 → Bool) :
    count16 f = consecPairs f + numRuns f := by
  have hgen : ∀ k : Nat, k < 16 →
      ((List.range (k + 1)).filter (fun t => if h : t < 16 then f ⟨t, h⟩ else false)).length
      = ((List.range k).filter (fun t => if h : t + 1 < 16 then f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)).length
      + ((if f ⟨0, by omega⟩ then 1 else 0)
         + ((List.range k).filter (fun t => if h : t + 1 < 16 then !f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)).length) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.filter_cons, List.filter_nil,
                 Nat.zero_lt_succ, ↓reduceDIte, List.length_nil]
      cases h0 : f ⟨0, by omega⟩ <;> simp [h0]
    | succ k' ih =>
      have hk' : k' < 16 := by omega
      have hih := ih hk'
      have hk1 : k' + 1 < 16 := hk
      have hlt0 : k' < 16 := by omega
      have hstepL : ((List.range (k' + 1 + 1)).filter (fun t => if h : t < 16 then f ⟨t, h⟩ else false)).length
                  = ((List.range (k' + 1)).filter (fun t => if h : t < 16 then f ⟨t, h⟩ else false)).length
                  + (if f ⟨k' + 1, hk1⟩ then 1 else 0) := by
        rw [List.range_succ, List.filter_append, List.length_append]
        simp only [List.filter_cons, List.filter_nil, hk1, ↓reduceDIte]
        cases f ⟨k' + 1, hk1⟩ <;> simp
      have hstepR1 : ((List.range (k' + 1)).filter (fun t => if h : t + 1 < 16 then f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)).length
                   = ((List.range k').filter (fun t => if h : t + 1 < 16 then f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)).length
                   + (if f ⟨k', hlt0⟩ && f ⟨k' + 1, hk1⟩ then 1 else 0) := by
        rw [List.range_succ, List.filter_append, List.length_append]
        simp only [List.filter_cons, List.filter_nil, hk1, ↓reduceDIte]
        cases f ⟨k', hlt0⟩ && f ⟨k' + 1, hk1⟩ <;> simp
      have hstepR2 : ((List.range (k' + 1)).filter (fun t => if h : t + 1 < 16 then !f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)).length
                   = ((List.range k').filter (fun t => if h : t + 1 < 16 then !f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)).length
                   + (if !f ⟨k', hlt0⟩ && f ⟨k' + 1, hk1⟩ then 1 else 0) := by
        rw [List.range_succ, List.filter_append, List.length_append]
        simp only [List.filter_cons, List.filter_nil, hk1, ↓reduceDIte]
        cases !f ⟨k', hlt0⟩ && f ⟨k' + 1, hk1⟩ <;> simp
      rw [hstepL, hstepR1, hstepR2]
      cases hfk : f ⟨k', hlt0⟩ <;> cases hfk1 : f ⟨k' + 1, hk1⟩ <;>
        simp only [hfk, hfk1, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte] <;> omega
  have h15 := hgen 15 (by omega)
  have hmap_len : ∀ n : Nat, ∀ p : Fin n → Bool,
      ((List.finRange n).filter p).length =
      ((List.range n).filter (fun t => if h : t < n then p ⟨t, h⟩ else false)).length := by
    intro n p
    have haux : ∀ k : Nat, k ≤ n →
        ((List.range k).filter (fun t => if h : t < n then p ⟨t, h⟩ else false)).length
        = ((List.finRange n).take k |>.filter p).length := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
        have hklt : k' < n := hk
        rw [List.range_succ, List.filter_append, List.length_append]
        have htake : (List.finRange n).take (k' + 1) = (List.finRange n).take k' ++ [⟨k', hklt⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            by_cases hlt : idx < k'
            · rw [List.getElem_append_left (by simp; omega)]
              simp [hlt]
            · have heq : idx = k' := by simp at h1; omega
              subst idx
              rw [List.getElem_append_right (by simp; omega)]
              have hlen : ((List.finRange n).take k').length = k' := by simp; omega
              simp [hlen]
        rw [htake, List.filter_append, List.length_append, ih (by omega)]
        simp only [List.filter_cons, List.filter_nil, hklt, ↓reduceDIte]
        cases hp : p ⟨k', hklt⟩ <;> simp [hp]
    have hn := haux n (Nat.le_refl n)
    rw [List.take_of_length_le (by simp)] at hn
    exact hn.symm
  unfold count16 consecPairs numRuns
  unfold finAll
  rw [hmap_len 16 f, hmap_len 15, hmap_len 15]
  have heq1 : ((List.range 15).filter (fun t => if h : t < 15 then f ⟨t, by omega⟩ && f ⟨t + 1, by omega⟩ else false))
            = ((List.range 15).filter (fun t => if h : t + 1 < 16 then f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)) := by
    congr 1; funext t; by_cases ht : t < 15 <;> simp [ht, show t + 1 < 16 ↔ t < 15 from by omega]
  have heq2 : ((List.range 15).filter (fun t => if h : t < 15 then !f ⟨t, by omega⟩ && f ⟨t + 1, by omega⟩ else false))
            = ((List.range 15).filter (fun t => if h : t + 1 < 16 then !f ⟨t, by omega⟩ && f ⟨t + 1, h⟩ else false)) := by
    congr 1; funext t; by_cases ht : t < 15 <;> simp [ht, show t + 1 < 16 ↔ t < 15 from by omega]
  rw [heq1, heq2]
  exact h15

/-- Every support `f` with `count16 f ≥ 1` has `numRuns f ≥ 1`! -/
theorem numRuns_pos_of_count16_pos (f : Fin 16 → Bool) (hpos : 1 ≤ count16 f) :
    1 ≤ numRuns f := by
  by_cases h0 : f ⟨0, by omega⟩ = true
  · unfold numRuns; simp only [h0, ↓reduceIte]; omega
  · have hex : ∃ t : Nat, ∃ ht : t < 16, f ⟨t, ht⟩ = true := by
      unfold count16 at hpos
      match h : (finAll 16).filter f with
      | [] => simp [h] at hpos
      | c :: _ =>
        have hc : c ∈ (finAll 16).filter f := h ▸ List.mem_cons_self ..
        exact ⟨c.val, c.isLt, (List.mem_filter.mp hc).2⟩
    have htrans : ∀ t : Nat, ∀ ht : t < 16, f ⟨t, ht⟩ = true →
        ∃ p : Fin 15, f ⟨p.val, by omega⟩ = false ∧ f ⟨p.val + 1, by omega⟩ = true := by
      intro t ht hft
      induction t with
      | zero => exact absurd hft h0
      | succ t' ih =>
        cases hprev : f ⟨t', by omega⟩
        · exact ⟨⟨t', by omega⟩, hprev, hft⟩
        · exact ih (by omega) hprev
    rcases hex with ⟨t, ht, hft⟩
    rcases htrans t ht hft with ⟨p, hp0, hp1⟩
    unfold numRuns
    have hmem : p ∈ (finAll 15).filter (fun p => !f ⟨p.val, by omega⟩ && f ⟨p.val + 1, by omega⟩) := by
      rw [List.mem_filter]; exact ⟨mem_finAll p, by simp [hp0, hp1]⟩
    have hne : ((finAll 15).filter (fun p => !f ⟨p.val, by omega⟩ && f ⟨p.val + 1, by omega⟩)).length ≥ 1 := by
      cases h : (finAll 15).filter (fun p => !f ⟨p.val, by omega⟩ && f ⟨p.val + 1, by omega⟩) with
      | nil => simp [h] at hmem
      | cons _ _ => simp
    omega

/-- **Shared Consecutive-Pair Overlap Bound** (5-line proof!):
    `consecPairs (f && g) ≤ count16 (f && g) - 1`. -/
theorem consecPairs_inter_le (f g : Fin 16 → Bool) :
    consecPairs (fun c => f c && g c) ≤ count16 (fun c => f c && g c) - 1 := by
  have hid := count16_eq_consecPairs_add_numRuns (fun c => f c && g c)
  by_cases h0 : count16 (fun c => f c && g c) = 0
  · omega
  · have hpos := numRuns_pos_of_count16_pos (fun c => f c && g c) (by omega)
    omega

/-- **Consecutive-Pair Lower Bound for `≤ 2`-Run Supports**:
    If `numRuns f ≤ 2`, then `count16 f ≤ consecPairs f + 2`. -/
theorem consecPairs_ge_of_two_runs (f : Fin 16 → Bool) (h2 : numRuns f ≤ 2) :
    count16 f ≤ consecPairs f + 2 := by
  have hid := count16_eq_consecPairs_add_numRuns f
  omega

/-- Consecutive-pair collisions restricted to a subset `K ⊆ Fin 20` of surviving nodes! -/
def edgeCollisionsOn (C : MDSCutSetCode 20) (K : List (Fin 20)) : Nat :=
  sumList (finAll 20) (fun j =>
    sumList (finAll 15) (fun p =>
      binom2 ((K.filter (fun i => decide (i ≠ j) &&
        C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length)))

/-- Exact double-counting identity for `edgeCollisionsOn C K`:
    equals the sum over all unordered pairs `(i, k) ∈ pairsOf K` and all common helpers `j ∉ {i, k}`
    of `consecPairs (S_{ij} ∩ S_{kj})`! -/
theorem edgeCollisionsOn_eq_pair_sum (C : MDSCutSetCode 20) (K : List (Fin 20)) :
    edgeCollisionsOn C K =
    sumList (pairsOf K) (fun ik =>
      sumList (commonHelpers 20 ik.1 ik.2) (fun j =>
        consecPairs (fun c => C.supp ik.1 j c && C.supp ik.2 j c))) := by
  unfold edgeCollisionsOn
  have hstep1 : ∀ j : Fin 20, ∀ p : Fin 15,
      binom2 ((K.filter (fun i => decide (i ≠ j) &&
        C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length)
      = sumList (pairsOf K) (fun ik =>
        if ik.1 ≠ j ∧ ik.2 ≠ j ∧
           (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
           (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
        then 1 else 0) := by
    intro j p
    rw [binom2_filter_eq_pairsOf]
    rw [← Nat.mul_one ((pairsOf K).filter _).length, ← sumList_ite_bool]
    apply sumList_congr
    intro ik _
    by_cases h1 : ik.1 ≠ j <;> by_cases h2 : ik.2 ≠ j <;>
      cases a0 : C.supp ik.1 j ⟨p.val, by omega⟩ <;>
      cases a1 : C.supp ik.1 j ⟨p.val + 1, by omega⟩ <;>
      cases b0 : C.supp ik.2 j ⟨p.val, by omega⟩ <;>
      cases b1 : C.supp ik.2 j ⟨p.val + 1, by omega⟩ <;>
      simp [h1, h2, a0, a1, b0, b1]
  have h1 : sumList (finAll 20) (fun j => sumList (finAll 15) (fun p =>
      binom2 ((K.filter (fun i => decide (i ≠ j) &&
        C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length)))
    = sumList (pairsOf K) (fun ik => sumList (finAll 20) (fun j => sumList (finAll 15) (fun p =>
        if ik.1 ≠ j ∧ ik.2 ≠ j ∧
           (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
           (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
        then 1 else 0))) := by
    have ha : sumList (finAll 20) (fun j => sumList (finAll 15) (fun p =>
        binom2 ((K.filter (fun i => decide (i ≠ j) &&
          C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length)))
      = sumList (finAll 20) (fun j => sumList (finAll 15) (fun p =>
        sumList (pairsOf K) (fun ik =>
          if ik.1 ≠ j ∧ ik.2 ≠ j ∧
             (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
             (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
          then 1 else 0))) :=
      sumList_congr _ _ _ (fun j _ => sumList_congr _ _ _ (fun p _ => hstep1 j p))
    have hb : sumList (finAll 20) (fun j => sumList (finAll 15) (fun p =>
        sumList (pairsOf K) (fun ik =>
          if ik.1 ≠ j ∧ ik.2 ≠ j ∧
             (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
             (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
          then 1 else 0)))
      = sumList (finAll 20) (fun j => sumList (pairsOf K) (fun ik => sumList (finAll 15) (fun p =>
          if ik.1 ≠ j ∧ ik.2 ≠ j ∧
             (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
             (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
          then 1 else 0))) :=
      sumList_congr _ _ _ (fun j _ => sumList_swap (finAll 15) (pairsOf K) _)
    rw [ha, hb, sumList_swap]
  rw [h1]
  apply sumList_congr; intro ik _
  unfold commonHelpers consecPairs
  have hinner : ∀ L : List (Fin 20),
      sumList L (fun j => sumList (finAll 15) (fun p =>
        if ik.1 ≠ j ∧ ik.2 ≠ j ∧
           (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
           (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
        then 1 else 0))
    = sumList (L.filter (fun j => decide (j ≠ ik.1) && decide (j ≠ ik.2))) (fun j =>
        ((finAll 15).filter (fun p =>
          (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
          (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩))).length) := by
    intro L; induction L with
    | nil => rfl
    | cons j js ih =>
      by_cases hj1 : j = ik.1
      · have hz : sumList (finAll 15) (fun p =>
            if ik.1 ≠ j ∧ ik.2 ≠ j ∧
               (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
               (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
            then 1 else 0) = 0 := by subst hj1; simp [sumList_const]
        have hf : (decide (j ≠ ik.1) && decide (j ≠ ik.2)) = false := by simp [hj1]
        rw [sumList_cons, List.filter_cons, hf, hz, Nat.zero_add]; exact ih
      · by_cases hj2 : j = ik.2
        · have hz : sumList (finAll 15) (fun p =>
              if ik.1 ≠ j ∧ ik.2 ≠ j ∧
                 (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
                 (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
              then 1 else 0) = 0 := by subst hj2; simp [sumList_const]
          have hf : (decide (j ≠ ik.1) && decide (j ≠ ik.2)) = false := by simp [hj2]
          rw [sumList_cons, List.filter_cons, hf, hz, Nat.zero_add]; exact ih
        · have hne1 : ik.1 ≠ j := fun h => hj1 h.symm
          have hne2 : ik.2 ≠ j := fun h => hj2 h.symm
          have hp : sumList (finAll 15) (fun p =>
              if ik.1 ≠ j ∧ ik.2 ≠ j ∧
                 (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
                 (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩) = true
              then 1 else 0)
            = ((finAll 15).filter (fun p =>
                (C.supp ik.1 j ⟨p.val, by omega⟩ && C.supp ik.2 j ⟨p.val, by omega⟩) &&
                (C.supp ik.1 j ⟨p.val + 1, by omega⟩ && C.supp ik.2 j ⟨p.val + 1, by omega⟩))).length := by
            rw [← Nat.mul_one ((finAll 15).filter _).length, ← sumList_ite_bool]
            apply sumList_congr; intro p _; simp [hne1, hne2]
          have hf : (decide (j ≠ ik.1) && decide (j ≠ ik.2)) = true := by simp [hj1, hj2]
          rw [sumList_cons, List.filter_cons, hf]; simp only [↓reduceIte, sumList_cons, hp, ih]
  exact hinner (finAll 20)

/-- **Astra's Matching-Deletion Arithmetic Core** (valid for ALL matching sizes `m : Nat`!):
    Whenever `|K| + m = 20`, `E_tot = E_K + E_M`, `E_K ≥ 4 * m`, `E_M ≥ 4 * m`,
    `2 * (38 * |K| + E_K) ≤ C_edge + 900`, and `C_edge ≤ (|K| - 1) * E_K`,
    we ALWAYS have `37 ≤ E_tot`! -/
theorem matching_deletion_arith (m kLen E_K E_M C_edge : Nat)
    (hpart : kLen + m = 20)
    (hEK_m : 4 * m ≤ E_K)
    (hEM_m : 4 * m ≤ E_M)
    (hLHS : 2 * (38 * kLen + E_K) ≤ C_edge + 900)
    (hRHS : C_edge ≤ (kLen - 1) * E_K) :
    37 ≤ E_K + E_M := by
  by_cases hm5 : 5 ≤ m
  · omega
  · match m with
    | 0 =>
      have hk : kLen = 20 := by omega
      subst hk; omega
    | 1 =>
      have hk : kLen = 19 := by omega
      subst hk; omega
    | 2 =>
      have hk : kLen = 18 := by omega
      subst hk; omega
    | 3 =>
      have hk : kLen = 17 := by omega
      subst hk; omega
    | 4 =>
      have hk : kLen = 16 := by omega
      subst hk; omega
    | _ + 5 => omega

/-- **THEOREM 5 (UNCONDITIONAL `≤ 2`-Run Mean Lower Bound + Astra's `D = 8` Matching-Deletion Proof!)**:
    For ANY linear `[20, 16], α = 16` MDS array code (`MDSCutSetCode 20`) with `≤ 2` runs/helper
    and `P_max ≤ 81`, total read pages satisfy **`1557 ≤ C.T`** (i.e. `E_tot ≥ 37`, `P_mean ≥ 77.85`)! -/
theorem two_run_20_16_a16_mean_lb (C : MDSCutSetCode 20)
    (h2run : ∀ i j : Fin 20, i ≠ j → numRuns (C.supp i j) ≤ 2)
    (hP : ∀ i : Fin 20, C.P i ≤ 81) : 1557 ≤ C.T := by
  have hsmin : ∀ i j : Fin 20, i ≠ j → 4 ≤ C.s i j :=
    C.s_min_four_of_code (by omega) (by omega) hP
  have hP_lb : ∀ i : Fin 20, 76 ≤ C.P i := by
    intro i; unfold MDSCutSetCode.P
    have h := sumList_le (helpersOf 20 i) (fun _ => 4) (fun j => C.s i j)
      (fun j hj => hsmin i j (of_decide_eq_true (List.mem_filter.mp hj).2).symm)
    rw [sumList_const, helpersOf_length] at h
    omega
  let E : Fin 20 → Nat := fun i => C.P i - 76
  have hD8_E4 : ∀ i k : Fin 20, i ≠ k → 8 ≤ C.D i k → 4 ≤ E i := by
    intro i k hik hD8
    have hsik : 8 ≤ C.s i k := Nat.le_trans hD8 (C.mds_pair_cap_self i k hik)
    have hsp := C.P_split_k i k hik
    have hrest := sumList_le (commonHelpers 20 i k) (fun _ => 4) (fun j => C.s i j) (fun j hj => by
      have hji : j ≠ i := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).1
      exact hsmin i j hji.symm)
    rw [sumList_const, commonHelpers_length 20 i k hik] at hrest
    have := hP_lb i
    simp only [E]; omega
  have hD8_unique : ∀ i k1 k2 : Fin 20,
      i ≠ k1 → i ≠ k2 → 8 ≤ C.D i k1 → 8 ≤ C.D i k2 → k1 = k2 := by
    intro i k1 k2 hik1 hik2 hD1 hD2
    by_cases h12 : k1 = k2
    · exact h12
    · exfalso
      have hs1 : 8 ≤ C.s i k1 := Nat.le_trans hD1 (C.mds_pair_cap_self i k1 hik1)
      have hs2 : 8 ≤ C.s i k2 := Nat.le_trans hD2 (C.mds_pair_cap_self i k2 hik2)
      have hsp := C.P_split_k i k1 hik1
      have hk2_mem : k2 ∈ commonHelpers 20 i k1 := by
        unfold commonHelpers; rw [List.mem_filter]
        exact ⟨mem_finAll k2, by simp [hik2.symm, Ne.symm h12]⟩
      have hperm := List.perm_cons_erase hk2_mem
      have hlenE : ((commonHelpers 20 i k1).erase k2).length = 17 := by
        have h1 := hperm.length_eq
        rw [commonHelpers_length 20 i k1 hik1, List.length_cons] at h1; omega
      have hrest := sumList_le ((commonHelpers 20 i k1).erase k2) (fun _ => 4) (fun j => C.s i j) (fun j hj => by
        have hmc : j ∈ commonHelpers 20 i k1 := List.mem_of_mem_erase hj
        have hji : j ≠ i := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hmc).2).1
        exact hsmin i j hji.symm)
      rw [sumList_const, hlenE] at hrest
      have hsum_c : sumList (commonHelpers 20 i k1) (fun j => C.s i j)
                  = C.s i k2 + sumList ((commonHelpers 20 i k1).erase k2) (fun j => C.s i j) := by
        rw [sumList_perm hperm, sumList_cons]
      have hPub := hP i
      omega
  have hnon_exc_pair : ∀ i k : Fin 20, i ≠ k → C.D i k ≤ 7 →
      sumList (commonHelpers 20 i k) (fun j => C.o i k j - 1) ≤ E i + E k := by
    intro i k hik hD7
    rcases pair_cutset_feasible C (by omega) hP hsmin i k hik with
      ⟨j1, j2, j3, j4, rest, hperm, hrest_len, hA_u, hfeas⟩
    have hcert := of_decide_eq_true (checkAllFeasible_sound 20 81 _ cert_pair_20_16_p81_non_exc
      (C.D i k) (C.u i k j1) (C.u i k j2) (C.u i k j3) (C.u i k j4) (C.D_le i k) hfeas)
    have hF6_le : F6 20 (C.u i k j1) (C.u i k j2) (C.u i k j3) (C.u i k j4) ≤ 2 * (C.D i k - 4) := by
      rcases hcert with hge8 | hle
      · omega
      · exact hle
    have hpt : ∀ j ∈ (j1 :: j2 :: j3 :: j4 :: rest),
        C.o i k j - 1 ≤ (7 - C.u i k j) + (C.u i k j + C.o i k j - 8) := by
      intro j _; omega
    have hsum1 : sumList (commonHelpers 20 i k) (fun j => C.o i k j - 1)
               ≤ sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => 7 - C.u i k j)
               + sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j + C.o i k j - 8) := by
      rw [← sumList_perm hperm, ← sumList_add]
      exact sumList_le _ _ _ hpt
    have hsum7 : sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => 7 - C.u i k j)
               ≤ F6 20 (C.u i k j1) (C.u i k j2) (C.u i k j3) (C.u i k j4) := by
      have hA7 : sumList (j4 :: rest) (fun j => 7 - C.u i k j) ≤ 15 * (7 - C.u i k j4) := by
        have hlen15 : (j4 :: rest).length = 15 := by simp [hrest_len]
        rw [← hlen15, ← sumList_const]
        exact sumList_le _ _ _ (fun x hx => by have := hA_u x hx; omega)
      unfold F6; simp only [sumList_cons] at hA7 ⊢; omega
    have hsumE : sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j + C.o i k j - 8) + 2 * (C.D i k - 4)
               ≤ E i + E k := by
      have hcomm_eq : commonHelpers 20 i k = commonHelpers 20 k i := by
        unfold commonHelpers; congr 1; funext j; exact Bool.and_comm _ _
      have heq_add : sumList (j1 :: j2 :: j3 :: j4 :: rest) (fun j => C.u i k j + C.o i k j - 8) + 144
                   = sumList (commonHelpers 20 i k) (fun j => C.s i j)
                   + sumList (commonHelpers 20 k i) (fun j => C.s k j) := by
        rw [sumList_perm hperm, ← hcomm_eq, ← sumList_add]
        have h144 : 144 = sumList (commonHelpers 20 i k) (fun _ => 8) := by
          rw [sumList_const, commonHelpers_length 20 i k hik]
        rw [h144, ← sumList_add]
        apply sumList_congr; intro j hj
        have hji : j ≠ i := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).1
        have hjk : j ≠ k := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).2
        have hsi := hsmin i j hji.symm
        have hsk := hsmin k j hjk.symm
        have huo := C.u_add_o i k j
        omega
      have hPi := C.P_split_k i k hik
      have hPk := C.P_split_k k i hik.symm
      have hsik : max (C.D i k) 4 ≤ C.s i k :=
        Nat.max_le.mpr ⟨C.mds_pair_cap_self i k hik, hsmin i k hik⟩
      have hski : max (C.D i k) 4 ≤ C.s k i := by
        have hsym := C.D_symm i k
        exact Nat.max_le.mpr ⟨hsym ▸ C.mds_pair_cap_self k i hik.symm, hsmin k i hik.symm⟩
      have hli := hP_lb i; have hlk := hP_lb k
      simp only [E]; omega
    omega
  -- Step 4: Construct the matching-deletion partition `M` (larger endpoints) and `K` (surviving nodes)!
  let isM : Fin 20 → Bool := fun v =>
    (finAll 20).any (fun i => decide (i.val < v.val ∧ 8 ≤ C.D i v))
  let M := (finAll 20).filter isM
  let K := (finAll 20).filter (fun v => !isM v)
  have hndM : M.Nodup := (finAll_nodup 20).filter _
  have hndK : K.Nodup := (finAll_nodup 20).filter _
  have hpart : K.length + M.length = 20 := by
    have h := length_filter_split (finAll 20) isM
    rw [finAll_length] at h
    show ((finAll 20).filter (fun v => !isM v)).length + ((finAll 20).filter isM).length = 20
    omega
  have hE_split : sumList K E + sumList M E = sumList (finAll 20) E := by
    have h := sumList_filter_split (finAll 20) isM E
    show sumList ((finAll 20).filter (fun v => !isM v)) E + sumList ((finAll 20).filter isM) E = sumList (finAll 20) E
    omega
  have hM_has_partner : ∀ v ∈ M, ∃ i : Fin 20, i.val < v.val ∧ 8 ≤ C.D i v := by
    intro v hv
    have hm := (List.mem_filter.mp hv).2
    rw [List.any_eq_true] at hm
    rcases hm with ⟨i, _, hi⟩
    exact ⟨i, of_decide_eq_true hi⟩
  let partner : Fin 20 → Fin 20 := fun v =>
    match (finAll 20).find? (fun (i : Fin 20) => decide (i.val < v.val ∧ 8 ≤ C.D i v)) with
    | some i => i
    | none => v
  have hpartner_spec : ∀ v ∈ M, (partner v).val < v.val ∧ 8 ≤ C.D (partner v) v := by
    intro v hv
    rcases hM_has_partner v hv with ⟨i0, hlt0, hD0⟩
    show (match (finAll 20).find? (fun (i : Fin 20) => decide (i.val < v.val ∧ 8 ≤ C.D i v)) with
          | some i => i | none => v).val < v.val ∧
         8 ≤ C.D (match (finAll 20).find? (fun (i : Fin 20) => decide (i.val < v.val ∧ 8 ≤ C.D i v)) with
                  | some i => i | none => v) v
    cases hf : (finAll 20).find? (fun (i : Fin 20) => decide (i.val < v.val ∧ 8 ≤ C.D i v)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf i0 (mem_finAll i0)
      simp [hlt0, hD0] at hnone
    | some i =>
      dsimp only
      have hsome := List.find?_some (p := fun j : Fin 20 => decide (j.val < v.val ∧ 8 ≤ C.D j v)) hf
      exact of_decide_eq_true hsome
  have hpartner_in_K : ∀ v ∈ M, partner v ∈ K := by
    intro v hv
    have ⟨hlt, hD⟩ := hpartner_spec v hv
    have hne : partner v ≠ v := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    rw [List.mem_filter]
    refine ⟨mem_finAll _, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hM_p
    rw [List.any_eq_true] at hM_p
    rcases hM_p with ⟨h, _, hh⟩
    have ⟨hlt_h, hD_h⟩ := of_decide_eq_true hh
    have hne_h : partner v ≠ h := fun heq => by rw [← heq] at hlt_h; exact Nat.lt_irrefl _ hlt_h
    have hD_sym : 8 ≤ C.D (partner v) h := C.D_symm h (partner v) ▸ hD_h
    have heq := hD8_unique (partner v) h v hne_h hne hD_sym hD
    subst heq; omega
  have hpartner_inj : ∀ v1 ∈ M, ∀ v2 ∈ M, partner v1 = partner v2 → v1 = v2 := by
    intro v1 hv1 v2 hv2 heq
    have ⟨hlt1, hD1⟩ := hpartner_spec v1 hv1
    have ⟨hlt2, hD2⟩ := hpartner_spec v2 hv2
    rw [heq] at hlt1 hD1
    have hne1 : partner v2 ≠ v1 := fun h => by rw [h] at hlt1; exact Nat.lt_irrefl _ hlt1
    have hne2 : partner v2 ≠ v2 := fun h => by rw [h] at hlt2; exact Nat.lt_irrefl _ hlt2
    exact hD8_unique (partner v2) v1 v2 hne1 hne2 hD1 hD2
  have hEM_ge : 4 * M.length ≤ sumList M E := by
    rw [Nat.mul_comm, ← sumList_const]
    apply sumList_le; intro v hv
    have ⟨hlt, hD⟩ := hpartner_spec v hv
    have hne : v ≠ partner v := fun h => by rw [← h] at hlt; exact Nat.lt_irrefl _ hlt
    exact hD8_E4 v (partner v) hne (C.D_symm (partner v) v ▸ hD)
  have hEK_ge : 4 * M.length ≤ sumList K E := by
    rw [Nat.mul_comm]
    exact sumList_ge_of_inj_mem M K partner E 4 hndM hpartner_in_K hpartner_inj (fun v hv => by
      have ⟨hlt, hD⟩ := hpartner_spec v hv
      have hne : partner v ≠ v := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
      exact hD8_E4 (partner v) v hne hD)
  have hK_lt : ∀ ik ∈ pairsOf K, ik.1.val < ik.2.val := by
    have hK_pw : K.Pairwise (fun a b : Fin 20 => a.val < b.val) := (finAll_pairwise_lt 20).filter _
    have hgen : ∀ L : List (Fin 20), L.Pairwise (fun a b : Fin 20 => a.val < b.val) →
        ∀ ik ∈ pairsOf L, ik.1.val < ik.2.val := by
      intro L hL
      induction L with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        rw [List.pairwise_cons] at hL
        intro ik hik
        simp only [pairsOf, List.mem_append, List.mem_map] at hik
        rcases hik with ⟨y, hy, rfl⟩ | hrest
        · exact hL.1 y hy
        · exact ih hL.2 ik hrest
    exact hgen K hK_pw
  have hK_no_D8 : ∀ ik ∈ pairsOf K, C.D ik.1 ik.2 ≤ 7 := by
    intro ik hik
    have hlt := hK_lt ik hik
    have hkK : ik.2 ∈ K := (pairsOf_mem_imp hik).2
    have hnotM : isM ik.2 = false := by
      have hm := (List.mem_filter.mp hkK).2
      simp at hm; exact hm
    by_cases h8 : 8 ≤ C.D ik.1 ik.2
    · exfalso
      have htrue : isM ik.2 = true := by
        simp only [isM, List.any_eq_true]
        exact ⟨ik.1, mem_finAll ik.1, decide_eq_true ⟨hlt, h8⟩⟩
      rw [htrue] at hnotM; cases hnotM
    · omega
  let C_edge := edgeCollisionsOn C K
  have hRHS_K : C_edge ≤ (K.length - 1) * sumList K E := by
    unfold C_edge
    rw [edgeCollisionsOn_eq_pair_sum, ← sumList_pairsOf_add K E]
    apply sumList_le
    intro ik hik
    have hne : ik.1 ≠ ik.2 := pairsOf_nodup_ne hndK hik
    have hD7 := hK_no_D8 ik hik
    have h1 := sumList_le (commonHelpers 20 ik.1 ik.2)
      (fun j => consecPairs (fun c => C.supp ik.1 j c && C.supp ik.2 j c))
      (fun j => C.o ik.1 ik.2 j - 1)
      (fun j _ => consecPairs_inter_le (C.supp ik.1 j) (C.supp ik.2 j))
    exact Nat.le_trans h1 (hnon_exc_pair ik.1 ik.2 hne hD7)
  have hLHS_K : 2 * (38 * K.length + sumList K E) ≤ C_edge + 900 := by
    have htan : 2 * sumList (finAll 20) (fun j => sumList (finAll 15) (fun p =>
        (K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length))
        ≤ C_edge + 900 := by
      unfold C_edge edgeCollisionsOn
      rw [← sumList_mul_left]
      have h1 : ∀ j : Fin 20,
          2 * sumList (finAll 15) (fun p =>
            (K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length)
          ≤ sumList (finAll 15) (fun p =>
            binom2 ((K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length)) + 45 := by
        intro j
        rw [← sumList_mul_left]
        have hle := sumList_le (finAll 15) _
          (fun p => binom2 ((K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length) + 3)
          (fun p _ => by have := binom2_tangent ((K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length) 2; omega)
        rw [sumList_add, sumList_const, finAll_length] at hle
        exact hle
      have h2 := sumList_le (finAll 20) _ _ (fun j _ => h1 j)
      rw [sumList_add, sumList_const, finAll_length] at h2
      exact h2
    have hswap : sumList (finAll 20) (fun j => sumList (finAll 15) (fun p =>
        (K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length))
        = sumList K (fun i => sumList (helpersOf 20 i) (fun j => consecPairs (C.supp i j))) := by
      have ha : ∀ j : Fin 20, sumList (finAll 15) (fun p =>
          (K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length)
          = sumList K (fun i => if i = j then 0 else consecPairs (C.supp i j)) := by
        intro j
        have h1 : ∀ p : Fin 15,
            (K.filter (fun i => decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩)).length
            = sumList K (fun i => if decide (i ≠ j) && C.supp i j ⟨p.val, by omega⟩ && C.supp i j ⟨p.val + 1, by omega⟩ then 1 else 0) := by
          intro p; rw [sumList_ite_bool, Nat.mul_one]
        rw [sumList_congr _ _ _ (fun p _ => h1 p), sumList_swap]
        apply sumList_congr; intro i _
        by_cases hij : i = j
        · subst hij; simp [sumList_const]
        · unfold consecPairs
          rw [← Nat.mul_one ((finAll 15).filter _).length, ← sumList_ite_bool]
          simp only [hij, ↓reduceIte]
          apply sumList_congr; intro p _; simp [hij]
      rw [sumList_congr _ _ _ (fun j _ => ha j), sumList_swap]
      apply sumList_congr; intro i _
      unfold helpersOf
      have hl : ∀ L : List (Fin 20),
          sumList L (fun j => if i = j then 0 else consecPairs (C.supp i j))
          = sumList (L.filter (fun j => decide (j ≠ i))) (fun j => consecPairs (C.supp i j)) := by
        intro L; induction L with
        | nil => rfl
        | cons j js ih =>
          by_cases hji : j = i
          · subst hji; simp [List.filter_cons, ih]
          · have hij : i ≠ j := fun h => hji h.symm
            simp [List.filter_cons, hji, hij, ih]
      exact hl (finAll 20)
    have hcp_lb : 38 * K.length + sumList K E
                ≤ sumList K (fun i => sumList (helpersOf 20 i) (fun j => consecPairs (C.supp i j))) := by
      have h1 : ∀ i : Fin 20, 38 + E i ≤ sumList (helpersOf 20 i) (fun j => consecPairs (C.supp i j)) := by
        intro i
        have hle := sumList_le (helpersOf 20 i) (fun j => C.s i j) (fun j => consecPairs (C.supp i j) + 2)
          (fun j hj => consecPairs_ge_of_two_runs (C.supp i j) (h2run i j (of_decide_eq_true (List.mem_filter.mp hj).2).symm))
        rw [sumList_add, sumList_const, helpersOf_length] at hle
        have hPi : sumList (helpersOf 20 i) (fun j => C.s i j) = C.P i := rfl
        have hlb := hP_lb i
        simp only [E]; omega
      have h2 := sumList_le K (fun i => 38 + E i) _ (fun i _ => h1 i)
      rw [sumList_add, sumList_const, Nat.mul_comm K.length 38] at h2
      exact h2
    rw [hswap] at htan
    omega
  have hEtot_ge : 37 ≤ sumList (finAll 20) E := by
    have h := matching_deletion_arith M.length K.length (sumList K E) (sumList M E) C_edge
      hpart hEK_ge hEM_ge hLHS_K hRHS_K
    omega
  have hT_eq : sumList (finAll 20) E + 1520 = C.T := by
    unfold MDSCutSetCode.T
    have h1 : sumList (finAll 20) (fun i => E i + 76) = sumList (finAll 20) (fun i => C.P i) :=
      sumList_congr _ _ _ (fun i _ => by have := hP_lb i; simp only [E]; omega)
    rw [sumList_add, sumList_const, finAll_length] at h1
    omega
  omega

/-- **THEOREM 6 (UNCONDITIONAL `≤ 2`-Run Impossibility at `P_max ≤ 77`)**:
    NO linear `[20, 16], α = 16` MDS array code with `≤ 2` runs/helper can achieve `P_max ≤ 77`!
    Immediate 2-line corollary of `two_run_20_16_a16_mean_lb` (`1557 ≤ C.T ≤ 20 * 77 = 1540`). -/
theorem two_run_20_16_a16_p77 (C : MDSCutSetCode 20)
    (h2run : ∀ i j : Fin 20, i ≠ j → numRuns (C.supp i j) ≤ 2)
    (hP : ∀ i : Fin 20, C.P i ≤ 77) : False := by
  have hlb := two_run_20_16_a16_mean_lb C h2run (fun i => Nat.le_trans (hP i) (by omega))
  have hub := C.T_ub_of_Pmax hP
  omega

end MosaicObstruction
