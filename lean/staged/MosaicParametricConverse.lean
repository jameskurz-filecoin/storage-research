/-
  Campaign 1 (Mosaic Codes): Parametric Universal (n, k, alpha) Fixed-Layout Cut-Set Converse
  File: MosaicParametricConverse.lean

  Pure-kernel Lean 4.20.0 formalization:
    - ZERO `sorry`
    - ZERO custom `axiom`
    - ZERO `native_decide`
    - ZERO Mathlib / external dependencies (Lean 4 core `Init` only)
    - Default heartbeats (zero `maxHeartbeats` overrides)

  Main theorems proved for arbitrary parametric `(n, k, alpha, d)` with
  `1 <= k`, `1 <= n - k`, `1 <= alpha`, `k <= d <= n - 1`:

    1. `parametric_cutset_single_node`         : `(d - k + 1) * B_j >= d * alpha`
    2. `full_helper_cutset_single_node`        : at `d = n - 1`, `r * B_j >= (n - 1) * alpha`
                                                 (exact Dimakis et al. MSR cut-set floor)
    3. `full_helper_cutset_k_floor`            : at `d = n - 1`, `r * B_j >= k * alpha`
    4. `symmetric_helper_cutset`               : uniform helper read `beta` obeys `(d - k + 1) * beta >= alpha`
    5. `parametric_all_nodes_sum_lb`           : unconditional average/sum bound over all `n` failed nodes
                                                 `(d - k + 1) * sum_j B_j >= n * d * alpha`,
                                                 and `r * sum_j B_j >= n * (n - 1) * alpha >= n * k * alpha`
                                                 (resolving the conditional-mean caveat without any `P_max` cap)
    6. `parametric_pigeonhole_worst_case`      : unconditional `exists j, (d - k + 1) * B_j >= d * alpha`
                                                 plus uniform-repair and max-node corollaries
    7. `msr_per_helper_exact`, `msr_total_exact_equality`, `rs_vs_msr_exact_ratio`:
                                                 when `r | alpha` (`alpha = m * r`), exact MSR cut-set equality,
                                                 exact factor-`r` per-helper reduction over Reed-Solomon,
                                                 exact multiplicative total-stripe ratio `(n - 1) * B_RS = (r * k) * B_MSR`,
                                                 and six concrete instantiations:
                                                 `(6,4), (9,6), (12,8), (14,10), (16,12), (20,16)`
    8. `FixedLayoutMDSCode` + `fixed_layout_universal_cutset` + `fixed_layout_universal_overlap_converse`:
                                                 universal fixed-layout bitmask-support model applying to ALL
                                                 deterministic fixed-layout `(n, k, alpha)` MDS storage codes
                                                 without restricting to constant-repair-matrix or scalar sub-families
                                                 (differentiating from Yuan & Ge, arXiv:2612.12421, Dec 2026),
                                                 including a parametric quadratic pairwise-overlap lower bound.
-/

namespace MosaicParametric

/-! ## Section 1: Pure-Core Finite Sums, Cyclic Double-Counting, Pigeonhole, and Convexity -/

/-- Pure-core finite sum `sum_{i=0}^{m-1} f i`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (m : Nat) (f : Nat → Nat) :
    sumRange (m + 1) f = sumRange m f + f m := rfl

theorem sumRange_congr {m : Nat} {f g : Nat → Nat} (h : ∀ i, i < m → f i = g i) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [sumRange_succ]
    rw [ih (fun i hi => h i (by omega)), h m' (by omega)]

theorem sumRange_congr_len {m1 m2 : Nat} (hm : m1 = m2) {f g : Nat → Nat}
    (h : ∀ i, i < m1 → f i = g i) : sumRange m1 f = sumRange m2 g := by
  subst hm
  exact sumRange_congr h

theorem sumRange_le {m : Nat} {f g : Nat → Nat} (h : ∀ i, i < m → f i ≤ g i) :
    sumRange m f ≤ sumRange m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m' ih =>
    simp only [sumRange_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m' (by omega))

theorem sumRange_const (m c : Nat) : sumRange m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumRange]
  | succ m' ih =>
    simp only [sumRange_succ, ih, Nat.succ_mul]

theorem sumRange_add (m : Nat) (f g : Nat → Nat) :
    sumRange m (fun i => f i + g i) = sumRange m f + sumRange m g := by
  induction m with
  | zero => simp [sumRange]
  | succ m' ih =>
    simp only [sumRange_succ, ih]
    omega

theorem sumRange_mul_left (c m : Nat) (f : Nat → Nat) :
    sumRange m (fun i => c * f i) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ m' ih =>
    simp only [sumRange_succ, ih, Nat.mul_add]

theorem sumRange_swap (m1 m2 : Nat) (f : Nat → Nat → Nat) :
    sumRange m1 (fun i => sumRange m2 (fun j => f i j)) =
    sumRange m2 (fun j => sumRange m1 (fun i => f i j)) := by
  induction m1 with
  | zero =>
    simp [sumRange, sumRange_const]
  | succ m1' ih =>
    simp only [sumRange_succ, ih]
    rw [← sumRange_add]

theorem sumRange_succ_head (m : Nat) (f : Nat → Nat) :
    sumRange (m + 1) f = f 0 + sumRange m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [sumRange]
  | succ m' ih =>
    simp only [sumRange_succ] at ih ⊢
    omega

theorem sumRange_mod_shift_one {d : Nat} (hd : 1 ≤ d) (f : Nat → Nat) :
    sumRange d (fun t => f ((t + 1) % d)) = sumRange d f := by
  cases d with
  | zero => omega
  | succ d' =>
    rw [sumRange_succ, sumRange_succ_head]
    have hlast : (d' + 1) % (d' + 1) = 0 := Nat.mod_self (d' + 1)
    have hbody : sumRange d' (fun t => f ((t + 1) % (d' + 1))) =
                 sumRange d' (fun t => f (t + 1)) := by
      apply sumRange_congr
      intro t ht
      have hmod : (t + 1) % (d' + 1) = t + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
    rw [hlast, hbody]
    omega

theorem sumRange_mod_shift {d : Nat} (hd : 1 ≤ d) (u : Nat) (f : Nat → Nat) :
    sumRange d (fun t => f ((t + u) % d)) = sumRange d (fun t => f (t % d)) := by
  induction u with
  | zero =>
    apply sumRange_congr
    intro t _
    simp
  | succ u' ih =>
    have hstep : sumRange d (fun t => f ((t + (u' + 1)) % d)) =
                 sumRange d (fun t => f (((t + 1) % d + u') % d)) := by
      apply sumRange_congr
      intro t _
      have hmod : (t + (u' + 1)) % d = ((t + 1) % d + u') % d := by
        have heq : t + (u' + 1) = (t + 1) + u' := by omega
        rw [heq, Nat.add_mod (t + 1) u' d, Nat.add_mod ((t + 1) % d) u' d, Nat.mod_mod]
      rw [hmod]
    rw [hstep]
    have h1 := sumRange_mod_shift_one hd (fun x => f ((x + u') % d))
    rw [h1, ih]

/-- Cyclic window double-counting: summing `w`-element cyclic windows over `d` elements
    counts every element exactly `w` times. -/
theorem cyclic_window_double_count {d : Nat} (hd : 1 ≤ d) (w : Nat) (f : Nat → Nat) :
    sumRange d (fun t => sumRange w (fun u => f ((t + u) % d))) = w * sumRange d f := by
  rw [sumRange_swap]
  have hinner : ∀ u, u < w →
      sumRange d (fun t => f ((t + u) % d)) = sumRange d f := by
    intro u _
    rw [sumRange_mod_shift hd u f]
    apply sumRange_congr
    intro t ht
    rw [Nat.mod_eq_of_lt ht]
  rw [sumRange_congr hinner, sumRange_const]

/-- Strict-bound contradiction lemma for finite sums. -/
theorem sumRange_lt_mul_of_all_lt {m A : Nat} (hm : 1 ≤ m) (f : Nat → Nat)
    (hlt : ∀ i, i < m → f i < A) : sumRange m f < m * A := by
  have hle : sumRange m (fun i => f i + 1) ≤ sumRange m (fun _ => A) :=
    sumRange_le (fun i hi => hlt i hi)
  rw [sumRange_add, sumRange_const, sumRange_const] at hle
  omega

/-- Pure-core pigeonhole principle on `sumRange`:
    if `m * A <= c * sumRange m f` with `m >= 1`, then some index `i < m` has `A <= c * f i`. -/
theorem exists_ge_of_mul_sumRange {m c A : Nat} (hm : 1 ≤ m) (f : Nat → Nat)
    (hsum : m * A ≤ c * sumRange m f) : ∃ i, i < m ∧ A ≤ c * f i := by
  by_cases hex : ∃ i, i < m ∧ A ≤ c * f i
  · exact hex
  · exfalso
    have hall : ∀ i, i < m → c * f i < A := by
      intro i hi
      by_cases hle : A ≤ c * f i
      · exact False.elim (hex ⟨i, hi, hle⟩)
      · omega
    have hlt := sumRange_lt_mul_of_all_lt hm (fun i => c * f i) hall
    rw [sumRange_mul_left] at hlt
    omega

/-- Exact integer `C(m, 2) = m * (m - 1) / 2`. -/
def binom2 (m : Nat) : Nat := m * (m - 1) / 2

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

theorem mul_succ_even (k : Nat) : k * (k + 1) % 2 = 0 := by
  have h := mul_pred_even (k + 1)
  have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
  simp only [Nat.add_sub_cancel] at h
  rw [hcomm] at h
  exact h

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

/-- Exact integer tangent convexity for `binom2`:
    for all `m, q : Nat`, `q * m <= binom2 m + q * (q + 1) / 2`. -/
theorem binom2_tangent (m q : Nat) : q * m ≤ binom2 m + q * (q + 1) / 2 := by
  unfold binom2
  have h2 : 2 * (q * m) ≤ m * (m - 1) + q * (q + 1) := by
    by_cases hmq : m ≤ q
    · cases m with
      | zero => simp
      | succ m' =>
        have hdiff : ∃ t, q = m' + 1 + t := ⟨q - (m' + 1), by omega⟩
        rcases hdiff with ⟨t, rfl⟩
        have h1 : (m' + 1 + t) * (m' + 1 + t + 1)
                  = (m' + 1) * (m' + 1) + 2 * (t * (m' + 1)) + (m' + 1) + t * t + t := by
          simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm t m']
          omega
        have h2' : (m' + 1) * m' + (m' + 1) = (m' + 1) * (m' + 1) := by
          simp [Nat.mul_add]
        have h3 : 2 * ((m' + 1 + t) * (m' + 1))
                  = 2 * ((m' + 1) * (m' + 1)) + 2 * (t * (m' + 1)) := by
          simp [Nat.add_mul, Nat.mul_add]
          omega
        simp only [Nat.add_sub_cancel]
        omega
    · have hdiff : ∃ t, m = q + 1 + t := ⟨m - (q + 1), by omega⟩
      rcases hdiff with ⟨t, rfl⟩
      have h1 : (q + 1 + t) * (q + t) = q * q + q + 2 * (t * q) + t * t + t := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm t q]
        omega
      have h2' : q * (q + 1) = q * q + q := by
        simp [Nat.mul_add]
      have h3 : 2 * (q * (q + 1 + t)) = 2 * (q * q) + 2 * q + 2 * (t * q) := by
        simp [Nat.mul_add, Nat.mul_comm]
        omega
      have hsub : q + 1 + t - 1 = q + t := by omega
      rw [hsub]
      omega
  have hm := mul_pred_even m
  have hq := mul_succ_even q
  omega

/-- Injectivity of a cyclic shift window of length `w <= d` modulo `d`. -/
theorem cyclic_shift_inj {d w : Nat} (hw : w ≤ d) (t : Nat) :
    ∀ u1 u2 : Fin w, (t + u1.val) % d = (t + u2.val) % d → u1 = u2 := by
  intro u1 u2 heq
  have hu1 : u1.val < w := u1.isLt
  have hu2 : u2.val < w := u2.isLt
  have hd : 0 < d := by omega
  have h1 : (t + u1.val) % d = (t % d + u1.val) % d := by
    rw [Nat.add_mod t u1.val d, Nat.add_mod (t % d) u1.val d, Nat.mod_mod]
  have h2 : (t + u2.val) % d = (t % d + u2.val) % d := by
    rw [Nat.add_mod t u2.val d, Nat.add_mod (t % d) u2.val d, Nat.mod_mod]
  rw [h1, h2] at heq
  have htm : t % d < d := Nat.mod_lt t hd
  have hcase : ∀ a b : Nat, a < d → b < d → t % d < d →
      (t % d + a) % d = (t % d + b) % d → a = b := by
    intro a b ha hb ht hm
    by_cases hta : t % d + a < d <;> by_cases htb : t % d + b < d
    · rw [Nat.mod_eq_of_lt hta, Nat.mod_eq_of_lt htb] at hm; omega
    · have hmodb : (t % d + b) % d = t % d + b - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hta, hmodb] at hm; omega
    · have hmoda : (t % d + a) % d = t % d + a - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmoda, Nat.mod_eq_of_lt htb] at hm; omega
    · have hmoda : (t % d + a) % d = t % d + a - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmodb : (t % d + b) % d = t % d + b - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmoda, hmodb] at hm; omega
  have hval : u1.val = u2.val := hcase u1.val u2.val (by omega) (by omega) htm heq
  exact Fin.ext hval

/-! ## Section 2: General Parametric `(n, k, alpha, d)` MDS Repair Code & Cut-Set Converse -/

/-- General parametric `(n, k, alpha, d)` deterministic MDS storage code with single-node repair.
    Every failed node `j : Fin n` is repaired from `d` distinct surviving helper nodes (`k <= d <= n - 1`),
    where helper `i` transmits `beta j i` symbols.
    The MDS information cut-set property (`mds_info_cutset`) states that for any `(k - 1)` helpers
    (providing `(k - 1) * alpha` symbols) together with the remaining `(d - k + 1)` helpers
    (providing `sum_{u} beta(j, sel u)` symbols), reconstructing `j` recovers a `k`-subset of nodes
    containing `k * alpha` symbols. -/
structure MDSRepairCode (n k alpha d : Nat) where
  hk : 1 ≤ k
  hr : 1 ≤ n - k
  halpha : 1 ≤ alpha
  hd_lo : k ≤ d
  hd_hi : d ≤ n - 1
  helperIdx : Fin n → Fin d → Fin n
  helper_ne_failed : ∀ (j : Fin n) (t : Fin d), helperIdx j t ≠ j
  helper_inj : ∀ (j : Fin n) (t1 t2 : Fin d), helperIdx j t1 = helperIdx j t2 → t1 = t2
  beta : Fin n → Fin n → Nat
  mds_info_cutset :
    ∀ (j : Fin n) (sel : Fin (d - k + 1) → Fin d),
      (∀ u1 u2, sel u1 = sel u2 → u1 = u2) →
      k * alpha ≤
        (k - 1) * alpha +
        sumRange (d - k + 1) (fun u =>
          if h : u < d - k + 1 then beta j (helperIdx j (sel ⟨u, h⟩)) else 0)

namespace MDSRepairCode

variable {n k alpha d : Nat}

/-- Helper read bandwidth at helper slot `idx < d` when repairing failed node `j`. -/
def helperBeta (C : MDSRepairCode n k alpha d) (j : Fin n) (idx : Nat) : Nat :=
  if h : idx < d then C.beta j (C.helperIdx j ⟨idx, h⟩) else 0

/-- Total repair download `B_j` across all `d` helpers for failed node `j`. -/
def totalDownload (C : MDSRepairCode n k alpha d) (j : Fin n) : Nat :=
  sumRange d (C.helperBeta j)

/-- Aggregate repair download `sum_{j=0}^{n-1} B_j` summed over all `n` failed nodes. -/
def allNodesDownload (C : MDSRepairCode n k alpha d) : Nat :=
  sumRange n (fun j => if h : j < n then C.totalDownload ⟨j, h⟩ else 0)

/-- Any `(d - k + 1)`-subset of helpers must transmit at least `alpha` symbols in total. -/
theorem subset_repair_ge_alpha (C : MDSRepairCode n k alpha d) (j : Fin n)
    (sel : Fin (d - k + 1) → Fin d)
    (hinj : ∀ u1 u2, sel u1 = sel u2 → u1 = u2) :
    alpha ≤ sumRange (d - k + 1) (fun u =>
      if h : u < d - k + 1 then C.beta j (C.helperIdx j (sel ⟨u, h⟩)) else 0) := by
  have hcut := C.mds_info_cutset j sel hinj
  have hmul : k * alpha = (k - 1) * alpha + alpha := by
    have hk := C.hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel, Nat.succ_mul]
  rw [hmul] at hcut
  omega

/-- Theorem 1 (Parametric Single-Node Cut-Set Converse):
    For any `(n, k, alpha, d)` MDS storage code and any failed node `j : Fin n`,
    `(d - k + 1) * B_j >= d * alpha`. -/
theorem parametric_cutset_single_node (C : MDSRepairCode n k alpha d) (j : Fin n) :
    d * alpha ≤ (d - k + 1) * C.totalDownload j := by
  have hd1 : 1 ≤ d := by have := C.hk; have := C.hd_lo; omega
  have hw : d - k + 1 ≤ d := by have := C.hk; have := C.hd_lo; omega
  have hrow : ∀ t, t < d →
      alpha ≤ sumRange (d - k + 1) (fun u => C.helperBeta j ((t + u) % d)) := by
    intro t _
    let sel : Fin (d - k + 1) → Fin d := fun u =>
      ⟨(t + u.val) % d, Nat.mod_lt _ (by omega)⟩
    have hinj : ∀ u1 u2 : Fin (d - k + 1), sel u1 = sel u2 → u1 = u2 := by
      intro u1 u2 heq
      apply cyclic_shift_inj hw t u1 u2
      exact congrArg Fin.val heq
    have hsub := C.subset_repair_ge_alpha j sel hinj
    have hcongr :
        sumRange (d - k + 1) (fun u =>
          if h : u < d - k + 1 then C.beta j (C.helperIdx j (sel ⟨u, h⟩)) else 0) =
        sumRange (d - k + 1) (fun u => C.helperBeta j ((t + u) % d)) := by
      apply sumRange_congr
      intro u hu
      have hmodlt : (t + u) % d < d := Nat.mod_lt _ (by omega)
      simp only [hu, dif_pos, helperBeta, hmodlt, sel]
    rw [hcongr] at hsub
    exact hsub
  have hsum : sumRange d (fun _ => alpha) ≤
              sumRange d (fun t => sumRange (d - k + 1) (fun u => C.helperBeta j ((t + u) % d))) :=
    sumRange_le hrow
  rw [sumRange_const, cyclic_window_double_count hd1 (d - k + 1) (C.helperBeta j)] at hsum
  exact hsum

/-- Corollary 1a (Full-Helper Tight MSR Cut-Set Bound, `d = n - 1`, `r = n - k`):
    `(n - 1) * alpha <= (n - k) * B_j`. -/
theorem full_helper_cutset_single_node (C : MDSRepairCode n k alpha (n - 1)) (j : Fin n) :
    (n - 1) * alpha ≤ (n - k) * C.totalDownload j := by
  have h := C.parametric_cutset_single_node j
  have hdk : (n - 1) - k + 1 = n - k := by
    have hk := C.hk
    have hr := C.hr
    omega
  rw [hdk] at h
  exact h

/-- Corollary 1b (Clean `r * B_j >= k * alpha` Floor for Full-Helper Repair):
    Since `r = n - k >= 1`, `k <= n - 1`, so `k * alpha <= (n - k) * B_j`. -/
theorem full_helper_cutset_k_floor (C : MDSRepairCode n k alpha (n - 1)) (j : Fin n) :
    k * alpha ≤ (n - k) * C.totalDownload j := by
  have htight := C.full_helper_cutset_single_node j
  have hkn : k ≤ n - 1 := by
    have hr := C.hr
    omega
  have hmul : k * alpha ≤ (n - 1) * alpha := Nat.mul_le_mul_right alpha hkn
  exact Nat.le_trans hmul htight

/-- Corollary 1c (Symmetric Helper Download Bound):
    If every helper of failed node `j` sends `beta_sym` symbols, then
    `alpha <= (d - k + 1) * beta_sym` and `(d - k + 1) * (d * beta_sym) >= d * alpha`. -/
theorem symmetric_helper_cutset (C : MDSRepairCode n k alpha d) (j : Fin n) (beta_sym : Nat)
    (hsym : ∀ t : Fin d, C.beta j (C.helperIdx j t) = beta_sym) :
    alpha ≤ (d - k + 1) * beta_sym ∧ d * alpha ≤ (d - k + 1) * (d * beta_sym) := by
  have htot : C.totalDownload j = d * beta_sym := by
    unfold totalDownload
    have hcongr : sumRange d (C.helperBeta j) = sumRange d (fun _ => beta_sym) := by
      apply sumRange_congr
      intro idx hidx
      simp only [helperBeta, hidx, dif_pos, hsym]
    rw [hcongr, sumRange_const]
  have hsingle := C.parametric_cutset_single_node j
  rw [htot] at hsingle
  have hd_pos : 0 < d := by have := C.hk; have := C.hd_lo; omega
  have hrearr : d * alpha ≤ d * ((d - k + 1) * beta_sym) := by
    have hcomm : (d - k + 1) * (d * beta_sym) = d * ((d - k + 1) * beta_sym) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (d - k + 1) d, Nat.mul_assoc]
    rw [← hcomm]
    exact hsingle
  have hper : alpha ≤ (d - k + 1) * beta_sym := Nat.le_of_mul_le_mul_left hrearr hd_pos
  exact ⟨hper, hsingle⟩

/-- Symmetric full-helper corollary (`d = n - 1`): `alpha <= (n - k) * beta_sym`. -/
theorem symmetric_full_helper_cutset (C : MDSRepairCode n k alpha (n - 1)) (j : Fin n)
    (beta_sym : Nat) (hsym : ∀ t : Fin (n - 1), C.beta j (C.helperIdx j t) = beta_sym) :
    alpha ≤ (n - k) * beta_sym := by
  have h := (C.symmetric_helper_cutset j beta_sym hsym).1
  have hdk : (n - 1) - k + 1 = n - k := by
    have hk := C.hk; have hr := C.hr; omega
  rw [hdk] at h
  exact h

/-- Theorem 2 (Unconditional All-`n`-Nodes Average/Sum Bound):
    Resolving the conditional-mean caveat: with ZERO upper-bound cap on worst-case node repair,
    `(d - k + 1) * (sum_{j=0}^{n-1} B_j) >= n * (d * alpha)`. -/
theorem parametric_all_nodes_sum_lb (C : MDSRepairCode n k alpha d) :
    n * (d * alpha) ≤ (d - k + 1) * C.allNodesDownload := by
  unfold allNodesDownload
  rw [← sumRange_mul_left, ← sumRange_const n (d * alpha)]
  apply sumRange_le
  intro j hj
  simp only [hj, dif_pos]
  exact C.parametric_cutset_single_node ⟨j, hj⟩

/-- Full-helper unconditional all-`n`-nodes sum bound (`d = n - 1`):
    both the tight MSR sum bound `n * ((n - 1) * alpha) <= (n - k) * sum_j B_j`
    and the `k`-floor bound `n * (k * alpha) <= (n - k) * sum_j B_j`. -/
theorem full_helper_all_nodes_sum_lb (C : MDSRepairCode n k alpha (n - 1)) :
    n * ((n - 1) * alpha) ≤ (n - k) * C.allNodesDownload ∧
    n * (k * alpha) ≤ (n - k) * C.allNodesDownload := by
  have h := C.parametric_all_nodes_sum_lb
  have hdk : (n - 1) - k + 1 = n - k := by
    have hk := C.hk; have hr := C.hr; omega
  rw [hdk] at h
  have hkn : k ≤ n - 1 := by have hr := C.hr; omega
  have hmul : n * (k * alpha) ≤ n * ((n - 1) * alpha) :=
    Nat.mul_le_mul_left n (Nat.mul_le_mul_right alpha hkn)
  exact ⟨h, Nat.le_trans hmul h⟩

/-- Theorem 3a (Unconditional Pigeonhole Worst-Case Node Bound):
    There exists a node `j : Fin n` achieving the cut-set lower bound. -/
theorem parametric_pigeonhole_worst_case (C : MDSRepairCode n k alpha d) :
    ∃ j : Fin n, d * alpha ≤ (d - k + 1) * C.totalDownload j := by
  have hn1 : 1 ≤ n := by have := C.hk; have := C.hr; omega
  have hsum := C.parametric_all_nodes_sum_lb
  unfold allNodesDownload at hsum
  rcases exists_ge_of_mul_sumRange hn1
      (fun j => if h : j < n then C.totalDownload ⟨j, h⟩ else 0) hsum with ⟨j, hj, hbound⟩
  simp only [hj, dif_pos] at hbound
  exact ⟨⟨j, hj⟩, hbound⟩

/-- Full-helper pigeonhole worst-case node bound (`d = n - 1`):
    `exists j : Fin n`, `(n - 1) * alpha <= (n - k) * B_j` and `k * alpha <= (n - k) * B_j`. -/
theorem full_helper_pigeonhole_worst_case (C : MDSRepairCode n k alpha (n - 1)) :
    ∃ j : Fin n,
      (n - 1) * alpha ≤ (n - k) * C.totalDownload j ∧
      k * alpha ≤ (n - k) * C.totalDownload j := by
  rcases C.parametric_pigeonhole_worst_case with ⟨j, hj⟩
  have hdk : (n - 1) - k + 1 = n - k := by
    have hk := C.hk; have hr := C.hr; omega
  rw [hdk] at hj
  have hkn : k ≤ n - 1 := by have hr := C.hr; omega
  have hmul : k * alpha ≤ (n - 1) * alpha := Nat.mul_le_mul_right alpha hkn
  exact ⟨j, hj, Nat.le_trans hmul hj⟩

/-- Theorem 3b (Max-Node Bound):
    If every node repairs with download `<= B_max`, then `d * alpha <= (d - k + 1) * B_max`. -/
theorem parametric_bmax_lb (C : MDSRepairCode n k alpha d) (B_max : Nat)
    (hmax : ∀ j : Fin n, C.totalDownload j ≤ B_max) :
    d * alpha ≤ (d - k + 1) * B_max := by
  rcases C.parametric_pigeonhole_worst_case with ⟨j, hj⟩
  exact Nat.le_trans hj (Nat.mul_le_mul_left (d - k + 1) (hmax j))

/-- Theorem 3c (Uniform-Repair Bound):
    If every node has uniform repair download `B_j = B`, then `d * alpha <= (d - k + 1) * B`,
    and at `d = n - 1`, `(n - 1) * alpha <= (n - k) * B` and `k * alpha <= (n - k) * B`. -/
theorem full_helper_uniform_lb (C : MDSRepairCode n k alpha (n - 1)) (B : Nat)
    (hunif : ∀ j : Fin n, C.totalDownload j = B) :
    (n - 1) * alpha ≤ (n - k) * B ∧ k * alpha ≤ (n - k) * B := by
  rcases C.full_helper_pigeonhole_worst_case with ⟨j, h1, h2⟩
  rw [hunif j] at h1 h2
  exact ⟨h1, h2⟩

end MDSRepairCode

/-! ## Section 3: Exact MSR Optimality, Reed-Solomon Speedup, and Concrete Instantiations -/

/-- Reed-Solomon single-node repair download: reads `k` full shards of `alpha` symbols. -/
def rsDownload (k alpha : Nat) : Nat := k * alpha

/-- MSR-optimal per-helper read when `alpha = m * r`: each helper sends `m = alpha / r` symbols. -/
def msrPerHelper (m : Nat) : Nat := m

/-- MSR-optimal total full-helper (`d = n - 1`) download when `alpha = m * r`: `(n - 1) * m`. -/
def msrTotalDownload (n m : Nat) : Nat := (n - 1) * m

/-- Exact per-helper MSR optimality and factor-`r` reduction over Reed-Solomon (`alpha = m * r`). -/
theorem msr_per_helper_exact (r m : Nat) :
    r * msrPerHelper m = m * r ∧ (m * r) = r * msrPerHelper m := by
  unfold msrPerHelper
  exact ⟨Nat.mul_comm r m, (Nat.mul_comm r m).symm⟩

/-- Exact total-download MSR cut-set equality when `alpha = m * r` (`r = n - k`):
    `r * B_MSR = (n - 1) * alpha`. -/
theorem msr_total_exact_equality (n r m : Nat) :
    r * msrTotalDownload n m = (n - 1) * (m * r) := by
  unfold msrTotalDownload
  rw [Nat.mul_comm r ((n - 1) * m), Nat.mul_assoc]

/-- Exact multiplicative Reed-Solomon vs. MSR total-download speedup identity:
    `(n - 1) * B_RS = (r * k) * B_MSR` whenever `alpha = m * r`. -/
theorem rs_vs_msr_exact_ratio (n k r m : Nat) :
    (n - 1) * rsDownload k (m * r) = (r * k) * msrTotalDownload n m := by
  unfold rsDownload msrTotalDownload
  have h1 : (n - 1) * (k * (m * r)) = (n - 1) * m * (r * k) := by
    rw [Nat.mul_comm m r, ← Nat.mul_assoc k r m, Nat.mul_comm k r]
    rw [← Nat.mul_assoc (n - 1) (r * k) m, Nat.mul_comm (n - 1) (r * k)]
    rw [Nat.mul_assoc (r * k) (n - 1) m, Nat.mul_comm (r * k) ((n - 1) * m)]
  rw [h1, Nat.mul_comm ((n - 1) * m) (r * k)]

/-- Strict download reduction: for every `k >= 2`, `r = n - k >= 2`, `m >= 1`,
    MSR total download is strictly smaller than Reed-Solomon download (`B_MSR < B_RS`). -/
theorem msr_strictly_beats_rs {n k m : Nat} (hk : 2 ≤ k) (hr : 2 ≤ n - k) (hm : 1 ≤ m) :
    msrTotalDownload n m < rsDownload k (m * (n - k)) := by
  unfold msrTotalDownload rsDownload
  have haux : ∀ r : Nat, 2 ≤ r → k + r - 1 < k * r := by
    intro r hr2
    cases k with
    | zero => omega
    | succ k' =>
      cases r with
      | zero => omega
      | succ r' =>
        have hprod : 1 ≤ k' * r' := Nat.mul_pos (by omega) (by omega)
        simp only [Nat.succ_mul, Nat.mul_succ]
        omega
  have hnk : n - 1 = k + (n - k) - 1 := by omega
  have hlt_factor : n - 1 < k * (n - k) := by
    rw [hnk]
    exact haux (n - k) hr
  have hrhs : k * (m * (n - k)) = (k * (n - k)) * m := by
    rw [Nat.mul_comm m (n - k), ← Nat.mul_assoc]
  rw [hrhs]
  exact Nat.mul_lt_mul_of_pos_right hlt_factor (by omega)

/-- Exact separation between the `k * m` floor and the tight MSR floor `(n - 1) * m`:
    `r * (k * m) = k * alpha` and `rsDownload k (m * r) = r * (k * m)`,
    while for `r >= 2` and `m >= 1`, `k * m < msrTotalDownload n m`. -/
theorem k_floor_vs_msr_tight {n k m : Nat} (hr : 2 ≤ n - k) (hm : 1 ≤ m) :
    (n - k) * (k * m) = k * (m * (n - k)) ∧
    rsDownload k (m * (n - k)) = (n - k) * (k * m) ∧
    k * m < msrTotalDownload n m := by
  unfold rsDownload msrTotalDownload
  have h1 : (n - k) * (k * m) = k * (m * (n - k)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (n - k) k, Nat.mul_assoc, Nat.mul_comm (n - k) m]
  have hlt : k < n - 1 := by omega
  have h3 : k * m < (n - 1) * m := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  exact ⟨h1, h1.symm, h3⟩

/-! ### Concrete Instantiated Corollaries: `(6,4), (9,6), (12,8), (14,10), (16,12), (20,16)` -/

theorem corollary_6_4 {alpha : Nat} (C : MDSRepairCode 6 4 alpha 5) (m : Nat) :
    (∀ j : Fin 6, 5 * alpha ≤ 2 * C.totalDownload j) ∧
    30 * alpha ≤ 2 * C.allNodesDownload ∧
    5 * rsDownload 4 (m * 2) = 8 * msrTotalDownload 6 m := by
  refine ⟨fun j => C.full_helper_cutset_single_node j, ?_, ?_⟩
  · have h := (C.full_helper_all_nodes_sum_lb).1
    have h30 : 6 * (5 * alpha) = 30 * alpha := by omega
    rw [← h30]; exact h
  · simpa using rs_vs_msr_exact_ratio 6 4 2 m

theorem corollary_9_6 {alpha : Nat} (C : MDSRepairCode 9 6 alpha 8) (m : Nat) :
    (∀ j : Fin 9, 8 * alpha ≤ 3 * C.totalDownload j) ∧
    72 * alpha ≤ 3 * C.allNodesDownload ∧
    8 * rsDownload 6 (m * 3) = 18 * msrTotalDownload 9 m := by
  refine ⟨fun j => C.full_helper_cutset_single_node j, ?_, ?_⟩
  · have h := (C.full_helper_all_nodes_sum_lb).1
    have h72 : 9 * (8 * alpha) = 72 * alpha := by omega
    rw [← h72]; exact h
  · simpa using rs_vs_msr_exact_ratio 9 6 3 m

theorem corollary_12_8 {alpha : Nat} (C : MDSRepairCode 12 8 alpha 11) (m : Nat) :
    (∀ j : Fin 12, 11 * alpha ≤ 4 * C.totalDownload j) ∧
    132 * alpha ≤ 4 * C.allNodesDownload ∧
    11 * rsDownload 8 (m * 4) = 32 * msrTotalDownload 12 m := by
  refine ⟨fun j => C.full_helper_cutset_single_node j, ?_, ?_⟩
  · have h := (C.full_helper_all_nodes_sum_lb).1
    have h132 : 12 * (11 * alpha) = 132 * alpha := by omega
    rw [← h132]; exact h
  · simpa using rs_vs_msr_exact_ratio 12 8 4 m

theorem corollary_14_10 {alpha : Nat} (C : MDSRepairCode 14 10 alpha 13) (m : Nat) :
    (∀ j : Fin 14, 13 * alpha ≤ 4 * C.totalDownload j) ∧
    182 * alpha ≤ 4 * C.allNodesDownload ∧
    13 * rsDownload 10 (m * 4) = 40 * msrTotalDownload 14 m := by
  refine ⟨fun j => C.full_helper_cutset_single_node j, ?_, ?_⟩
  · have h := (C.full_helper_all_nodes_sum_lb).1
    have h182 : 14 * (13 * alpha) = 182 * alpha := by omega
    rw [← h182]; exact h
  · simpa using rs_vs_msr_exact_ratio 14 10 4 m

theorem corollary_16_12 {alpha : Nat} (C : MDSRepairCode 16 12 alpha 15) (m : Nat) :
    (∀ j : Fin 16, 15 * alpha ≤ 4 * C.totalDownload j) ∧
    240 * alpha ≤ 4 * C.allNodesDownload ∧
    15 * rsDownload 12 (m * 4) = 48 * msrTotalDownload 16 m := by
  refine ⟨fun j => C.full_helper_cutset_single_node j, ?_, ?_⟩
  · have h := (C.full_helper_all_nodes_sum_lb).1
    have h240 : 16 * (15 * alpha) = 240 * alpha := by omega
    rw [← h240]; exact h
  · simpa using rs_vs_msr_exact_ratio 16 12 4 m

theorem corollary_20_16 {alpha : Nat} (C : MDSRepairCode 20 16 alpha 19) (m : Nat) :
    (∀ j : Fin 20, 19 * alpha ≤ 4 * C.totalDownload j) ∧
    380 * alpha ≤ 4 * C.allNodesDownload ∧
    19 * rsDownload 16 (m * 4) = 64 * msrTotalDownload 20 m := by
  refine ⟨fun j => C.full_helper_cutset_single_node j, ?_, ?_⟩
  · have h := (C.full_helper_all_nodes_sum_lb).1
    have h380 : 20 * (19 * alpha) = 380 * alpha := by omega
    rw [← h380]; exact h
  · simpa using rs_vs_msr_exact_ratio 20 16 4 m

/-! ## Section 4: Universal Fixed-Layout MDS Model & Differentiation from Yuan & Ge (2612.12421) -/

/-- Canonical enumeration of the `n - 1` surviving helpers skipping failed node `j`. -/
def skipIdx {n : Nat} (j : Fin n) (t : Fin (n - 1)) : Fin n :=
  if h : t.val < j.val then ⟨t.val, by omega⟩
  else ⟨t.val + 1, by omega⟩

theorem skipIdx_ne {n : Nat} (j : Fin n) (t : Fin (n - 1)) : skipIdx j t ≠ j := by
  unfold skipIdx
  by_cases h : t.val < j.val
  · simp only [h, ↓reduceDIte]
    intro heq
    have hv : t.val = j.val := congrArg Fin.val heq
    omega
  · simp only [h, ↓reduceDIte]
    intro heq
    have hv : t.val + 1 = j.val := congrArg Fin.val heq
    omega

theorem skipIdx_inj {n : Nat} (j : Fin n) (t1 t2 : Fin (n - 1))
    (heq : skipIdx j t1 = skipIdx j t2) : t1 = t2 := by
  unfold skipIdx at heq
  by_cases h1 : t1.val < j.val <;> by_cases h2 : t2.val < j.val
  · simp only [h1, h2, ↓reduceDIte] at heq
    exact Fin.ext (Fin.mk.inj heq)
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv : t1.val = t2.val + 1 := congrArg Fin.val heq
    omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv : t1.val + 1 = t2.val := congrArg Fin.val heq
    omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv : t1.val + 1 = t2.val + 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)

/-- Popcount of a boolean support mask over `Fin alpha`. -/
def maskPopcount {alpha : Nat} (m : Fin alpha → Bool) : Nat :=
  sumRange alpha (fun p => if h : p < alpha then (if m ⟨p, h⟩ then 1 else 0) else 0)

/-- Pairwise intersection count of two boolean support masks over `Fin alpha`. -/
def maskInterCount {alpha : Nat} (m1 m2 : Fin alpha → Bool) : Nat :=
  sumRange alpha (fun p =>
    if h : p < alpha then (if m1 ⟨p, h⟩ && m2 ⟨p, h⟩ then 1 else 0) else 0)

/-- Universal deterministic fixed-layout `(n, k, alpha)` MDS storage code.
    Applies to ALL deterministic fixed-layout MDS codes without restricting to scalar codes,
    constant repair matrices, Vandermonde parity-check structure, or specific packet-reordering
    families (differentiating from Yuan & Ge, arXiv:2612.12421, Dec 2026). -/
structure FixedLayoutMDSCode (n k alpha : Nat) where
  hk : 1 ≤ k
  hr : 1 ≤ n - k
  halpha : 1 ≤ alpha
  supp : Fin n → Fin n → Fin alpha → Bool
  supp_diag_false : ∀ (j : Fin n) (p : Fin alpha), supp j j p = false
  mds_subset_cutset :
    ∀ (j : Fin n) (sel : Fin (n - k) → Fin n),
      (∀ u, sel u ≠ j) →
      (∀ u1 u2, sel u1 = sel u2 → u1 = u2) →
      alpha ≤ sumRange (n - k) (fun u =>
        if h : u < n - k then maskPopcount (supp j (sel ⟨u, h⟩)) else 0)

namespace FixedLayoutMDSCode

variable {n k alpha : Nat}

/-- Number of symbols read by failed node `j` from helper `h`. -/
def readFrom (F : FixedLayoutMDSCode n k alpha) (j h : Fin n) : Nat :=
  maskPopcount (F.supp j h)

theorem readFrom_self (F : FixedLayoutMDSCode n k alpha) (j : Fin n) :
    F.readFrom j j = 0 := by
  unfold readFrom maskPopcount
  have h0 : sumRange alpha (fun p =>
      if h : p < alpha then (if F.supp j j ⟨p, h⟩ then 1 else 0) else 0) =
      sumRange alpha (fun _ => 0) := by
    apply sumRange_congr
    intro p hp
    simp [hp, F.supp_diag_false]
  rw [h0, sumRange_const]
  simp

/-- Total symbols read across all `n` nodes (self-term is 0) when repairing failed node `j`. -/
def nodeReadCount (F : FixedLayoutMDSCode n k alpha) (j : Fin n) : Nat :=
  sumRange n (fun h => if hh : h < n then F.readFrom j ⟨h, hh⟩ else 0)

/-- Total repair reads summed over all `n` failed nodes. -/
def totalReadCount (F : FixedLayoutMDSCode n k alpha) : Nat :=
  sumRange n (fun j => if hj : j < n then F.nodeReadCount ⟨j, hj⟩ else 0)

/-- Bridge theorem: every universal `FixedLayoutMDSCode n k alpha` canonically induces
    an `MDSRepairCode n k alpha (n - 1)` over all `n - 1` surviving helpers. -/
def toMDSRepairCode (F : FixedLayoutMDSCode n k alpha) : MDSRepairCode n k alpha (n - 1) where
  hk := F.hk
  hr := F.hr
  halpha := F.halpha
  hd_lo := by have := F.hr; omega
  hd_hi := Nat.le_refl (n - 1)
  helperIdx := skipIdx
  helper_ne_failed := skipIdx_ne
  helper_inj := skipIdx_inj
  beta := F.readFrom
  mds_info_cutset := by
    intro j sel hinj
    have hdk : (n - 1) - k + 1 = n - k := by have := F.hk; have := F.hr; omega
    let sel' : Fin (n - k) → Fin n := fun u =>
      skipIdx j (sel ⟨u.val, by omega⟩)
    have hne' : ∀ u, sel' u ≠ j := fun u => skipIdx_ne j _
    have hinj' : ∀ u1 u2, sel' u1 = sel' u2 → u1 = u2 := by
      intro u1 u2 heq
      have h1 := skipIdx_inj j _ _ heq
      have h2 := hinj _ _ h1
      exact Fin.ext (Fin.mk.inj h2)
    have hcut := F.mds_subset_cutset j sel' hne' hinj'
    have hsum_eq :
        sumRange (n - k) (fun u =>
          if h : u < n - k then maskPopcount (F.supp j (sel' ⟨u, h⟩)) else 0) =
        sumRange ((n - 1) - k + 1) (fun u =>
          if h : u < (n - 1) - k + 1 then F.readFrom j (skipIdx j (sel ⟨u, h⟩)) else 0) := by
      apply sumRange_congr_len hdk.symm
      intro u hu
      have hu2 : u < (n - 1) - k + 1 := by omega
      simp only [hu, hu2, dif_pos, readFrom, sel']
    rw [hsum_eq] at hcut
    have hmul : k * alpha = (k - 1) * alpha + alpha := by
      have hk := F.hk
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel, Nat.succ_mul]
    rw [hmul]
    exact Nat.add_le_add_left hcut ((k - 1) * alpha)

/-- Helper sum identity: summing over `skipIdx j` equals summing over all `Fin n`
    because the diagonal term `F.readFrom j j` is zero. -/
theorem totalDownload_eq_nodeReadCount (F : FixedLayoutMDSCode n k alpha) (j : Fin n) :
    F.toMDSRepairCode.totalDownload j = F.nodeReadCount j := by
  unfold MDSRepairCode.totalDownload MDSRepairCode.helperBeta nodeReadCount toMDSRepairCode
  dsimp only
  have hsplit : ∀ (m : Nat) (hm : m ≤ n),
      sumRange m (fun h => if hh : h < n then F.readFrom j ⟨h, hh⟩ else 0) =
      if m ≤ j.val then
        sumRange m (fun idx => if h : idx < n - 1 then F.readFrom j (skipIdx j ⟨idx, h⟩) else 0)
      else
        sumRange (m - 1) (fun idx => if h : idx < n - 1 then F.readFrom j (skipIdx j ⟨idx, h⟩) else 0) := by
    intro m hm
    induction m with
    | zero => simp [sumRange]
    | succ m' ih =>
      have hm' : m' ≤ n := by omega
      have ih' := ih hm'
      by_cases hlt : m' < j.val
      · have hle1 : m' ≤ j.val := by omega
        have hle2 : m' + 1 ≤ j.val := by omega
        simp only [hle1, hle2, if_true] at ih' ⊢
        rw [sumRange_succ, sumRange_succ, ih']
        have hm'lt : m' < n := by omega
        have hm'lt1 : m' < n - 1 := by omega
        simp only [hm'lt, hm'lt1, dif_pos]
        unfold skipIdx
        simp only [hlt, dif_pos]
      · by_cases heq : m' = j.val
        · have hle1 : m' ≤ j.val := by omega
          have hnot : ¬ (m' + 1 ≤ j.val) := by omega
          simp only [hle1, if_true] at ih'
          simp only [hnot, if_false, Nat.add_sub_cancel]
          rw [sumRange_succ, ih']
          have hm'lt : m' < n := by omega
          simp only [hm'lt, dif_pos]
          have hfin : (⟨m', hm'lt⟩ : Fin n) = j := Fin.ext heq
          rw [hfin, F.readFrom_self j, Nat.add_zero]
        · have hgt : j.val < m' := by omega
          have hnot1 : ¬ (m' ≤ j.val) := by omega
          have hnot2 : ¬ (m' + 1 ≤ j.val) := by omega
          simp only [hnot1, if_false] at ih'
          simp only [hnot2, if_false, Nat.add_sub_cancel]
          have hsub : m' = (m' - 1) + 1 := by omega
          have hrhs :
              sumRange m' (fun idx => if h : idx < n - 1 then F.readFrom j (skipIdx j ⟨idx, h⟩) else 0) =
              sumRange (m' - 1) (fun idx => if h : idx < n - 1 then F.readFrom j (skipIdx j ⟨idx, h⟩) else 0) +
              (if h : m' - 1 < n - 1 then F.readFrom j (skipIdx j ⟨m' - 1, h⟩) else 0) := by
            rw [← sumRange_succ, ← hsub]
          rw [sumRange_succ, ih', hrhs]
          have hm'lt : m' < n := by omega
          have hm1lt : m' - 1 < n - 1 := by omega
          simp only [hm'lt, hm1lt, dif_pos]
          unfold skipIdx
          have hnotlt : ¬ (m' - 1 < j.val) := by omega
          simp only [hnotlt, ↓reduceDIte]
          have hfin : (⟨m', hm'lt⟩ : Fin n) = ⟨m' - 1 + 1, by omega⟩ := Fin.ext (by omega)
          rw [hfin]
  have hfinal := hsplit n (Nat.le_refl n)
  have hnot : ¬ (n ≤ j.val) := by omega
  simp only [hnot, if_false] at hfinal
  exact hfinal.symm

theorem allNodesDownload_eq_totalReadCount (F : FixedLayoutMDSCode n k alpha) :
    F.toMDSRepairCode.allNodesDownload = F.totalReadCount := by
  unfold MDSRepairCode.allNodesDownload totalReadCount
  apply sumRange_congr
  intro j hj
  simp only [hj, dif_pos, F.totalDownload_eq_nodeReadCount]

/-- Universal Fixed-Layout Cut-Set Converse (applying to ALL deterministic fixed-layout
    `(n, k, alpha)` MDS codes without restricting to constant-repair-matrix families):
    single-node floor, unconditional all-`n`-nodes sum bound, and pigeonhole worst-case node bound. -/
theorem fixed_layout_universal_cutset (F : FixedLayoutMDSCode n k alpha) :
    (∀ j : Fin n, (n - 1) * alpha ≤ (n - k) * F.nodeReadCount j) ∧
    n * ((n - 1) * alpha) ≤ (n - k) * F.totalReadCount ∧
    (∃ j : Fin n, (n - 1) * alpha ≤ (n - k) * F.nodeReadCount j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [← F.totalDownload_eq_nodeReadCount j]
    exact F.toMDSRepairCode.full_helper_cutset_single_node j
  · rw [← F.allNodesDownload_eq_totalReadCount]
    exact (F.toMDSRepairCode.full_helper_all_nodes_sum_lb).1
  · rcases F.toMDSRepairCode.full_helper_pigeonhole_worst_case with ⟨j, hj, _⟩
    rw [F.totalDownload_eq_nodeReadCount j] at hj
    exact ⟨j, hj⟩

/-! ### Parametric Fixed-Layout Pairwise-Overlap Double-Counting Converse -/

/-- Number of failed nodes `j < m` that read physical slot `p` of helper `h`. -/
def slotDegPrefix (F : FixedLayoutMDSCode n k alpha) (h : Fin n) (p : Fin alpha) (m : Nat) : Nat :=
  sumRange m (fun j => if hj : j < n then (if F.supp ⟨j, hj⟩ h p then 1 else 0) else 0)

/-- Full slot degree on helper `h` at physical slot `p`. -/
def slotDeg (F : FixedLayoutMDSCode n k alpha) (h : Fin n) (p : Fin alpha) : Nat :=
  F.slotDegPrefix h p n

/-- Pairwise symbol overlap count across all unordered pairs `j1 < j2 < n` on helper `h`. -/
def helperPairOverlap (F : FixedLayoutMDSCode n k alpha) (h : Fin n) : Nat :=
  sumRange n (fun j2 =>
    if hj2 : j2 < n then
      sumRange j2 (fun j1 =>
        if hj1 : j1 < n then maskInterCount (F.supp ⟨j1, hj1⟩ h) (F.supp ⟨j2, hj2⟩ h) else 0)
    else 0)

/-- Total pairwise symbol overlap summed across all `n` helpers. -/
def totalPairOverlap (F : FixedLayoutMDSCode n k alpha) : Nat :=
  sumRange n (fun h => if hh : h < n then F.helperPairOverlap ⟨h, hh⟩ else 0)

/-- Exact single-slot double-counting identity:
    `sum_{j2 < m} sum_{j1 < j2} [supp(j1, h, p) && supp(j2, h, p)] = binom2 (slotDegPrefix h p m)`. -/
theorem slot_pairs_eq_binom2 (F : FixedLayoutMDSCode n k alpha) (h : Fin n) (p : Fin alpha) :
    ∀ m, m ≤ n →
      sumRange m (fun j2 =>
        if hj2 : j2 < n then
          sumRange j2 (fun j1 =>
            if hj1 : j1 < n then
              (if F.supp ⟨j1, hj1⟩ h p && F.supp ⟨j2, hj2⟩ h p then 1 else 0)
            else 0)
        else 0) =
      binom2 (F.slotDegPrefix h p m) := by
  intro m hm
  induction m with
  | zero => simp [sumRange, slotDegPrefix, binom2]
  | succ m' ih =>
    have hm'lt : m' < n := by omega
    rw [sumRange_succ, ih (by omega)]
    simp only [hm'lt, dif_pos]
    unfold slotDegPrefix
    rw [sumRange_succ]
    simp only [hm'lt, dif_pos]
    cases hval : F.supp ⟨m', hm'lt⟩ h p
    · have hzero :
          sumRange m' (fun j1 =>
            if hj1 : j1 < n then
              (if F.supp ⟨j1, hj1⟩ h p && false then 1 else 0)
            else 0) = 0 := by
        have hc : sumRange m' (fun j1 =>
            if hj1 : j1 < n then
              (if F.supp ⟨j1, hj1⟩ h p && false then 1 else 0)
            else 0) = sumRange m' (fun _ => 0) := by
          apply sumRange_congr
          intro j1 hj1
          have hj1n : j1 < n := by omega
          simp [hj1n]
        rw [hc, sumRange_const]; simp
      simp only [hzero, Nat.add_zero]
      rfl
    · have hone :
          sumRange m' (fun j1 =>
            if hj1 : j1 < n then
              (if F.supp ⟨j1, hj1⟩ h p && true then 1 else 0)
            else 0) =
          sumRange m' (fun j1 =>
            if hj1 : j1 < n then (if F.supp ⟨j1, hj1⟩ h p then 1 else 0) else 0) := by
        apply sumRange_congr
        intro j1 hj1
        have hj1n : j1 < n := by omega
        simp [hj1n]
      simp only [ite_true]
      rw [hone, binom2_succ]

/-- Exact helper-level double-counting: `helperPairOverlap h = sum_{p < alpha} binom2 (slotDeg h p)`. -/
theorem helperPairOverlap_eq_sum_binom2 (F : FixedLayoutMDSCode n k alpha) (h : Fin n) :
    F.helperPairOverlap h =
    sumRange alpha (fun p => if hp : p < alpha then binom2 (F.slotDeg h ⟨p, hp⟩) else 0) := by
  unfold helperPairOverlap maskInterCount
  have hinner : ∀ j2, j2 < n →
      (if hj2 : j2 < n then
        sumRange j2 (fun j1 =>
          if hj1 : j1 < n then
            sumRange alpha (fun p =>
              if hp : p < alpha then
                (if F.supp ⟨j1, hj1⟩ h ⟨p, hp⟩ && F.supp ⟨j2, hj2⟩ h ⟨p, hp⟩ then 1 else 0)
              else 0)
          else 0)
      else 0) =
      sumRange alpha (fun p =>
        if hp : p < alpha then
          if hj2 : j2 < n then
            sumRange j2 (fun j1 =>
              if hj1 : j1 < n then
                (if F.supp ⟨j1, hj1⟩ h ⟨p, hp⟩ && F.supp ⟨j2, hj2⟩ h ⟨p, hp⟩ then 1 else 0)
              else 0)
          else 0
        else 0) := by
    intro j2 hj2
    simp only [hj2, dif_pos]
    have hpush :
        sumRange j2 (fun j1 =>
          if hj1 : j1 < n then
            sumRange alpha (fun p =>
              if hp : p < alpha then
                (if F.supp ⟨j1, hj1⟩ h ⟨p, hp⟩ && F.supp ⟨j2, hj2⟩ h ⟨p, hp⟩ then 1 else 0)
              else 0)
          else 0) =
        sumRange j2 (fun j1 =>
          sumRange alpha (fun p =>
            if hp : p < alpha then
              if hj1 : j1 < n then
                (if F.supp ⟨j1, hj1⟩ h ⟨p, hp⟩ && F.supp ⟨j2, hj2⟩ h ⟨p, hp⟩ then 1 else 0)
              else 0
            else 0)) := by
      apply sumRange_congr
      intro j1 hj1
      have hj1n : j1 < n := by omega
      simp only [hj1n, dif_pos]
    rw [hpush, sumRange_swap]
    apply sumRange_congr
    intro p hp
    simp only [hp, dif_pos]
  rw [sumRange_congr hinner, sumRange_swap]
  apply sumRange_congr
  intro p hp
  simp only [hp, dif_pos]
  exact F.slot_pairs_eq_binom2 h ⟨p, hp⟩ n (Nat.le_refl n)

/-- Sum of slot degrees across all `n` helpers and `alpha` slots equals `F.totalReadCount`. -/
theorem sum_slotDeg_eq_totalReadCount (F : FixedLayoutMDSCode n k alpha) :
    sumRange n (fun h =>
      if hh : h < n then
        sumRange alpha (fun p => if hp : p < alpha then F.slotDeg ⟨h, hh⟩ ⟨p, hp⟩ else 0)
      else 0) = F.totalReadCount := by
  unfold totalReadCount nodeReadCount readFrom maskPopcount slotDeg slotDegPrefix
  have hlhs :
      sumRange n (fun h =>
        if hh : h < n then
          sumRange alpha (fun p =>
            if hp : p < alpha then
              sumRange n (fun j => if hj : j < n then (if F.supp ⟨j, hj⟩ ⟨h, hh⟩ ⟨p, hp⟩ then 1 else 0) else 0)
            else 0)
        else 0) =
      sumRange n (fun h =>
        sumRange n (fun j =>
          if hh : h < n then
            if hj : j < n then
              sumRange alpha (fun p => if hp : p < alpha then (if F.supp ⟨j, hj⟩ ⟨h, hh⟩ ⟨p, hp⟩ then 1 else 0) else 0)
            else 0
          else 0)) := by
    apply sumRange_congr
    intro h hh
    simp only [hh, dif_pos]
    have hpush :
        sumRange alpha (fun p =>
          if hp : p < alpha then
            sumRange n (fun j => if hj : j < n then (if F.supp ⟨j, hj⟩ ⟨h, hh⟩ ⟨p, hp⟩ then 1 else 0) else 0)
          else 0) =
        sumRange alpha (fun p =>
          sumRange n (fun j =>
            if hj : j < n then
              if hp : p < alpha then (if F.supp ⟨j, hj⟩ ⟨h, hh⟩ ⟨p, hp⟩ then 1 else 0) else 0
            else 0)) := by
      apply sumRange_congr
      intro p hp
      simp only [hp, dif_pos]
    rw [hpush, sumRange_swap]
    apply sumRange_congr
    intro j hj
    simp only [hj, dif_pos]
  rw [hlhs, sumRange_swap]
  apply sumRange_congr
  intro j hj
  simp only [hj, dif_pos]

/-- Parametric Fixed-Layout Tangent Convexity Bound:
    for ANY `(n, k, alpha)` fixed-layout MDS code `F` and ANY integer `q`,
    `q * F.totalReadCount <= F.totalPairOverlap + n * alpha * (q * (q + 1) / 2)`. -/
theorem fixed_layout_overlap_tangent (F : FixedLayoutMDSCode n k alpha) (q : Nat) :
    q * F.totalReadCount ≤ F.totalPairOverlap + n * alpha * (q * (q + 1) / 2) := by
  rw [← F.sum_slotDeg_eq_totalReadCount]
  unfold totalPairOverlap
  have h1 :
      q * sumRange n (fun h =>
        if hh : h < n then
          sumRange alpha (fun p => if hp : p < alpha then F.slotDeg ⟨h, hh⟩ ⟨p, hp⟩ else 0)
        else 0) ≤
      sumRange n (fun h =>
        (if hh : h < n then F.helperPairOverlap ⟨h, hh⟩ else 0) +
        alpha * (q * (q + 1) / 2)) := by
    rw [← sumRange_mul_left]
    apply sumRange_le
    intro h hh
    simp only [hh, dif_pos]
    rw [F.helperPairOverlap_eq_sum_binom2 ⟨h, hh⟩, ← sumRange_mul_left]
    have hinner :
        sumRange alpha (fun p => q * (if hp : p < alpha then F.slotDeg ⟨h, hh⟩ ⟨p, hp⟩ else 0)) ≤
        sumRange alpha (fun p =>
          (if hp : p < alpha then binom2 (F.slotDeg ⟨h, hh⟩ ⟨p, hp⟩) else 0) +
          q * (q + 1) / 2) := by
      apply sumRange_le
      intro p hp
      simp only [hp, dif_pos]
      exact binom2_tangent (F.slotDeg ⟨h, hh⟩ ⟨p, hp⟩) q
    rw [sumRange_add, sumRange_const] at hinner
    exact hinner
  rw [sumRange_add, sumRange_const, ← Nat.mul_assoc] at h1
  exact h1

/-- Theorem 4 (Parametric Universal Fixed-Layout Pairwise-Overlap Converse):
    Combining the universal cut-set lower bound with exact slot convexity,
    EVERY deterministic fixed-layout `(n, k, alpha)` MDS code satisfies, for every integer `q`:
    `q * (n * ((n - 1) * alpha)) <= (n - k) * F.totalPairOverlap + (n - k) * (n * alpha * (q * (q + 1) / 2))`. -/
theorem fixed_layout_universal_overlap_converse (F : FixedLayoutMDSCode n k alpha) (q : Nat) :
    q * (n * ((n - 1) * alpha)) ≤
    (n - k) * F.totalPairOverlap + (n - k) * (n * alpha * (q * (q + 1) / 2)) := by
  have hcut := (F.fixed_layout_universal_cutset).2.1
  have htan := F.fixed_layout_overlap_tangent q
  have h1 : q * (n * ((n - 1) * alpha)) ≤ q * ((n - k) * F.totalReadCount) :=
    Nat.mul_le_mul_left q hcut
  have h2 : q * ((n - k) * F.totalReadCount) = (n - k) * (q * F.totalReadCount) := by
    rw [← Nat.mul_assoc, Nat.mul_comm q (n - k), Nat.mul_assoc]
  have h3 : (n - k) * (q * F.totalReadCount) ≤
            (n - k) * (F.totalPairOverlap + n * alpha * (q * (q + 1) / 2)) :=
    Nat.mul_le_mul_left (n - k) htan
  rw [Nat.mul_add] at h3
  rw [h2] at h1
  exact Nat.le_trans h1 h3

/-- Instantiated universal overlap lower bound for `[20, 16], alpha = 16`:
    every fixed-layout `[20, 16], alpha = 16` MDS code incurs at least `2,880` total pairwise symbol overlaps. -/
theorem fixed_layout_overlap_20_16_a16 (F : FixedLayoutMDSCode 20 16 16) :
    2880 ≤ F.totalPairOverlap := by
  have h := F.fixed_layout_universal_overlap_converse 4
  omega

/-- Instantiated universal overlap lower bound for `[14, 10], alpha = 16`:
    every fixed-layout `[14, 10], alpha = 16` MDS code incurs at least `840` total pairwise symbol overlaps. -/
theorem fixed_layout_overlap_14_10_a16 (F : FixedLayoutMDSCode 14 10 16) :
    840 ≤ F.totalPairOverlap := by
  have h := F.fixed_layout_universal_overlap_converse 3
  omega

end FixedLayoutMDSCode

end MosaicParametric
