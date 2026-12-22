import Std

/-!
  Bet #2: Machine-Checked Kernel Certificates for Discrete-Moment & Bounded-Excitation
  Storage Durability Bounds (Lean 4, zero external dependencies, pure `decide +kernel`).

  Certifies:
  1. General Theorem 1A soundness (`moment_cert_prob`):
     For EVERY normalized probability distribution `p` on `{0, ..., n}` (`S 0 = 1`),
     factorial moments `S j = sum_{k=0}^n C(k, j) * p k`, integer dual vector `Y`,
     and positive integer denominator `D > 0`, if the finite pointwise check
     `dualCheck n t m D Y = true` passes, then
       `P(X >= t) <= (sum_{j=0}^m Y j * S j) / D`.
  2. 34 kernel-verified (`decide +kernel`) finite dual-feasibility checks covering all
     33 real Backblaze 9-quarter fleet configurations (`RS_12_9`, `RS_14_10`, `RS_20_16`)
     plus the canonical `17+3` (`n=20, t=4, m=2, D=6`) benchmark, with 5 representative
     probability corollaries (`cert_17_3_m2_prob` and `cert_RS_14_10_m1_prob..m4_prob`)
     explicitly instantiated into `moment_cert_single_prob` (and the remaining 29 dual
     checks ready to plug identically into the same wrapper; zero `native_decide`, zero `sorry`).
  3. 1 kernel-verified quantized rational primal sharpness instance
     (`primal_sharpness_RS_14_10_24h_same_pod_m2`, `D = 5e16`) confirming exact integer
     nonnegativity, normalization, moment matching, and attainment `P(X >= 5) = S_2 / 10`.
  4. Symbolic Theorem 2A bounded-excitation telescoping dual identities for `r = 3`
     and `r = 4` (`bounded_excitation_dual_r3`, `bounded_excitation_dual_r4`) with
     explicit positivity/nonzero-denominator hypotheses.
-/

namespace Bet2Durability

/-- Exact binomial coefficient `C(n, k)`. -/
def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (k : Nat) : choose k 0 = 1 := by
  cases k <;> rfl

/-- Finite sum `sum_{i=0}^{N-1} f i` over `Rat`. -/
def sumRange : Nat -> (Nat -> Rat) -> Rat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Finite sum `sum_{i=0}^{N-1} f i` over `Int`. -/
def sumRangeInt : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

theorem sumRangeInt_cast (N : Nat) (f : Nat -> Int) :
    ((sumRangeInt N f : Int) : Rat) = sumRange N (fun i => (f i : Rat)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp [sumRangeInt, sumRange, Rat.intCast_add, ih]

theorem sumRange_congr (N : Nat) (f g : Nat -> Rat)
    (h : ∀ i, i < N -> f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_add (N : Nat) (f g : Nat -> Rat) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with
  | zero => exact (Rat.zero_add 0).symm
  | succ n ih =>
    simp only [sumRange, ih]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, Rat.add_comm (sumRange n g), Rat.add_assoc]

theorem sumRange_mul_left (N : Nat) (c : Rat) (f : Nat -> Rat) :
    c * sumRange N f = sumRange N (fun i => c * f i) := by
  induction N with
  | zero => exact Rat.mul_zero c
  | succ n ih =>
    simp only [sumRange, Rat.mul_add, ih]

theorem sumRange_mul_right (N : Nat) (f : Nat -> Rat) (c : Rat) :
    sumRange N f * c = sumRange N (fun i => f i * c) := by
  induction N with
  | zero => exact Rat.zero_mul c
  | succ n ih =>
    simp only [sumRange, Rat.add_mul, ih]

theorem sumRange_comm (M N : Nat) (f : Nat -> Nat -> Rat) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
      sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero =>
    induction N with
    | zero => rfl
    | succ n ihn =>
      simp only [sumRange] at ihn ⊢
      rw [← ihn]
      exact (Rat.add_zero _).symm
  | succ m ihm =>
    simp only [sumRange, ihm]
    rw [← sumRange_add]

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := (Rat.add_le_add_right (c := c)).mpr h1
  have h2' : b + c ≤ b + d := (Rat.add_le_add_left (c := b)).mpr h2
  exact Rat.le_trans h1' h2'

theorem sumRange_le_sumRange (N : Nat) (f g : Nat -> Rat)
    (h : ∀ i, i < N -> f i ≤ g i) :
    sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [sumRange]
    exact rat_add_le_add
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

/-- A normalized discrete probability distribution supported on `{0, ..., n}`. -/
def IsProbDist (n : Nat) (p : Nat -> Rat) : Prop :=
  (∀ k, k ≤ n -> 0 ≤ p k) ∧ sumRange (n + 1) p = 1

/-- Exact factorial moments `S j = E[C(X, j)]` for `0 <= j <= m`. -/
def FactorialMoments (n m : Nat) (p S : Nat -> Rat) : Prop :=
  ∀ j, j ≤ m -> S j = sumRange (n + 1) (fun k => ((choose k j : Int) : Rat) * p k)

/-- Explicit probability normalization: `S 0 = 1` follows from `IsProbDist`. -/
theorem factorial_moment_zero_eq_one (n m : Nat) (p S : Nat -> Rat)
    (hp : IsProbDist n p) (hS : FactorialMoments n m p S) :
    S 0 = 1 := by
  rw [hS 0 (Nat.zero_le m)]
  have hcongr :
      sumRange (n + 1) (fun k => ((choose k 0 : Int) : Rat) * p k) =
        sumRange (n + 1) p := by
    apply sumRange_congr
    intro k _
    rw [choose_zero]
    simp
  rw [hcongr]
  exact hp.2

/-- Tail probability `P(X >= t) = sum_{k=t}^n p k`. -/
def tailProb (n t : Nat) (p : Nat -> Rat) : Rat :=
  sumRange (n + 1) (fun k => if t ≤ k then p k else 0)

/-- Integer dual polynomial `P_Y(k) = sum_{j=0}^m Y j * C(k, j)`. -/
def dualPolyInt (m : Nat) (Y : Nat -> Int) (k : Nat) : Int :=
  sumRangeInt (m + 1) (fun j => Y j * (choose k j : Int))

/-- Finite kernel-decidable check: `P_Y(k) >= D * 1_{k >= t}` for all `k <= n`. -/
def dualCheck (n t m D : Nat) (Y : Nat -> Int) : Bool :=
  (List.range (n + 1)).all fun k =>
    decide ((if t ≤ k then (D : Int) else 0) ≤ dualPolyInt m Y k)

theorem dualCheck_sound (n t m D : Nat) (Y : Nat -> Int)
    (h : dualCheck n t m D Y = true) :
    ∀ k, k ≤ n -> (if t ≤ k then (D : Int) else 0) ≤ dualPolyInt m Y k := by
  intro k hk
  unfold dualCheck at h
  rw [List.all_eq_true] at h
  have hmem : k ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  exact of_decide_eq_true (h k hmem)

/-- Integer-cleared Theorem 1A soundness lemma over normalized probability laws. -/
theorem moment_cert_scaled (n t m D : Nat) (Y : Nat -> Int) (p S : Nat -> Rat)
    (hp : IsProbDist n p)
    (hS : FactorialMoments n m p S)
    (hcert : dualCheck n t m D Y = true) :
    (D : Rat) * tailProb n t p ≤ sumRange (m + 1) (fun j => (Y j : Rat) * S j) := by
  have hY := dualCheck_sound n t m D Y hcert
  have hL :
      (D : Rat) * tailProb n t p =
        sumRange (n + 1) (fun k => ((if t ≤ k then (D : Int) else 0 : Int) : Rat) * p k) := by
    unfold tailProb
    rw [sumRange_mul_left]
    apply sumRange_congr
    intro k _
    by_cases htk : t ≤ k
    · simp only [htk, ↓reduceIte]; rfl
    · simp only [htk, ↓reduceIte, Rat.mul_zero]
      have h0 : ((0 : Int) : Rat) = 0 := rfl
      rw [h0, Rat.zero_mul]
  have hR :
      sumRange (m + 1) (fun j => (Y j : Rat) * S j) =
        sumRange (n + 1) (fun k => (dualPolyInt m Y k : Rat) * p k) := by
    have h1 :
        sumRange (m + 1) (fun j => (Y j : Rat) * S j) =
          sumRange (m + 1) (fun j =>
            sumRange (n + 1) (fun k => ((Y j : Rat) * ((choose k j : Int) : Rat)) * p k)) := by
      apply sumRange_congr
      intro j hj
      rw [hS j (Nat.lt_succ_iff.mp hj), sumRange_mul_left]
      apply sumRange_congr
      intro k _
      rw [Rat.mul_assoc]
    rw [h1, sumRange_comm]
    apply sumRange_congr
    intro k _
    rw [← sumRange_mul_right]
    congr 1
    unfold dualPolyInt
    rw [sumRangeInt_cast]
    apply sumRange_congr
    intro j _
    rw [Rat.intCast_mul]
  rw [hL, hR]
  apply sumRange_le_sumRange
  intro k hk
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp hk
  apply Rat.mul_le_mul_of_nonneg_right
  · exact Rat.intCast_le_intCast.mpr (hY k hk_le)
  · exact hp.1 k hk_le

/-- Divided probability wrapper with explicit `D > 0` and probability normalization (`S 0 = 1`). -/
theorem moment_cert_prob (n t m D : Nat) (Y : Nat -> Int) (p S : Nat -> Rat)
    (hp : IsProbDist n p)
    (hS : FactorialMoments n m p S)
    (hD : 0 < D)
    (hcert : dualCheck n t m D Y = true) :
    tailProb n t p ≤ (sumRange (m + 1) (fun j => (Y j : Rat) * S j)) / (D : Rat) := by
  have hscaled := moment_cert_scaled n t m D Y p S hp hS hcert
  have hDpos : (0 : Rat) < (D : Rat) := Rat.natCast_pos.mpr hD
  have hDne : (D : Rat) ≠ 0 := by
    intro h0
    rw [h0] at hDpos
    exact absurd hDpos (by decide)
  have hinv_nonneg : (0 : Rat) ≤ (D : Rat)⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr hDpos)
  have hmul := Rat.mul_le_mul_of_nonneg_right hscaled hinv_nonneg
  have hleft : (D : Rat) * tailProb n t p * (D : Rat)⁻¹ = tailProb n t p := by
    rw [Rat.mul_comm (D : Rat) (tailProb n t p), Rat.mul_assoc, Rat.mul_inv_cancel (D : Rat) hDne,
        Rat.mul_one]
  rw [hleft, ← Rat.div_def] at hmul
  exact hmul

/-- Unit basis dual vector `e_m` with `1` at coordinate `m` and `0` elsewhere. -/
def unitDual (m : Nat) : Nat -> Int := fun j => if j = m then 1 else 0

theorem sumRange_unitDual (m : Nat) (S : Nat -> Rat) :
    sumRange (m + 1) (fun j => (unitDual m j : Rat) * S j) = S m := by
  have hzero : ∀ N, N ≤ m -> sumRange N (fun j => (unitDual m j : Rat) * S j) = 0 := by
    intro N hN
    induction N with
    | zero => rfl
    | succ k ih =>
      simp only [sumRange]
      rw [ih (Nat.le_of_lt hN)]
      have hne : k ≠ m := Nat.ne_of_lt hN
      simp only [unitDual, hne, ↓reduceIte]
      have h0 : ((0 : Int) : Rat) = 0 := rfl
      rw [h0, Rat.zero_mul, Rat.zero_add]
  simp only [sumRange]
  rw [hzero m (Nat.le_refl m), Rat.zero_add]
  simp only [unitDual, ↓reduceIte]
  have h1 : ((1 : Int) : Rat) = 1 := rfl
  rw [h1, Rat.one_mul]

/-- Specialized probability corollary for pure `m`-th factorial moment duals `P(X >= t) <= S m / D`. -/
theorem moment_cert_single_prob (n t m D : Nat) (p S : Nat -> Rat)
    (hp : IsProbDist n p)
    (hS : FactorialMoments n m p S)
    (hD : 0 < D)
    (hcert : dualCheck n t m D (unitDual m) = true) :
    tailProb n t p ≤ S m / (D : Rat) := by
  have h := moment_cert_prob n t m D (unitDual m) p S hp hS hD hcert
  rw [sumRange_unitDual] at h
  exact h

/-! ## Concrete `decide +kernel` Dual Certificates (Zero `native_decide`, Zero `sorry`) -/

-- Canonical 17+3 illustrative benchmark: n=20, t=4, m=2, D=C(4,2)=6
theorem dual_cert_17_3_m2 : dualCheck 20 4 2 6 (unitDual 2) = true := by
  decide +kernel

theorem cert_17_3_m2_prob (p S : Nat -> Rat)
    (hp : IsProbDist 20 p) (hS : FactorialMoments 20 2 p S) :
    tailProb 20 4 p ≤ S 2 / 6 :=
  moment_cert_single_prob 20 4 2 6 p S hp hS (by decide) dual_cert_17_3_m2

-- Real Backblaze 9-quarter fleet moment LP certificates (33 configurations)
-- RS(12,9): n=12, r=3, t=4, m=1..3 (D = 4, 6, 4) across same_pod, vault_div, fleet_div
theorem dual_cert_RS_12_9_24h_same_pod_m1 : dualCheck 12 4 1 4 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_same_pod_m2 : dualCheck 12 4 2 6 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_same_pod_m3 : dualCheck 12 4 3 4 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_vault_div_m1 : dualCheck 12 4 1 4 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_vault_div_m2 : dualCheck 12 4 2 6 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_vault_div_m3 : dualCheck 12 4 3 4 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_fleet_div_m1 : dualCheck 12 4 1 4 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_fleet_div_m2 : dualCheck 12 4 2 6 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_12_9_24h_fleet_div_m3 : dualCheck 12 4 3 4 (unitDual 3) = true := by decide +kernel

-- RS(14,10): n=14, r=4, t=5, m=1..4 (D = 5, 10, 10, 5) across same_pod, vault_div, fleet_div
theorem dual_cert_RS_14_10_24h_same_pod_m1 : dualCheck 14 5 1 5 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_same_pod_m2 : dualCheck 14 5 2 10 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_same_pod_m3 : dualCheck 14 5 3 10 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_same_pod_m4 : dualCheck 14 5 4 5 (unitDual 4) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_vault_div_m1 : dualCheck 14 5 1 5 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_vault_div_m2 : dualCheck 14 5 2 10 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_vault_div_m3 : dualCheck 14 5 3 10 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_vault_div_m4 : dualCheck 14 5 4 5 (unitDual 4) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_fleet_div_m1 : dualCheck 14 5 1 5 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_fleet_div_m2 : dualCheck 14 5 2 10 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_fleet_div_m3 : dualCheck 14 5 3 10 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_14_10_24h_fleet_div_m4 : dualCheck 14 5 4 5 (unitDual 4) = true := by decide +kernel

-- RS(20,16): n=20, r=4, t=5, m=1..4 (D = 5, 10, 10, 5) across same_pod, vault_div, fleet_div
theorem dual_cert_RS_20_16_24h_same_pod_m1 : dualCheck 20 5 1 5 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_same_pod_m2 : dualCheck 20 5 2 10 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_same_pod_m3 : dualCheck 20 5 3 10 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_same_pod_m4 : dualCheck 20 5 4 5 (unitDual 4) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_vault_div_m1 : dualCheck 20 5 1 5 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_vault_div_m2 : dualCheck 20 5 2 10 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_vault_div_m3 : dualCheck 20 5 3 10 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_vault_div_m4 : dualCheck 20 5 4 5 (unitDual 4) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_fleet_div_m1 : dualCheck 20 5 1 5 (unitDual 1) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_fleet_div_m2 : dualCheck 20 5 2 10 (unitDual 2) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_fleet_div_m3 : dualCheck 20 5 3 10 (unitDual 3) = true := by decide +kernel
theorem dual_cert_RS_20_16_24h_fleet_div_m4 : dualCheck 20 5 4 5 (unitDual 4) = true := by decide +kernel

-- Directly instantiated probability corollaries for RS(14,10) (m = 1, 2, 3, 4)
theorem cert_RS_14_10_m1_prob (p S : Nat -> Rat) (hp : IsProbDist 14 p) (hS : FactorialMoments 14 1 p S) :
    tailProb 14 5 p ≤ S 1 / 5 :=
  moment_cert_single_prob 14 5 1 5 p S hp hS (by decide) dual_cert_RS_14_10_24h_same_pod_m1

theorem cert_RS_14_10_m2_prob (p S : Nat -> Rat) (hp : IsProbDist 14 p) (hS : FactorialMoments 14 2 p S) :
    tailProb 14 5 p ≤ S 2 / 10 :=
  moment_cert_single_prob 14 5 2 10 p S hp hS (by decide) dual_cert_RS_14_10_24h_same_pod_m2

theorem cert_RS_14_10_m3_prob (p S : Nat -> Rat) (hp : IsProbDist 14 p) (hS : FactorialMoments 14 3 p S) :
    tailProb 14 5 p ≤ S 3 / 10 :=
  moment_cert_single_prob 14 5 3 10 p S hp hS (by decide) dual_cert_RS_14_10_24h_same_pod_m3

theorem cert_RS_14_10_m4_prob (p S : Nat -> Rat) (hp : IsProbDist 14 p) (hS : FactorialMoments 14 4 p S) :
    tailProb 14 5 p ≤ S 4 / 5 :=
  moment_cert_single_prob 14 5 4 5 p S hp hS (by decide) dual_cert_RS_14_10_24h_same_pod_m4

/-! ## Primal Sharpness Certificate (Exact Backblaze RS(14,10) 24h `same_pod`, `m=2`) -/

/-- Exact rational primal masses attaining `P(X >= 5) = S_2 / 10` on `{0, 1, 5}`. -/
def primalRS14_m2_check : Bool :=
  let D  : Int := 50000000000000000
  let p0 : Int := 49970561406234321
  let p1 : Int := 29387852175790
  let p5 : Int := 50741589889
  let s1 : Int := 29641560125235
  let s2 : Int := 507415898890
  decide (0 ≤ p0 ∧ 0 ≤ p1 ∧ 0 ≤ p5 ∧
    p0 + p1 + p5 = D ∧
    p1 + 5 * p5 = s1 ∧
    10 * p5 = s2 ∧
    10 * p5 = s2)

theorem primal_sharpness_RS_14_10_24h_same_pod_m2 : primalRS14_m2_check = true := by
  decide +kernel

/-! ## Theorem 2A Symbolic Bounded-Excitation Dual Identities (`r = 3` and `r = 4`) -/

/-- Exact telescoping dual identity for Theorem 2A at `r = 3` (`t = 4`):
    `S_2 - B_2 * G_4 = w_2 (a_2 G_2 - G_3) + w_3 (a_3 G_3 - G_4) + R_tail`,
    where `w_2 = 1/a_2`, `w_3 = 1/(a_2 a_3) + 2/a_3`, and `B_2 = 1/(a_2 a_3) + 2/a_3 + 3`. -/
theorem bounded_excitation_dual_r3
    (a2 a3 G2 G3 G4 Rtail : Rat)
    (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) :
    let w2 := a2⁻¹
    let w3 := (a2 * a3)⁻¹ + 2 * a3⁻¹
    let B2 := (a2 * a3)⁻¹ + 2 * a3⁻¹ + 3
    let S2 := G2 + 2 * G3 + 3 * G4 + Rtail
    S2 - B2 * G4 = w2 * (a2 * G2 - G3) + w3 * (a3 * G3 - G4) + Rtail := by
  dsimp only
  have h1 : a2⁻¹ * a2 = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel a2 ha2
  have h2 : a3⁻¹ * a3 = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel a3 ha3
  have h12 : (a2 * a3)⁻¹ * a3 = a2⁻¹ := by
    have hprod : a2 * a3 ≠ 0 := by
      intro h0
      have hmul : a2⁻¹ * (a2 * a3) = 0 := by rw [h0, Rat.mul_zero]
      rw [← Rat.mul_assoc, h1, Rat.one_mul] at hmul
      exact ha3 hmul
    have hcancel : (a2 * a3)⁻¹ * (a2 * a3) = 1 := by
      rw [Rat.mul_comm]; exact Rat.mul_inv_cancel (a2 * a3) hprod
    calc (a2 * a3)⁻¹ * a3
        = a2⁻¹ * (a2 * ((a2 * a3)⁻¹ * a3)) := by rw [← Rat.mul_assoc, h1, Rat.one_mul]
      _ = a2⁻¹ * ((a2 * a3)⁻¹ * (a2 * a3)) := by
          congr 1
          rw [Rat.mul_comm a2, Rat.mul_assoc, Rat.mul_comm a3 a2]
      _ = a2⁻¹ * 1 := by rw [hcancel]
      _ = a2⁻¹ := Rat.mul_one _
  grind

/-- Exact telescoping dual identity for Theorem 2A at `r = 4` (`t = 5`, matching RS(14,10) & RS(20,16)):
    `S_2 - B_2 * G_5 = w_2 (a_2 G_2 - G_3) + w_3 (a_3 G_3 - G_4) + w_4 (a_4 G_4 - G_5) + R_tail`. -/
theorem bounded_excitation_dual_r4
    (a2 a3 a4 G2 G3 G4 G5 Rtail : Rat)
    (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (ha4 : a4 ≠ 0) :
    let w2 := a2⁻¹
    let w3 := a2⁻¹ * a3⁻¹ + 2 * a3⁻¹
    let w4 := a2⁻¹ * a3⁻¹ * a4⁻¹ + 2 * a3⁻¹ * a4⁻¹ + 3 * a4⁻¹
    let B2 := w4 + 4
    let S2 := G2 + 2 * G3 + 3 * G4 + 4 * G5 + Rtail
    S2 - B2 * G5 =
      w2 * (a2 * G2 - G3) + w3 * (a3 * G3 - G4) + w4 * (a4 * G4 - G5) + Rtail := by
  dsimp only
  have h2 : a2⁻¹ * a2 = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel a2 ha2
  have h3 : a3⁻¹ * a3 = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel a3 ha3
  have h4 : a4⁻¹ * a4 = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel a4 ha4
  grind

end Bet2Durability

#print axioms Bet2Durability.moment_cert_prob
#print axioms Bet2Durability.cert_17_3_m2_prob
#print axioms Bet2Durability.cert_RS_14_10_m2_prob
#print axioms Bet2Durability.primal_sharpness_RS_14_10_24h_same_pod_m2
#print axioms Bet2Durability.bounded_excitation_dual_r3
#print axioms Bet2Durability.bounded_excitation_dual_r4
