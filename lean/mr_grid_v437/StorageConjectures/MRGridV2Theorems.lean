/-
  StorageConjectures/MRGridV2Theorems.lean
  Standalone Pure-Kernel Lean 4 Formalization of Paper 1 v2 Verified Theorems:

    Part 1 -- Theorem A (Second-Moment Cauchy-Schwarz Algebraic Core for Unrestricted
             T_{3 x n}(1, 1, 2), Any Characteristic):
      • Self-contained discrete Cauchy-Schwarz inequality over Int and Nat (List & Fin).
      • Exact polynomial rearrangement:
          2 * M^2 <= q^2 * (q - 2n + 1) + (2q + 3n - 6) * M - n * (q - 2n + 1).
      • End-to-end multiplicity theorem & shifted-quartic universal bounds:
          q = 4096 => n <= 566 (hence n = 609 fails, proving n <= 608 vs linear 1025),
          q = 1024 => n <= 194, q = 256 => n <= 66, q = 128 => n <= 39.

    Part 2 -- Cycle-Bisection Tensor Theorem (Claim 1 Sufficiency Core + U_4, U_6, U_8):
      • Pure-kernel tensor cycle-sum sufficiency: any F_2-linear functional crossing a
        cycle at exactly two indices s != t forces x_s = x_t on any zero-sum cycle,
        contradicting column-label injectivity.
      • Direct kernel `decide` verification of U_4 = [0,1,2,3] (m=4, k=2) on all simple
        cycles of lengths 2, 3, 4.
      • Full structural proof (zero brute force, zero `native_decide`) of cycle-bisection
        for U_8 = [0,1,2,3,4,5,8,9] (m=8, k=4), yielding U_6 (m=6, k=3) and U_4 (m=4, k=2)
        as immediate corollaries, plus end-to-end MR rank-1 cycle non-vanishing theorems.

    Part 3 -- Even-h Moore-Tower Packing Injection (Theorem E, h = 2t):
      • Self-contained finite pigeonhole/injection cardinality bound on Fin A -> Fin B.
      • Exact 3-color support/XOR parity-class & cycle-rank theorem: two distinct
        non-monochromatic (t+1)-colored supports in the same parity class XOR to a
        nonempty Eulerian subgraph with 1 <= w <= 2t + 2 and beta_1 <= 2t = h
        (if w = 2t + 2 then mixed-colored so beta_1 = w - 2 = 2t;
         if w <= 2t + 1 then beta_1 <= w - 1 <= 2t).
      • Packing bound 4 * q >= (3^(t+1) - 3) * C(n, t+1) and explicit h = 2, 4, 6 bounds.

    Part 4 -- Elementary Additive-Energy Finite TCSF Upper Bound (Remark F):
      • Exact integer/natural algebra step:
          3N(Q-N) + 3N^2(N-1)^2 <= (3N^2 + N^2(N-1))(Q-N)  ==>  4N^2 <= Q(N+3).
      • End-to-end Cauchy-Schwarz energy bridge.
      • Universal Q = 4k bound N <= k + 2 and concrete corollaries:
          Q = 128 => N <= 34 (t(7) <= 34), Q = 256 => N <= 66 (t(8) <= 66).

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide` -- pure kernel Lean 4!
-/

namespace StorageConjectures.MRGridV2

-- ============================================================================
-- Small Pure-Kernel Helpers (Zero Mathlib Dependencies)
-- ============================================================================

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | n + 2 => omega

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | n + 4 => omega

private theorem fin6_cases (x : Fin 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | n + 6 => omega

private theorem fin8_cases (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | n + 8 => omega

private theorem fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  have := i.isLt
  omega

private theorem list_card_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, B, hnd, hsub => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hxB : x ∈ B := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ B.erase x := by
      intro y hy
      have hyx : y ≠ x := by
        intro e
        subst e
        exact hx_not hy
      exact (List.mem_erase_of_ne hyx).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hle := list_card_le_of_nodup_subset xs (B.erase x) hnd_xs hsub'
    have her : (B.erase x).length = B.length - 1 := List.length_erase_of_mem hxB
    have hpos : 0 < B.length := List.length_pos_of_mem hxB
    simp only [List.length_cons]
    omega

private theorem list_nodup_map_inj_on {α β : Type} (f : α → β) :
    ∀ (L : List α), L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have hyx := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
      subst hyx
      exact hx_not hy
    · exact list_nodup_map_inj_on f xs hnd_xs (fun a ha b hb h =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)

-- ============================================================================
-- Part 1: Discrete Cauchy-Schwarz & Theorem A (Unrestricted T_{3 x n}(1, 1, 2))
-- ============================================================================

section TheoremA

/-- Finite sum over a List of values in Int. -/
def listSumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + listSumInt xs f

/-- Finite sum over a List of values in Nat. -/
def listSumNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + listSumNat xs f

/-- Finite sum over `Fin k` in Int. -/
def sumFinInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

/-- Finite sum over `Fin k` in Nat. -/
def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFinNat (fun i => f i.castSucc) + f (Fin.last _)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem listSumInt_nonneg {α : Type} (L : List α) (f : α → Int)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ listSumInt L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    unfold listSumInt
    have hx := hf x
    omega

private theorem listSumInt_sq_diff {α : Type} (L : List α) (a : Int) (m : α → Int) :
    listSumInt L (fun x => (a - m x) * (a - m x)) =
      (L.length : Int) * (a * a) - 2 * a * listSumInt L m +
      listSumInt L (fun x => m x * m x) := by
  induction L with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    unfold listSumInt
    dsimp only
    rw [ih]
    have hlen : ((x :: xs).length : Int) = (xs.length : Int) + 1 := by simp
    rw [hlen]
    grind

/-- Discrete Cauchy-Schwarz Inequality over `List α` in `Int` (Pure Kernel). -/
theorem cauchy_schwarz_list_int {α : Type} (L : List α) (m : α → Int) :
    listSumInt L m * listSumInt L m ≤
      (L.length : Int) * listSumInt L (fun x => m x * m x) := by
  induction L with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    unfold listSumInt
    dsimp only
    have hdiff_nn : 0 ≤ listSumInt xs (fun y => (m x - m y) * (m x - m y)) :=
      listSumInt_nonneg xs _ (fun y => int_sq_nonneg (m x - m y))
    have hdiff_eq := listSumInt_sq_diff xs (m x) m
    have hlen : ((x :: xs).length : Int) = (xs.length : Int) + 1 := by simp
    rw [hlen]
    grind

private theorem listSumNat_toInt {α : Type} (L : List α) (m : α → Nat) :
    (listSumNat L m : Int) = listSumInt L (fun x => (m x : Int)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold listSumNat listSumInt
    dsimp only
    rw [Int.natCast_add, ih]

/-- Discrete Cauchy-Schwarz Inequality over `List α` in `Nat` (Pure Kernel). -/
theorem cauchy_schwarz_list_nat {α : Type} (L : List α) (m : α → Nat) :
    listSumNat L m * listSumNat L m ≤
      L.length * listSumNat L (fun x => m x * m x) := by
  have h := cauchy_schwarz_list_int L (fun x => (m x : Int))
  have hL : listSumInt L (fun x => (m x : Int)) = (listSumNat L m : Int) :=
    (listSumNat_toInt L m).symm
  have hR : listSumInt L (fun x => (m x : Int) * (m x : Int)) =
      (listSumNat L (fun x => m x * m x) : Int) := by
    rw [listSumNat_toInt]
    rfl
  rw [hL, hR] at h
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using h)

private theorem sumFinInt_nonneg {k : Nat} (f : Fin k → Int)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ sumFinInt f := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold sumFinInt
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last k)
    omega

private theorem sumFinInt_sq_diff {k : Nat} (a : Int) (m : Fin k → Int) :
    sumFinInt (fun i => (a - m i) * (a - m i)) =
      (k : Int) * (a * a) - 2 * a * sumFinInt m +
      sumFinInt (fun i => m i * m i) := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih =>
    unfold sumFinInt
    dsimp only
    rw [ih (fun i => m i.castSucc)]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk]
    grind

/-- Discrete Cauchy-Schwarz Inequality over `Fin k` in `Int` (Pure Kernel). -/
theorem cauchy_schwarz_fin_int {k : Nat} (m : Fin k → Int) :
    sumFinInt m * sumFinInt m ≤
      (k : Int) * sumFinInt (fun i => m i * m i) := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih =>
    unfold sumFinInt
    dsimp only
    have hih := ih (fun i => m i.castSucc)
    have hdiff_nn : 0 ≤ sumFinInt (fun i : Fin k => (m (Fin.last k) - m i.castSucc) *
        (m (Fin.last k) - m i.castSucc)) :=
      sumFinInt_nonneg _ (fun i => int_sq_nonneg _)
    have hdiff_eq := sumFinInt_sq_diff (m (Fin.last k)) (fun i : Fin k => m i.castSucc)
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk]
    grind

private theorem sumFinNat_toInt {k : Nat} (m : Fin k → Nat) :
    (sumFinNat m : Int) = sumFinInt (fun i => (m i : Int)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumFinNat sumFinInt
    dsimp only
    rw [Int.natCast_add, ih]

/-- Discrete Cauchy-Schwarz Inequality over `Fin k` in `Nat` (Pure Kernel). -/
theorem cauchy_schwarz_fin_nat {k : Nat} (m : Fin k → Nat) :
    sumFinNat m * sumFinNat m ≤
      k * sumFinNat (fun i => m i * m i) := by
  have h := cauchy_schwarz_fin_int (fun i => (m i : Int))
  have hL : sumFinInt (fun i => (m i : Int)) = (sumFinNat m : Int) :=
    (sumFinNat_toInt m).symm
  have hR : sumFinInt (fun i => (m i : Int) * (m i : Int)) =
      (sumFinNat (fun i => m i * m i) : Int) := by
    rw [sumFinNat_toInt]
    rfl
  rw [hL, hR] at h
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using h)

private theorem theorem_A_poly_identity (q n M : Int) :
    (q * q - 2 * M - n) * (M * M + (q - 2 * n + 1) * M) - ((q - 2) * M) * ((q - 2) * M) =
      M * (q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M - n * (q - 2 * n + 1) - 2 * M * M) := by
  grind

/-- Theorem A (Second-Moment Cauchy-Schwarz Algebraic Core for Unrestricted T_{3 x n}(1, 1, 2),
    Any Characteristic -- Pure Kernel):
    From `Ucard + 2*M + n <= q^2`, `S1 = (q - 2)*M`, `S2 <= M^2 + (q - 2n + 1)*M`,
    and Cauchy-Schwarz `S1^2 <= Ucard * S2`, proves:
      `2 * M^2 <= q^2 * (q - 2*n + 1) + (2*q + 3*n - 6) * M - n * (q - 2*n + 1)`. -/
theorem theorem_A_algebraic_core (q n M Ucard S1 S2 : Int)
    (hM : M ≥ 1) (_hn : n ≥ 2) (_hq : q ≥ 2)
    (hU_nn : Ucard ≥ 0) (hS2_nn : S2 ≥ 0)
    (hU : Ucard + 2 * M + n ≤ q * q)
    (hS1 : S1 = (q - 2) * M)
    (hS2 : S2 ≤ M * M + (q - 2 * n + 1) * M)
    (hCS : S1 * S1 ≤ Ucard * S2) :
    2 * M * M ≤ q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M - n * (q - 2 * n + 1) := by
  have hU_le : Ucard ≤ q * q - 2 * M - n := by omega
  have hB_nn : 0 ≤ q * q - 2 * M - n := by omega
  have hstep1 : Ucard * S2 ≤ (q * q - 2 * M - n) * S2 :=
    Int.mul_le_mul_of_nonneg_right hU_le hS2_nn
  have hstep2 : (q * q - 2 * M - n) * S2 ≤
      (q * q - 2 * M - n) * (M * M + (q - 2 * n + 1) * M) :=
    Int.mul_le_mul_of_nonneg_left hS2 hB_nn
  have hcomb : ((q - 2) * M) * ((q - 2) * M) ≤
      (q * q - 2 * M - n) * (M * M + (q - 2 * n + 1) * M) := by
    rw [← hS1]
    exact Int.le_trans hCS (Int.le_trans hstep1 hstep2)
  have hdiff_nn : 0 ≤ (q * q - 2 * M - n) * (M * M + (q - 2 * n + 1) * M) -
      ((q - 2) * M) * ((q - 2) * M) := by omega
  rw [theorem_A_poly_identity q n M] at hdiff_nn
  have hM_pos : 0 < M := by omega
  have hfactor : 0 ≤ q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M -
      n * (q - 2 * n + 1) - 2 * M * M := by
    by_cases hge : 0 ≤ q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M -
        n * (q - 2 * n + 1) - 2 * M * M
    · exact hge
    · have h1 : M * (-(q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M -
          n * (q - 2 * n + 1) - 2 * M * M)) > 0 :=
        Int.mul_pos hM_pos (by omega)
      rw [Int.mul_neg] at h1
      omega
  omega

/-- End-to-End Theorem A from an explicit multiplicity function `m : Fin Ucard -> Nat`,
    combining `cauchy_schwarz_fin_nat` with `theorem_A_algebraic_core`. -/
theorem theorem_A_from_multiplicity (q n M Ucard : Nat) (m : Fin Ucard → Nat)
    (hM : M ≥ 1) (hn : n ≥ 2) (hq : q ≥ 2)
    (hU : Ucard + 2 * M + n ≤ q * q)
    (hS1 : (sumFinNat m : Int) = ((q : Int) - 2) * (M : Int))
    (hS2 : (sumFinNat (fun i => m i * m i) : Int) ≤
      (M : Int) * (M : Int) + ((q : Int) - 2 * (n : Int) + 1) * (M : Int)) :
    2 * (M : Int) * (M : Int) ≤
      (q : Int) * (q : Int) * ((q : Int) - 2 * (n : Int) + 1) +
      (2 * (q : Int) + 3 * (n : Int) - 6) * (M : Int) -
      (n : Int) * ((q : Int) - 2 * (n : Int) + 1) := by
  have hCS_nat := cauchy_schwarz_fin_nat m
  have hCS_int : (sumFinNat m : Int) * (sumFinNat m : Int) ≤
      (Ucard : Int) * (sumFinNat (fun i => m i * m i) : Int) := by
    have := Int.ofNat_le.mpr hCS_nat
    simpa [Int.natCast_mul] using this
  have hU_int : (Ucard : Int) + 2 * (M : Int) + (n : Int) ≤ (q : Int) * (q : Int) := by
    have := Int.ofNat_le.mpr hU
    simpa [Int.natCast_add, Int.natCast_mul] using this
  exact theorem_A_algebraic_core (q : Int) (n : Int) (M : Int) (Ucard : Int)
    (sumFinNat m : Int) (sumFinNat (fun i => m i * m i) : Int)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hU_int hS1 hS2 hCS_int

/-- Exact Theorem A inequality predicate for pair `(q, n)` with `M = C(n, 2)` (`2*M = n*(n-1)`). -/
def TheoremABound (q n M : Int) : Prop :=
  2 * M * M ≤ q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M - n * (q - 2 * n + 1)

/-- Exact quartic polynomial `P_q(n) = 2 * (LHS - RHS)` when `2 * M = n * (n - 1)`. -/
def theoremAQuartic (q n : Int) : Int :=
  n * n * n * n - 5 * n * n * n + (6 - 2 * q) * n * n + (4 * q * q + 4 * q - 4) * n -
    2 * q * q * q - 2 * q * q

private theorem theoremA_twice_gap_eq_quartic (q n M : Int) (h2M : 2 * M = n * (n - 1)) :
    2 * (2 * M * M - (q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M - n * (q - 2 * n + 1))) =
      theoremAQuartic q n := by
  unfold theoremAQuartic
  grind

private theorem theoremAQuartic_taylor (q n0 d : Int) :
    theoremAQuartic q (n0 + d) =
      theoremAQuartic q n0 +
      (4 * n0 * n0 * n0 - 15 * n0 * n0 + 2 * (6 - 2 * q) * n0 + (4 * q * q + 4 * q - 4)) * d +
      (6 * n0 * n0 - 15 * n0 + (6 - 2 * q)) * (d * d) +
      (4 * n0 - 5) * (d * d * d) +
      d * d * d * d := by
  unfold theoremAQuartic
  grind

/-- Universal shifted-quartic criterion: if all Taylor coefficients of `theoremAQuartic q`
    at `n0` are non-negative with `theoremAQuartic q n0 > 0`, then Theorem A's inequality
    fails for EVERY `n >= n0` (with `2 * M = n * (n - 1)`). -/
theorem theorem_A_quartic_violation (q n0 n M : Int)
    (h2M : 2 * M = n * (n - 1))
    (hn : n ≥ n0)
    (ht0 : theoremAQuartic q n0 > 0)
    (ht1 : 4 * n0 * n0 * n0 - 15 * n0 * n0 + 2 * (6 - 2 * q) * n0 + (4 * q * q + 4 * q - 4) ≥ 0)
    (ht2 : 6 * n0 * n0 - 15 * n0 + (6 - 2 * q) ≥ 0)
    (ht3 : 4 * n0 - 5 ≥ 0) :
    ¬ TheoremABound q n M := by
  intro hbound
  unfold TheoremABound at hbound
  have hgap_le : 2 * (2 * M * M - (q * q * (q - 2 * n + 1) + (2 * q + 3 * n - 6) * M -
      n * (q - 2 * n + 1))) ≤ 0 := by omega
  rw [theoremA_twice_gap_eq_quartic q n M h2M] at hgap_le
  let d : Int := n - n0
  have hd_nn : 0 ≤ d := by omega
  have hn_eq : n = n0 + d := by omega
  rw [hn_eq, theoremAQuartic_taylor q n0 d] at hgap_le
  have hd2_nn : 0 ≤ d * d := Int.mul_nonneg hd_nn hd_nn
  have hd3_nn : 0 ≤ d * d * d := Int.mul_nonneg hd2_nn hd_nn
  have hd4_nn : 0 ≤ d * d * d * d := Int.mul_nonneg hd3_nn hd_nn
  have p1 : 0 ≤ (4 * n0 * n0 * n0 - 15 * n0 * n0 + 2 * (6 - 2 * q) * n0 +
      (4 * q * q + 4 * q - 4)) * d := Int.mul_nonneg ht1 hd_nn
  have p2 : 0 ≤ (6 * n0 * n0 - 15 * n0 + (6 - 2 * q)) * (d * d) := Int.mul_nonneg ht2 hd2_nn
  have p3 : 0 ≤ (4 * n0 - 5) * (d * d * d) := Int.mul_nonneg ht3 hd3_nn
  omega

/-- Concrete Corollary A.1: At `q = 4096, n = 609` (`M = C(609, 2) = 185136`),
    Theorem A's inequality FAILS (`68,550,676,992 > 50,153,618,321`). -/
theorem theorem_A_gf4096_n609_fails :
    ¬ TheoremABound 4096 609 185136 := by
  unfold TheoremABound
  omega

/-- Concrete Corollary A.2: Over `GF(4096)`, Theorem A forces `n <= 566` (hence `n <= 608`),
    strictly beating the linear `4n - 6 <= 4096` bound which allows `n = 1025`! -/
theorem theorem_A_gf4096_bound (n M : Int)
    (h2M : 2 * M = n * (n - 1))
    (hbound : TheoremABound 4096 n M) :
    n ≤ 566 ∧ n ≤ 608 := by
  have h566 : n ≤ 566 := by
    by_cases hle : n ≤ 566
    · exact hle
    · exact False.elim (theorem_A_quartic_violation 4096 567 n M h2M (by omega)
        (by unfold theoremAQuartic; omega) (by omega) (by omega) (by omega) hbound)
  exact ⟨h566, by omega⟩

/-- Concrete Corollary A.3: Over `GF(1024)`, Theorem A forces `n <= 194`. -/
theorem theorem_A_gf1024_bound (n M : Int)
    (h2M : 2 * M = n * (n - 1))
    (hbound : TheoremABound 1024 n M) :
    n ≤ 194 := by
  by_cases hle : n ≤ 194
  · exact hle
  · exact False.elim (theorem_A_quartic_violation 1024 195 n M h2M (by omega)
      (by unfold theoremAQuartic; omega) (by omega) (by omega) (by omega) hbound)

/-- Concrete Corollary A.4: Over `GF(256)`, Theorem A forces `n <= 66`. -/
theorem theorem_A_gf256_bound (n M : Int)
    (h2M : 2 * M = n * (n - 1))
    (hbound : TheoremABound 256 n M) :
    n ≤ 66 := by
  by_cases hle : n ≤ 66
  · exact hle
  · exact False.elim (theorem_A_quartic_violation 256 67 n M h2M (by omega)
      (by unfold theoremAQuartic; omega) (by omega) (by omega) (by omega) hbound)

/-- Concrete Corollary A.5: Over `GF(128)`, Theorem A forces `n <= 39`. -/
theorem theorem_A_gf128_bound (n M : Int)
    (h2M : 2 * M = n * (n - 1))
    (hbound : TheoremABound 128 n M) :
    n ≤ 39 := by
  by_cases hle : n ≤ 39
  · exact hle
  · exact False.elim (theorem_A_quartic_violation 128 40 n M h2M (by omega)
      (by unfold theoremAQuartic; omega) (by omega) (by omega) (by omega) hbound)

end TheoremA

-- ============================================================================
-- Part 2: Cycle-Bisection Tensor Theorem (Claim 1 Core + U_4, U_6, U_8)
-- ============================================================================

section CycleBisection

/-- Finite XOR sum over `Fin n` in `Bool`. -/
def xorFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (xorFin (fun i => f i.castSucc)) (f (Fin.last _))

private theorem xorFin_false {n : Nat} : xorFin (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorFin
    rw [ih]
    rfl

private theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin f = xorFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorFin
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem xorFin_xor {n : Nat} (f g : Fin n → Bool) :
    xorFin (fun i => xor (f i) (g i)) = xor (xorFin f) (xorFin g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorFin
    dsimp only
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases xorFin (fun i => f i.castSucc) <;>
    cases xorFin (fun i => g i.castSucc) <;>
    cases f (Fin.last n) <;>
    cases g (Fin.last n) <;> decide

private theorem xorFin_single {n : Nat} (s : Fin n) (f : Fin n → Bool)
    (h : ∀ i, i ≠ s → f i = false) :
    xorFin f = f s := by
  induction n with
  | zero => exact Fin.elim0 s
  | succ n ih =>
    unfold xorFin
    revert h
    refine Fin.lastCases ?_ ?_ s
    · intro h
      have hzero : xorFin (fun i : Fin n => f i.castSucc) = false := by
        rw [xorFin_congr (fun i => h i.castSucc (fin_castSucc_ne_last i))]
        exact xorFin_false
      rw [hzero, Bool.false_xor]
    · intro s0 h
      have hlast : f (Fin.last n) = false := h (Fin.last n) (fin_castSucc_ne_last s0).symm
      have hsub : xorFin (fun i : Fin n => f i.castSucc) = f s0.castSucc :=
        ih s0 (fun i => f i.castSucc) (fun i hi =>
          h i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))
      rw [hlast, hsub, Bool.xor_false]

private theorem xorFin_two_terms {n : Nat} (s t : Fin n) (hst : s ≠ t) (f : Fin n → Bool)
    (h : ∀ i, i ≠ s → i ≠ t → f i = false) :
    xorFin f = xor (f s) (f t) := by
  let f1 : Fin n → Bool := fun i => if i = s then f s else false
  let f2 : Fin n → Bool := fun i => if i = t then f t else false
  have hsplit : ∀ i, f i = xor (f1 i) (f2 i) := by
    intro i
    by_cases his : i = s
    · subst his
      simp [f1, f2, hst]
    · by_cases hit : i = t
      · subst hit
        simp [f1, f2, his]
      · simp [f1, f2, his, hit, h i his hit]
  rw [xorFin_congr hsplit, xorFin_xor]
  have h1 : xorFin f1 = f s := by
    rw [xorFin_single s f1 (fun i hi => by simp [f1, hi])]
    simp [f1]
  have h2 : xorFin f2 = f t := by
    rw [xorFin_single t f2 (fun i hi => by simp [f2, hi])]
    simp [f2]
  rw [h1, h2]

/-- An `F_2`-linear functional on `Fin k -> Bool`. -/
def IsF2Linear {k : Nat} (phi : (Fin k → Bool) → Bool) : Prop :=
  phi (fun _ => false) = false ∧
  ∀ v w : Fin k → Bool, phi (fun a => xor (v a) (w a)) = xor (phi v) (phi w)

private theorem IsF2Linear.map_and_const {k : Nat} {phi : (Fin k → Bool) → Bool}
    (hlin : IsF2Linear phi) (v : Fin k → Bool) (b : Bool) :
    phi (fun a => v a && b) = (phi v && b) := by
  cases b
  · simpa [Bool.and_false] using hlin.1
  · simp [Bool.and_true]

private theorem IsF2Linear.map_xorFin {k L : Nat} {phi : (Fin k → Bool) → Bool}
    (hlin : IsF2Linear phi) (F : Fin L → Fin k → Bool) :
    phi (fun a => xorFin (fun i => F i a)) = xorFin (fun i => phi (F i)) := by
  induction L with
  | zero => exact hlin.1
  | succ L ih =>
    unfold xorFin
    rw [hlin.2 (fun a => xorFin (fun i : Fin L => F i.castSucc a)) (F (Fin.last L))]
    rw [ih (fun i => F i.castSucc)]

/-- Cyclic successor index `(i + 1) mod L` on `Fin L` (for `L >= 2`). -/
def cycNext {L : Nat} (hL : L ≥ 2) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor index `(i + L - 1) mod L` on `Fin L` (for `L >= 2`). -/
def cycPrev {L : Nat} (hL : L ≥ 2) (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩

/-- Rank-one tensor cycle sum `(a, b)`-entry over `F_2`:
    `sum_{i in Fin L} (u_i(a) XOR u_{i+1}(a)) * x_i(b)`. -/
def tensorCycleSum {k r L : Nat} (hL : L ≥ 2)
    (u : Fin L → Fin k → Bool) (x : Fin L → Fin r → Bool)
    (a : Fin k) (b : Fin r) : Bool :=
  xorFin (fun i : Fin L => xor (u i a) (u (cycNext hL i) a) && x i b)

/-- A linear functional `phi` crosses cycle `u` at exactly two distinct indices `s != t`. -/
def ExactlyTwoCrossings {k L : Nat} (hL : L ≥ 2)
    (phi : (Fin k → Bool) → Bool) (u : Fin L → Fin k → Bool) : Prop :=
  ∃ s t : Fin L, s ≠ t ∧
    phi (fun a => xor (u s a) (u (cycNext hL s) a)) = true ∧
    phi (fun a => xor (u t a) (u (cycNext hL t) a)) = true ∧
    ∀ i : Fin L, i ≠ s → i ≠ t →
      phi (fun a => xor (u i a) (u (cycNext hL i) a)) = false

/-- Theorem 2A (Claim 1 Cycle-Bisection Tensor Sufficiency Core -- Pure Kernel):
    For ANY cycle `u : Fin L -> (Fin k -> Bool)`, ANY column labels `x : Fin L -> (Fin r -> Bool)`,
    and ANY `F_2`-linear functional `phi` crossing the cycle at exactly two indices `s != t`,
    if the rank-one tensor cycle sum vanishes identically, then `x s = x t`
    (contradicting injectivity of `x`). -/
theorem cycle_bisection_tensor_sufficiency {k r L : Nat} (hL : L ≥ 2)
    (u : Fin L → Fin k → Bool) (x : Fin L → Fin r → Bool)
    (phi : (Fin k → Bool) → Bool)
    (hlin : IsF2Linear phi)
    (hcross : ExactlyTwoCrossings hL phi u)
    (hzero : ∀ a b, tensorCycleSum hL u x a b = false) :
    ∃ s t : Fin L, s ≠ t ∧ x s = x t := by
  rcases hcross with ⟨s, t, hst, hs, ht, hother⟩
  refine ⟨s, t, hst, funext (fun b => ?_)⟩
  have hphi0 : phi (fun a => tensorCycleSum hL u x a b) = false := by
    have heq : (fun a => tensorCycleSum hL u x a b) = (fun _ => false) :=
      funext (fun a => hzero a b)
    rw [heq]
    exact hlin.1
  unfold tensorCycleSum at hphi0
  rw [hlin.map_xorFin] at hphi0
  have hrew : ∀ i : Fin L,
      phi (fun a => xor (u i a) (u (cycNext hL i) a) && x i b) =
      (phi (fun a => xor (u i a) (u (cycNext hL i) a)) && x i b) :=
    fun i => hlin.map_and_const (fun a => xor (u i a) (u (cycNext hL i) a)) (x i b)
  rw [xorFin_congr hrew] at hphi0
  rw [xorFin_two_terms s t hst _ (fun i his hit => by rw [hother i his hit]; rfl)] at hphi0
  rw [hs, ht, Bool.true_and, Bool.true_and] at hphi0
  cases hxs : x s b <;> cases hxt : x t b <;> simp [hxs, hxt] at hphi0 ⊢

/-- Corollary: Under injective column labels `x`, any cycle bisected by an `F_2`-linear
    functional has NONZERO tensor cycle sum. -/
theorem cycle_bisection_nonzero_of_injective {k r L : Nat} (hL : L ≥ 2)
    (u : Fin L → Fin k → Bool) (x : Fin L → Fin r → Bool)
    (hx : Function.Injective x)
    (phi : (Fin k → Bool) → Bool)
    (hlin : IsF2Linear phi)
    (hcross : ExactlyTwoCrossings hL phi u) :
    ∃ a b, tensorCycleSum hL u x a b = true := by
  apply Classical.byContradiction
  intro hnot
  have hzero : ∀ a b, tensorCycleSum hL u x a b = false := by
    intro a b
    cases hval : tensorCycleSum hL u x a b
    · rfl
    · exact False.elim (hnot ⟨a, b, hval⟩)
  rcases cycle_bisection_tensor_sufficiency hL u x phi hlin hcross hzero with ⟨s, t, hst, heq⟩
  exact hst (hx heq)

/-- Convert a `BitVec k` to `Fin k -> Bool` via LSB-first bit indexing. -/
def bvToVec {k : Nat} (v : BitVec k) : Fin k → Bool :=
  fun a => v.getLsbD a.val

/-- Inner product `F_2`-linear functional defined by a mask `mask : BitVec k`. -/
def dotFunctional {k : Nat} (mask : BitVec k) : (Fin k → Bool) → Bool :=
  fun v => xorFin (fun a : Fin k => mask.getLsbD a.val && v a)

theorem dotFunctional_isF2Linear {k : Nat} (mask : BitVec k) :
    IsF2Linear (dotFunctional mask) := by
  constructor
  · unfold dotFunctional
    rw [xorFin_congr (fun a => Bool.and_false _)]
    exact xorFin_false
  · intro v w
    unfold dotFunctional
    rw [← xorFin_xor]
    apply xorFin_congr
    intro a
    dsimp only
    cases mask.getLsbD a.val <;> cases v a <;> cases w a <;> decide

private theorem cycPrev_next {L : Nat} (hL : L ≥ 2) (i : Fin L) :
    cycNext hL (cycPrev hL i) = i := by
  apply Fin.ext
  change ((i.val + L - 1) % L + 1) % L = i.val
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, Nat.zero_add]
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + L - 1) % L = i.val - 1 := by
      have heq : i.val + L - 1 = (i.val - 1) + L := by omega
      rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2]
    exact Nat.mod_eq_of_lt hi

private theorem cycNext_inj {L : Nat} (hL : L ≥ 2) {i j : Fin L}
    (h : cycNext hL i = cycNext hL j) : i = j := by
  have hv : (i.val + 1) % L = (j.val + 1) % L := congrArg Fin.val h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi1 : i.val + 1 < L
  · by_cases hj1 : j.val + 1 < L
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hv; omega
    · have hjL : j.val + 1 = L := by omega
      rw [Nat.mod_eq_of_lt hi1, hjL, Nat.mod_self] at hv; omega
  · have hiL : i.val + 1 = L := by omega
    by_cases hj1 : j.val + 1 < L
    · rw [hiL, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hv; omega
    · omega

private theorem cycNext_ne_self {L : Nat} (hL : L ≥ 2) (i : Fin L) :
    cycNext hL i ≠ i := by
  intro h
  have hv : (i.val + 1) % L = i.val := congrArg Fin.val h
  have hi := i.isLt
  by_cases hi1 : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi1] at hv; omega
  · have hiL : i.val + 1 = L := by omega
    rw [hiL, Nat.mod_self] at hv; omega

/-- Cyclic shift `(start + d) mod L` on `Fin L`. -/
def cycShift {L : Nat} (hL : L ≥ 2) (start : Fin L) (d : Nat) : Fin L :=
  ⟨(start.val + d) % L, Nat.mod_lt _ (by omega)⟩

/-- Membership in the cyclic arc `{start, start+1, ..., start+len-1}` (modulo `L`). -/
abbrev inCyclicArc {L : Nat} (start : Fin L) (len : Nat) (i : Fin L) : Prop :=
  (i.val + L - start.val) % L < len

private theorem dist_cycNext_eq {L : Nat} (hL : L ≥ 2) (start i : Fin L) :
    ((cycNext hL i).val + L - start.val) % L = (((i.val + L - start.val) % L) + 1) % L := by
  have hi := i.isLt
  have hs := start.isLt
  change ((i.val + 1) % L + L - start.val) % L = (((i.val + L - start.val) % L) + 1) % L
  by_cases hi1 : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi1]
    by_cases hge : start.val ≤ i.val
    · have hA : (i.val + L - start.val) % L = i.val - start.val := by
        have : i.val + L - start.val = (i.val - start.val) + L := by omega
        rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have hB : (i.val + 1 + L - start.val) % L = i.val + 1 - start.val := by
        have : i.val + 1 + L - start.val = (i.val + 1 - start.val) + L := by omega
        rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [hA, hB]
      have : i.val - start.val + 1 = i.val + 1 - start.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have hA : (i.val + L - start.val) % L = i.val + L - start.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hA]
      by_cases hhit : i.val + 1 = start.val
      · have h1 : i.val + 1 + L - start.val = L := by omega
        have h2 : i.val + L - start.val + 1 = L := by omega
        rw [h1, h2, Nat.mod_self]
      · have h1 : (i.val + 1 + L - start.val) % L = i.val + 1 + L - start.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : i.val + L - start.val + 1 = i.val + 1 + L - start.val := by omega
        rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  · have hiL : i.val + 1 = L := by omega
    rw [hiL, Nat.mod_self, Nat.zero_add]
    by_cases hs0 : start.val = 0
    · rw [hs0]
      have h1 : (L - 0) % L = 0 := by simp
      have h2 : (i.val + L - 0) % L = L - 1 := by
        have : i.val + L - 0 = (L - 1) + L := by omega
        rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h3 : L - 1 + 1 = L := by omega
      rw [h3, Nat.mod_self]
    · have h1 : (L - start.val) % L = L - start.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (i.val + L - start.val) % L = L - 1 - start.val := by
        have : i.val + L - start.val = (L - 1 - start.val) + L := by omega
        rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h3 : L - 1 - start.val + 1 = L - start.val := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]

/-- Key Structural Lemma: If a linear functional `phi` takes constant value `c` on a nonempty
    proper cyclic arc of length `len` (`1 <= len < L`) and `!c` outside it, then `phi`
    crosses the cycle at EXACTLY two indices! -/
theorem exactlyTwoCrossings_of_cyclicArc {k L : Nat} (hL : L ≥ 2)
    (phi : (Fin k → Bool) → Bool) (hlin : IsF2Linear phi)
    (u : Fin L → Fin k → Bool)
    (start : Fin L) (len : Nat) (hlen1 : 1 ≤ len) (hlen2 : len < L)
    (c : Bool)
    (harc : ∀ i : Fin L, phi (u i) = if inCyclicArc start len i then c else !c) :
    ExactlyTwoCrossings hL phi u := by
  let s : Fin L := cycPrev hL start
  let t : Fin L := cycShift hL start (len - 1)
  have hdist_s : (s.val + L - start.val) % L = L - 1 := by
    have hnext := dist_cycNext_eq hL start s
    rw [cycPrev_next hL start] at hnext
    have h0 : (start.val + L - start.val) % L = 0 := by
      have : start.val + L - start.val = L := by omega
      rw [this, Nat.mod_self]
    rw [h0] at hnext
    have hlt : (s.val + L - start.val) % L < L := Nat.mod_lt _ (by omega)
    by_cases hlast : (s.val + L - start.val) % L + 1 < L
    · rw [Nat.mod_eq_of_lt hlast] at hnext; omega
    · omega
  have hdist_t : (t.val + L - start.val) % L = len - 1 := by
    change ((start.val + (len - 1)) % L + L - start.val) % L = len - 1
    have hs := start.isLt
    by_cases hwrap : start.val + (len - 1) < L
    · rw [Nat.mod_eq_of_lt hwrap]
      have : start.val + (len - 1) + L - start.val = (len - 1) + L := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · have hmod : (start.val + (len - 1)) % L = start.val + (len - 1) - L := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have : start.val + (len - 1) - L + L - start.val = len - 1 := by omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
  have hst : s ≠ t := by
    intro h
    rw [h] at hdist_s
    omega
  have hcross_iff : ∀ i : Fin L,
      phi (fun a => xor (u i a) (u (cycNext hL i) a)) =
      (decide (inCyclicArc start len i) != decide (inCyclicArc start len (cycNext hL i))) := by
    intro i
    rw [hlin.2, harc i, harc (cycNext hL i)]
    cases c <;> by_cases h1 : inCyclicArc start len i <;>
      by_cases h2 : inCyclicArc start len (cycNext hL i) <;>
      simp [h1, h2]
  refine ⟨s, t, hst, ?_, ?_, ?_⟩
  · rw [hcross_iff s]
    have h1 : ¬ inCyclicArc start len s := by omega
    have h2 : inCyclicArc start len (cycNext hL s) := by
      show ((cycNext hL s).val + L - start.val) % L < len
      rw [dist_cycNext_eq hL start s, hdist_s]
      have : L - 1 + 1 = L := by omega
      rw [this, Nat.mod_self]; omega
    simp [h1, h2]
  · rw [hcross_iff t]
    have h1 : inCyclicArc start len t := by omega
    have h2 : ¬ inCyclicArc start len (cycNext hL t) := by
      show ¬ (((cycNext hL t).val + L - start.val) % L < len)
      rw [dist_cycNext_eq hL start t, hdist_t]
      have hlen_lt : len - 1 + 1 = len := by omega
      rw [hlen_lt, Nat.mod_eq_of_lt hlen2]; omega
    simp [h1, h2]
  · intro i his hit
    rw [hcross_iff i]
    let di := (i.val + L - start.val) % L
    have hdi_lt : di < L := Nat.mod_lt _ (by omega)
    have hdi_ne_last : di ≠ L - 1 := by
      intro heq
      apply his
      have hnext_i : (cycNext hL i).val = start.val := by
        have h1 := dist_cycNext_eq hL start i
        change ((cycNext hL i).val + L - start.val) % L = (di + 1) % L at h1
        rw [heq] at h1
        have hL1 : L - 1 + 1 = L := by omega
        rw [hL1, Nat.mod_self] at h1
        have hlt := (cycNext hL i).isLt
        have hs := start.isLt
        by_cases hge : start.val ≤ (cycNext hL i).val
        · have : ((cycNext hL i).val + L - start.val) % L = (cycNext hL i).val - start.val := by
            have : (cycNext hL i).val + L - start.val = ((cycNext hL i).val - start.val) + L := by omega
            rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          rw [this] at h1; omega
        · have : ((cycNext hL i).val + L - start.val) % L = (cycNext hL i).val + L - start.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [this] at h1; omega
      exact cycNext_inj hL (by rw [cycPrev_next hL start]; exact Fin.ext hnext_i)
    have hdi_ne_end : di ≠ len - 1 := by
      intro heq
      apply hit
      apply Fin.ext
      have hi := i.isLt
      have hs := start.isLt
      have ht_val : (t.val + L - start.val) % L = di := by rw [hdist_t, heq]
      have ht_lt := t.isLt
      by_cases h1 : start.val ≤ i.val <;> by_cases h2 : start.val ≤ t.val
      · have e1 : di = i.val - start.val := by
          change (i.val + L - start.val) % L = i.val - start.val
          have : i.val + L - start.val = (i.val - start.val) + L := by omega
          rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : (t.val + L - start.val) % L = t.val - start.val := by
          have : t.val + L - start.val = (t.val - start.val) + L := by omega
          rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have e1 : di = i.val - start.val := by
          change (i.val + L - start.val) % L = i.val - start.val
          have : i.val + L - start.val = (i.val - start.val) + L := by omega
          rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : (t.val + L - start.val) % L = t.val + L - start.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have e1 : di = i.val + L - start.val := Nat.mod_eq_of_lt (by omega)
        have e2 : (t.val + L - start.val) % L = t.val - start.val := by
          have : t.val + L - start.val = (t.val - start.val) + L := by omega
          rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have e1 : di = i.val + L - start.val := Nat.mod_eq_of_lt (by omega)
        have e2 : (t.val + L - start.val) % L = t.val + L - start.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    have hnext_d : ((cycNext hL i).val + L - start.val) % L = di + 1 := by
      rw [dist_cycNext_eq hL start i]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hlt : di < len
    · have h1 : inCyclicArc start len i := hlt
      have h2 : inCyclicArc start len (cycNext hL i) := by omega
      simp [h1, h2]
    · have h1 : ¬ inCyclicArc start len i := hlt
      have h2 : ¬ inCyclicArc start len (cycNext hL i) := by omega
      simp [h1, h2]

-- ----------------------------------------------------------------------------
-- Concrete U_4 = [0, 1, 2, 3] (m = 4, k = 2): Direct Pure-Kernel `decide` Check
-- ----------------------------------------------------------------------------

/-- Popcount mod 2 inner product on `BitVec 2`. -/
def dot2 (a v : BitVec 2) : Bool :=
  xor ((a.getLsbD 0) && (v.getLsbD 0)) ((a.getLsbD 1) && (v.getLsbD 1))

/-- Count crossings of linear functional `a` around a cycle `cyc : List (BitVec 2)`. -/
def countCrossings2 (a : BitVec 2) (cyc : List (BitVec 2)) : Nat :=
  match cyc with
  | [] => 0
  | x0 :: xs =>
    let rec go (prev : BitVec 2) : List (BitVec 2) → Nat
      | [] => if dot2 a (prev ^^^ x0) then 1 else 0
      | y :: ys => (if dot2 a (prev ^^^ y) then 1 else 0) + go y ys
    go x0 xs

/-- Boolean check: does `cyc` admit a linear functional `a in F_2^2` with exactly 2 crossings? -/
def hasBisector2 (cyc : List (BitVec 2)) : Bool :=
  [1#2, 2#2, 3#2].any (fun a => countCrossings2 a cyc == 2)

/-- All ordered simple cycles of lengths 2, 3, 4 in `U_4 = [0, 1, 2, 3]` (60 total). -/
def allSimpleCyclesU4 : List (List (BitVec 2)) :=
  let U : List (BitVec 2) := [0#2, 1#2, 2#2, 3#2]
  let c2 := U.flatMap fun a => (U.filter (· ≠ a)).map fun b => [a, b]
  let c3 := U.flatMap fun a =>
    (U.filter (· ≠ a)).flatMap fun b =>
      (U.filter (fun c => c ≠ a && c ≠ b)).map fun c => [a, b, c]
  let c4 := U.flatMap fun a =>
    (U.filter (· ≠ a)).flatMap fun b =>
      (U.filter (fun c => c ≠ a && c ≠ b)).flatMap fun c =>
        (U.filter (fun d => d ≠ a && d ≠ b && d ≠ c)).map fun d => [a, b, c, d]
  c2 ++ c3 ++ c4

/-- Theorem 2B (Concrete `U_4 = [0, 1, 2, 3]`, `m = 4, k = 2` Exhaustive Kernel `decide`):
    Every simple cycle of length 2, 3, or 4 in `U_4` (all 60 ordered simple cycles)
    is bisected by a nonzero `F_2`-linear functional in `F_2^2`. ZERO `native_decide`! -/
theorem u4_all_simple_cycles_bisected_decide :
    allSimpleCyclesU4.all hasBisector2 = true := by
  decide

-- ----------------------------------------------------------------------------
-- Universal Structural Proof for U_8 = [0,1,2,3,4,5,8,9] (m=8, k=4),
-- implying U_6 = [0,1,2,3,4,5] (m=6, k=3) AND U_4 = [0,1,2,3] (m=4, k=2)!
-- ----------------------------------------------------------------------------

/-- The canonical `m = 8, k = 4` cycle-bisection set `U_8 = {0,1,2,3,4,5,8,9} ⊂ F_2^4`
    consisting of four twin pairs `{0,1}, {2,3}, {4,5}, {8,9}`. -/
def inU8 (v : BitVec 4) : Prop :=
  v = 0#4 ∨ v = 1#4 ∨ v = 2#4 ∨ v = 3#4 ∨ v = 4#4 ∨ v = 5#4 ∨ v = 8#4 ∨ v = 9#4

/-- The canonical `m = 6, k = 3` set `U_6 = {0,1,2,3,4,5} ⊂ F_2^3`. -/
def inU6 (v : BitVec 3) : Prop :=
  v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3

/-- The canonical `m = 4, k = 2` set `U_4 = {0,1,2,3} ⊂ F_2^2`. -/
def inU4 (v : BitVec 2) : Prop :=
  v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2

/-- Map each point of `U_8` to its twin-pair color in `Fin 4`:
    `{0,1} ↦ 0`, `{2,3} ↦ 1`, `{4,5} ↦ 2`, `{8,9} ↦ 3`. -/
def u8Pair (v : BitVec 4) : Fin 4 :=
  if v = 0#4 ∨ v = 1#4 then 0
  else if v = 2#4 ∨ v = 3#4 then 1
  else if v = 4#4 ∨ v = 5#4 then 2
  else 3

/-- The twin bit (bit 0) of `v : BitVec 4`. -/
def u8Bit0 (v : BitVec 4) : Bool := v.getLsbD 0

private theorem u8_eq_of_pair_bit0 {v w : BitVec 4} (hv : inU8 v) (hw : inU8 w)
    (hp : u8Pair v = u8Pair w) (hb : u8Bit0 v = u8Bit0 w) : v = w := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | (simp [u8Pair, u8Bit0] at hp hb)

/-- Pair-indicator mask on `U_8`: for `c ∈ Fin 4`, returns `(mask, target)` such that
    for every `v ∈ U_8`, `dotFunctional mask (bvToVec v) = (if u8Pair v = c then target else !target)`. -/
def u8SinglePairMask (c : Fin 4) : BitVec 4 × Bool :=
  match c with
  | ⟨0, _⟩ => (14#4, false)
  | ⟨1, _⟩ => (2#4, true)
  | ⟨2, _⟩ => (4#4, true)
  | ⟨3, _⟩ => (8#4, true)

private theorem u8SinglePairMask_spec (c : Fin 4) (v : BitVec 4) (hv : inU8 v) :
    dotFunctional (u8SinglePairMask c).1 (bvToVec v) =
      if u8Pair v = c then (u8SinglePairMask c).2 else !(u8SinglePairMask c).2 := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

/-- Two-pair indicator mask on `U_8`: for distinct `c1, c2 ∈ Fin 4`, returns `(mask, target)`
    separating `{c1, c2}` from the other two pairs on `U_8`. -/
def u8TwoPairMask (c1 c2 : Fin 4) : BitVec 4 × Bool :=
  let bit (c : Fin 4) : BitVec 4 :=
    match c with
    | ⟨0, _⟩ => 0#4
    | ⟨1, _⟩ => 2#4
    | ⟨2, _⟩ => 4#4
    | ⟨3, _⟩ => 8#4
  if c1 = 0 ∨ c2 = 0 then
    (14#4 ^^^ (bit c1 ||| bit c2), false)
  else
    (bit c1 ||| bit c2, true)

private theorem u8TwoPairMask_spec (c1 c2 : Fin 4) (hne : c1 ≠ c2) (v : BitVec 4) (hv : inU8 v) :
    dotFunctional (u8TwoPairMask c1 c2).1 (bvToVec v) =
      if (u8Pair v = c1 ∨ u8Pair v = c2) then (u8TwoPairMask c1 c2).2
      else !(u8TwoPairMask c1 c2).2 := by
  rcases fin4_cases c1 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases c2 with rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (hne rfl)
    | (rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Transversal functional on `U_8`: given desired Bool values `f : Fin 4 -> Bool` on the
    four `bit0 = false` representatives `{0, 2, 4, 8}`, builds `(mask, flip)` such that for all `v ∈ U_8`:
      `dotFunctional mask (bvToVec v) = xor flip (xor (f (u8Pair v)) (u8Bit0 v))`. -/
def u8TransversalMask (f : Fin 4 → Bool) : BitVec 4 × Bool :=
  let b1 : BitVec 4 := if xor (f 1) (f 0) then 2#4 else 0#4
  let b2 : BitVec 4 := if xor (f 2) (f 0) then 4#4 else 0#4
  let b3 : BitVec 4 := if xor (f 3) (f 0) then 8#4 else 0#4
  (1#4 ||| b1 ||| b2 ||| b3, f 0)

private theorem u8TransversalMask_spec (f : Fin 4 → Bool) (v : BitVec 4) (hv : inU8 v) :
    dotFunctional (u8TransversalMask f).1 (bvToVec v) =
      xor (u8TransversalMask f).2 (xor (f (u8Pair v)) (u8Bit0 v)) := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (dsimp only [u8TransversalMask]
   simp only [u8Pair, u8Bit0, ↓reduceIte, or_true, true_or, show ¬ (2#4 = 0#4 ∨ 2#4 = 1#4) by decide,
     show ¬ (3#4 = 0#4 ∨ 3#4 = 1#4) by decide, show ¬ (4#4 = 0#4 ∨ 4#4 = 1#4) by decide,
     show ¬ (5#4 = 0#4 ∨ 5#4 = 1#4) by decide, show ¬ (8#4 = 0#4 ∨ 8#4 = 1#4) by decide,
     show ¬ (9#4 = 0#4 ∨ 9#4 = 1#4) by decide, show ¬ (4#4 = 2#4 ∨ 4#4 = 3#4) by decide,
     show ¬ (5#4 = 2#4 ∨ 5#4 = 3#4) by decide, show ¬ (8#4 = 2#4 ∨ 8#4 = 3#4) by decide,
     show ¬ (9#4 = 2#4 ∨ 9#4 = 3#4) by decide, show ¬ (8#4 = 4#4 ∨ 8#4 = 5#4) by decide,
     show ¬ (9#4 = 4#4 ∨ 9#4 = 5#4) by decide]
   generalize f 0 = a0
   generalize f 1 = a1
   generalize f 2 = a2
   generalize f 3 = a3
   cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide)

/-- Count how many indices `i : Fin L` have `p i = c`. -/
def countPair {L : Nat} (p : Fin L → Fin 4) (c : Fin 4) : Nat :=
  (List.finRange L).countP (fun i => p i == c)

private theorem pair_at_most_two {L : Nat} (u : Fin L → BitVec 4)
    (hinj : Function.Injective u) (hu : ∀ i, inU8 (u i))
    (i j k : Fin L) (hp1 : u8Pair (u i) = u8Pair (u j)) (hp2 : u8Pair (u i) = u8Pair (u k)) :
    i = j ∨ i = k ∨ j = k := by
  cases hi : u8Bit0 (u i) <;> cases hj : u8Bit0 (u j) <;> cases hk : u8Bit0 (u k)
  · left; exact hinj (u8_eq_of_pair_bit0 (hu i) (hu j) hp1 (by rw [hi, hj]))
  · left; exact hinj (u8_eq_of_pair_bit0 (hu i) (hu j) hp1 (by rw [hi, hj]))
  · right; left; exact hinj (u8_eq_of_pair_bit0 (hu i) (hu k) hp2 (by rw [hi, hk]))
  · right; right; exact hinj (u8_eq_of_pair_bit0 (hu j) (hu k) (hp1.symm.trans hp2) (by rw [hj, hk]))
  · right; right; exact hinj (u8_eq_of_pair_bit0 (hu j) (hu k) (hp1.symm.trans hp2) (by rw [hj, hk]))
  · right; left; exact hinj (u8_eq_of_pair_bit0 (hu i) (hu k) hp2 (by rw [hi, hk]))
  · left; exact hinj (u8_eq_of_pair_bit0 (hu i) (hu j) hp1 (by rw [hi, hj]))
  · left; exact hinj (u8_eq_of_pair_bit0 (hu i) (hu j) hp1 (by rw [hi, hj]))

private theorem u8_len_le_eight {L : Nat} (u : Fin L → BitVec 4)
    (hinj : Function.Injective u) (hu : ∀ i, inU8 (u i)) : L ≤ 8 := by
  by_cases hle : L ≤ 8
  · exact hle
  · exfalso
    let idx : Fin 9 → BitVec 4 := fun i => u ⟨i.val, by omega⟩
    have hnodup : ((List.finRange 9).map idx).Nodup :=
      list_nodup_map_inj_on idx (List.finRange 9) (List.nodup_finRange 9)
        (fun a _ b _ heq => by
          have h1 : (⟨a.val, by omega⟩ : Fin L) = ⟨b.val, by omega⟩ := hinj heq
          have hv : a.val = b.val := congrArg (Fin.val (n := L)) h1
          exact Fin.ext hv)
    have hsub : ∀ x ∈ (List.finRange 9).map idx, x ∈ [0#4, 1#4, 2#4, 3#4, 4#4, 5#4, 8#4, 9#4] := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases hu ⟨a.val, by omega⟩ with h | h | h | h | h | h | h | h <;> simp [idx, h]
    have hle8 := list_card_le_of_nodup_subset _ _ hnodup hsub
    simp at hle8

-- Pure 6-branch case analysis (zero brute force!) proving Fable's 8-cycle twin-pair lemma:
private def has4DistinctWindow (w : Fin 8 → Fin 4) (s : Fin 8) : Prop :=
  let i0 := s
  let i1 : Fin 8 := ⟨(s.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin 8 := ⟨(s.val + 2) % 8, Nat.mod_lt _ (by omega)⟩
  let i3 : Fin 8 := ⟨(s.val + 3) % 8, Nat.mod_lt _ (by omega)⟩
  w i0 ≠ w i1 ∧ w i0 ≠ w i2 ∧ w i0 ≠ w i3 ∧ w i1 ≠ w i2 ∧ w i1 ≠ w i3 ∧ w i2 ≠ w i3

private def has2ColorWindow (w : Fin 8 → Fin 4) (s : Fin 8) (c1 c2 : Fin 4) : Prop :=
  c1 ≠ c2 ∧
  ∀ d : Fin 4,
    let idx : Fin 8 := ⟨(s.val + d.val) % 8, Nat.mod_lt _ (by omega)⟩
    w idx = c1 ∨ w idx = c2

private theorem mk4Win {w : Fin 8 → Fin 4} {s : Fin 8} {a b c d : Fin 4}
    (h0 : w s = a)
    (h1 : w ⟨(s.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ = b)
    (h2 : w ⟨(s.val + 2) % 8, Nat.mod_lt _ (by omega)⟩ = c)
    (h3 : w ⟨(s.val + 3) % 8, Nat.mod_lt _ (by omega)⟩ = d)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    has4DistinctWindow w s := by
  unfold has4DistinctWindow
  dsimp only
  rw [h0, h1, h2, h3]
  exact hne

private theorem twin_word_8_window_normalized (w : Fin 8 → Fin 4)
    (htwice : ∀ c : Fin 4, ∃ i j : Fin 8, i ≠ j ∧ w i = c ∧ w j = c ∧
      ∀ k : Fin 8, w k = c → k = i ∨ k = j)
    (hnoadj : ∀ i : Fin 8, w i ≠ w ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩)
    (h0 : w 0 = 0) (h1 : w 1 = 1) :
    (∃ s : Fin 8, has4DistinctWindow w s) ∨
    (∃ s : Fin 8, ∃ c1 c2 : Fin 4, has2ColorWindow w s c1 c2) := by
  have hne_third : ∀ (c : Fin 4) (a b k : Fin 8), a ≠ b → w a = c → w b = c →
      k ≠ a → k ≠ b → w k ≠ c := by
    intro c a b k hab ha hb hka hkb hkc
    rcases htwice c with ⟨i, j, hij, hi, hj, hall⟩
    rcases hall a ha with rfl | rfl <;> rcases hall b hb with rfl | rfl
    · exact hab rfl
    · rcases hall k hkc with rfl | rfl <;> first | exact hka rfl | exact hkb rfl
    · rcases hall k hkc with rfl | rfl <;> first | exact hkb rfl | exact hka rfl
    · exact hab rfl
  have h57_of_not_01234 : ∀ (c : Fin 4),
      w 0 ≠ c → w 1 ≠ c → w 2 ≠ c → w 3 ≠ c → w 4 ≠ c → w 5 = c ∧ w 7 = c := by
    intro c hn0 hn1 hn2 hn3 hn4
    rcases htwice c with ⟨i, j, hij, hi, hj, _⟩
    have hi567 : i = 5 ∨ i = 6 ∨ i = 7 := by
      rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hn0 hi)
      · exact False.elim (hn1 hi)
      · exact False.elim (hn2 hi)
      · exact False.elim (hn3 hi)
      · exact False.elim (hn4 hi)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hj567 : j = 5 ∨ j = 6 ∨ j = 7 := by
      rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hn0 hj)
      · exact False.elim (hn1 hj)
      · exact False.elim (hn2 hj)
      · exact False.elim (hn3 hj)
      · exact False.elim (hn4 hj)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h56 : w 5 ≠ w 6 := hnoadj 5
    have h67 : w 6 ≠ w 7 := hnoadj 6
    rcases hi567 with rfl | rfl | rfl <;> rcases hj567 with rfl | rfl | rfl
    · exact False.elim (hij rfl)
    · exact False.elim (h56 (hi.trans hj.symm))
    · exact ⟨hi, hj⟩
    · exact False.elim (h56 (hj.trans hi.symm))
    · exact False.elim (hij rfl)
    · exact False.elim (h67 (hi.trans hj.symm))
    · exact ⟨hj, hi⟩
    · exact False.elim (h67 (hj.trans hi.symm))
    · exact False.elim (hij rfl)
  have hw2_ne1 : w 2 ≠ 1 := by
    have : w 1 ≠ w 2 := hnoadj 1; rw [h1] at this; exact fun e => this e.symm
  have hw7_ne0 : w 7 ≠ 0 := by
    have : w 7 ≠ w 0 := hnoadj 7; rw [h0] at this; exact this
  rcases fin4_cases (w 2) with hw2 | hw2 | hw2 | hw2
  · -- Case A: w 0 = 0, w 1 = 1, w 2 = 0
    have hw3_ne0 : w 3 ≠ 0 := by
      have : w 2 ≠ w 3 := hnoadj 2; rw [hw2] at this; exact fun e => this e.symm
    rcases fin4_cases (w 3) with hw3 | hw3 | hw3 | hw3
    · exact False.elim (hw3_ne0 hw3)
    · -- Window (0,1,2,3) has only {0, 1}
      right; refine ⟨0, 0, 1, by decide, ?_⟩
      intro d; rcases fin4_cases d with rfl | rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr h1
      · exact Or.inl hw2
      · exact Or.inr hw3
    · -- w 3 = 2
      have hw4_ne0 : w 4 ≠ 0 := hne_third 0 0 2 4 (by decide) h0 hw2 (by decide) (by decide)
      have hw4_ne2 : w 4 ≠ 2 := by
        have : w 3 ≠ w 4 := hnoadj 3; rw [hw3] at this; exact fun e => this e.symm
      rcases fin4_cases (w 4) with hw4 | hw4 | hw4 | hw4
      · exact False.elim (hw4_ne0 hw4)
      · have ⟨hw5, hw7⟩ := h57_of_not_01234 3
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [hw2]; decide)
          (by rw [hw3]; decide) (by rw [hw4]; decide)
        have hw6_ne0 : w 6 ≠ 0 := hne_third 0 0 2 6 (by decide) h0 hw2 (by decide) (by decide)
        have hw6_ne1 : w 6 ≠ 1 := hne_third 1 1 4 6 (by decide) h1 hw4 (by decide) (by decide)
        have hw6_ne3 : w 6 ≠ 3 := hne_third 3 5 7 6 (by decide) hw5 hw7 (by decide) (by decide)
        have hw6 : w 6 = 2 := by
          rcases fin4_cases (w 6) with h | h | h | h
          · exact False.elim (hw6_ne0 h)
          · exact False.elim (hw6_ne1 h)
          · exact h
          · exact False.elim (hw6_ne3 h)
        left; exact ⟨6, mk4Win hw6 hw7 h0 h1 (by decide)⟩
      · exact False.elim (hw4_ne2 hw4)
      · left; exact ⟨1, mk4Win h1 hw2 hw3 hw4 (by decide)⟩
    · -- w 3 = 3
      have hw4_ne0 : w 4 ≠ 0 := hne_third 0 0 2 4 (by decide) h0 hw2 (by decide) (by decide)
      have hw4_ne3 : w 4 ≠ 3 := by
        have : w 3 ≠ w 4 := hnoadj 3; rw [hw3] at this; exact fun e => this e.symm
      rcases fin4_cases (w 4) with hw4 | hw4 | hw4 | hw4
      · exact False.elim (hw4_ne0 hw4)
      · have ⟨hw5, hw7⟩ := h57_of_not_01234 2
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [hw2]; decide)
          (by rw [hw3]; decide) (by rw [hw4]; decide)
        have hw6_ne0 : w 6 ≠ 0 := hne_third 0 0 2 6 (by decide) h0 hw2 (by decide) (by decide)
        have hw6_ne1 : w 6 ≠ 1 := hne_third 1 1 4 6 (by decide) h1 hw4 (by decide) (by decide)
        have hw6_ne2 : w 6 ≠ 2 := hne_third 2 5 7 6 (by decide) hw5 hw7 (by decide) (by decide)
        have hw6 : w 6 = 3 := by
          rcases fin4_cases (w 6) with h | h | h | h
          · exact False.elim (hw6_ne0 h)
          · exact False.elim (hw6_ne1 h)
          · exact False.elim (hw6_ne2 h)
          · exact h
        left; exact ⟨6, mk4Win hw6 hw7 h0 h1 (by decide)⟩
      · left; exact ⟨1, mk4Win h1 hw2 hw3 hw4 (by decide)⟩
      · exact False.elim (hw4_ne3 hw4)
  · exact False.elim (hw2_ne1 hw2)
  · -- Case B: w 0 = 0, w 1 = 1, w 2 = 2
    have hw3_ne2 : w 3 ≠ 2 := by
      have : w 2 ≠ w 3 := hnoadj 2; rw [hw2] at this; exact fun e => this e.symm
    rcases fin4_cases (w 3) with hw3 | hw3 | hw3 | hw3
    · -- Subcase B1: w 3 = 0
      by_cases hw4_3 : w 4 = 3
      · left; exact ⟨1, mk4Win h1 hw2 hw3 hw4_3 (by decide)⟩
      · have ⟨_, hw7⟩ := h57_of_not_01234 3
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [hw2]; decide)
          (by rw [hw3]; decide) hw4_3
        left; exact ⟨7, mk4Win hw7 h0 h1 hw2 (by decide)⟩
    · -- Subcase B2: w 3 = 1
      have hw4_ne1 : w 4 ≠ 1 := by
        have : w 3 ≠ w 4 := hnoadj 3; rw [hw3] at this; exact fun e => this e.symm
      rcases fin4_cases (w 4) with hw4 | hw4 | hw4 | hw4
      · have ⟨_, hw7⟩ := h57_of_not_01234 3
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [hw2]; decide)
          (by rw [hw3]; decide) (by rw [hw4]; decide)
        left; exact ⟨7, mk4Win hw7 h0 h1 hw2 (by decide)⟩
      · exact False.elim (hw4_ne1 hw4)
      · right; refine ⟨1, 1, 2, by decide, ?_⟩
        intro d; rcases fin4_cases d with rfl | rfl | rfl | rfl
        · exact Or.inl h1
        · exact Or.inr hw2
        · exact Or.inl hw3
        · exact Or.inr hw4
      · by_cases hw7_3 : w 7 = 3
        · left; exact ⟨7, mk4Win hw7_3 h0 h1 hw2 (by decide)⟩
        · have hw7_ne1 : w 7 ≠ 1 := hne_third 1 1 3 7 (by decide) h1 hw3 (by decide) (by decide)
          have hw7 : w 7 = 2 := by
            rcases fin4_cases (w 7) with h | h | h | h
            · exact False.elim (hw7_ne0 h)
            · exact False.elim (hw7_ne1 h)
            · exact h
            · exact False.elim (hw7_3 h)
          have hw5_ne3 : w 5 ≠ 3 := by
            have : w 4 ≠ w 5 := hnoadj 4; rw [hw4] at this; exact fun e => this e.symm
          have hw6 : w 6 = 3 := by
            rcases htwice 3 with ⟨i, j, hij, hi, hj, _⟩
            have hmem : ∀ k : Fin 8, w k = 3 → k = 4 ∨ k = 6 := by
              intro k hk
              rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [h0] at hk; exact absurd hk (by decide)
              · rw [h1] at hk; exact absurd hk (by decide)
              · rw [hw2] at hk; exact absurd hk (by decide)
              · rw [hw3] at hk; exact absurd hk (by decide)
              · exact Or.inl rfl
              · exact False.elim (hw5_ne3 hk)
              · exact Or.inr rfl
              · rw [hw7] at hk; exact absurd hk (by decide)
            rcases hmem i hi with rfl | rfl <;> rcases hmem j hj with rfl | rfl
            · exact False.elim (hij rfl)
            · exact hj
            · exact hi
            · exact False.elim (hij rfl)
          left; exact ⟨6, mk4Win hw6 hw7 h0 h1 (by decide)⟩
    · exact False.elim (hw3_ne2 hw3)
    · left; exact ⟨0, mk4Win h0 h1 hw2 hw3 (by decide)⟩
  · -- Case C: w 0 = 0, w 1 = 1, w 2 = 3 (mirror of Case B swapping 2 <-> 3)
    have hw3_ne3 : w 3 ≠ 3 := by
      have : w 2 ≠ w 3 := hnoadj 2; rw [hw2] at this; exact fun e => this e.symm
    rcases fin4_cases (w 3) with hw3 | hw3 | hw3 | hw3
    · by_cases hw4_2 : w 4 = 2
      · left; exact ⟨1, mk4Win h1 hw2 hw3 hw4_2 (by decide)⟩
      · have ⟨_, hw7⟩ := h57_of_not_01234 2
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [hw2]; decide)
          (by rw [hw3]; decide) hw4_2
        left; exact ⟨7, mk4Win hw7 h0 h1 hw2 (by decide)⟩
    · have hw4_ne1 : w 4 ≠ 1 := by
        have : w 3 ≠ w 4 := hnoadj 3; rw [hw3] at this; exact fun e => this e.symm
      rcases fin4_cases (w 4) with hw4 | hw4 | hw4 | hw4
      · have ⟨_, hw7⟩ := h57_of_not_01234 2
          (by rw [h0]; decide) (by rw [h1]; decide) (by rw [hw2]; decide)
          (by rw [hw3]; decide) (by rw [hw4]; decide)
        left; exact ⟨7, mk4Win hw7 h0 h1 hw2 (by decide)⟩
      · exact False.elim (hw4_ne1 hw4)
      · by_cases hw7_2 : w 7 = 2
        · left; exact ⟨7, mk4Win hw7_2 h0 h1 hw2 (by decide)⟩
        · have hw7_ne1 : w 7 ≠ 1 := hne_third 1 1 3 7 (by decide) h1 hw3 (by decide) (by decide)
          have hw7 : w 7 = 3 := by
            rcases fin4_cases (w 7) with h | h | h | h
            · exact False.elim (hw7_ne0 h)
            · exact False.elim (hw7_ne1 h)
            · exact False.elim (hw7_2 h)
            · exact h
          have hw5_ne2 : w 5 ≠ 2 := by
            have : w 4 ≠ w 5 := hnoadj 4; rw [hw4] at this; exact fun e => this e.symm
          have hw6 : w 6 = 2 := by
            rcases htwice 2 with ⟨i, j, hij, hi, hj, _⟩
            have hmem : ∀ k : Fin 8, w k = 2 → k = 4 ∨ k = 6 := by
              intro k hk
              rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [h0] at hk; exact absurd hk (by decide)
              · rw [h1] at hk; exact absurd hk (by decide)
              · rw [hw2] at hk; exact absurd hk (by decide)
              · rw [hw3] at hk; exact absurd hk (by decide)
              · exact Or.inl rfl
              · exact False.elim (hw5_ne2 hk)
              · exact Or.inr rfl
              · rw [hw7] at hk; exact absurd hk (by decide)
            rcases hmem i hi with rfl | rfl <;> rcases hmem j hj with rfl | rfl
            · exact False.elim (hij rfl)
            · exact hj
            · exact hi
            · exact False.elim (hij rfl)
          left; exact ⟨6, mk4Win hw6 hw7 h0 h1 (by decide)⟩
      · right; refine ⟨1, 1, 3, by decide, ?_⟩
        intro d; rcases fin4_cases d with rfl | rfl | rfl | rfl
        · exact Or.inl h1
        · exact Or.inr hw2
        · exact Or.inl hw3
        · exact Or.inr hw4
    · left; exact ⟨0, mk4Win h0 h1 hw2 hw3 (by decide)⟩
    · exact False.elim (hw3_ne3 hw3)

-- Permutation on Fin 4 sending `a ↦ 0, b ↦ 1`
private def permFin4 (a b : Fin 4) : Fin 4 → Fin 4 :=
  let r0 : Fin 4 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
  fun x =>
    if x = a then 0
    else if x = b then 1
    else if x = r0 then 2
    else 3

private theorem permFin4_bijective (a b : Fin 4) (hab : a ≠ b) :
    Function.Injective (permFin4 a b) ∧ Function.Surjective (permFin4 a b) := by
  constructor
  · intro x y hxy
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl
    all_goals first
      | exact False.elim (hab rfl)
      | (rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
         rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
         first | rfl | exact absurd hxy (by decide))
  · intro y
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl
    all_goals first
      | exact False.elim (hab rfl)
      | (rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
          first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
                | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩)

private theorem twin_word_8_window (w : Fin 8 → Fin 4)
    (htwice : ∀ c : Fin 4, ∃ i j : Fin 8, i ≠ j ∧ w i = c ∧ w j = c ∧
      ∀ k : Fin 8, w k = c → k = i ∨ k = j)
    (hnoadj : ∀ i : Fin 8, w i ≠ w ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) :
    (∃ s : Fin 8, has4DistinctWindow w s) ∨
    (∃ s : Fin 8, ∃ c1 c2 : Fin 4, has2ColorWindow w s c1 c2) := by
  have h01 : w 0 ≠ w 1 := hnoadj 0
  have ⟨hpinj, hpsurj⟩ := permFin4_bijective (w 0) (w 1) h01
  let σ := permFin4 (w 0) (w 1)
  let w' : Fin 8 → Fin 4 := fun i => σ (w i)
  have htwice' : ∀ c : Fin 4, ∃ i j : Fin 8, i ≠ j ∧ w' i = c ∧ w' j = c ∧
      ∀ k : Fin 8, w' k = c → k = i ∨ k = j := by
    intro c
    rcases hpsurj c with ⟨c0, rfl⟩
    rcases htwice c0 with ⟨i, j, hij, hi, hj, hall⟩
    exact ⟨i, j, hij, congrArg σ hi, congrArg σ hj, fun k hk => hall k (hpinj hk)⟩
  have hnoadj' : ∀ i : Fin 8, w' i ≠ w' ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ :=
    fun i heq => hnoadj i (hpinj heq)
  have h0' : w' 0 = 0 := by simp [w', σ, permFin4]
  have h1' : w' 1 = 1 := by simp [w', σ, permFin4, h01.symm]
  rcases twin_word_8_window_normalized w' htwice' hnoadj' h0' h1' with
    ⟨s, hs⟩ | ⟨s, c1, c2, hne, hwin⟩
  · left
    refine ⟨s, fun e => hs.1 (congrArg σ e), fun e => hs.2.1 (congrArg σ e),
      fun e => hs.2.2.1 (congrArg σ e), fun e => hs.2.2.2.1 (congrArg σ e),
      fun e => hs.2.2.2.2.1 (congrArg σ e), fun e => hs.2.2.2.2.2 (congrArg σ e)⟩
  · right
    rcases hpsurj c1 with ⟨d1, rfl⟩
    rcases hpsurj c2 with ⟨d2, rfl⟩
    refine ⟨s, d1, d2, fun e => hne (congrArg σ e), fun d => ?_⟩
    rcases hwin d with h | h
    · exact Or.inl (hpinj h)
    · exact Or.inr (hpinj h)

private theorem twin_word_6_window (w : Fin 6 → Fin 4)
    (htwice : ∀ i : Fin 6, ∃ j : Fin 6, j ≠ i ∧ w j = w i ∧
      ∀ k : Fin 6, w k = w i → k = i ∨ k = j)
    (hnoadj : ∀ i : Fin 6, w i ≠ w ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) :
    ∃ s : Fin 6,
      let i0 := s
      let i1 : Fin 6 := ⟨(s.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin 6 := ⟨(s.val + 2) % 6, Nat.mod_lt _ (by omega)⟩
      w i0 ≠ w i1 ∧ w i0 ≠ w i2 ∧ w i1 ≠ w i2 := by
  have h01 : w 0 ≠ w 1 := hnoadj 0
  have h12 : w 1 ≠ w 2 := hnoadj 1
  by_cases h02 : w 0 = w 2
  · have h23 : w 2 ≠ w 3 := hnoadj 2
    have h13 : w 1 ≠ w 3 := by
      intro heq
      have h4_ne0 : w 4 ≠ w 0 := by
        intro h40
        rcases htwice 0 with ⟨j, _, _, hall⟩
        rcases hall 2 h02.symm with h | rfl
        · exact absurd h (by decide)
        · rcases hall 4 h40 with h | h <;> exact absurd h (by decide)
      have h4_ne1 : w 4 ≠ w 1 := by
        intro h41
        rcases htwice 1 with ⟨j, _, _, hall⟩
        rcases hall 3 heq.symm with h | rfl
        · exact absurd h (by decide)
        · rcases hall 4 h41 with h | h <;> exact absurd h (by decide)
      rcases htwice 4 with ⟨j, hj4, hjw, _⟩
      have hj5 : j = 5 := by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (h4_ne0 hjw.symm)
        · exact False.elim (h4_ne1 hjw.symm)
        · exact False.elim (h4_ne0 (hjw.symm.trans h02.symm))
        · exact False.elim (h4_ne1 (hjw.symm.trans heq.symm))
        · exact False.elim (hj4 rfl)
        · rfl
      rw [hj5] at hjw
      exact hnoadj 4 hjw.symm
    exact ⟨1, h12, h13, h23⟩
  · exact ⟨0, h01, h02, h12⟩

private theorem u8_bisect_from_distinct_half_arc {L half : Nat} (hL : L ≥ 2)
    (hL_eq : L = 2 * half) (hhalf : 1 ≤ half)
    (u : Fin L → BitVec 4) (hinj : Function.Injective u) (hu : ∀ i, inU8 (u i))
    (hpairs : ∀ i : Fin L, ∃ j : Fin L, j ≠ i ∧ u8Pair (u j) = u8Pair (u i))
    (start : Fin L)
    (hdist : ∀ a b : Fin L, inCyclicArc start half a → inCyclicArc start half b →
      u8Pair (u a) = u8Pair (u b) → a = b) :
    ∃ mask : BitVec 4, ExactlyTwoCrossings hL (dotFunctional mask) (fun i => bvToVec (u i)) := by
  let findInArc (c : Fin 4) : Bool :=
    match (List.finRange L).find? (fun i => decide (inCyclicArc start half i) && (u8Pair (u i) == c)) with
    | some i => u8Bit0 (u i)
    | none => false
  have hfind_arc : ∀ i : Fin L, inCyclicArc start half i →
      findInArc (u8Pair (u i)) = u8Bit0 (u i) := by
    intro i hi
    dsimp only [findInArc]
    have hex : ∃ j ∈ List.finRange L,
        (decide (inCyclicArc start half j) && (u8Pair (u j) == u8Pair (u i))) = true :=
      ⟨i, List.mem_finRange i, by simp [hi]⟩
    cases hres : (List.finRange L).find?
        (fun j => decide (inCyclicArc start half j) && (u8Pair (u j) == u8Pair (u i))) with
    | none =>
      rcases hex with ⟨j, hjm, hjp⟩
      exact absurd ((List.find?_eq_none.mp hres) j hjm) (by simp [hjp])
    | some j =>
      have hjp := List.find?_some hres
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hjp
      have hji : j = i := hdist j i hjp.1 hi hjp.2
      rw [hji]
  have htwin_in_arc : ∀ i : Fin L, ¬ inCyclicArc start half i →
      ∃ j : Fin L, inCyclicArc start half j ∧ u8Pair (u j) = u8Pair (u i) ∧ j ≠ i := by
    intro i hi_out
    apply Classical.byContradiction
    intro hnone
    let arcList : List (Fin L) := (List.finRange L).filter (fun a => decide (inCyclicArc start half a))
    let outList : List (Fin L) := (List.finRange L).filter (fun a => !decide (inCyclicArc start half a))
    have htwin_exists : ∀ a : Fin L, inCyclicArc start half a →
        ∃ b : Fin L, ¬ inCyclicArc start half b ∧ u8Pair (u b) = u8Pair (u a) ∧ b ≠ i := by
      intro a ha
      rcases hpairs a with ⟨b, hba, hbp⟩
      have hb_out : ¬ inCyclicArc start half b := fun hbin => hba (hdist b a hbin ha hbp)
      have hbi : b ≠ i := by
        intro hbe
        subst hbe
        exact hnone ⟨a, ha, hbp.symm, fun e => hi_out (e ▸ ha)⟩
      exact ⟨b, hb_out, hbp, hbi⟩
    have harc_nd : (arcList.map (fun a => u8Pair (u a))).Nodup :=
      list_nodup_map_inj_on _ arcList (List.Pairwise.filter _ (List.nodup_finRange L)) (by
        intro a ha b hb heq
        simp only [arcList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
        exact hdist a b ha hb heq)
    have hsub : ∀ c ∈ arcList.map (fun a => u8Pair (u a)),
        c ∈ (outList.erase i).map (fun b => u8Pair (u b)) := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
      simp only [arcList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
      rcases htwin_exists a ha with ⟨b, hbout, hbp, hbi⟩
      refine List.mem_map.mpr ⟨b, ?_, hbp⟩
      rw [List.mem_erase_of_ne hbi]
      simp [outList, hbout]
    have hle := list_card_le_of_nodup_subset _ _ harc_nd hsub
    simp only [List.length_map] at hle
    have hsplit_len : arcList.length + outList.length = L := by
      have hpart : ∀ (xs : List (Fin L)) (p : Fin L → Bool),
          (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
        intro xs p
        induction xs with
        | nil => simp
        | cons x xs ih =>
          cases hp : p x <;> simp [hp] <;> omega
      have := hpart (List.finRange L) (fun a => decide (inCyclicArc start half a))
      simpa [arcList, outList] using this
    have harc_ge : half ≤ arcList.length := by
      let shiftList : List (Fin L) := (List.finRange half).map (fun d => cycShift hL start d.val)
      have hsh_nd : shiftList.Nodup :=
        list_nodup_map_inj_on _ (List.finRange half) (List.nodup_finRange half) (by
          intro a _ b _ heq
          have hv : (start.val + a.val) % L = (start.val + b.val) % L := congrArg Fin.val heq
          have ha := a.isLt; have hb := b.isLt; have hs := start.isLt
          apply Fin.ext
          by_cases h1 : start.val + a.val < L <;> by_cases h2 : start.val + b.val < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
          · have hmod2 : (start.val + b.val) % L = start.val + b.val - L := by
              rw [Nat.mod_eq_sub_mod (by omega)]
              exact Nat.mod_eq_of_lt (by omega)
            rw [Nat.mod_eq_of_lt h1, hmod2] at hv; omega
          · have hmod1 : (start.val + a.val) % L = start.val + a.val - L := by
              rw [Nat.mod_eq_sub_mod (by omega)]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hmod1, Nat.mod_eq_of_lt h2] at hv; omega
          · have hmod1 : (start.val + a.val) % L = start.val + a.val - L := by
              rw [Nat.mod_eq_sub_mod (by omega)]
              exact Nat.mod_eq_of_lt (by omega)
            have hmod2 : (start.val + b.val) % L = start.val + b.val - L := by
              rw [Nat.mod_eq_sub_mod (by omega)]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hmod1, hmod2] at hv; omega)
      have hsh_sub : ∀ x ∈ shiftList, x ∈ arcList := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
        simp only [arcList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        change ((start.val + d.val) % L + L - start.val) % L < half
        have hd := d.isLt; have hs := start.isLt
        by_cases hwrap : start.val + d.val < L
        · rw [Nat.mod_eq_of_lt hwrap]
          have : start.val + d.val + L - start.val = d.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact hd
        · have hmod : (start.val + d.val) % L = start.val + d.val - L := by
            rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : start.val + d.val - L + L - start.val = d.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; exact hd
      have hle' := list_card_le_of_nodup_subset shiftList arcList hsh_nd hsh_sub
      simpa [shiftList] using hle'
    have hi_outList : i ∈ outList := by simp [outList, hi_out]
    have herase : (outList.erase i).length + 1 = outList.length := by
      have := List.length_erase_of_mem hi_outList
      have hpos : 0 < outList.length := List.length_pos_of_mem hi_outList
      omega
    omega
  let mpair := u8TransversalMask findInArc
  refine ⟨mpair.1, exactlyTwoCrossings_of_cyclicArc hL (dotFunctional mpair.1)
    (dotFunctional_isF2Linear mpair.1) (fun i => bvToVec (u i)) start half hhalf (by omega)
    mpair.2 ?_⟩
  intro i
  rw [u8TransversalMask_spec findInArc (u i) (hu i)]
  by_cases hi : inCyclicArc start half i
  · split
    · rw [hfind_arc i hi]
      cases mpair.2 <;> cases u8Bit0 (u i) <;> decide
    · contradiction
  · split
    · contradiction
    · rcases htwin_in_arc i hi with ⟨j, hjin, hjp, hji⟩
      rw [← hjp, hfind_arc j hjin]
      have hbit_ne : u8Bit0 (u j) ≠ u8Bit0 (u i) := by
        intro heq
        exact hji (hinj (u8_eq_of_pair_bit0 (hu j) (hu i) hjp heq))
      cases hj0 : u8Bit0 (u j) <;> cases hi0 : u8Bit0 (u i) <;> cases mpair.2 <;>
        simp [hj0, hi0] at hbit_ne ⊢

/-- Theorem 2C (Universal Cycle-Bisection Theorem for `U_8 = {0,1,2,3,4,5,8,9}`, `m = 8, k = 4`):
    For EVERY cycle length `L >= 2` and EVERY injective `u : Fin L -> BitVec 4` valued in `U_8`,
    there exists a linear functional `mask : BitVec 4` crossing the cycle at EXACTLY two indices!
    (Pure structural proof -- ZERO `native_decide`, ZERO brute force!) -/
theorem u8_cycle_bisection {L : Nat} (hL : L ≥ 2)
    (u : Fin L → BitVec 4) (hinj : Function.Injective u) (hu : ∀ i, inU8 (u i)) :
    ∃ mask : BitVec 4, ExactlyTwoCrossings hL (dotFunctional mask) (fun i => bvToVec (u i)) := by
  by_cases hsingle : ∃ i0 : Fin L, ∀ j : Fin L, u8Pair (u j) = u8Pair (u i0) → j = i0
  · rcases hsingle with ⟨i0, hi0⟩
    let mp := u8SinglePairMask (u8Pair (u i0))
    refine ⟨mp.1, exactlyTwoCrossings_of_cyclicArc hL (dotFunctional mp.1)
      (dotFunctional_isF2Linear mp.1) (fun i => bvToVec (u i)) i0 1 (by omega) (by omega) mp.2 ?_⟩
    intro i
    rw [u8SinglePairMask_spec (u8Pair (u i0)) (u i) (hu i)]
    have hiff : u8Pair (u i) = u8Pair (u i0) ↔ inCyclicArc i0 1 i := by
      constructor
      · intro hp
        have heq := hi0 i hp
        subst heq
        show (i.val + L - i.val) % L < 1
        have : i.val + L - i.val = L := by omega
        rw [this, Nat.mod_self]; omega
      · intro harc
        have h0 : (i.val + L - i0.val) % L = 0 := by omega
        have hi := i.isLt; have hi0lt := i0.isLt
        have heq : i = i0 := by
          apply Fin.ext
          by_cases hge : i0.val ≤ i.val
          · have : (i.val + L - i0.val) % L = i.val - i0.val := by
              have : i.val + L - i0.val = (i.val - i0.val) + L := by omega
              rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
            omega
          · have : (i.val + L - i0.val) % L = i.val + L - i0.val := Nat.mod_eq_of_lt (by omega)
            omega
        rw [heq]
    by_cases h : u8Pair (u i) = u8Pair (u i0)
    · have ha : inCyclicArc i0 1 i := hiff.mp h
      simp [h, ha, mp]
    · have ha : ¬ inCyclicArc i0 1 i := fun ha => h (hiff.mpr ha)
      simp [h, ha, mp]
  · have hpairs : ∀ i : Fin L, ∃ j : Fin L, j ≠ i ∧ u8Pair (u j) = u8Pair (u i) := by
      intro i
      apply Classical.byContradiction
      intro hno
      apply hsingle
      refine ⟨i, fun j hjp => ?_⟩
      apply Classical.byContradiction
      intro hji
      exact hno ⟨j, hji, hjp⟩
    by_cases hL2 : L = 2
    · subst hL2
      refine ⟨1#4, ?_⟩
      rcases hpairs 0 with ⟨j, hj0, hjp⟩
      have hj1 : j = 1 := by
        rcases fin2_cases j with rfl | rfl
        · exact False.elim (hj0 rfl)
        · rfl
      subst hj1
      have hbit_ne : u8Bit0 (u 0) ≠ u8Bit0 (u 1) := fun hb =>
        (by decide : (1 : Fin 2) ≠ 0) (hinj (u8_eq_of_pair_bit0 (hu 1) (hu 0) hjp hb.symm))
      have hdot1 : ∀ v : BitVec 4, dotFunctional 1#4 (bvToVec v) = u8Bit0 v := by
        intro v
        simp only [dotFunctional, bvToVec, u8Bit0, xorFin, Fin.val_last, Fin.val_castSucc]
        simp
      refine exactlyTwoCrossings_of_cyclicArc (by omega) (dotFunctional 1#4)
        (dotFunctional_isF2Linear 1#4) (fun i => bvToVec (u i)) 0 1 (by omega) (by omega)
        (u8Bit0 (u 0)) ?_
      intro i
      rcases fin2_cases i with rfl | rfl
      · rw [hdot1 (u 0)]
        have ha : inCyclicArc (0 : Fin 2) 1 (0 : Fin 2) := by decide
        split <;> first | rfl | contradiction
      · rw [hdot1 (u 1)]
        have ha : ¬ inCyclicArc (0 : Fin 2) 1 (1 : Fin 2) := by decide
        split
        · contradiction
        · cases h0 : u8Bit0 (u 0) <;> cases h1 : u8Bit0 (u 1) <;> simp [h0, h1] at hbit_ne ⊢
    · by_cases hadj : ∃ i0 : Fin L, u8Pair (u i0) = u8Pair (u (cycNext hL i0))
      · rcases hadj with ⟨i0, hi0⟩
        let mp := u8SinglePairMask (u8Pair (u i0))
        refine ⟨mp.1, exactlyTwoCrossings_of_cyclicArc hL (dotFunctional mp.1)
          (dotFunctional_isF2Linear mp.1) (fun i => bvToVec (u i)) i0 2 (by omega) (by omega) mp.2 ?_⟩
        intro i
        rw [u8SinglePairMask_spec (u8Pair (u i0)) (u i) (hu i)]
        have hiff : u8Pair (u i) = u8Pair (u i0) ↔ inCyclicArc i0 2 i := by
          constructor
          · intro hp
            rcases pair_at_most_two u hinj hu i0 (cycNext hL i0) i hi0 hp.symm with h | h | h
            · exact False.elim (cycNext_ne_self hL i0 h.symm)
            · subst h
              show (i0.val + L - i0.val) % L < 2
              have : i0.val + L - i0.val = L := by omega
              rw [this, Nat.mod_self]; omega
            · subst h
              show ((cycNext hL i0).val + L - i0.val) % L < 2
              rw [dist_cycNext_eq hL i0 i0]
              have : i0.val + L - i0.val = L := by omega
              rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · intro harc
            have hi := i.isLt; have hi0lt := i0.isLt
            have h01 : (i.val + L - i0.val) % L = 0 ∨ (i.val + L - i0.val) % L = 1 := by omega
            rcases h01 with h0 | h1
            · have heq : i = i0 := by
                apply Fin.ext
                by_cases hge : i0.val ≤ i.val
                · have : (i.val + L - i0.val) % L = i.val - i0.val := by
                    have : i.val + L - i0.val = (i.val - i0.val) + L := by omega
                    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                  omega
                · have : (i.val + L - i0.val) % L = i.val + L - i0.val := Nat.mod_eq_of_lt (by omega)
                  omega
              rw [heq]
            · have heq : i = cycNext hL i0 := by
                apply Fin.ext
                change i.val = (i0.val + 1) % L
                by_cases hge : i0.val ≤ i.val
                · have : (i.val + L - i0.val) % L = i.val - i0.val := by
                    have : i.val + L - i0.val = (i.val - i0.val) + L := by omega
                    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                  have hi_eq : i.val = i0.val + 1 := by omega
                  rw [hi_eq, Nat.mod_eq_of_lt (by omega)]
                · have : (i.val + L - i0.val) % L = i.val + L - i0.val := Nat.mod_eq_of_lt (by omega)
                  have hi0L : i0.val + 1 = L := by omega
                  have hi_eq : i.val = 0 := by omega
                  rw [hi_eq, hi0L, Nat.mod_self]
              rw [heq]; exact hi0.symm
        by_cases h : u8Pair (u i) = u8Pair (u i0)
        · have ha : inCyclicArc i0 2 i := hiff.mp h
          simp [h, ha, mp]
        · have ha : ¬ inCyclicArc i0 2 i := fun ha => h (hiff.mpr ha)
          simp [h, ha, mp]
      · have hnoadj : ∀ i : Fin L, u8Pair (u i) ≠ u8Pair (u (cycNext hL i)) :=
          fun i heq => hadj ⟨i, heq⟩
        have hL_le8 : L ≤ 8 := u8_len_le_eight u hinj hu
        have hL_even : L % 2 = 0 := by
          have hcnt : ∀ c : Fin 4, countPair (fun i => u8Pair (u i)) c = 0 ∨
              countPair (fun i => u8Pair (u i)) c = 2 := by
            intro c
            by_cases hex : ∃ i : Fin L, u8Pair (u i) = c
            · right
              rcases hex with ⟨i, hi⟩
              rcases hpairs i with ⟨j, hji, hjp⟩
              have hj : u8Pair (u j) = c := hjp.trans hi
              have hall : ∀ k : Fin L, u8Pair (u k) = c ↔ (k = i ∨ k = j) := by
                intro k
                constructor
                · intro hk
                  rcases pair_at_most_two u hinj hu i j k hjp.symm (hi.trans hk.symm) with h | h | h
                  · exact False.elim (hji h.symm)
                  · exact Or.inl h.symm
                  · exact Or.inr h.symm
                · rintro (rfl | rfl) <;> assumption
              unfold countPair
              rw [List.countP_eq_length_filter]
              have hnd : ((List.finRange L).filter (fun k => u8Pair (u k) == c)).Nodup :=
                List.Pairwise.filter _ (List.nodup_finRange L)
              have hsub1 : ∀ x ∈ (List.finRange L).filter (fun k => u8Pair (u k) == c), x ∈ [i, j] := by
                intro x hx
                simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hx
                rcases (hall x).mp hx with rfl | rfl <;> simp
              have hsub2 : ∀ x ∈ [i, j], x ∈ (List.finRange L).filter (fun k => u8Pair (u k) == c) := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
                rcases hx with rfl | rfl
                · exact hi
                · exact hj
              have hle1 := list_card_le_of_nodup_subset _ [i, j] hnd hsub1
              have hnd2 : ([i, j] : List (Fin L)).Nodup := by
                simp [List.nodup_cons, hji.symm]
              have hle2 := list_card_le_of_nodup_subset [i, j] _ hnd2 hsub2
              exact Nat.le_antisymm hle1 hle2
            · left
              unfold countPair
              rw [List.countP_eq_zero]
              intro k _
              simp only [beq_iff_eq]
              exact fun hk => hex ⟨k, hk⟩
          have hsum : ∀ (xs : List (Fin L)),
              xs.countP (fun i => u8Pair (u i) == 0) +
              xs.countP (fun i => u8Pair (u i) == 1) +
              xs.countP (fun i => u8Pair (u i) == 2) +
              xs.countP (fun i => u8Pair (u i) == 3) = xs.length := by
            intro xs
            induction xs with
            | nil => simp
            | cons x xs ih =>
              simp only [List.countP_cons, List.length_cons]
              rcases fin4_cases (u8Pair (u x)) with hc | hc | hc | hc <;>
                (rw [hc]; simp; omega)
          have hLsum := hsum (List.finRange L)
          simp only [List.length_finRange] at hLsum
          change countPair (fun i => u8Pair (u i)) 0 + countPair (fun i => u8Pair (u i)) 1 +
            countPair (fun i => u8Pair (u i)) 2 + countPair (fun i => u8Pair (u i)) 3 = L at hLsum
          rcases hcnt 0 with h0 | h0 <;> rcases hcnt 1 with h1 | h1 <;>
          rcases hcnt 2 with h2 | h2 <;> rcases hcnt 3 with h3 | h3 <;> omega
        have hL468 : L = 4 ∨ L = 6 ∨ L = 8 := by omega
        rcases hL468 with rfl | rfl | rfl
        · -- Subcase L = 4
          refine u8_bisect_from_distinct_half_arc (half := 2) (by omega) rfl (by omega) u hinj hu hpairs 0 ?_
          intro a b ha hb hpeq
          have ha01 : a = 0 ∨ a = 1 := by
            rcases fin4_cases a with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd ha (by decide)
            · exact absurd ha (by decide)
          have hb01 : b = 0 ∨ b = 1 := by
            rcases fin4_cases b with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hb (by decide)
            · exact absurd hb (by decide)
          have h01 : u8Pair (u 0) ≠ u8Pair (u 1) := hnoadj 0
          rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
          · rfl
          · exact False.elim (h01 hpeq)
          · exact False.elim (h01 hpeq.symm)
          · rfl
        · -- Subcase L = 6
          have htw6 : ∀ i : Fin 6, ∃ j : Fin 6, j ≠ i ∧ u8Pair (u j) = u8Pair (u i) ∧
              ∀ k : Fin 6, u8Pair (u k) = u8Pair (u i) → k = i ∨ k = j := by
            intro i
            rcases hpairs i with ⟨j, hji, hjp⟩
            refine ⟨j, hji, hjp, fun k hk => ?_⟩
            rcases pair_at_most_two u hinj hu i j k hjp.symm hk.symm with h | h | h
            · exact False.elim (hji h.symm)
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          rcases twin_word_6_window (fun i => u8Pair (u i)) htw6 hnoadj with ⟨s, hs01, hs02, hs12⟩
          refine u8_bisect_from_distinct_half_arc (half := 3) (by omega) rfl (by omega) u hinj hu hpairs s ?_
          intro a b ha hb hpeq
          have hmem3 : ∀ x : Fin 6, inCyclicArc s 3 x →
              x = s ∨ x = ⟨(s.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ ∨
              x = ⟨(s.val + 2) % 6, Nat.mod_lt _ (by omega)⟩ := by
            intro x hx
            rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hx (by decide) | exact Or.inl rfl
                  | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
          rcases hmem3 a ha with ha1 | ha2 | ha3 <;> rcases hmem3 b hb with hb1 | hb2 | hb3
          · rw [ha1, hb1]
          · rw [ha1, hb2] at hpeq; exact False.elim (hs01 hpeq)
          · rw [ha1, hb3] at hpeq; exact False.elim (hs02 hpeq)
          · rw [ha2, hb1] at hpeq; exact False.elim (hs01 hpeq.symm)
          · rw [ha2, hb2]
          · rw [ha2, hb3] at hpeq; exact False.elim (hs12 hpeq)
          · rw [ha3, hb1] at hpeq; exact False.elim (hs02 hpeq.symm)
          · rw [ha3, hb2] at hpeq; exact False.elim (hs12 hpeq.symm)
          · rw [ha3, hb3]
        · -- Subcase L = 8
          have htw8 : ∀ c : Fin 4, ∃ i j : Fin 8, i ≠ j ∧ u8Pair (u i) = c ∧ u8Pair (u j) = c ∧
              ∀ k : Fin 8, u8Pair (u k) = c → k = i ∨ k = j := by
            have hall_hit : ∀ c : Fin 4, ∃ i : Fin 8, u8Pair (u i) = c := by
              intro c
              apply Classical.byContradiction
              intro hno
              have hle6 : ∀ (xs : List (Fin 8)),
                  xs.countP (fun i => u8Pair (u i) == 0) +
                  xs.countP (fun i => u8Pair (u i) == 1) +
                  xs.countP (fun i => u8Pair (u i) == 2) +
                  xs.countP (fun i => u8Pair (u i) == 3) = xs.length := by
                intro xs; induction xs with
                | nil => simp
                | cons x xs ih =>
                  simp only [List.countP_cons, List.length_cons]
                  rcases fin4_cases (u8Pair (u x)) with hc | hc | hc | hc <;>
                    (rw [hc]; simp; omega)
              have hsum := hle6 (List.finRange 8)
              simp only [List.length_finRange] at hsum
              have hle2 : ∀ col : Fin 4, countPair (fun i => u8Pair (u i)) col ≤ 2 := by
                intro col
                by_cases hx : ∃ i : Fin 8, u8Pair (u i) = col
                · rcases hx with ⟨i, hi⟩
                  rcases hpairs i with ⟨j, hji, hjp⟩
                  unfold countPair
                  rw [List.countP_eq_length_filter]
                  have hsub : ∀ x ∈ (List.finRange 8).filter (fun k => u8Pair (u k) == col),
                      x ∈ [i, j] := by
                    intro x hx
                    simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hx
                    rcases pair_at_most_two u hinj hu i j x hjp.symm (hi.trans hx.symm) with h | h | h
                    · exact False.elim (hji h.symm)
                    · simp [h]
                    · simp [h]
                  exact list_card_le_of_nodup_subset _ [i, j]
                    (List.Pairwise.filter _ (List.nodup_finRange 8)) hsub
                · unfold countPair
                  rw [List.countP_eq_zero.mpr (fun k _ => by simp only [beq_iff_eq]; exact fun hk => hx ⟨k, hk⟩)]
                  omega
              have hc0 : countPair (fun i => u8Pair (u i)) c = 0 := by
                unfold countPair
                exact List.countP_eq_zero.mpr (fun k _ => by simp only [beq_iff_eq]; exact fun hk => hno ⟨k, hk⟩)
              have h0 := hle2 0; have h1 := hle2 1; have h2 := hle2 2; have h3 := hle2 3
              change countPair (fun i => u8Pair (u i)) 0 + countPair (fun i => u8Pair (u i)) 1 +
                countPair (fun i => u8Pair (u i)) 2 + countPair (fun i => u8Pair (u i)) 3 = 8 at hsum
              rcases fin4_cases c with rfl | rfl | rfl | rfl <;> omega
            intro c
            rcases hall_hit c with ⟨i, hi⟩
            rcases hpairs i with ⟨j, hji, hjp⟩
            refine ⟨i, j, hji.symm, hi, hjp.trans hi, fun k hk => ?_⟩
            rcases pair_at_most_two u hinj hu i j k hjp.symm (hi.trans hk.symm) with h | h | h
            · exact False.elim (hji h.symm)
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          rcases twin_word_8_window (fun i => u8Pair (u i)) htw8 hnoadj with
            ⟨s, hs⟩ | ⟨s, c1, c2, hne, hwin⟩
          · refine u8_bisect_from_distinct_half_arc (half := 4) (by omega) rfl (by omega) u hinj hu hpairs s ?_
            intro a b ha hb hpeq
            have hmem4 : ∀ x : Fin 8, inCyclicArc s 4 x →
                x = s ∨ x = ⟨(s.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ ∨
                x = ⟨(s.val + 2) % 8, Nat.mod_lt _ (by omega)⟩ ∨
                x = ⟨(s.val + 3) % 8, Nat.mod_lt _ (by omega)⟩ := by
              intro x hx
              rcases fin8_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd hx (by decide) | exact Or.inl rfl
                    | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
                    | exact Or.inr (Or.inr (Or.inr rfl))
            rcases hmem4 a ha with ha0 | ha1 | ha2 | ha3 <;>
            rcases hmem4 b hb with hb0 | hb1 | hb2 | hb3
            · rw [ha0, hb0]
            · rw [ha0, hb1] at hpeq; exact False.elim (hs.1 hpeq)
            · rw [ha0, hb2] at hpeq; exact False.elim (hs.2.1 hpeq)
            · rw [ha0, hb3] at hpeq; exact False.elim (hs.2.2.1 hpeq)
            · rw [ha1, hb0] at hpeq; exact False.elim (hs.1 hpeq.symm)
            · rw [ha1, hb1]
            · rw [ha1, hb2] at hpeq; exact False.elim (hs.2.2.2.1 hpeq)
            · rw [ha1, hb3] at hpeq; exact False.elim (hs.2.2.2.2.1 hpeq)
            · rw [ha2, hb0] at hpeq; exact False.elim (hs.2.1 hpeq.symm)
            · rw [ha2, hb1] at hpeq; exact False.elim (hs.2.2.2.1 hpeq.symm)
            · rw [ha2, hb2]
            · rw [ha2, hb3] at hpeq; exact False.elim (hs.2.2.2.2.2 hpeq)
            · rw [ha3, hb0] at hpeq; exact False.elim (hs.2.2.1 hpeq.symm)
            · rw [ha3, hb1] at hpeq; exact False.elim (hs.2.2.2.2.1 hpeq.symm)
            · rw [ha3, hb2] at hpeq; exact False.elim (hs.2.2.2.2.2 hpeq.symm)
            · rw [ha3, hb3]
          · let mp := u8TwoPairMask c1 c2
            refine ⟨mp.1, exactlyTwoCrossings_of_cyclicArc (by omega) (dotFunctional mp.1)
              (dotFunctional_isF2Linear mp.1) (fun i => bvToVec (u i)) s 4 (by omega) (by omega) mp.2 ?_⟩
            intro i
            rw [u8TwoPairMask_spec c1 c2 hne (u i) (hu i)]
            have hiff : (u8Pair (u i) = c1 ∨ u8Pair (u i) = c2) ↔ inCyclicArc s 4 i := by
              constructor
              · intro hcol
                apply Classical.byContradiction
                intro hout
                have hne_i : i ≠ s ∧ i ≠ ⟨(s.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ ∧
                    i ≠ ⟨(s.val + 2) % 8, Nat.mod_lt _ (by decide)⟩ ∧
                    i ≠ ⟨(s.val + 3) % 8, Nat.mod_lt _ (by decide)⟩ := by
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro heq; apply hout; rw [heq]
                    rcases fin8_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  · intro heq; apply hout; rw [heq]
                    rcases fin8_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  · intro heq; apply hout; rw [heq]
                    rcases fin8_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  · intro heq; apply hout; rw [heq]
                    rcases fin8_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                have hwin_nd : ([s, ⟨(s.val + 1) % 8, Nat.mod_lt _ (by decide)⟩,
                    ⟨(s.val + 2) % 8, Nat.mod_lt _ (by decide)⟩,
                    ⟨(s.val + 3) % 8, Nat.mod_lt _ (by decide)⟩] : List (Fin 8)).Nodup := by
                  rcases fin8_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                let i0 : Fin 8 := s
                let i1 : Fin 8 := ⟨(s.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
                let i2 : Fin 8 := ⟨(s.val + 2) % 8, Nat.mod_lt _ (by decide)⟩
                let i3 : Fin 8 := ⟨(s.val + 3) % 8, Nat.mod_lt _ (by decide)⟩
                have h5nd : ([i0, i1, i2, i3, i] : List (Fin 8)).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hwin_nd ⊢
                  rcases hwin_nd with ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c0, _⟩
                  exact ⟨⟨a1, a2, a3, hne_i.1.symm⟩, ⟨b1, b2, hne_i.2.1.symm⟩,
                    ⟨c0, hne_i.2.2.1.symm⟩, hne_i.2.2.2.symm, by simp⟩
                rcases htw8 c1 with ⟨a1, b1, _, _, _, hall1⟩
                rcases htw8 c2 with ⟨a2, b2, _, _, _, hall2⟩
                have hsub : ∀ x ∈ ([i0, i1, i2, i3, i] : List (Fin 8)), x ∈ [a1, b1, a2, b2] := by
                  intro x hx
                  have hxcol : u8Pair (u x) = c1 ∨ u8Pair (u x) = c2 := by
                    rcases List.mem_cons.mp hx with h | hx
                    · rw [h]
                      have hw0 := hwin 0
                      dsimp only at hw0
                      have hs0 : (⟨(s.val + (0 : Fin 4).val) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i0 := by
                        apply Fin.ext; simp [i0, Nat.mod_eq_of_lt s.isLt]
                      rw [hs0] at hw0; exact hw0
                    · rcases List.mem_cons.mp hx with h | hx
                      · rw [h]; exact hwin 1
                      · rcases List.mem_cons.mp hx with h | hx
                        · rw [h]; exact hwin 2
                        · rcases List.mem_cons.mp hx with h | hx
                          · rw [h]; exact hwin 3
                          · rw [List.mem_singleton.mp hx]; exact hcol
                  rcases hxcol with h | h
                  · rcases hall1 x h with rfl | rfl <;> simp
                  · rcases hall2 x h with rfl | rfl <;> simp
                have hle := list_card_le_of_nodup_subset [i0, i1, i2, i3, i] [a1, b1, a2, b2] h5nd hsub
                simp at hle
              · intro harc
                have hmem4 : ∃ d : Fin 4, i = ⟨(s.val + d.val) % 8, Nat.mod_lt _ (by omega)⟩ := by
                  rcases fin8_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals first
                    | exact absurd harc (by decide)
                    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
                rcases hmem4 with ⟨d, hd⟩
                rw [hd]
                exact hwin d
            by_cases h : (u8Pair (u i) = c1 ∨ u8Pair (u i) = c2)
            · have ha : inCyclicArc s 4 i := hiff.mp h
              simp [h, ha, mp]
            · have ha : ¬ inCyclicArc s 4 i := fun ha => h (hiff.mpr ha)
              simp [h, ha, mp]

/-- Corollary 2D (`m = 6, k = 3` Cycle-Bisection Theorem for `U_6 = {0,1,2,3,4,5} ⊂ F_2^3`):
    Directly deduced from `u8_cycle_bisection` by zero-padding bit 3! -/
theorem u6_cycle_bisection {L : Nat} (hL : L ≥ 2)
    (u : Fin L → BitVec 3) (hinj : Function.Injective u) (hu : ∀ i, inU6 (u i)) :
    ∃ mask : BitVec 3, ExactlyTwoCrossings hL (dotFunctional mask) (fun i => bvToVec (u i)) := by
  let lift : BitVec 3 → BitVec 4 := fun v => BitVec.setWidth 4 v
  have hlift_inj : Function.Injective (fun i => lift (u i)) := by
    intro i j heq
    apply hinj
    have hval := congrArg BitVec.toNat heq
    simp only [lift, BitVec.toNat_setWidth] at hval
    have hi : (u i).toNat < 2 ^ 4 := Nat.lt_trans (u i).isLt (by decide)
    have hj : (u j).toNat < 2 ^ 4 := Nat.lt_trans (u j).isLt (by decide)
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact BitVec.eq_of_toNat_eq hval
  have hlift_u8 : ∀ i, inU8 (lift (u i)) := by
    intro i
    rcases hu i with h | h | h | h | h | h <;> rw [h] <;> simp [lift, inU8]
  rcases u8_cycle_bisection hL (fun i => lift (u i)) hlift_inj hlift_u8 with ⟨mask4, hcross⟩
  let mask3 : BitVec 3 := BitVec.setWidth 3 mask4
  have hdot_eq : ∀ v w : BitVec 3,
      dotFunctional mask3 (fun a => xor (bvToVec v a) (bvToVec w a)) =
      dotFunctional mask4 (fun a => xor (bvToVec (lift v) a) (bvToVec (lift w) a)) := by
    intro v w
    have hv3 : v.getLsbD 3 = false := BitVec.getLsbD_of_ge v 3 (by decide)
    have hw3 : w.getLsbD 3 = false := BitVec.getLsbD_of_ge w 3 (by decide)
    simp only [dotFunctional, bvToVec, lift, mask3, xorFin, Fin.val_last, Fin.val_castSucc,
      BitVec.getLsbD_setWidth, hv3, hw3]
    simp
  rcases hcross with ⟨s, t, hst, hs, ht, hother⟩
  refine ⟨mask3, s, t, hst, ?_, ?_, ?_⟩
  · rw [hdot_eq]; exact hs
  · rw [hdot_eq]; exact ht
  · intro i his hit; rw [hdot_eq]; exact hother i his hit

/-- Corollary 2E (`m = 4, k = 2` Universal Cycle-Bisection Theorem for `U_4 = {0,1,2,3} ⊂ F_2^2`):
    Directly deduced from `u6_cycle_bisection` by zero-padding bit 2! -/
theorem u4_cycle_bisection {L : Nat} (hL : L ≥ 2)
    (u : Fin L → BitVec 2) (hinj : Function.Injective u) (hu : ∀ i, inU4 (u i)) :
    ∃ mask : BitVec 2, ExactlyTwoCrossings hL (dotFunctional mask) (fun i => bvToVec (u i)) := by
  let lift : BitVec 2 → BitVec 3 := fun v => BitVec.setWidth 3 v
  have hlift_inj : Function.Injective (fun i => lift (u i)) := by
    intro i j heq
    apply hinj
    have hval := congrArg BitVec.toNat heq
    simp only [lift, BitVec.toNat_setWidth] at hval
    have hi : (u i).toNat < 2 ^ 3 := Nat.lt_trans (u i).isLt (by decide)
    have hj : (u j).toNat < 2 ^ 3 := Nat.lt_trans (u j).isLt (by decide)
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact BitVec.eq_of_toNat_eq hval
  have hlift_u6 : ∀ i, inU6 (lift (u i)) := by
    intro i
    rcases hu i with h | h | h | h <;> rw [h] <;> simp [lift, inU6]
  rcases u6_cycle_bisection hL (fun i => lift (u i)) hlift_inj hlift_u6 with ⟨mask3, hcross⟩
  let mask2 : BitVec 2 := BitVec.setWidth 2 mask3
  have hdot_eq : ∀ v w : BitVec 2,
      dotFunctional mask2 (fun a => xor (bvToVec v a) (bvToVec w a)) =
      dotFunctional mask3 (fun a => xor (bvToVec (lift v) a) (bvToVec (lift w) a)) := by
    intro v w
    have hv2 : v.getLsbD 2 = false := BitVec.getLsbD_of_ge v 2 (by decide)
    have hw2 : w.getLsbD 2 = false := BitVec.getLsbD_of_ge w 2 (by decide)
    simp only [dotFunctional, bvToVec, lift, mask2, xorFin, Fin.val_last, Fin.val_castSucc,
      BitVec.getLsbD_setWidth, hv2, hw2]
    simp
  rcases hcross with ⟨s, t, hst, hs, ht, hother⟩
  refine ⟨mask2, s, t, hst, ?_, ?_, ?_⟩
  · rw [hdot_eq]; exact hs
  · rw [hdot_eq]; exact ht
  · intro i his hit; rw [hdot_eq]; exact hother i his hit

/-- End-to-End MR Rank-1 Non-Vanishing for `U_4` (`m = 4, k = 2`, field size `N^2`). -/
theorem mr_rank1_U4_no_zero_cycle {r L : Nat} (hL : L ≥ 2)
    (u : Fin L → BitVec 2) (hu_inj : Function.Injective u) (hu : ∀ i, inU4 (u i))
    (x : Fin L → Fin r → Bool) (hx_inj : Function.Injective x) :
    ∃ a b, tensorCycleSum hL (fun i => bvToVec (u i)) x a b = true := by
  rcases u4_cycle_bisection hL u hu_inj hu with ⟨mask, hcross⟩
  exact cycle_bisection_nonzero_of_injective hL _ x hx_inj
    (dotFunctional mask) (dotFunctional_isF2Linear mask) hcross

/-- End-to-End MR Rank-1 Non-Vanishing for `U_6` (`m = 6, k = 3`, field size `N^3`). -/
theorem mr_rank1_U6_no_zero_cycle {r L : Nat} (hL : L ≥ 2)
    (u : Fin L → BitVec 3) (hu_inj : Function.Injective u) (hu : ∀ i, inU6 (u i))
    (x : Fin L → Fin r → Bool) (hx_inj : Function.Injective x) :
    ∃ a b, tensorCycleSum hL (fun i => bvToVec (u i)) x a b = true := by
  rcases u6_cycle_bisection hL u hu_inj hu with ⟨mask, hcross⟩
  exact cycle_bisection_nonzero_of_injective hL _ x hx_inj
    (dotFunctional mask) (dotFunctional_isF2Linear mask) hcross

/-- End-to-End MR Rank-1 Non-Vanishing for `U_8` (`m = 8, k = 4`, field size `N^4`). -/
theorem mr_rank1_U8_no_zero_cycle {r L : Nat} (hL : L ≥ 2)
    (u : Fin L → BitVec 4) (hu_inj : Function.Injective u) (hu : ∀ i, inU8 (u i))
    (x : Fin L → Fin r → Bool) (hx_inj : Function.Injective x) :
    ∃ a b, tensorCycleSum hL (fun i => bvToVec (u i)) x a b = true := by
  rcases u8_cycle_bisection hL u hu_inj hu with ⟨mask, hcross⟩
  exact cycle_bisection_nonzero_of_injective hL _ x hx_inj
    (dotFunctional mask) (dotFunctional_isF2Linear mask) hcross

end CycleBisection

-- ============================================================================
-- Part 3: Even-h Moore-Tower Packing Injection (Theorem E, even h = 2t)
-- ============================================================================

section TheoremE

/-- Pure-kernel finite injection cardinality theorem: if `f : Fin A -> Fin B` is injective,
    then `A <= B`. -/
theorem card_le_of_injective_fin : ∀ {A B : Nat} (f : Fin A → Fin B),
    Function.Injective f → A ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f 0)
  | A + 1, B + 1, f, hf => by
    let lastImg : Fin (B + 1) := f (Fin.last A)
    let g : Fin A → Fin B := fun i =>
      let y := f i.castSucc
      if hlt : y.val < B then
        ⟨y.val, hlt⟩
      else
        ⟨lastImg.val, by
          have hyB : y = Fin.last B := Fin.ext (by have := y.isLt; simp only [Fin.val_last]; omega)
          have hne : y ≠ lastImg := fun heq => fin_castSucc_ne_last i (hf heq)
          have hlast_ne : lastImg ≠ Fin.last B := fun heq => hne (hyB.trans heq.symm)
          have hlt' := lastImg.isLt
          have : lastImg.val ≠ B := fun hv => hlast_ne (Fin.ext (by simp [hv]))
          omega⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hval : (g i).val = (g j).val := congrArg Fin.val hij
      dsimp only [g] at hval
      split at hval <;> split at hval
      · exact Fin.castSucc_inj.mp (hf (Fin.ext hval))
      · have heq : f i.castSucc = lastImg := Fin.ext hval
        exact False.elim (fin_castSucc_ne_last i (hf heq))
      · have heq : lastImg = f j.castSucc := Fin.ext hval
        exact False.elim (fin_castSucc_ne_last j (hf heq.symm))
      · rename_i hni hnj
        have hiB : (f i.castSucc).val = B := by have := (f i.castSucc).isLt; omega
        have hjB : (f j.castSucc).val = B := by have := (f j.castSucc).isLt; omega
        exact Fin.castSucc_inj.mp (hf (Fin.ext (hiB.trans hjB.symm)))
    exact Nat.succ_le_succ (card_le_of_injective_fin g hg_inj)

/-- Exact Pascal binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ihm => simp [binom, ihm]; omega

theorem binom_two_mul (n : Nat) : 2 * binom n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, binom_one, Nat.mul_add, Nat.add_sub_cancel]
    rw [ih]
    cases n with
    | zero => rfl
    | succ m => grind

theorem binom_three_mul (n : Nat) : 6 * binom n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, Nat.mul_add, Nat.add_sub_cancel]
    have h2 := binom_two_mul n
    rw [ih]
    have h62 : 6 * binom n 2 = 3 * (2 * binom n 2) := by omega
    rw [h62, h2]
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ k => grind

/-- The 3 row-pair colors in `K_{3,n}`: `a = {0,1}`, `b = {0,2}`, `c = {1,2}`. -/
inductive Color3 where
  | a | b | c
  deriving DecidableEq, Repr

/-- Group XOR on `Option Color3` (`F_2^2` law: `a ^ b = c`, `b ^ c = a`, `c ^ a = b`, `x ^ x = none`). -/
def Color3.xorOpt : Option Color3 → Option Color3 → Option Color3
  | none, y => y
  | x, none => x
  | some .a, some .a => none
  | some .b, some .b => none
  | some .c, some .c => none
  | some .a, some .b => some .c
  | some .b, some .a => some .c
  | some .b, some .c => some .a
  | some .c, some .b => some .a
  | some .c, some .a => some .b
  | some .a, some .c => some .b

/-- Column-wise symmetric difference (XOR) of two 3-colored column supports. -/
def xorSupport {n : Nat} (s1 s2 : Fin n → Option Color3) : Fin n → Option Color3 :=
  fun j => Color3.xorOpt (s1 j) (s2 j)

/-- Number of active columns in a 3-colored support. -/
def supportSize {n : Nat} (s : Fin n → Option Color3) : Nat :=
  (List.finRange n).countP (fun j => (s j).isSome)

/-- Number of columns of a specific color `col`. -/
def colorCount {n : Nat} (s : Fin n → Option Color3) (col : Color3) : Nat :=
  (List.finRange n).countP (fun j => s j == some col)

/-- A 3-colored support is mixed-colored (non-monochromatic) if it uses at least two distinct colors. -/
def IsMixedColored {n : Nat} (s : Fin n → Option Color3) : Prop :=
  ∃ i j : Fin n, ∃ c1 c2 : Color3, s i = some c1 ∧ s j = some c2 ∧ c1 ≠ c2

/-- Parity class of `(na, nb)` mod 2 (since `na + nb + nc = t + 1`, this determines `nc % 2`,
    giving at most `2 * 2 = 4` parity classes!). -/
def parityClass {n : Nat} (s : Fin n → Option Color3) : Bool × Bool :=
  (colorCount s .a % 2 == 1, colorCount s .b % 2 == 1)

/-- Row degrees in `K_{3,n}`: row 0 = `na + nb`, row 1 = `na + nc`, row 2 = `nb + nc`. -/
def row0Deg {n : Nat} (s : Fin n → Option Color3) : Nat := colorCount s .a + colorCount s .b
def row1Deg {n : Nat} (s : Fin n → Option Color3) : Nat := colorCount s .a + colorCount s .c
def row2Deg {n : Nat} (s : Fin n → Option Color3) : Nat := colorCount s .b + colorCount s .c

open Classical in
/-- Cycle rank `beta_1` of a nonempty 2-edge-per-active-column subgraph of `K_{3,n}`:
    mixed-colored uses all 3 rows (`beta_1 = w - 2`); monochromatic uses 2 rows (`beta_1 = w - 1`). -/
noncomputable def eulerBeta1 {n : Nat} (s : Fin n → Option Color3) : Nat :=
  if IsMixedColored s then supportSize s - 2 else supportSize s - 1

private theorem xorOpt_eq_none_iff (x y : Option Color3) :
    Color3.xorOpt x y = none ↔ x = y := by
  cases x with
  | none => cases y <;> simp [Color3.xorOpt]
  | some cx => cases y with
    | none => simp [Color3.xorOpt]
    | some cy => cases cx <;> cases cy <;> simp [Color3.xorOpt]

/-- Two distinct 3-colored supports XOR to a NONEMPTY support (`w >= 1`). -/
theorem xorSupport_nonempty {n : Nat} (s1 s2 : Fin n → Option Color3) (hne : s1 ≠ s2) :
    1 ≤ supportSize (xorSupport s1 s2) := by
  have hex : ∃ j : Fin n, s1 j ≠ s2 j := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext j
    apply Classical.byContradiction
    intro hj
    exact hall ⟨j, hj⟩
  rcases hex with ⟨j, hj⟩
  have hsome : (xorSupport s1 s2 j).isSome = true := by
    unfold xorSupport
    cases h : Color3.xorOpt (s1 j) (s2 j)
    · exact False.elim (hj ((xorOpt_eq_none_iff (s1 j) (s2 j)).mp h))
    · rfl
  unfold supportSize
  have hpos : 0 < (List.finRange n).countP (fun k => (xorSupport s1 s2 k).isSome) :=
    List.countP_pos_iff.mpr ⟨j, List.mem_finRange j, hsome⟩
  omega

/-- Row degrees of `s1 XOR s2` are ALL EVEN whenever `s1, s2` have the same support size
    and the same parity class! -/
theorem xorSupport_eulerian_even_rows {n : Nat} (s1 s2 : Fin n → Option Color3)
    (hsize : supportSize s1 = supportSize s2)
    (hpar : parityClass s1 = parityClass s2) :
    row0Deg (xorSupport s1 s2) % 2 = 0 ∧
    row1Deg (xorSupport s1 s2) % 2 = 0 ∧
    row2Deg (xorSupport s1 s2) % 2 = 0 := by
  let hasR0 : Option Color3 → Bool
    | some .a => true | some .b => true | _ => false
  let hasR1 : Option Color3 → Bool
    | some .a => true | some .c => true | _ => false
  let hasR2 : Option Color3 → Bool
    | some .b => true | some .c => true | _ => false
  have hr0_xor : ∀ x y, hasR0 (Color3.xorOpt x y) = xor (hasR0 x) (hasR0 y) := by
    intro x y
    match x, y with
    | none, none => rfl
    | none, some .a => rfl | none, some .b => rfl | none, some .c => rfl
    | some .a, none => rfl | some .b, none => rfl | some .c, none => rfl
    | some .a, some .a => rfl | some .a, some .b => rfl | some .a, some .c => rfl
    | some .b, some .a => rfl | some .b, some .b => rfl | some .b, some .c => rfl
    | some .c, some .a => rfl | some .c, some .b => rfl | some .c, some .c => rfl
  have hr1_xor : ∀ x y, hasR1 (Color3.xorOpt x y) = xor (hasR1 x) (hasR1 y) := by
    intro x y
    match x, y with
    | none, none => rfl
    | none, some .a => rfl | none, some .b => rfl | none, some .c => rfl
    | some .a, none => rfl | some .b, none => rfl | some .c, none => rfl
    | some .a, some .a => rfl | some .a, some .b => rfl | some .a, some .c => rfl
    | some .b, some .a => rfl | some .b, some .b => rfl | some .b, some .c => rfl
    | some .c, some .a => rfl | some .c, some .b => rfl | some .c, some .c => rfl
  have hr2_xor : ∀ x y, hasR2 (Color3.xorOpt x y) = xor (hasR2 x) (hasR2 y) := by
    intro x y
    match x, y with
    | none, none => rfl
    | none, some .a => rfl | none, some .b => rfl | none, some .c => rfl
    | some .a, none => rfl | some .b, none => rfl | some .c, none => rfl
    | some .a, some .a => rfl | some .a, some .b => rfl | some .a, some .c => rfl
    | some .b, some .a => rfl | some .b, some .b => rfl | some .b, some .c => rfl
    | some .c, some .a => rfl | some .c, some .b => rfl | some .c, some .c => rfl
  have hcount_xor_mod2 : ∀ (xs : List (Fin n)) (p q : Fin n → Bool),
      (xs.countP (fun j => xor (p j) (q j))) % 2 = (xs.countP p + xs.countP q) % 2 := by
    intro xs p q
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.countP_cons]
      cases p x <;> cases q x <;> simp <;> omega
  have hdeg_eq : ∀ (s : Fin n → Option Color3),
      row0Deg s = (List.finRange n).countP (fun j => hasR0 (s j)) ∧
      row1Deg s = (List.finRange n).countP (fun j => hasR1 (s j)) ∧
      row2Deg s = (List.finRange n).countP (fun j => hasR2 (s j)) ∧
      supportSize s = colorCount s .a + colorCount s .b + colorCount s .c := by
    intro s
    have haux : ∀ (xs : List (Fin n)),
        xs.countP (fun j => s j == some .a) + xs.countP (fun j => s j == some .b) =
          xs.countP (fun j => hasR0 (s j)) ∧
        xs.countP (fun j => s j == some .a) + xs.countP (fun j => s j == some .c) =
          xs.countP (fun j => hasR1 (s j)) ∧
        xs.countP (fun j => s j == some .b) + xs.countP (fun j => s j == some .c) =
          xs.countP (fun j => hasR2 (s j)) ∧
        xs.countP (fun j => (s j).isSome) =
          xs.countP (fun j => s j == some .a) + xs.countP (fun j => s j == some .b) +
          xs.countP (fun j => s j == some .c) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rcases ih with ⟨i0, i1, i2, i3⟩
        simp only [List.countP_cons]
        cases s x with
        | none =>
          simp only [show hasR0 none = false from rfl, show hasR1 none = false from rfl,
            show hasR2 none = false from rfl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            show (none == some Color3.a) = false from rfl,
            show (none == some Color3.b) = false from rfl,
            show (none == some Color3.c) = false from rfl]
          omega
        | some col =>
          cases col with
          | a =>
            simp only [show hasR0 (some .a) = true from rfl, show hasR1 (some .a) = true from rfl,
              show hasR2 (some .a) = false from rfl, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
              show (some Color3.a == some Color3.a) = true from rfl,
              show (some Color3.a == some Color3.b) = false from rfl,
              show (some Color3.a == some Color3.c) = false from rfl]
            omega
          | b =>
            simp only [show hasR0 (some .b) = true from rfl, show hasR1 (some .b) = false from rfl,
              show hasR2 (some .b) = true from rfl, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
              show (some Color3.b == some Color3.a) = false from rfl,
              show (some Color3.b == some Color3.b) = true from rfl,
              show (some Color3.b == some Color3.c) = false from rfl]
            omega
          | c =>
            simp only [show hasR0 (some .c) = false from rfl, show hasR1 (some .c) = true from rfl,
              show hasR2 (some .c) = true from rfl, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
              show (some Color3.c == some Color3.a) = false from rfl,
              show (some Color3.c == some Color3.b) = false from rfl,
              show (some Color3.c == some Color3.c) = true from rfl]
            omega
    exact haux (List.finRange n)
  rcases hdeg_eq s1 with ⟨e10, e11, e12, es1⟩
  rcases hdeg_eq s2 with ⟨e20, e21, e22, es2⟩
  rcases hdeg_eq (xorSupport s1 s2) with ⟨ex0, ex1, ex2, _⟩
  unfold parityClass at hpar
  have hpa : colorCount s1 .a % 2 = colorCount s2 .a % 2 := by
    have hf := congrArg Prod.fst hpar
    dsimp only at hf
    cases h1 : (colorCount s1 .a % 2 == 1) <;> cases h2 : (colorCount s2 .a % 2 == 1)
    · simp only [beq_eq_false_iff_ne] at h1 h2; omega
    · simp [h1, h2] at hf
    · simp [h1, h2] at hf
    · simp only [beq_iff_eq] at h1 h2; omega
  have hpb : colorCount s1 .b % 2 = colorCount s2 .b % 2 := by
    have hs := congrArg Prod.snd hpar
    dsimp only at hs
    cases h1 : (colorCount s1 .b % 2 == 1) <;> cases h2 : (colorCount s2 .b % 2 == 1)
    · simp only [beq_eq_false_iff_ne] at h1 h2; omega
    · simp [h1, h2] at hs
    · simp [h1, h2] at hs
    · simp only [beq_iff_eq] at h1 h2; omega
  have hpc : colorCount s1 .c % 2 = colorCount s2 .c % 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [ex0]
    have hc : (List.finRange n).countP (fun j => hasR0 (xorSupport s1 s2 j)) =
        (List.finRange n).countP (fun j => xor (hasR0 (s1 j)) (hasR0 (s2 j))) := by
      congr 1; funext j; exact hr0_xor (s1 j) (s2 j)
    rw [hc, hcount_xor_mod2, ← e10, ← e20]
    unfold row0Deg; omega
  · rw [ex1]
    have hc : (List.finRange n).countP (fun j => hasR1 (xorSupport s1 s2 j)) =
        (List.finRange n).countP (fun j => xor (hasR1 (s1 j)) (hasR1 (s2 j))) := by
      congr 1; funext j; exact hr1_xor (s1 j) (s2 j)
    rw [hc, hcount_xor_mod2, ← e11, ← e21]
    unfold row1Deg; omega
  · rw [ex2]
    have hc : (List.finRange n).countP (fun j => hasR2 (xorSupport s1 s2 j)) =
        (List.finRange n).countP (fun j => xor (hasR2 (s1 j)) (hasR2 (s2 j))) := by
      congr 1; funext j; exact hr2_xor (s1 j) (s2 j)
    rw [hc, hcount_xor_mod2, ← e12, ← e22]
    unfold row2Deg; omega

/-- Subadditivity of support size under XOR, AND exact disjointness characterization:
    `supportSize (s1 XOR s2) <= supportSize s1 + supportSize s2`, with equality ONLY IF
    `s1` and `s2` have completely disjoint supports! -/
theorem xorSupport_size_le_and_disjoint {n : Nat} (s1 s2 : Fin n → Option Color3) :
    supportSize (xorSupport s1 s2) ≤ supportSize s1 + supportSize s2 ∧
    (supportSize (xorSupport s1 s2) = supportSize s1 + supportSize s2 →
      ∀ j : Fin n, (s1 j).isSome = true → s2 j = none) := by
  have haux : ∀ (xs : List (Fin n)),
      xs.countP (fun j => (xorSupport s1 s2 j).isSome) ≤
        xs.countP (fun j => (s1 j).isSome) + xs.countP (fun j => (s2 j).isSome) ∧
      (xs.countP (fun j => (xorSupport s1 s2 j).isSome) =
        xs.countP (fun j => (s1 j).isSome) + xs.countP (fun j => (s2 j).isSome) →
        ∀ j ∈ xs, (s1 j).isSome = true → s2 j = none) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rcases ih with ⟨hle, heq⟩
      have hstep :
          ((xorSupport s1 s2 x).isSome.toNat ≤ (s1 x).isSome.toNat + (s2 x).isSome.toNat) ∧
          (((xorSupport s1 s2 x).isSome.toNat = (s1 x).isSome.toNat + (s2 x).isSome.toNat) →
            (s1 x).isSome = true → s2 x = none) := by
        unfold xorSupport
        cases h1 : s1 x with
        | none => cases h2 : s2 x <;> simp [Color3.xorOpt]
        | some c1 => cases h2 : s2 x with
          | none => cases c1 <;> simp [Color3.xorOpt]
          | some c2 => cases c1 <;> cases c2 <;> simp [Color3.xorOpt]
      constructor
      · simp only [List.countP_cons]
        cases h0 : (xorSupport s1 s2 x).isSome <;> cases h1 : (s1 x).isSome <;>
          cases h2 : (s2 x).isSome <;> simp [h0, h1, h2] at hstep ⊢ <;> omega
      · intro hfull j hj hs1j
        simp only [List.countP_cons] at hfull
        have hxs_eq : xs.countP (fun k => (xorSupport s1 s2 k).isSome) =
            xs.countP (fun k => (s1 k).isSome) + xs.countP (fun k => (s2 k).isSome) := by
          cases h0 : (xorSupport s1 s2 x).isSome <;> cases h1 : (s1 x).isSome <;>
            cases h2 : (s2 x).isSome <;> simp [h0, h1, h2] at hstep hfull ⊢ <;> omega
        have hx_eq : (xorSupport s1 s2 x).isSome.toNat =
            (s1 x).isSome.toNat + (s2 x).isSome.toNat := by
          cases h0 : (xorSupport s1 s2 x).isSome <;> cases h1 : (s1 x).isSome <;>
            cases h2 : (s2 x).isSome <;> simp [h0, h1, h2] at hstep hfull ⊢ <;> omega
        rcases List.mem_cons.mp hj with rfl | hjxs
        · exact hstep.2 hx_eq hs1j
        · exact heq hxs_eq j hjxs hs1j
  rcases haux (List.finRange n) with ⟨h1, h2⟩
  exact ⟨h1, fun heq j hj => h2 heq j (List.mem_finRange j) hj⟩

/-- Theorem 3A (Exact Parity-Class / Cycle-Rank Lemma for Even `h = 2t` -- Pure Kernel):
    For ANY two distinct non-monochromatic `(t+1)`-colored supports `s1, s2` in the same
    parity class, their symmetric difference `D = s1 XOR s2` is a nonempty Eulerian subgraph
    with active column count `1 <= w <= 2t + 2` and:
      • If `w = 2t + 2`, then `D` is mixed-colored, so `beta_1(D) = w - 2 = 2t = h`;
      • If `w <= 2t + 1`, then `beta_1(D) <= w - 1 <= 2t = h`;
      • Hence in ALL cases, `beta_1(D) <= 2t = h`! -/
theorem even_h_xor_cycle_rank_bound {n t : Nat} (s1 s2 : Fin n → Option Color3)
    (hs1 : supportSize s1 = t + 1) (hs2 : supportSize s2 = t + 1)
    (hmix1 : IsMixedColored s1) (_hmix2 : IsMixedColored s2)
    (hne : s1 ≠ s2)
    (hpar : parityClass s1 = parityClass s2) :
    let D := xorSupport s1 s2
    1 ≤ supportSize D ∧
    supportSize D ≤ 2 * t + 2 ∧
    (supportSize D = 2 * t + 2 → IsMixedColored D ∧ eulerBeta1 D = 2 * t) ∧
    (supportSize D ≤ 2 * t + 1 → eulerBeta1 D ≤ supportSize D - 1 ∧ eulerBeta1 D ≤ 2 * t) ∧
    eulerBeta1 D ≤ 2 * t ∧
    row0Deg D % 2 = 0 ∧ row1Deg D % 2 = 0 ∧ row2Deg D % 2 = 0 := by
  dsimp only
  have hge1 : 1 ≤ supportSize (xorSupport s1 s2) := xorSupport_nonempty s1 s2 hne
  have ⟨hle_sum, hdisj⟩ := xorSupport_size_le_and_disjoint s1 s2
  have hle : supportSize (xorSupport s1 s2) ≤ 2 * t + 2 := by omega
  have heuler := xorSupport_eulerian_even_rows s1 s2 (by omega) hpar
  have hfull : supportSize (xorSupport s1 s2) = 2 * t + 2 →
      IsMixedColored (xorSupport s1 s2) ∧ eulerBeta1 (xorSupport s1 s2) = 2 * t := by
    intro hw
    have hdisj' := hdisj (by omega)
    have hmixD : IsMixedColored (xorSupport s1 s2) := by
      rcases hmix1 with ⟨i, j, c1, c2, hi, hj, hne12⟩
      have hs2i : s2 i = none := hdisj' i (by rw [hi]; rfl)
      have hs2j : s2 j = none := hdisj' j (by rw [hj]; rfl)
      refine ⟨i, j, c1, c2, ?_, ?_, hne12⟩
      · change Color3.xorOpt (s1 i) (s2 i) = some c1; rw [hi, hs2i]; rfl
      · change Color3.xorOpt (s1 j) (s2 j) = some c2; rw [hj, hs2j]; rfl
    refine ⟨hmixD, ?_⟩
    unfold eulerBeta1
    split
    · omega
    · contradiction
  have hsmall : supportSize (xorSupport s1 s2) ≤ 2 * t + 1 →
      eulerBeta1 (xorSupport s1 s2) ≤ supportSize (xorSupport s1 s2) - 1 ∧
      eulerBeta1 (xorSupport s1 s2) ≤ 2 * t := by
    intro hw
    unfold eulerBeta1
    split <;> omega
  have hbeta : eulerBeta1 (xorSupport s1 s2) ≤ 2 * t := by
    by_cases hw : supportSize (xorSupport s1 s2) = 2 * t + 2
    · exact Nat.le_of_eq (hfull hw).2
    · exact (hsmall (by omega)).2
  exact ⟨hge1, hle, hfull, hsmall, hbeta, heuler.1, heuler.2.1, heuler.2.2⟩

/-- Theorem 3B (Even-`h` Moore-Tower Packing Injection Bound -- Pure Kernel):
    For any injective map `Phi` from `(3^(t+1) - 3) * C(n, t+1)` mixed-colored `(t+1)`-subsets
    into `4 * q` augmented (parity-class, syndrome) pairs:
      `(3^(t+1) - 3) * C(n, t+1) <= 4 * q`. -/
theorem theorem_E_even_h_packing_bound (t n q : Nat)
    (Phi : Fin ((3 ^ (t + 1) - 3) * binom n (t + 1)) → Fin (4 * q))
    (hinj : Function.Injective Phi) :
    (3 ^ (t + 1) - 3) * binom n (t + 1) ≤ 4 * q :=
  card_le_of_injective_fin Phi hinj

/-- Concrete Corollary E.1 (`h = 2, t = 1`): `3 * n * (n - 1) <= 4 * q`. -/
theorem theorem_E_h2_bound (n q : Nat)
    (Phi : Fin ((3 ^ 2 - 3) * binom n 2) → Fin (4 * q))
    (hinj : Function.Injective Phi) :
    3 * (n * (n - 1)) ≤ 4 * q := by
  have h := theorem_E_even_h_packing_bound 1 n q Phi hinj
  have hpow : 3 ^ 2 - 3 = 6 := by decide
  rw [hpow] at h
  have h2 := binom_two_mul n
  have h6 : 6 * binom n 2 = 3 * (2 * binom n 2) := by omega
  rw [h6, h2] at h
  exact h

/-- Concrete Corollary E.2 (`h = 4, t = 2`): `n * (n - 1) * (n - 2) <= q`. -/
theorem theorem_E_h4_bound (n q : Nat)
    (Phi : Fin ((3 ^ 3 - 3) * binom n 3) → Fin (4 * q))
    (hinj : Function.Injective Phi) :
    n * (n - 1) * (n - 2) ≤ q := by
  have h := theorem_E_even_h_packing_bound 2 n q Phi hinj
  have hpow : 3 ^ 3 - 3 = 24 := by decide
  rw [hpow] at h
  have h3 := binom_three_mul n
  have h24 : 24 * binom n 3 = 4 * (6 * binom n 3) := by omega
  rw [h24, h3] at h
  omega

/-- Concrete Corollary E.3 (`h = 6, t = 3`): `39 * C(n, 4) <= 2 * q`. -/
theorem theorem_E_h6_bound (n q : Nat)
    (Phi : Fin ((3 ^ 4 - 3) * binom n 4) → Fin (4 * q))
    (hinj : Function.Injective Phi) :
    39 * binom n 4 ≤ 2 * q := by
  have h : (3 ^ 4 - 3) * binom n 4 ≤ 4 * q :=
    theorem_E_even_h_packing_bound 3 n q Phi hinj
  have hpow : 3 ^ 4 - 3 = 78 := by decide
  rw [hpow] at h
  omega

end TheoremE

-- ============================================================================
-- Part 4: Elementary Additive-Energy Finite TCSF Upper Bound (Remark F)
-- ============================================================================

section RemarkF

private theorem remark_F_factor_identity (Q N : Int) :
    (3 * N * N + N * N * (N - 1)) * (Q - N) -
      (3 * N * (Q - N) + 3 * N * N * (N - 1) * (N - 1)) =
    N * (N - 1) * (Q * (N + 3) - 4 * N * N) := by
  grind

/-- Theorem 4A (Remark F Exact Integer Algebra Core -- Pure Kernel):
    For `Q > N >= 2`, from
      `3*N*(Q - N) + 3*N^2*(N - 1)^2 <= (3*N^2 + N^2*(N - 1)) * (Q - N)`
    proves `4 * N * N <= Q * (N + 3)`. -/
theorem remark_F_algebra_int (Q N : Int)
    (hN : N ≥ 2) (_hQN : N < Q)
    (hineq : 3 * N * (Q - N) + 3 * N * N * (N - 1) * (N - 1) ≤
      (3 * N * N + N * N * (N - 1)) * (Q - N)) :
    4 * N * N ≤ Q * (N + 3) := by
  have hdiff : 0 ≤ (3 * N * N + N * N * (N - 1)) * (Q - N) -
      (3 * N * (Q - N) + 3 * N * N * (N - 1) * (N - 1)) := by omega
  rw [remark_F_factor_identity Q N] at hdiff
  have hpos : 0 < N * (N - 1) := Int.mul_pos (by omega) (by omega)
  by_cases hle : 4 * N * N ≤ Q * (N + 3)
  · exact hle
  · have hprod_pos : 0 < (N * (N - 1)) * (-(Q * (N + 3) - 4 * N * N)) :=
      Int.mul_pos hpos (by omega)
    rw [Int.mul_neg] at hprod_pos
    omega

/-- Theorem 4B (Remark F Exact Natural-Number Algebra Core -- Pure Kernel). -/
theorem remark_F_algebra_nat (Q N : Nat)
    (hN : N ≥ 2) (hQN : N < Q)
    (hineq : 3 * N * (Q - N) + 3 * N * N * (N - 1) * (N - 1) ≤
      (3 * N * N + N * N * (N - 1)) * (Q - N)) :
    4 * N * N ≤ Q * (N + 3) := by
  have hint := Int.ofNat_le.mpr hineq
  have hsubQ : ((Q - N : Nat) : Int) = (Q : Int) - (N : Int) := Int.ofNat_sub (by omega)
  have hsubN : ((N - 1 : Nat) : Int) = (N : Int) - 1 := Int.ofNat_sub (by omega)
  simp only [Int.natCast_add, Int.natCast_mul, hsubQ, hsubN] at hint
  have hres := remark_F_algebra_int (Q : Int) (N : Int) (by omega) (by omega) hint
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_add] using hres)

/-- End-to-End Remark F from Cauchy-Schwarz on the 3 off-diagonal multiplicity functions
    `rXY, rYZ, rZX : Fin (Q - N) -> Nat` of a size-`N` TCSF in `F_2^d` (`Q = 2^d`). -/
theorem remark_F_from_energies (Q N : Nat)
    (hN : N ≥ 2) (hQN : N < Q)
    (rXY rYZ rZX : Fin (Q - N) → Nat)
    (hSXY : sumFinNat rXY = N * (N - 1))
    (hSYZ : sumFinNat rYZ = N * (N - 1))
    (hSZX : sumFinNat rZX = N * (N - 1))
    (hEnergyUB : 3 * N + sumFinNat (fun i => rXY i * rXY i) +
      sumFinNat (fun i => rYZ i * rYZ i) + sumFinNat (fun i => rZX i * rZX i) ≤
      3 * N * N + N * N * (N - 1)) :
    4 * N * N ≤ Q * (N + 3) := by
  have h1 := cauchy_schwarz_fin_nat rXY
  have h2 := cauchy_schwarz_fin_nat rYZ
  have h3 := cauchy_schwarz_fin_nat rZX
  rw [hSXY] at h1; rw [hSYZ] at h2; rw [hSZX] at h3
  have hmul_ub := Nat.mul_le_mul_right (Q - N) hEnergyUB
  have hcomb : 3 * N * (Q - N) + 3 * N * N * (N - 1) * (N - 1) ≤
      (3 * N * N + N * N * (N - 1)) * (Q - N) := by
    grind
  exact remark_F_algebra_nat Q N hN hQN hcomb

/-- Universal `Q = 4k` Corollary of Remark F: `4 * N^2 <= (4 * k) * (N + 3)` implies `N <= k + 2`! -/
theorem remark_F_div4_bound (k N : Nat) (h : 4 * N * N ≤ (4 * k) * (N + 3)) :
    N ≤ k + 2 := by
  by_cases hle : N ≤ k + 2
  · exact hle
  · exfalso
    let d := N - (k + 3)
    have hN : N = k + 3 + d := by omega
    have h1 : N * N ≤ k * (N + 3) := by grind
    rw [hN] at h1
    have h2 : (k + 3 + d) * (k + 3 + d) = k * (k + 3 + d + 3) + 9 + k * d + 6 * d + d * d := by
      grind
    omega

/-- Concrete Corollary F.1 (`d = 7`, `Q = 128`): `t(7) <= 34`! -/
theorem remark_F_t7_le_34 (N : Nat) (h : 4 * N * N ≤ 128 * (N + 3)) :
    N ≤ 34 :=
  remark_F_div4_bound 32 N h

/-- Concrete Corollary F.2 (`d = 8`, `Q = 256`): `t(8) <= 66`! -/
theorem remark_F_t8_le_66 (N : Nat) (h : 4 * N * N ≤ 256 * (N + 3)) :
    N ≤ 66 :=
  remark_F_div4_bound 64 N h

/-- Combined Remark F end-to-end corollary for `Q = 128` (`d = 7`). -/
theorem remark_F_t7_from_ineq (N : Nat) (hN : N ≥ 2) (hQN : N < 128)
    (hineq : 3 * N * (128 - N) + 3 * N * N * (N - 1) * (N - 1) ≤
      (3 * N * N + N * N * (N - 1)) * (128 - N)) :
    N ≤ 34 :=
  remark_F_t7_le_34 N (remark_F_algebra_nat 128 N hN hQN hineq)

/-- Combined Remark F end-to-end corollary for `Q = 256` (`d = 8`). -/
theorem remark_F_t8_from_ineq (N : Nat) (hN : N ≥ 2) (hQN : N < 256)
    (hineq : 3 * N * (256 - N) + 3 * N * N * (N - 1) * (N - 1) ≤
      (3 * N * N + N * N * (N - 1)) * (256 - N)) :
    N ≤ 66 :=
  remark_F_t8_le_66 N (remark_F_algebra_nat 256 N hN hQN hineq)

end RemarkF

end StorageConjectures.MRGridV2
