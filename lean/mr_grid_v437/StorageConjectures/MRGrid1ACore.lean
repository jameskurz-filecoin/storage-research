/-
  StorageConjectures/MRGrid1ACore.lean
  Standalone Pure-Kernel Lean 4 Formalization of the Core Algebraic Engines of Paper 1A
  ("An Unbounded Characteristic Gap for Maximally Recoverable Grid Codes"):

    Part 1 -- Theorem 1 (Digit-Lifting Lemma, Exact Integer Induction):
      • Translation-invariant linear forms F(x) = sum a_i x_i and G(x) = sum a'_i x_i
        with sum a_i = 0, a_i ≡ a'_i (mod B), B >= 2.
      • If every D-valued solution of G(d) = 0 is constant and |G(d)| < B on D^k,
        then by induction on s, every s-digit base-B solution of F(x) = 0 with digits
        in D has all digits constant (hence x is constant).
      • Also proves exact equivalence between recursive Horner base-B evaluation and
        the explicit power sum sum_{j < s} d_j * B^j.

    Part 2 -- Theorem 2 / Theorem C (Path-vs-Cycle Binomial Degree-Drop Identity &
             Newton Finite-Difference Contradiction modulo p^s):
      • Falling factorials `fallPow` over Int, factorial divisibility `c! | fallPow x c`
        for ALL x : Int (including x = 0 and x = -1), exact integer binomial `intBinom x c`,
        and Pascal's finite-difference identity `intBinom (x + 1) (c + 1) - intBinom x (c + 1) = intBinom x c`.
      • Exact Path-vs-Cycle Binomial Degree-Drop Identity over ALL k, j : Int:
          (D! / c) * k * C(k - j - 1, c - 1) - D! * C(k - j, c)
            = (D! / c) * j * C(k - j - 1, c - 1)
        (reducing degree in k from c to c - 1!).
      • Exact Newton Forward-Difference Vanishing Theorem modulo ANY M : Int (including M = p^s,
        ZERO division!): if `iterFwdDiff (r + 1) f` vanishes (or vanishes mod M) everywhere and
        f vanishes mod M at r + 1 consecutive integers k0, ..., k0 + r, then M | f k for ALL k : Int.
      • Instantiated for BOTH arbitrary Z-polynomials `evalPolyFin` of degree <= r AND
        arbitrary Z-linear combinations of shifted `intBinom (k - j) c` of degree <= r.
      • End-to-end Theorem C contradiction step: P (deg <= D-1, vanishes mod p^s on D-1..2D-2),
        C (deg <= D-1, vanishes mod p^s on D+1..2D-1), Q(k) = C(k) - P(k-1) (deg <= D-2)
        ==> p^s | C(0), contradicting C(0) = D! * m! and ¬(p^s | D! * m!).

    Part 3 -- Proposition A.4 (Universal Maximal-Arc Obstruction):
      • For n >= 2, d >= 1, q >= 1: (n - 1) * d <= q and n * (n - 1) <= q * d
        ==> n * (n - 1)^2 <= q^2 (and (n - 1)^3 < q^2), over both Nat and Int.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide` -- pure kernel Lean 4!
-/

namespace StorageConjectures.MRGrid1A

-- ============================================================================
-- Shared Finite-Sum Infrastructure (Self-Contained, Zero Mathlib)
-- ============================================================================

/-- Finite sum over `Fin k` in `Int`. -/
def sumFinInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

private theorem sumFinInt_zero {k : Nat} : sumFinInt (fun _ : Fin k => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold sumFinInt; rw [ih]; rfl

private theorem sumFinInt_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumFinInt
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem sumFinInt_add {k : Nat} (f g : Fin k → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumFinInt
    dsimp only
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFinInt_sub {k : Nat} (f g : Fin k → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumFinInt
    dsimp only
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFinInt_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih =>
    unfold sumFinInt
    dsimp only
    rw [ih (fun i => f i.castSucc)]
    grind

private theorem sumFinInt_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih =>
    unfold sumFinInt
    dsimp only
    rw [ih (fun i => f i.castSucc)]
    grind

private theorem sumFinInt_dvd {k : Nat} (M : Int) (f : Fin k → Int) (h : ∀ i, M ∣ f i) :
    M ∣ sumFinInt f := by
  induction k with
  | zero => exact ⟨0, by simp [sumFinInt]⟩
  | succ k ih =>
    unfold sumFinInt
    exact Int.dvd_add (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last k))

private theorem sumFinInt_succ_head {k : Nat} (f : Fin (k + 1) → Int) :
    sumFinInt f = f 0 + sumFinInt (fun i : Fin k => f i.succ) := by
  induction k with
  | zero =>
    unfold sumFinInt
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0]
    simp [sumFinInt]
  | succ k ih =>
    unfold sumFinInt
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have hstep := ih (fun i : Fin (k + 1) => f i.castSucc)
    dsimp only at hstep ⊢
    rw [hstep, h0, hlast]
    have hcongr : sumFinInt (fun i : Fin k => f i.succ.castSucc) =
        sumFinInt (fun i : Fin k => f i.castSucc.succ) :=
      sumFinInt_congr (fun i => rfl)
    rw [hcongr]
    omega

-- ============================================================================
-- Part 1: Theorem 1 -- Digit-Lifting Lemma (Exact Integer Induction)
-- ============================================================================

section DigitLifting

/-- Evaluate an integer linear form `F(x) = sum_{i < k} a_i * x_i`. -/
def evalLin {k : Nat} (a x : Fin k → Int) : Int :=
  sumFinInt (fun i => a i * x i)

/-- Recursive base-`B` evaluation of `s` digits `d : Fin s -> Int`:
    `baseBVal B 0 d = 0`, `baseBVal B (s + 1) d = d 0 + B * baseBVal B s (fun j => d j.succ)`. -/
def baseBVal (B : Int) : {s : Nat} → (Fin s → Int) → Int
  | 0, _ => 0
  | _ + 1, d => d 0 + B * baseBVal B (fun j => d j.succ)

/-- Exact equivalence between recursive Horner `baseBVal` and explicit power sum
    `sum_{j < s} d_j * B^j`. -/
theorem baseBVal_eq_power_sum (B : Int) :
    ∀ {s : Nat} (d : Fin s → Int),
      baseBVal B d = sumFinInt (fun j : Fin s => d j * B ^ j.val)
  | 0, _ => rfl
  | s + 1, d => by
    unfold baseBVal
    rw [baseBVal_eq_power_sum B (fun j : Fin s => d j.succ)]
    rw [sumFinInt_succ_head (fun j : Fin (s + 1) => d j * B ^ j.val)]
    rw [← sumFinInt_mul_left B (fun j : Fin s => d j.succ * B ^ j.val)]
    have h0 : d 0 * B ^ (0 : Fin (s + 1)).val = d 0 := by simp
    have htail : sumFinInt (fun j : Fin s => B * (d j.succ * B ^ j.val)) =
        sumFinInt (fun j : Fin s => d j.succ * B ^ j.succ.val) := by
      apply sumFinInt_congr
      intro j
      simp only [Fin.val_succ, Int.pow_succ]
      grind
    rw [h0, htail]

private theorem evalLin_const {k : Nat} (a : Fin k → Int) (hsum : sumFinInt a = 0) (c : Int) :
    evalLin a (fun _ => c) = 0 := by
  unfold evalLin
  rw [sumFinInt_mul_right a c, hsum]
  simp

private theorem evalLin_add_mul {k : Nat} (a d y : Fin k → Int) (B : Int) :
    evalLin a (fun i => d i + B * y i) = evalLin a d + B * evalLin a y := by
  unfold evalLin
  have hrew : (fun i => a i * (d i + B * y i)) = (fun i => a i * d i + B * (a i * y i)) := by
    funext i; grind
  rw [hrew, sumFinInt_add, sumFinInt_mul_left]

private theorem evalLin_sub_dvd {k : Nat} (a a' d : Fin k → Int) (B : Int)
    (hmod : ∀ i, B ∣ (a i - a' i)) :
    B ∣ (evalLin a d - evalLin a' d) := by
  unfold evalLin
  rw [← sumFinInt_sub]
  apply sumFinInt_dvd
  intro i
  have hrew : a i * d i - a' i * d i = (a i - a' i) * d i := by grind
  rw [hrew]
  exact Int.dvd_trans (hmod i) (Int.dvd_mul_right _ _)

private theorem eq_zero_of_dvd_of_abs_lt {B x : Int} (hB : 0 < B)
    (hdvd : B ∣ x) (hlo : -B < x) (hhi : x < B) : x = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  by_cases hq0 : q = 0
  · rw [hq0]; simp
  · by_cases hpos : 0 < q
    · have hge : B * 1 ≤ B * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      simp at hge; omega
    · have hle : B * q ≤ B * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_neg, Int.mul_one] at hle; omega

/-- Theorem 1A (Digit-Lifting Lemma -- Digit-by-Digit Constancy by Induction on `s`):
    Given translation-invariant integer linear forms `F(x) = sum a_i x_i` (`sum a_i = 0`)
    and `G(x) = sum a'_i x_i` with `a_i ≡ a'_i (mod B)` (`B >= 2`), and a digit set `D`
    such that every `D`-valued solution of `G(d) = 0` is constant and `|G(d)| < B` on `D^k`:
    for ANY `s : Nat` and ANY digits `digits : Fin k -> Fin s -> Int` in `D`,
    if `F(x) = 0` where `x_i = sum_{j < s} digits i j * B^j`, then EVERY digit slice is constant! -/
theorem digit_lifting_digits_constant {k : Nat} (B : Int) (hB : B ≥ 2)
    (a a' : Fin k → Int)
    (hsum : sumFinInt a = 0)
    (hmod : ∀ i : Fin k, B ∣ (a i - a' i))
    (D : Int → Prop)
    (hG_const : ∀ d : Fin k → Int, (∀ i, D (d i)) → evalLin a' d = 0 → ∀ i j : Fin k, d i = d j)
    (hG_bound : ∀ d : Fin k → Int, (∀ i, D (d i)) → -B < evalLin a' d ∧ evalLin a' d < B) :
    ∀ (s : Nat) (digits : Fin k → Fin s → Int),
      (∀ i j, D (digits i j)) →
      evalLin a (fun i => baseBVal B (digits i)) = 0 →
      ∀ (i₁ i₂ : Fin k) (j : Fin s), digits i₁ j = digits i₂ j
  | 0, _, _, _ => fun _ _ j => Fin.elim0 j
  | s + 1, digits, hD, hF0 => by
    let d0 : Fin k → Int := fun i => digits i 0
    let tail : Fin k → Fin s → Int := fun i j => digits i j.succ
    let y : Fin k → Int := fun i => baseBVal B (tail i)
    -- Step 1: F(x) = F(d0) + B * F(y) = 0  ==>  B | F(d0)
    have hsplit : evalLin a d0 + B * evalLin a y = 0 := by
      have hx : (fun i => baseBVal B (digits i)) = (fun i => d0 i + B * y i) := by
        funext i; rfl
      rw [hx, evalLin_add_mul] at hF0
      exact hF0
    have hBdvd_F0 : B ∣ evalLin a d0 := ⟨-(evalLin a y), by grind⟩
    -- Step 2: a_i ≡ a'_i (mod B)  ==>  B | (F(d0) - G(d0))  ==>  B | G(d0)
    have hBdvd_diff : B ∣ (evalLin a d0 - evalLin a' d0) := evalLin_sub_dvd a a' d0 B hmod
    have hBdvd_G0 : B ∣ evalLin a' d0 := by
      have heq : evalLin a' d0 = evalLin a d0 - (evalLin a d0 - evalLin a' d0) := by omega
      rw [heq]
      exact Int.dvd_sub hBdvd_F0 hBdvd_diff
    -- Step 3: |G(d0)| < B and B | G(d0)  ==>  G(d0) = 0
    have hD0 : ∀ i, D (d0 i) := fun i => hD i 0
    have ⟨hlo, hhi⟩ := hG_bound d0 hD0
    have hG0 : evalLin a' d0 = 0 := eq_zero_of_dvd_of_abs_lt (by omega) hBdvd_G0 hlo hhi
    -- Step 4: G(d0) = 0  ==>  d0 is constant
    have hd0_const : ∀ i₁ i₂ : Fin k, d0 i₁ = d0 i₂ := hG_const d0 hD0 hG0
    -- Step 5: Translation invariance of F  ==>  F(d0) = 0
    have hF_d0_zero : evalLin a d0 = 0 := by
      cases k with
      | zero => rfl
      | succ k' =>
        have hconst : d0 = fun _ => d0 0 := funext (fun i => hd0_const i 0)
        rw [hconst]
        exact evalLin_const a hsum (d0 0)
    -- Step 6: Divide B * F(y) = 0 by B > 0  ==>  F(y) = 0
    have hFy0 : evalLin a y = 0 := by
      rw [hF_d0_zero, Int.zero_add] at hsplit
      rcases Int.mul_eq_zero.mp hsplit with hB0 | hy0
      · omega
      · exact hy0
    -- Step 7: Induction hypothesis on the remaining s digits!
    have htail_const := digit_lifting_digits_constant B hB a a' hsum hmod D hG_const hG_bound
      s tail (fun i j => hD i j.succ) hFy0
    intro i₁ i₂ j
    refine Fin.cases ?_ ?_ j
    · exact hd0_const i₁ i₂
    · intro j'
      exact htail_const i₁ i₂ j'

/-- Theorem 1B (Digit-Lifting Lemma -- Value Constancy with Explicit Power Sum):
    Under the hypotheses of `digit_lifting_digits_constant`, every solution of `F(x) = 0`
    with `x_i = sum_{j < s} digits i j * B^j` (`digits i j ∈ D`) is constant: `x_{i₁} = x_{i₂}`. -/
theorem digit_lifting_lemma {k s : Nat} (B : Int) (hB : B ≥ 2)
    (a a' : Fin k → Int)
    (hsum : sumFinInt a = 0)
    (hmod : ∀ i : Fin k, B ∣ (a i - a' i))
    (D : Int → Prop)
    (hG_const : ∀ d : Fin k → Int, (∀ i, D (d i)) → evalLin a' d = 0 → ∀ i j : Fin k, d i = d j)
    (hG_bound : ∀ d : Fin k → Int, (∀ i, D (d i)) → -B < evalLin a' d ∧ evalLin a' d < B)
    (digits : Fin k → Fin s → Int)
    (hD : ∀ i j, D (digits i j))
    (hF0 : evalLin a (fun i => sumFinInt (fun j : Fin s => digits i j * B ^ j.val)) = 0) :
    ∀ i₁ i₂ : Fin k,
      sumFinInt (fun j : Fin s => digits i₁ j * B ^ j.val) =
      sumFinInt (fun j : Fin s => digits i₂ j * B ^ j.val) := by
  have hrew : (fun i => sumFinInt (fun j : Fin s => digits i j * B ^ j.val)) =
      (fun i => baseBVal B (digits i)) := funext (fun i => (baseBVal_eq_power_sum B (digits i)).symm)
  rw [hrew] at hF0
  have hconst := digit_lifting_digits_constant B hB a a' hsum hmod D hG_const hG_bound
    s digits hD hF0
  intro i₁ i₂
  apply sumFinInt_congr
  intro j
  rw [hconst i₁ i₂ j]

end DigitLifting

-- ============================================================================
-- Part 2: Theorem 2 (Theorem C) -- Path-vs-Cycle Binomial Degree-Drop Identity
--         & Newton Finite-Difference Contradiction modulo p^s
-- ============================================================================

section TheoremC

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_dvd_fact {c D : Nat} (hle : c ≤ D) : fact c ∣ fact D := by
  induction D with
  | zero =>
    have hc : c = 0 := by omega
    rw [hc]; exact Nat.dvd_refl 1
  | succ D ih =>
    by_cases h : c = D + 1
    · rw [h]; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (fact D) (D + 1))

theorem dvd_fact_of_pos_le {c D : Nat} (hc1 : 1 ≤ c) (hcD : c ≤ D) : c ∣ fact D := by
  have h1 : c ∣ fact c := by
    cases c with
    | zero => omega
    | succ c' => exact Nat.dvd_mul_right (c' + 1) (fact c')
  exact Nat.dvd_trans h1 (fact_dvd_fact hcD)

/-- Exact integer falling factorial `fallPow x c = x * (x - 1) * ... * (x - c + 1)`,
    defined for ALL `x : Int` (including `x = 0` and `x = -1`). -/
def fallPow (x : Int) : Nat → Int
  | 0 => 1
  | c + 1 => x * fallPow (x - 1) c

theorem fallPow_zero_succ (c : Nat) : fallPow 0 (c + 1) = 0 := by
  simp [fallPow]

theorem fallPow_succ_right (x : Int) (c : Nat) :
    fallPow x (c + 1) = fallPow x c * (x - (c : Int)) := by
  induction c generalizing x with
  | zero => simp [fallPow]
  | succ c ih =>
    unfold fallPow
    rw [ih (x - 1)]
    have hshift : x - 1 - (c : Int) = x - ((c + 1 : Nat) : Int) := by omega
    rw [hshift]
    grind

/-- Exact Pascal finite-difference identity for falling factorials over ALL `x : Int`:
    `fallPow (x + 1) (c + 1) - fallPow x (c + 1) = (c + 1) * fallPow x c`. -/
theorem fallPow_pascal (x : Int) (c : Nat) :
    fallPow (x + 1) (c + 1) - fallPow x (c + 1) = ((c + 1 : Nat) : Int) * fallPow x c := by
  have hL : fallPow (x + 1) (c + 1) = (x + 1) * fallPow x c := by
    change (x + 1) * fallPow (x + 1 - 1) c = (x + 1) * fallPow x c
    have h : x + 1 - 1 = x := by omega
    rw [h]
  have hR : fallPow x (c + 1) = fallPow x c * (x - (c : Int)) := fallPow_succ_right x c
  rw [hL, hR]
  have hc : ((c + 1 : Nat) : Int) = (c : Int) + 1 := by omega
  rw [hc]
  grind

/-- Exact divisibility `c! | fallPow x c` for EVERY integer `x : Int` and EVERY `c : Nat`. -/
theorem fact_dvd_fallPow (c : Nat) : ∀ x : Int, (fact c : Int) ∣ fallPow x c := by
  induction c with
  | zero =>
    intro x
    exact ⟨1, by simp [fact, fallPow]⟩
  | succ c ih =>
    have hstep : ∀ x : Int, (fact (c + 1) : Int) ∣ (fallPow (x + 1) (c + 1) - fallPow x (c + 1)) := by
      intro x
      rw [fallPow_pascal x c]
      rcases ih x with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hq]
      simp only [fact, Int.natCast_mul]
      grind
    have hiff : ∀ x : Int, ((fact (c + 1) : Int) ∣ fallPow x (c + 1)) ↔
        ((fact (c + 1) : Int) ∣ fallPow (x + 1) (c + 1)) := by
      intro x
      constructor
      · intro hx
        have heq : fallPow (x + 1) (c + 1) = fallPow x (c + 1) +
            (fallPow (x + 1) (c + 1) - fallPow x (c + 1)) := by omega
        rw [heq]
        exact Int.dvd_add hx (hstep x)
      · intro hx1
        have heq : fallPow x (c + 1) = fallPow (x + 1) (c + 1) -
            (fallPow (x + 1) (c + 1) - fallPow x (c + 1)) := by omega
        rw [heq]
        exact Int.dvd_sub hx1 (hstep x)
    have hnat : ∀ n : Nat, (fact (c + 1) : Int) ∣ fallPow (n : Int) (c + 1) := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp [fallPow]⟩
      | succ n ihn =>
        have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        rw [h]
        exact (hiff (n : Int)).mp ihn
    have hneg : ∀ n : Nat, (fact (c + 1) : Int) ∣ fallPow (-(n : Int)) (c + 1) := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp [fallPow]⟩
      | succ n ihn =>
        have h : -((n + 1 : Nat) : Int) + 1 = -(n : Int) := by omega
        apply (hiff (-((n + 1 : Nat) : Int))).mpr
        rw [h]
        exact ihn
    intro x
    cases x with
    | ofNat n => exact hnat n
    | negSucc n =>
      have h : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [h]
      exact hneg (n + 1)

/-- Exact integer binomial coefficient `C(x, c) = fallPow x c / c!` for ALL `x : Int`. -/
def intBinom (x : Int) (c : Nat) : Int :=
  fallPow x c / (fact c : Int)

theorem intBinom_mul_fact (x : Int) (c : Nat) :
    intBinom x c * (fact c : Int) = fallPow x c := by
  unfold intBinom
  exact Int.ediv_mul_cancel (fact_dvd_fallPow c x)

theorem intBinom_zero (x : Int) : intBinom x 0 = 1 := by
  simp [intBinom, fallPow, fact]

theorem intBinom_zero_succ (c : Nat) : intBinom 0 (c + 1) = 0 := by
  simp [intBinom, fallPow]

/-- Exact Pascal finite-difference identity for `intBinom` over ALL `x : Int`:
    `intBinom (x + 1) (c + 1) - intBinom x (c + 1) = intBinom x c`. -/
theorem intBinom_pascal (x : Int) (c : Nat) :
    intBinom (x + 1) (c + 1) - intBinom x (c + 1) = intBinom x c := by
  have hpos : (fact (c + 1) : Int) ≠ 0 := by
    have := fact_pos (c + 1); omega
  have hmul : (intBinom (x + 1) (c + 1) - intBinom x (c + 1)) * (fact (c + 1) : Int) =
      intBinom x c * (fact (c + 1) : Int) := by
    rw [Int.sub_mul, intBinom_mul_fact, intBinom_mul_fact, fallPow_pascal]
    have hfac : (fact (c + 1) : Int) = ((c + 1 : Nat) : Int) * (fact c : Int) := by
      simp [fact, Int.natCast_mul]
    rw [hfac, ← Int.mul_assoc, Int.mul_comm (intBinom x c) ((c + 1 : Nat) : Int),
        Int.mul_assoc, intBinom_mul_fact]
  exact Int.eq_of_mul_eq_mul_right hpos hmul

/-- Theorem 2A (Exact Path-vs-Cycle Binomial Degree-Drop Identity -- Falling-Factorial Form):
    For ALL `1 <= c <= D` and ALL integers `k, j : Int` (including `k = 0` and `k = -1`):
      `(D!/c!) * k * fallPow (k - j - 1) (c - 1) - (D!/c!) * fallPow (k - j) c
        = (D!/c!) * j * fallPow (k - j - 1) (c - 1)`. -/
theorem path_cycle_degree_drop_fallPow (D c : Nat) (hc1 : 1 ≤ c) (k j : Int) :
    ((fact D / fact c : Nat) : Int) * k * fallPow (k - j - 1) (c - 1) -
      ((fact D / fact c : Nat) : Int) * fallPow (k - j) c =
    ((fact D / fact c : Nat) : Int) * j * fallPow (k - j - 1) (c - 1) := by
  cases c with
  | zero => omega
  | succ c' =>
    simp only [Nat.add_sub_cancel]
    have hfp : fallPow (k - j) (c' + 1) = (k - j) * fallPow (k - j - 1) c' := rfl
    rw [hfp]
    grind

/-- Theorem 2B (Exact Path-vs-Cycle Binomial Degree-Drop Identity -- Exact `intBinom` Form):
    For ALL `1 <= c <= D - 1` (hence `c | D!` and `c! | D!`) and ALL integers `k, j : Int`
    (including `k = 0` and `k = -1`):
      `(D!/c) * k * C(k - j - 1, c - 1) - D! * C(k - j, c)
        = (D!/c) * j * C(k - j - 1, c - 1)`.
    Crucially, the degree in `k` drops from `c` to `c - 1`! -/
theorem path_cycle_degree_drop_binom (D c : Nat) (hc1 : 1 ≤ c) (hcD : c ≤ D - 1) (k j : Int) :
    ((fact D / c : Nat) : Int) * k * intBinom (k - j - 1) (c - 1) -
      (fact D : Int) * intBinom (k - j) c =
    ((fact D / c : Nat) : Int) * j * intBinom (k - j - 1) (c - 1) := by
  cases c with
  | zero => omega
  | succ c' =>
    simp only [Nat.add_sub_cancel]
    have hfac_pos : (fact c' : Int) ≠ 0 := by have := fact_pos c'; omega
    have hcdvd : (c' + 1) ∣ fact D := dvd_fact_of_pos_le (by omega) (by omega)
    have hdiv_eq : ((fact D / (c' + 1) : Nat) : Int) * ((c' + 1 : Nat) : Int) = (fact D : Int) := by
      have hnat : fact D / (c' + 1) * (c' + 1) = fact D := Nat.div_mul_cancel hcdvd
      rw [← Int.natCast_mul, hnat]
    have hmul :
        (((fact D / (c' + 1) : Nat) : Int) * k * intBinom (k - j - 1) c' -
          (fact D : Int) * intBinom (k - j) (c' + 1)) * (fact c' : Int) =
        (((fact D / (c' + 1) : Nat) : Int) * j * intBinom (k - j - 1) c') * (fact c' : Int) := by
      rw [Int.sub_mul]
      have t1 : ((fact D / (c' + 1) : Nat) : Int) * k * intBinom (k - j - 1) c' * (fact c' : Int) =
          ((fact D / (c' + 1) : Nat) : Int) * k * fallPow (k - j - 1) c' := by
        rw [Int.mul_assoc, intBinom_mul_fact]
      have t2 : (fact D : Int) * intBinom (k - j) (c' + 1) * (fact c' : Int) =
          ((fact D / (c' + 1) : Nat) : Int) * fallPow (k - j) (c' + 1) := by
        rw [← hdiv_eq]
        have hfac1 : ((c' + 1 : Nat) : Int) * (fact c' : Int) = (fact (c' + 1) : Int) := by
          simp [fact, Int.natCast_mul]
        calc
          ((fact D / (c' + 1) : Nat) : Int) * ((c' + 1 : Nat) : Int) *
              intBinom (k - j) (c' + 1) * (fact c' : Int)
            = ((fact D / (c' + 1) : Nat) : Int) *
                (intBinom (k - j) (c' + 1) * (((c' + 1 : Nat) : Int) * (fact c' : Int))) := by
              grind
          _ = ((fact D / (c' + 1) : Nat) : Int) *
                (intBinom (k - j) (c' + 1) * (fact (c' + 1) : Int)) := by rw [hfac1]
          _ = ((fact D / (c' + 1) : Nat) : Int) * fallPow (k - j) (c' + 1) := by
              rw [intBinom_mul_fact]
      have t3 : ((fact D / (c' + 1) : Nat) : Int) * j * intBinom (k - j - 1) c' * (fact c' : Int) =
          ((fact D / (c' + 1) : Nat) : Int) * j * fallPow (k - j - 1) c' := by
        rw [Int.mul_assoc, intBinom_mul_fact]
      rw [t1, t2, t3]
      have hfp : fallPow (k - j) (c' + 1) = (k - j) * fallPow (k - j - 1) c' := rfl
      rw [hfp]
      grind
    exact Int.eq_of_mul_eq_mul_right hfac_pos hmul

-- ----------------------------------------------------------------------------
-- Newton Forward-Difference Vanishing Theorem modulo ANY M : Int (NO Division!)
-- ----------------------------------------------------------------------------

/-- Single forward difference `(Δ f)(k) = f(k + 1) - f(k)`. -/
def fwdDiff (f : Int → Int) : Int → Int :=
  fun k => f (k + 1) - f k

/-- `r`-th iterated forward difference `Δ^r f`. -/
def iterFwdDiff : Nat → (Int → Int) → (Int → Int)
  | 0, f => f
  | r + 1, f => fwdDiff (iterFwdDiff r f)

theorem iterFwdDiff_succ_inner (r : Nat) (f : Int → Int) :
    iterFwdDiff (r + 1) f = iterFwdDiff r (fwdDiff f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change fwdDiff (iterFwdDiff (r + 1) f) = fwdDiff (iterFwdDiff r (fwdDiff f))
    rw [ih]

theorem iterFwdDiff_add (r : Nat) (f g : Int → Int) (k : Int) :
    iterFwdDiff r (fun x => f x + g x) k = iterFwdDiff r f k + iterFwdDiff r g k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    unfold iterFwdDiff fwdDiff
    rw [ih (k + 1), ih k]
    omega

theorem iterFwdDiff_sub (r : Nat) (f g : Int → Int) (k : Int) :
    iterFwdDiff r (fun x => f x - g x) k = iterFwdDiff r f k - iterFwdDiff r g k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    unfold iterFwdDiff fwdDiff
    rw [ih (k + 1), ih k]
    omega

theorem iterFwdDiff_mul_const (r : Nat) (c : Int) (f : Int → Int) (k : Int) :
    iterFwdDiff r (fun x => c * f x) k = c * iterFwdDiff r f k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    unfold iterFwdDiff fwdDiff
    rw [ih (k + 1), ih k]
    grind

theorem iterFwdDiff_shift (r : Nat) (f : Int → Int) (s k : Int) :
    iterFwdDiff r (fun x => f (x - s)) k = iterFwdDiff r f (k - s) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    unfold iterFwdDiff fwdDiff
    have hshift : k + 1 - s = (k - s) + 1 := by omega
    rw [ih (k + 1), ih k, hshift]

theorem iterFwdDiff_sumFinInt {n : Nat} (r : Nat) (F : Fin n → Int → Int) (k : Int) :
    iterFwdDiff r (fun x => sumFinInt (fun i => F i x)) k =
      sumFinInt (fun i => iterFwdDiff r (F i) k) := by
  induction n with
  | zero =>
    have hzero : ∀ m k', iterFwdDiff m (fun _ => (0 : Int)) k' = 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm => intro k'; unfold iterFwdDiff fwdDiff; rw [ihm (k' + 1), ihm k']; rfl
    exact hzero r k
  | succ n ih =>
    have hsplit : (fun x => sumFinInt (fun i : Fin (n + 1) => F i x)) =
        (fun x => sumFinInt (fun i : Fin n => F i.castSucc x) + F (Fin.last n) x) := rfl
    rw [hsplit, iterFwdDiff_add, ih (fun i => F i.castSucc)]
    rfl

private theorem dvd_all_of_dvd_step {M k0 : Int} {f : Int → Int}
    (hk0 : M ∣ f k0) (hstep : ∀ k : Int, M ∣ (f (k + 1) - f k)) :
    ∀ k : Int, M ∣ f k := by
  have hiff : ∀ k : Int, (M ∣ f k) ↔ (M ∣ f (k + 1)) := by
    intro k
    constructor
    · intro hk
      have heq : f (k + 1) = f k + (f (k + 1) - f k) := by omega
      rw [heq]; exact Int.dvd_add hk (hstep k)
    · intro hk1
      have heq : f k = f (k + 1) - (f (k + 1) - f k) := by omega
      rw [heq]; exact Int.dvd_sub hk1 (hstep k)
  have hup : ∀ n : Nat, M ∣ f (k0 + (n : Int)) := by
    intro n
    induction n with
    | zero => simpa using hk0
    | succ n ihn =>
      have h : k0 + ((n + 1 : Nat) : Int) = (k0 + (n : Int)) + 1 := by omega
      rw [h]; exact (hiff _).mp ihn
  have hdn : ∀ n : Nat, M ∣ f (k0 - (n : Int)) := by
    intro n
    induction n with
    | zero => simpa using hk0
    | succ n ihn =>
      have h : (k0 - ((n + 1 : Nat) : Int)) + 1 = k0 - (n : Int) := by omega
      apply (hiff _).mpr
      rw [h]; exact ihn
  intro k
  by_cases hge : k0 ≤ k
  · have hnat : k = k0 + ((k - k0).toNat : Int) := by omega
    rw [hnat]; exact hup (k - k0).toNat
  · have hnat : k = k0 - ((k0 - k).toNat : Int) := by omega
    rw [hnat]; exact hdn (k0 - k).toNat

/-- Theorem 2C (Exact Newton Forward-Difference Vanishing Theorem modulo ANY `M : Int`,
    NO Division Required!):
    If `Δ^{r+1} f` vanishes modulo `M` everywhere (in particular, if `Δ^{r+1} f = 0` identically)
    AND `f` vanishes modulo `M` at `r + 1` consecutive integers `k0, k0 + 1, ..., k0 + r`,
    then `f` vanishes modulo `M` at EVERY integer `k : Int`! -/
theorem newton_fwdDiff_vanish_mod :
    ∀ (r : Nat) (M k0 : Int) (f : Int → Int),
      (∀ k : Int, M ∣ iterFwdDiff (r + 1) f k) →
      (∀ i : Nat, i ≤ r → M ∣ f (k0 + (i : Int))) →
      ∀ k : Int, M ∣ f k
  | 0, M, k0, f, hdeg, hconsec =>
    dvd_all_of_dvd_step (by simpa using hconsec 0 (Nat.le_refl 0)) hdeg
  | r + 1, M, k0, f, hdeg, hconsec => by
    have hg_deg : ∀ k : Int, M ∣ iterFwdDiff (r + 1) (fwdDiff f) k := by
      intro k
      rw [← iterFwdDiff_succ_inner]
      exact hdeg k
    have hg_consec : ∀ i : Nat, i ≤ r → M ∣ fwdDiff f (k0 + (i : Int)) := by
      intro i hi
      unfold fwdDiff
      have h1 : M ∣ f (k0 + (i : Int)) := hconsec i (by omega)
      have h2 : M ∣ f (k0 + ((i + 1 : Nat) : Int)) := hconsec (i + 1) (by omega)
      have hshift : k0 + (i : Int) + 1 = k0 + ((i + 1 : Nat) : Int) := by omega
      rw [hshift]
      exact Int.dvd_sub h2 h1
    have hstep : ∀ k : Int, M ∣ (f (k + 1) - f k) :=
      newton_fwdDiff_vanish_mod r M k0 (fwdDiff f) hg_deg hg_consec
    exact dvd_all_of_dvd_step (by simpa using hconsec 0 (Nat.zero_le _)) hstep

/-- Exact `iterFwdDiff` vanishing on the integer binomial basis `k ↦ intBinom (k - j) c`:
    for every `c <= r`, `Δ^{r+1} (fun k => intBinom (k - j) c) = 0`. -/
theorem iterFwdDiff_intBinom_zero (r c : Nat) (hle : c ≤ r) (j k : Int) :
    iterFwdDiff (r + 1) (fun x => intBinom (x - j) c) k = 0 := by
  rw [iterFwdDiff_shift (r + 1) (fun x => intBinom x c) j k]
  generalize k - j = y
  induction r generalizing c y with
  | zero =>
    have hc : c = 0 := by omega
    subst hc
    unfold iterFwdDiff fwdDiff
    simp [intBinom_zero, iterFwdDiff]
  | succ r ih =>
    rw [iterFwdDiff_succ_inner]
    cases c with
    | zero =>
      have hf : fwdDiff (fun x => intBinom x 0) = fun _ => 0 := by
        funext x; unfold fwdDiff; simp [intBinom_zero]
      rw [hf]
      have h0 : ∀ m z, iterFwdDiff m (fun _ => (0 : Int)) z = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro z; unfold iterFwdDiff fwdDiff; rw [ihm (z + 1), ihm z]; rfl
      exact h0 (r + 1) y
    | succ c' =>
      have hf : fwdDiff (fun x => intBinom x (c' + 1)) = fun x => intBinom x c' := by
        funext x; unfold fwdDiff; exact intBinom_pascal x c'
      rw [hf]
      exact ih c' (by omega) y

/-- Exact Pascal binomial coefficient for the standard polynomial basis bridge. -/
private def natBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natBinom n k + natBinom n (k + 1)

private theorem natBinom_self : ∀ n : Nat, natBinom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b : Nat, a < b → natBinom a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a iha =>
        intro b hb; cases b with | zero => omega | succ b' =>
          simp [natBinom, iha b' (by omega), iha (b' + 1) (by omega)]
    simp [natBinom, natBinom_self n, hgt n (n + 1) (by omega)]

private theorem int_pow_succ_binom (n : Nat) (x : Int) :
    (x + 1) ^ n = sumFinInt (fun j : Fin (n + 1) => (natBinom n j.val : Int) * x ^ j.val) := by
  induction n with
  | zero => simp [sumFinInt, natBinom]
  | succ n ih =>
    have hpow : (x + 1) ^ (n + 1) = (x + 1) ^ n * x + (x + 1) ^ n := by
      rw [Int.pow_succ]; grind
    rw [hpow, ih, ← sumFinInt_mul_right]
    -- Split LHS into `j = 0`, middle `1 <= j <= n`, and `j = n + 1`
    have hterm1 : sumFinInt (fun j : Fin (n + 1) => (natBinom n j.val : Int) * x ^ j.val * x) =
        sumFinInt (fun j : Fin (n + 1) => (natBinom n j.val : Int) * x ^ (j.val + 1)) := by
      apply sumFinInt_congr; intro j; rw [Int.pow_succ]; grind
    rw [hterm1]
    -- Expand RHS using `sumFinInt_succ_head` and `unfold sumFinInt`
    rw [sumFinInt_succ_head (fun j : Fin (n + 2) => (natBinom (n + 1) j.val : Int) * x ^ j.val)]
    have hr0 : (natBinom (n + 1) (0 : Fin (n + 2)).val : Int) * x ^ (0 : Fin (n + 2)).val = 1 := by
      simp [natBinom]
    rw [hr0]
    -- Split LHS second sum by `sumFinInt_succ_head` BEFORE unfolding `sumFinInt`
    rw [sumFinInt_succ_head (fun j : Fin (n + 1) => (natBinom n j.val : Int) * x ^ j.val)]
    have hl0 : (natBinom n (0 : Fin (n + 1)).val : Int) * x ^ (0 : Fin (n + 1)).val = 1 := by
      simp [natBinom]
    rw [hl0]
    -- Split LHS first sum and RHS tail sum into `Fin n` + `Fin.last n`
    have hL1 : sumFinInt (fun j : Fin (n + 1) => (natBinom n j.val : Int) * x ^ (j.val + 1)) =
        sumFinInt (fun j : Fin n => (natBinom n j.castSucc.val : Int) * x ^ (j.castSucc.val + 1)) +
        (natBinom n (Fin.last n).val : Int) * x ^ ((Fin.last n).val + 1) := rfl
    have hR1 : sumFinInt (fun j : Fin (n + 1) => (natBinom (n + 1) j.succ.val : Int) * x ^ j.succ.val) =
        sumFinInt (fun j : Fin n => (natBinom (n + 1) j.castSucc.succ.val : Int) * x ^ j.castSucc.succ.val) +
        (natBinom (n + 1) (Fin.last n).succ.val : Int) * x ^ (Fin.last n).succ.val := rfl
    rw [hL1, hR1]
    have hlast : (natBinom (n + 1) (Fin.last n).succ.val : Int) * x ^ (Fin.last n).succ.val =
        (natBinom n (Fin.last n).val : Int) * x ^ ((Fin.last n).val + 1) := by
      simp only [Fin.val_succ, Fin.val_last, natBinom_self]
    rw [hlast]
    -- Combine the two middle sums of length `n` using Pascal's rule `natBinom (n+1) (j+1) = natBinom n j + natBinom n (j+1)`!
    have hmid : sumFinInt (fun j : Fin n => (natBinom n j.castSucc.val : Int) * x ^ (j.castSucc.val + 1)) +
        sumFinInt (fun j : Fin n => (natBinom n j.succ.val : Int) * x ^ j.succ.val) =
        sumFinInt (fun j : Fin n => (natBinom (n + 1) j.castSucc.succ.val : Int) * x ^ j.castSucc.succ.val) := by
      rw [← sumFinInt_add]
      apply sumFinInt_congr
      intro j
      simp only [Fin.val_castSucc, Fin.val_succ, natBinom, Int.natCast_add]
      grind
    omega

/-- Exact `iterFwdDiff` vanishing on monomials `x ↦ x^d`:
    for every `d <= r`, `Δ^{r+1} (fun x => x^d) = 0`. -/
theorem iterFwdDiff_monomial_zero :
    ∀ (r d : Nat) (_hle : d ≤ r) (k : Int),
      iterFwdDiff (r + 1) (fun x => x ^ d) k = 0
  | 0, d, hle, k => by
    have hd : d = 0 := by omega
    subst hd
    unfold iterFwdDiff fwdDiff
    simp [iterFwdDiff]
  | r + 1, d, hle, k => by
    rw [iterFwdDiff_succ_inner]
    cases d with
    | zero =>
      have hf : fwdDiff (fun x : Int => x ^ 0) = fun _ => 0 := by
        funext x; unfold fwdDiff; simp
      rw [hf]
      have h0 : ∀ m z, iterFwdDiff m (fun _ => (0 : Int)) z = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro z; unfold iterFwdDiff fwdDiff; rw [ihm (z + 1), ihm z]; rfl
      exact h0 (r + 1) k
    | succ d' =>
      have hf : fwdDiff (fun x : Int => x ^ (d' + 1)) =
          fun x => sumFinInt (fun j : Fin (d' + 1) => (natBinom (d' + 1) j.val : Int) * x ^ j.val) := by
        funext x
        unfold fwdDiff
        dsimp only
        rw [int_pow_succ_binom (d' + 1) x]
        have hsplit : sumFinInt (fun j : Fin (d' + 2) => (natBinom (d' + 1) j.val : Int) * x ^ j.val) =
            sumFinInt (fun j : Fin (d' + 1) => (natBinom (d' + 1) j.val : Int) * x ^ j.val) +
            (natBinom (d' + 1) (d' + 1) : Int) * x ^ (d' + 1) := rfl
        rw [hsplit, natBinom_self]
        simp
      rw [hf, iterFwdDiff_sumFinInt]
      have hterm0 : ∀ j : Fin (d' + 1),
          iterFwdDiff (r + 1) (fun x => (natBinom (d' + 1) j.val : Int) * x ^ j.val) k = 0 := by
        intro j
        rw [iterFwdDiff_mul_const, iterFwdDiff_monomial_zero r j.val (by omega) k]
        simp
      rw [sumFinInt_congr hterm0, sumFinInt_zero]

/-- Evaluate an integer polynomial `P(x) = sum_{i < d} coeffs i * x^i` in `Z[x]` (degree `<= d - 1`). -/
def evalPolyFin {d : Nat} (coeffs : Fin d → Int) (x : Int) : Int :=
  sumFinInt (fun i : Fin d => coeffs i * x ^ i.val)

/-- Every `Z`-polynomial of degree `<= r` (`coeffs : Fin (r + 1) -> Int`) has `Δ^{r+1} P = 0`. -/
theorem iterFwdDiff_evalPolyFin_zero {r : Nat} (coeffs : Fin (r + 1) → Int) (k : Int) :
    iterFwdDiff (r + 1) (evalPolyFin coeffs) k = 0 := by
  unfold evalPolyFin
  rw [iterFwdDiff_sumFinInt]
  have h0 : ∀ i : Fin (r + 1), iterFwdDiff (r + 1) (fun x => coeffs i * x ^ i.val) k = 0 := by
    intro i
    rw [iterFwdDiff_mul_const, iterFwdDiff_monomial_zero r i.val (by omega) k]
    simp
  rw [sumFinInt_congr h0, sumFinInt_zero]

/-- Theorem 2D (Newton Polynomial Vanishing Theorem modulo ANY `M : Int`, `Z[x]` Form):
    If `P ∈ Z[x]` has degree `<= r` and vanishes mod `M` at `r + 1` consecutive integers
    `k0, k0 + 1, ..., k0 + r`, then `M | P(k)` for EVERY integer `k : Int`! -/
theorem newton_poly_vanish_mod {r : Nat} (M k0 : Int) (coeffs : Fin (r + 1) → Int)
    (hconsec : ∀ i : Nat, i ≤ r → M ∣ evalPolyFin coeffs (k0 + (i : Int))) :
    ∀ k : Int, M ∣ evalPolyFin coeffs k :=
  newton_fwdDiff_vanish_mod r M k0 (evalPolyFin coeffs)
    (fun k => ⟨0, by simp [iterFwdDiff_evalPolyFin_zero coeffs k]⟩) hconsec

/-- Theorem 2E (Newton Binomial-Combination Vanishing Theorem modulo ANY `M : Int`):
    If `f(k) = sum_{t < L} w_t * intBinom (k - shift_t) (deg_t)` with every `deg_t <= r`
    vanishes mod `M` at `r + 1` consecutive integers `k0, ..., k0 + r`, then `M | f(k)`
    for EVERY integer `k : Int`! -/
theorem newton_binom_comb_vanish_mod {L : Nat} (r : Nat) (M k0 : Int)
    (w shift : Fin L → Int) (deg : Fin L → Nat) (hdeg : ∀ t, deg t ≤ r)
    (hconsec : ∀ i : Nat, i ≤ r →
      M ∣ sumFinInt (fun t : Fin L => w t * intBinom ((k0 + (i : Int)) - shift t) (deg t))) :
    ∀ k : Int, M ∣ sumFinInt (fun t : Fin L => w t * intBinom (k - shift t) (deg t)) := by
  apply newton_fwdDiff_vanish_mod r M k0
    (fun x => sumFinInt (fun t : Fin L => w t * intBinom (x - shift t) (deg t)))
  · intro k
    rw [iterFwdDiff_sumFinInt]
    have h0 : ∀ t : Fin L,
        iterFwdDiff (r + 1) (fun x => w t * intBinom (x - shift t) (deg t)) k = 0 := by
      intro t
      rw [iterFwdDiff_mul_const, iterFwdDiff_intBinom_zero r (deg t) (hdeg t) (shift t) k]
      simp
    rw [sumFinInt_congr h0, sumFinInt_zero]
    exact ⟨0, by simp⟩
  · exact hconsec

/-- Theorem 2F (End-to-End Theorem C Contradiction -- Abstract Finite-Difference Form):
    For any `D >= 2` and modulus `M = p^s` (or any `M : Int`):
    If `P` has `Δ^D P = 0` (degree `<= D - 1`) and vanishes mod `M` on `D - 1, ..., 2*D - 2`,
    `C` vanishes mod `M` on `D + 1, ..., 2*D - 1`, and `Q(k) = C(k) - P(k - 1)` has
    `Δ^{D - 1} Q = 0` (degree `<= D - 2`), then:
      1. `M | P(k)` for ALL `k : Int` (in particular `M | P(-1)`),
      2. `M | Q(k)` for ALL `k : Int` (in particular `M | Q(0)`),
      3. `M | C(0)`! -/
theorem theorem_C_vanish_at_zero (D : Nat) (hD : D ≥ 2) (M : Int) (P C : Int → Int)
    (hP_deg : ∀ k : Int, iterFwdDiff D P k = 0)
    (hP_van : ∀ i : Nat, i ≤ D - 1 → M ∣ P (((D - 1 : Nat) : Int) + (i : Int)))
    (hC_van : ∀ i : Nat, i ≤ D - 2 → M ∣ C (((D + 1 : Nat) : Int) + (i : Int)))
    (hQ_deg : ∀ k : Int, iterFwdDiff (D - 1) (fun x => C x - P (x - 1)) k = 0) :
    M ∣ C 0 := by
  -- Step 1: P vanishes mod M everywhere (including k = -1 and k = D, ..., 2D - 2)
  have hD_eq : (D - 1) + 1 = D := by omega
  have hP_all : ∀ k : Int, M ∣ P k :=
    newton_fwdDiff_vanish_mod (D - 1) M ((D - 1 : Nat) : Int) P
      (fun k => ⟨0, by rw [hD_eq, hP_deg k]; simp⟩) hP_van
  -- Step 2: Q(k) = C(k) - P(k - 1) vanishes mod M on the D - 1 consecutive points D+1 .. 2D-1
  have hQ_consec : ∀ i : Nat, i ≤ D - 2 →
      M ∣ (C (((D + 1 : Nat) : Int) + (i : Int)) - P ((((D + 1 : Nat) : Int) + (i : Int)) - 1)) :=
    fun i hi => Int.dvd_sub (hC_van i hi) (hP_all _)
  have hD1_eq : (D - 2) + 1 = D - 1 := by omega
  have hQ_all : ∀ k : Int, M ∣ (C k - P (k - 1)) :=
    newton_fwdDiff_vanish_mod (D - 2) M ((D + 1 : Nat) : Int) (fun x => C x - P (x - 1))
      (fun k => ⟨0, by rw [hD1_eq, hQ_deg k]; simp⟩) hQ_consec
  -- Step 3: Combine M | (C 0 - P (-1)) and M | P (-1)  ==>  M | C 0!
  have hQ0 : M ∣ (C 0 - P (-1)) := by simpa using hQ_all 0
  have hPm1 : M ∣ P (-1) := hP_all (-1)
  have heq : C 0 = (C 0 - P (-1)) + P (-1) := by omega
  rw [heq]
  exact Int.dvd_add hQ0 hPm1

/-- Theorem 2G (End-to-End Theorem C Contradiction modulo `p^s` for `Z[k]` Polynomials):
    If `P(k) ∈ Z[k]` (`deg <= D - 1`) vanishes mod `p^s` at `k = D - 1, ..., 2*D - 2`,
    `C(k) ∈ Z[k]` (`deg <= D - 1`) vanishes mod `p^s` at `k = D + 1, ..., 2*D - 1`,
    `Q(k) = C(k) - P(k - 1) ∈ Z[k]` has `deg <= D - 2`, and `C(0) = D! * m!`,
    then `p^s | D! * m!` -- contradicting `¬ (p^s | D! * m!)`! -/
theorem theorem_C_contradiction_mod_prime_pow (D m p s : Nat) (hD : D ≥ 2)
    (coeffsP coeffsC : Fin D → Int)
    (coeffsQ : Fin (D - 1) → Int)
    (hQ_eq : ∀ k : Int, evalPolyFin coeffsC k - evalPolyFin coeffsP (k - 1) = evalPolyFin coeffsQ k)
    (hP_van : ∀ i : Nat, i ≤ D - 1 →
      ((p : Int) ^ s) ∣ evalPolyFin coeffsP (((D - 1 : Nat) : Int) + (i : Int)))
    (hC_van : ∀ i : Nat, i ≤ D - 2 →
      ((p : Int) ^ s) ∣ evalPolyFin coeffsC (((D + 1 : Nat) : Int) + (i : Int)))
    (hC0 : evalPolyFin coeffsC 0 = (fact D : Int) * (fact m : Int))
    (hndvd : ¬ (((p : Int) ^ s) ∣ (fact D : Int) * (fact m : Int))) :
    False := by
  have hP_deg : ∀ k : Int, iterFwdDiff D (evalPolyFin coeffsP) k = 0 := by
    intro k
    cases D with
    | zero => omega
    | succ r => exact iterFwdDiff_evalPolyFin_zero coeffsP k
  have hQ_deg : ∀ k : Int,
      iterFwdDiff (D - 1) (fun x => evalPolyFin coeffsC x - evalPolyFin coeffsP (x - 1)) k = 0 := by
    intro k
    have hfun : (fun x => evalPolyFin coeffsC x - evalPolyFin coeffsP (x - 1)) = evalPolyFin coeffsQ :=
      funext hQ_eq
    rw [hfun]
    cases D with
    | zero => omega
    | succ d1 =>
      cases d1 with
      | zero => omega
      | succ d2 =>
        exact iterFwdDiff_evalPolyFin_zero coeffsQ k
  have hdvd0 : ((p : Int) ^ s) ∣ evalPolyFin coeffsC 0 :=
    theorem_C_vanish_at_zero D hD ((p : Int) ^ s) (evalPolyFin coeffsP) (evalPolyFin coeffsC)
      hP_deg hP_van hC_van hQ_deg
  rw [hC0] at hdvd0
  exact hndvd hdvd0

/-- Theorem 2H (Exact Binomial Degree-Drop Bridge into Theorem C):
    For any finite family of terms `(w_t, j_t, c_t)` with `1 <= c_t <= D - 1`,
    the difference `Q(k) = sum_t w_t * ((D!/c_t) * k * C(k - j_t - 1, c_t - 1) - D! * C(k - j_t, c_t))`
    has degree `<= D - 2` (`Δ^{D - 1} Q = 0` identically over `Int`), directly by
    `path_cycle_degree_drop_binom`! -/
theorem theorem_C_degree_drop_kills_diff {L : Nat} (D : Nat) (hD : D ≥ 2)
    (w j : Fin L → Int) (c : Fin L → Nat)
    (hc1 : ∀ t, 1 ≤ c t) (hcD : ∀ t, c t ≤ D - 1) (k : Int) :
    iterFwdDiff (D - 1)
      (fun x => sumFinInt (fun t : Fin L =>
        w t * (((fact D / c t : Nat) : Int) * x * intBinom (x - j t - 1) (c t - 1) -
          (fact D : Int) * intBinom (x - j t) (c t)))) k = 0 := by
  have hrew : (fun x => sumFinInt (fun t : Fin L =>
        w t * (((fact D / c t : Nat) : Int) * x * intBinom (x - j t - 1) (c t - 1) -
          (fact D : Int) * intBinom (x - j t) (c t)))) =
      (fun x => sumFinInt (fun t : Fin L =>
        (w t * ((fact D / c t : Nat) : Int) * j t) * intBinom (x - (j t + 1)) (c t - 1))) := by
    funext x
    apply sumFinInt_congr
    intro t
    rw [path_cycle_degree_drop_binom D (c t) (hc1 t) (hcD t) x (j t)]
    have hsub : x - j t - 1 = x - (j t + 1) := by omega
    rw [hsub]
    grind
  rw [hrew, iterFwdDiff_sumFinInt]
  have hD1 : D - 1 = (D - 2) + 1 := by omega
  have h0 : ∀ t : Fin L,
      iterFwdDiff (D - 1) (fun x =>
        (w t * ((fact D / c t : Nat) : Int) * j t) * intBinom (x - (j t + 1)) (c t - 1)) k = 0 := by
    intro t
    rw [iterFwdDiff_mul_const, hD1,
        iterFwdDiff_intBinom_zero (D - 2) (c t - 1) (by have := hcD t; omega) (j t + 1) k]
    simp
  rw [sumFinInt_congr h0, sumFinInt_zero]

end TheoremC

-- ============================================================================
-- Part 3: Proposition A.4 -- Universal Maximal-Arc Obstruction
-- ============================================================================

section PropA4

/-- Proposition A.4 (Universal Maximal-Arc Obstruction -- `Nat` Form, Pure Kernel):
    For `n >= 2`, `d >= 1`, `q >= 1`:
    if `(n - 1) * d <= q` and `n * (n - 1) <= q * d`, then `n * (n - 1)^2 <= q^2`. -/
theorem prop_A4_maximal_arc_obstruction_nat (n d q : Nat)
    (_hn : n ≥ 2) (_hd : d ≥ 1) (_hq : q ≥ 1)
    (h1 : (n - 1) * d ≤ q)
    (h2 : n * (n - 1) ≤ q * d) :
    n * (n - 1) * (n - 1) ≤ q * q := by
  have step1 : n * (n - 1) * (n - 1) ≤ q * d * (n - 1) :=
    Nat.mul_le_mul_right (n - 1) h2
  have step2 : q * ((n - 1) * d) ≤ q * q :=
    Nat.mul_le_mul_left q h1
  have hcomm : q * d * (n - 1) = q * ((n - 1) * d) := by
    rw [Nat.mul_assoc, Nat.mul_comm d (n - 1)]
  rw [hcomm] at step1
  exact Nat.le_trans step1 step2

/-- Proposition A.4 (Universal Maximal-Arc Obstruction -- `Int` Form, Pure Kernel):
    For `n >= 2`, `d >= 1`, `q >= 1`:
    if `(n - 1) * d <= q` and `n * (n - 1) <= q * d`, then `n * (n - 1)^2 <= q^2`. -/
theorem prop_A4_maximal_arc_obstruction_int (n d q : Int)
    (hn : n ≥ 2) (_hd : d ≥ 1) (hq : q ≥ 1)
    (h1 : (n - 1) * d ≤ q)
    (h2 : n * (n - 1) ≤ q * d) :
    n * (n - 1) * (n - 1) ≤ q * q := by
  have step1 : n * (n - 1) * (n - 1) ≤ q * d * (n - 1) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have step2 : q * ((n - 1) * d) ≤ q * q :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have hcomm : q * d * (n - 1) = q * ((n - 1) * d) := by grind
  rw [hcomm] at step1
  exact Int.le_trans step1 step2

/-- Corollary A.4.1 (Strict Cubic Lower Bound `(n - 1)^3 < q^2`, i.e., `n < q^{2/3} + 1`):
    Under the hypotheses of Proposition A.4, `(n - 1)^3 < q^2`. -/
theorem prop_A4_strict_cubic_bound (n d q : Nat)
    (hn : n ≥ 2) (hd : d ≥ 1) (hq : q ≥ 1)
    (h1 : (n - 1) * d ≤ q)
    (h2 : n * (n - 1) ≤ q * d) :
    (n - 1) * (n - 1) * (n - 1) < q * q := by
  have hle := prop_A4_maximal_arc_obstruction_nat n d q hn hd hq h1 h2
  have hpos : 0 < (n - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hlt : (n - 1) * ((n - 1) * (n - 1)) < n * ((n - 1) * (n - 1)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have hassoc1 : (n - 1) * (n - 1) * (n - 1) = (n - 1) * ((n - 1) * (n - 1)) := Nat.mul_assoc ..
  have hassoc2 : n * (n - 1) * (n - 1) = n * ((n - 1) * (n - 1)) := Nat.mul_assoc ..
  omega

end PropA4

end StorageConjectures.MRGrid1A
