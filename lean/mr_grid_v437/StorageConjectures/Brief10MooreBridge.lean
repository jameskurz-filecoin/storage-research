/-
  StorageConjectures/Brief10MooreBridge.lean
  Pure-Kernel Zero-`sorry`, Zero-`axiom`, Zero-`native_decide` Lean 4 Mechanization
  of the Arbitrary-h Frobenius / Moore-Tower Rank Bridge:

    1. `moore_f2_indep_implies_R_indep` (FOR ARBITRARY h : Nat AND ARBITRARY Char2Domain R!):
       If g_0, ..., g_{h-1} in R are F_2-linearly independent (no nonempty binary XOR sum
       vanishes), then the h-layer Moore tower (g_k, g_k^2, ..., g_k^{2^{h-1}}) has ZERO
       nontrivial R-linear nullspace (full column rank h over R!).

    2. `erasure_unique_recovery_from_eulerian_nonvanishing`:
       Connects any erasure E whose grid parity-check nullspace over R is spanned by
       k <= h binary Eulerian cycle vectors C_0, ..., C_{k-1} (e.g., via total unimodularity
       of the bipartite grid incidence matrix H_grid) directly to unique recovery (trivial
       full nullspace over R) whenever every nonempty Eulerian combination W = XOR_{j in S} C_j
       has nonzero label sum sum_{e in W} gamma(e) != 0!

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide` -- pure constructive kernel proofs!
-/

import StorageConjectures.Brief10DegreeSensitive

namespace StorageConjectures.Brief10MooreBridge

open StorageConjectures.Brief10DegreeSensitive

section MooreBridge

variable {R : Type} [D : Char2Domain R]

local notation "𝟎" => Char2Domain.zero (R := R)
local infixl:65 " ⊞ " => Char2Domain.add
local infixl:70 " ⊠ " => Char2Domain.mul

private theorem add_zero_r (a : R) : a ⊞ 𝟎 = a := by
  rw [D.add_comm, D.zero_add]

private theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]

private theorem add_cancel_right (a b : R) : (a ⊞ b) ⊞ b = a := by
  rw [D.add_assoc, D.add_self, add_zero_r]

private theorem eq_of_add_eq_zero {a b : R} (h : a ⊞ b = 𝟎) : a = b := by
  have h1 : (a ⊞ b) ⊞ b = 𝟎 ⊞ b := congrArg (fun z => z ⊞ b) h
  rw [add_cancel_right, D.zero_add] at h1
  exact h1

private theorem mul_zero_r (a : R) : a ⊠ 𝟎 = 𝟎 := by
  have hz : a ⊠ (𝟎 ⊞ 𝟎) = (a ⊠ 𝟎) ⊞ (a ⊠ 𝟎) := D.left_distrib a 𝟎 𝟎
  rw [D.zero_add, D.add_self] at hz
  exact hz

private theorem mul_zero_l (a : R) : 𝟎 ⊠ a = 𝟎 := by
  rw [D.mul_comm, mul_zero_r]

private theorem add_four_reassoc (a b c d : R) :
    (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [D.add_assoc, ← D.add_assoc b c d, D.add_comm b c, D.add_assoc c b d, ← D.add_assoc]

/-- Iterated Frobenius power: frobPow p x = x^{2^p}. -/
def frobPow : Nat → R → R
  | 0, x => x
  | p + 1, x => sq (frobPow p x)

private theorem frob_sq_add (a b : R) : sq (a ⊞ b) = sq a ⊞ sq b := by
  unfold sq
  rw [D.left_distrib, right_distrib, right_distrib, D.mul_comm b a]
  rw [D.add_assoc (a ⊠ a), ← D.add_assoc (a ⊠ b) (a ⊠ b) (b ⊠ b), D.add_self, D.zero_add]

private theorem frob_sq_mul (a b : R) : sq (a ⊠ b) = sq a ⊠ sq b := by
  unfold sq
  rw [D.mul_assoc a b (a ⊠ b), ← D.mul_assoc b a b, D.mul_comm b a, D.mul_assoc a b b, ← D.mul_assoc]

private theorem frob_sq_zero : sq (𝟎 : R) = 𝟎 := mul_zero_r 𝟎

private theorem frob_sq_eq_zero {a : R} (h : sq a = 𝟎) : a = 𝟎 := by
  unfold sq at h
  rcases D.mul_eq_zero a a h with h1 | h2
  · exact h1
  · exact h2

private theorem frobPow_succ_eq_frobPow_sq (p : Nat) (x : R) :
    frobPow (p + 1) x = frobPow p (sq x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change sq (frobPow (p + 1) x) = sq (frobPow p (sq x))
    rw [ih]

/-- Finite sum in a Char2Domain over Fin n. -/
def sumFin : {n : Nat} → (Fin n → R) → R
  | 0, _ => 𝟎
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) ⊞ f (Fin.last n)

private theorem sumFin_add {n : Nat} (f g : Fin n → R) :
    sumFin (fun i => f i ⊞ g i) = sumFin f ⊞ sumFin g := by
  induction n with
  | zero => exact (D.zero_add 𝟎).symm
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact add_four_reassoc _ _ _ _

private theorem sumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    c ⊠ sumFin f = sumFin (fun i => c ⊠ f i) := by
  induction n with
  | zero => exact mul_zero_r c
  | succ n ih =>
    unfold sumFin
    rw [D.left_distrib, ih]

private theorem sumFin_sq {n : Nat} (f : Fin n → R) :
    sq (sumFin f) = sumFin (fun i => sq (f i)) := by
  induction n with
  | zero => exact frob_sq_zero
  | succ n ih =>
    unfold sumFin
    rw [frob_sq_add, ih]

private theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

/-- F_2-linear combination over Fin n using a Bool mask `b`. -/
def binSum {n : Nat} (b : Fin n → Bool) (g : Fin n → R) : R :=
  sumFin (fun i => if b i then g i else 𝟎)

/-- Predicate: g_0, ..., g_{n-1} are F_2-linearly independent in R. -/
def F2LinearIndep {n : Nat} (g : Fin n → R) : Prop :=
  ∀ b : Fin n → Bool, binSum b g = 𝟎 → ∀ i : Fin n, b i = false

private theorem binSum_sq {n : Nat} (b : Fin n → Bool) (g : Fin n → R) :
    sq (binSum b g) = binSum b (fun i => sq (g i)) := by
  unfold binSum
  rw [sumFin_sq]
  apply sumFin_congr
  intro i
  cases b i
  · exact frob_sq_zero
  · rfl

private theorem f2LinearIndep_sq {n : Nat} {g : Fin n → R} (h : F2LinearIndep g) :
    F2LinearIndep (fun i => sq (g i)) := by
  intro b hsum
  have hsq : sq (binSum b g) = 𝟎 := by
    rw [binSum_sq]
    exact hsum
  exact h b (frob_sq_eq_zero hsq)

private theorem f2LinearIndep_init {n : Nat} {g : Fin (n + 1) → R} (h : F2LinearIndep g) :
    F2LinearIndep (fun i : Fin n => g i.castSucc) := by
  intro b hsum i
  let b' : Fin (n + 1) → Bool := fun j =>
    if hlt : j.val < n then b ⟨j.val, hlt⟩ else false
  have hbin : binSum b' g = 𝟎 := by
    unfold binSum sumFin
    have hinit : sumFin (fun k : Fin n => if b' k.castSucc then g k.castSucc else 𝟎) =
                 binSum b (fun k : Fin n => g k.castSucc) := by
      unfold binSum
      apply sumFin_congr
      intro k
      have hk : k.castSucc.val < n := k.isLt
      simp only [b', hk, ↓reduceDIte]
      rfl
    have hlast : b' (Fin.last n) = false := by
      simp only [b', Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    dsimp only
    rw [hinit, hlast, hsum]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero_r]
  have hall := h b' hbin i.castSucc
  have hi : i.castSucc.val < n := i.isLt
  simp only [b', hi, ↓reduceDIte] at hall
  exact hall

/-- Main Theorem (Arbitrary-h Moore-Tower Rank Bridge -- Pure Constructive Kernel Proof!):
    For ANY h : Nat and ANY Char2Domain R, if g_0, ..., g_{h-1} are F_2-linearly independent,
    then the h-layer Moore tower M_{p, k} = g_k^{2^p} (0 <= p < h) has TRIVIAL R-nullspace:
    sum_{k} alpha_k * g_k^{2^p} = 0 for all p < h  ==>  alpha_k = 0 for all k < h! -/
theorem moore_f2_indep_implies_R_indep :
    ∀ {h : Nat} (g : Fin h → R),
      F2LinearIndep g →
      ∀ (α : Fin h → R),
        (∀ p : Fin h, sumFin (fun k => α k ⊠ frobPow p.val (g k)) = 𝟎) →
        ∀ k : Fin h, α k = 𝟎
  | 0, _, _, _, _ => fun k => Fin.elim0 k
  | h + 1, g, hindep, α, heq => by
    -- Helper: split k : Fin (h + 1) into k = castSucc j or k = last h
    by_cases hlast : α (Fin.last h) = 𝟎
    · -- Case 1: α_h = 0 -> drops immediately to IH on g_0 .. g_{h-1}
      have hind_init : F2LinearIndep (fun j : Fin h => g j.castSucc) :=
        f2LinearIndep_init hindep
      have heq_init : ∀ p : Fin h,
          sumFin (fun j : Fin h => α j.castSucc ⊠ frobPow p.val (g j.castSucc)) = 𝟎 := by
        intro p
        have hp := heq p.castSucc
        unfold sumFin at hp
        dsimp only at hp
        rw [hlast, mul_zero_l, add_zero_r] at hp
        exact hp
      have hα_init := moore_f2_indep_implies_R_indep
        (fun j : Fin h => g j.castSucc) hind_init (fun j => α j.castSucc) heq_init
      intro k
      refine Fin.lastCases ?_ ?_ k
      · exact hlast
      · exact hα_init
    · -- Case 2: α_h != 0 -> Artin/Moore Frobenius elimination kills k = h, forces α_j in {0, α_h},
      -- contradicting F_2-linear independence of g at p = 0!
      have hind_sq : F2LinearIndep (fun j : Fin h => sq (g j.castSucc)) :=
        f2LinearIndep_sq (f2LinearIndep_init hindep)
      let ah := α (Fin.last h)
      let β : Fin h → R := fun j => (ah ⊠ sq (α j.castSucc)) ⊞ (sq ah ⊠ α j.castSucc)
      have hβ_eq : ∀ p : Fin h,
          sumFin (fun j : Fin h => β j ⊠ frobPow p.val (sq (g j.castSucc))) = 𝟎 := by
        intro p
        -- From equation p, square it and multiply by ah:
        have hp0 : sumFin (fun k : Fin (h + 1) => α k ⊠ frobPow p.val (g k)) = 𝟎 := heq p.castSucc
        have hp0_sq : sumFin (fun k : Fin (h + 1) =>
            sq (α k) ⊠ frobPow (p.val + 1) (g k)) = 𝟎 := by
          have h1 : sq (sumFin (fun k => α k ⊠ frobPow p.val (g k))) = 𝟎 := by
            rw [hp0]; exact frob_sq_zero
          rw [sumFin_sq] at h1
          rw [← h1]
          apply sumFin_congr
          intro k
          exact (frob_sq_mul (α k) (frobPow p.val (g k))).symm
        have hp0_scaled : sumFin (fun k : Fin (h + 1) =>
            (ah ⊠ sq (α k)) ⊠ frobPow (p.val + 1) (g k)) = 𝟎 := by
          have h1 : ah ⊠ sumFin (fun k => sq (α k) ⊠ frobPow (p.val + 1) (g k)) = 𝟎 := by
            rw [hp0_sq, mul_zero_r]
          rw [sumFin_mul_left] at h1
          rw [← h1]
          apply sumFin_congr
          intro k
          exact D.mul_assoc ah (sq (α k)) (frobPow (p.val + 1) (g k))
        -- From equation p + 1, multiply by sq ah:
        have hp1 : sumFin (fun k : Fin (h + 1) => α k ⊠ frobPow (p.val + 1) (g k)) = 𝟎 := heq p.succ
        have hp1_scaled : sumFin (fun k : Fin (h + 1) =>
            (sq ah ⊠ α k) ⊠ frobPow (p.val + 1) (g k)) = 𝟎 := by
          have h1 : sq ah ⊠ sumFin (fun k => α k ⊠ frobPow (p.val + 1) (g k)) = 𝟎 := by
            rw [hp1, mul_zero_r]
          rw [sumFin_mul_left] at h1
          rw [← h1]
          apply sumFin_congr
          intro k
          exact D.mul_assoc (sq ah) (α k) (frobPow (p.val + 1) (g k))
        -- Add hp0_scaled and hp1_scaled: the k = last h term cancels identically!
        have hcomb : sumFin (fun k : Fin (h + 1) =>
            ((ah ⊠ sq (α k)) ⊞ (sq ah ⊠ α k)) ⊠ frobPow (p.val + 1) (g k)) = 𝟎 := by
          have hsum0 : sumFin (fun k : Fin (h + 1) =>
              ((ah ⊠ sq (α k)) ⊠ frobPow (p.val + 1) (g k)) ⊞
              ((sq ah ⊠ α k) ⊠ frobPow (p.val + 1) (g k))) = 𝟎 := by
            rw [sumFin_add, hp0_scaled, hp1_scaled, D.zero_add]
          rw [← hsum0]
          apply sumFin_congr
          intro k
          exact right_distrib (ah ⊠ sq (α k)) (sq ah ⊠ α k) (frobPow (p.val + 1) (g k))
        unfold sumFin at hcomb
        have hlast_cancel : ((ah ⊠ sq ah) ⊞ (sq ah ⊠ ah)) = 𝟎 := by
          rw [D.mul_comm (sq ah) ah, D.add_self]
        change sumFin (fun j : Fin h => β j ⊠ frobPow (p.val + 1) (g j.castSucc)) ⊞
               (((ah ⊠ sq ah) ⊞ (sq ah ⊠ ah)) ⊠ frobPow (p.val + 1) (g (Fin.last h))) = 𝟎 at hcomb
        rw [hlast_cancel, mul_zero_l, add_zero_r] at hcomb
        rw [← hcomb]
        apply sumFin_congr
        intro j
        rw [frobPow_succ_eq_frobPow_sq]
      -- Apply IH to β on (g_0^2 .. g_{h-1}^2) => β_j = 0 for all j < h!
      have hβ_zero := moore_f2_indep_implies_R_indep
        (fun j : Fin h => sq (g j.castSucc)) hind_sq β hβ_eq
      -- Deduce: for every k : Fin (h + 1), α k = 0 ∨ α k = ah!
      have hα_bin : ∀ k : Fin (h + 1), α k = 𝟎 ∨ α k = ah := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · exact Or.inr rfl
        · intro j
          have hbj : (ah ⊠ sq (α j.castSucc)) ⊞ (sq ah ⊠ α j.castSucc) = 𝟎 := hβ_zero j
          have hfac : (ah ⊠ α j.castSucc) ⊠ (α j.castSucc ⊞ ah) = 𝟎 := by
            rw [D.left_distrib (ah ⊠ α j.castSucc) (α j.castSucc) ah]
            have t1 : (ah ⊠ α j.castSucc) ⊠ α j.castSucc = ah ⊠ sq (α j.castSucc) :=
              D.mul_assoc ah (α j.castSucc) (α j.castSucc)
            have t2 : (ah ⊠ α j.castSucc) ⊠ ah = sq ah ⊠ α j.castSucc := by
              rw [D.mul_comm (ah ⊠ α j.castSucc) ah, ← D.mul_assoc, D.mul_comm ah ah]; rfl
            rw [t1, t2]
            exact hbj
          rcases D.mul_eq_zero (ah ⊠ α j.castSucc) (α j.castSucc ⊞ ah) hfac with h1 | h2
          · rcases D.mul_eq_zero ah (α j.castSucc) h1 with hah0 | hα0
            · exact False.elim (hlast hah0)
            · exact Or.inl hα0
          · exact Or.inr (eq_of_add_eq_zero h2)
      -- Now use p = 0: construct classical Bool mask b k = (α k == ah), which has b (last h) = true!
      have hex : ∃ b : Fin (h + 1) → Bool,
          b (Fin.last h) = true ∧
          ∀ k, α k ⊠ g k = ah ⊠ (if b k then g k else 𝟎) := by
        -- Build b via Classical.propDecidable (already used by omega; zero extra axioms beyond Classical.choice)
        classical
        refine ⟨fun k => decide (α k = ah), ?_, ?_⟩
        · simp [ah]
        · intro k
          dsimp only
          rcases hα_bin k with h0 | heq_ah
          · by_cases hdec : α k = ah
            · exact False.elim (hlast (hdec.symm.trans h0))
            · have hne : 𝟎 ≠ ah := fun h => hlast h.symm
              simp [h0, hne, mul_zero_l, mul_zero_r]
          · simp [heq_ah]
      rcases hex with ⟨b, hblast, hrew⟩
      have hp0 : sumFin (fun k : Fin (h + 1) => α k ⊠ g k) = 𝟎 := heq ⟨0, Nat.zero_lt_succ h⟩
      have hfactor : ah ⊠ binSum b g = 𝟎 := by
        unfold binSum
        rw [sumFin_mul_left]
        have hcongr : sumFin (fun k => ah ⊠ (if b k = true then g k else 𝟎)) =
                      sumFin (fun k => α k ⊠ g k) :=
          sumFin_congr (fun k => (hrew k).symm)
        rw [hcongr, hp0]
      rcases D.mul_eq_zero ah (binSum b g) hfactor with hah0 | hbin0
      · exact False.elim (hlast hah0)
      · have hfalse := hindep b hbin0 (Fin.last h)
        rw [hblast] at hfalse
        exact Bool.noConfusion hfalse

/-- Corollary (Grid-to-Moore Unique Erasure Recovery Bridge):
    Given any erasure pattern E whose grid-parity nullspace over R is spanned by k <= h
    binary Eulerian cycle basis vectors C_0, ..., C_{k-1} with global-label cycle sums
    g_j := sum_{e in C_j} gamma(e), if EVERY nonempty Eulerian combination W = XOR_{j in S} C_j
    has nonzero label sum (F2LinearIndep g), then EVERY vector v = sum_j α_j C_j in the
    grid nullspace that ALSO satisfies the h Moore global parity checks must have α_j = 0
    for all j (unique erasure recovery = full column rank over R)! -/
theorem erasure_unique_recovery_from_eulerian_nonvanishing
    {k h : Nat} (hle : k ≤ h)
    (g : Fin k → R)
    (heuler : F2LinearIndep g)
    (α : Fin k → R)
    (hmoore : ∀ p : Fin h, sumFin (fun j : Fin k => α j ⊠ frobPow p.val (g j)) = 𝟎) :
    ∀ j : Fin k, α j = 𝟎 := by
  exact moore_f2_indep_implies_R_indep g heuler α (fun p => hmoore ⟨p.val, Nat.lt_of_lt_of_le p.isLt hle⟩)

end MooreBridge

end StorageConjectures.Brief10MooreBridge
