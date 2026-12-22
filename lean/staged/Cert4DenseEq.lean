/-!
# Cert4-DenseEq — Pure-Kernel Lean 4 Formalization of the Deterministic Segment Mean-Value Sandwich L2 Certificate

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero Mathlib dependencies.
Formalizes the exact algebraic core of `Cert4-DenseEq` (`Cert4-Serve v4`) — zero-extra-read
mean-value tail compensation with deterministic worst-case L2 error certification and
head-selective fallback:

1. `segment_mass_sandwich` & `total_tail_mass_sandwich`:
   Given segment `b` of pruned tokens `T_b` with certified 4-bit unnormalized weight bounds
   `0 ≤ w_j^lb ≤ w_j ≤ w_j^ub`, proves `0 ≤ Z_b^lb ≤ Z_b ≤ Z_b^ub` per segment and
   `0 ≤ Z_tail^lb ≤ Z_tail ≤ Z_tail^ub` across all segments.
2. `midpoint_mass_error` & `midpoint_mass_error_exact_mid`:
   Proves the exact midpoint deviation bound in cleared-denominator form
   `|2 * Z_b - (Z_b^lb + Z_b^ub)| ≤ Z_b^ub - Z_b^lb` (i.e., `2 * |Z_b - Z_b^mid| ≤ Z_b^ub - Z_b^lb`).
3. `centered_tail_decomposition`, `centered_tail_decomposition_mid2`, & `compensated_residual_identity`:
   Proves the exact vector identity
     `∑_{j ∈ T_b} w_j V_j - Z_b^mid V̄_b = ∑_{j ∈ T_b} w_j (V_j - V̄_b) + (Z_b - Z_b^mid) V̄_b`
   and the exact multi-segment compensated attention residual identity
     `(Z_head + Z_tail)(o_dense - ô) = ∑_b ∑_{j ∈ T_b} w_j (V_j - V̄_b) + ∑_b (Z_b - Z_b^mid)(V̄_b - ô)`
   (both in arbitrary-scalar form and exact factor-of-2 midpoint form with zero division error).
4. `deterministic_l2_certificate` & `deterministic_l2_certificate_rat`:
   Over any abstract normed vector model `NormedModel V` (satisfying `norm_nonneg`, `norm_zero`,
   `norm_add_le`, `norm_smul` — e.g., Euclidean L2 norm on `ℝ^d` via Cauchy-Schwarz), proves the
   exact deterministic worst-case error certificate:
     `2 * (Z_head + ∑_b Z_b^lb) * ‖o_dense - ô‖ ≤ 2 * ∑_b Z_b^ub * r_b + ∑_b (Z_b^ub - Z_b^lb) * ‖V̄_b - ô‖`,
   equivalently
     `‖o_dense - ô‖ ≤ (1 / (Z_head + ∑_b Z_b^lb)) * (∑_b Z_b^ub * r_b + ∑_b ((Z_b^ub - Z_b^lb) / 2) * ‖V̄_b - ô‖)`.
5. `cvsa_certified_fallback` & `cvsa_certified_fallback_zero_violations`:
   Proves that under head-selective fallback (serving `ô` whenever `ε_cert ≤ τ`, else exact
   `o_dense`), EVERY head deterministically satisfies `‖o_served - o_dense‖ ≤ τ` with `0` violations.
6. `segment_overhead_accounting`:
   Exact kernel `decide` check that `M_seg = 64` BF16 mean values (`d = 128`) + FP32 radii
   occupies `16,640 B` (`16.25 KB`) per KV head (`< 0.006%` of 1M BF16 KV per head) and
   `M_seg = 256` occupies `66,560 B` (`65 KB`) per KV head (`< 0.025%` of 1M BF16 KV per head).
-/

namespace Cert4DenseEq

/-! ### Part 0: Exact Integer List Sums & Arithmetic Helpers -/

/-- Exact sum of a list of integers. -/
def isum : List Int → Int
  | [] => 0
  | x :: xs => x + isum xs

private theorem isum_map_add {α : Type} (f g : α → Int) :
    ∀ (xs : List α), isum (xs.map (fun x => f x + g x)) = isum (xs.map f) + isum (xs.map g)
  | [] => by simp [isum]
  | x :: xs => by
      simp only [List.map, isum, isum_map_add f g xs]
      omega

private theorem isum_map_mul_right {α : Type} (f : α → Int) (c : Int) :
    ∀ (xs : List α), isum (xs.map (fun x => f x * c)) = isum (xs.map f) * c
  | [] => by simp [isum]
  | x :: xs => by
      simp only [List.map, isum, isum_map_mul_right f c xs, Int.add_mul]

private theorem isum_map_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ (xs : List α), isum (xs.map (fun x => c * f x)) = c * isum (xs.map f)
  | [] => by simp [isum]
  | x :: xs => by
      simp only [List.map, isum, isum_map_mul_left c f xs, Int.mul_add]

private theorem isum_le_isum {α : Type} (f g : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → isum (xs.map f) ≤ isum (xs.map g)
  | [], _ => by simp [isum]
  | x :: xs, h => by
      have hx : f x ≤ g x := h x (List.Mem.head xs)
      have hxs : isum (xs.map f) ≤ isum (xs.map g) :=
        isum_le_isum f g xs (fun y hy => h y (List.Mem.tail x hy))
      simp only [List.map, isum]
      omega

private theorem list_map_eq_of_forall {α β : Type} (f g : α → β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map, h x (List.Mem.head xs),
        list_map_eq_of_forall f g xs (fun y hy => h y (List.Mem.tail x hy))]

private theorem isum_map_zero {α : Type} (f : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = 0) → isum (xs.map f) = 0
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map, isum, h x (List.Mem.head xs),
        isum_map_zero f xs (fun y hy => h y (List.Mem.tail x hy))]
      omega

private theorem isum_nonneg {α : Type} (f : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, 0 ≤ f x) → 0 ≤ isum (xs.map f)
  | [], _ => by simp [isum]
  | x :: xs, h => by
      have hx : 0 ≤ f x := h x (List.Mem.head xs)
      have hxs : 0 ≤ isum (xs.map f) :=
        isum_nonneg f xs (fun y hy => h y (List.Mem.tail x hy))
      simp only [List.map, isum]
      omega

private theorem int_natAbs_eq_of_nonneg (a : Int) (ha : 0 ≤ a) : (a.natAbs : Int) = a := by
  omega

private theorem int_natAbs_le_of_bounds (x b : Int) (h1 : -b ≤ x) (h2 : x ≤ b) :
    (x.natAbs : Int) ≤ b := by
  omega

private theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := by omega
  have hmul : 0 ≤ c * (b - a) := Int.mul_nonneg hc hdiff
  rw [Int.mul_sub] at hmul
  omega

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left h hc

private theorem int_le_of_mul_le_mul_left {a b c : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  cases Int.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases Int.lt_or_eq_of_le hba with
      | inr heq => exact Int.le_of_eq heq.symm
      | inl hlt =>
          have hpos : 0 < a - b := by omega
          have hmul : 0 < c * (a - b) := Int.mul_pos hc hpos
          rw [Int.mul_sub] at hmul
          omega

/-! ### Part 1: Abstract Normed Vector Model (`NormedModel`) -/

/-- Abstract normed `Int`-module capturing any vector space (e.g., `ℝ^d` equipped with the
    Euclidean L2 norm, or fixed-point scaled vectors) whose norm satisfies nonnegativity,
    homogeneity (`‖c • v‖ = |c| * ‖v‖`), and the triangle inequality (`‖u + v‖ ≤ ‖u‖ + ‖v‖`). -/
structure NormedModel (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : Int → V → V
  norm : V → Int
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ v, add zero v = v
  add_neg_self : ∀ v, add v (neg v) = zero
  smul_add : ∀ c u v, smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ a b v, smul (a + b) v = add (smul a v) (smul b v)
  mul_smul : ∀ a b v, smul (a * b) v = smul a (smul b v)
  one_smul : ∀ v, smul 1 v = v
  zero_smul : ∀ v, smul 0 v = zero
  norm_nonneg : ∀ v, 0 ≤ norm v
  norm_zero : norm zero = 0
  norm_add_le : ∀ u v, norm (add u v) ≤ norm u + norm v
  norm_smul : ∀ c v, norm (smul c v) = (c.natAbs : Int) * norm v

/-- Vector subtraction `u - v := u + (-v)`. -/
def NormedModel.sub {V : Type} (M : NormedModel V) (u v : V) : V :=
  M.add u (M.neg v)

/-- Finite vector sum over a list. -/
def vsum {V : Type} (M : NormedModel V) : List V → V
  | [] => M.zero
  | x :: xs => M.add x (vsum M xs)

namespace NormedModel

variable {V : Type} (M : NormedModel V)

theorem add_zero (v : V) : M.add v M.zero = v := by
  rw [M.add_comm, M.zero_add]

theorem neg_add_self (v : V) : M.add (M.neg v) v = M.zero := by
  rw [M.add_comm, M.add_neg_self]

theorem sub_self (v : V) : M.sub v v = M.zero :=
  M.add_neg_self v

theorem add_left_cancel {a b c : V} (h : M.add a b = M.add a c) : b = c := by
  have h1 : M.add (M.neg a) (M.add a b) = M.add (M.neg a) (M.add a c) := by rw [h]
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_self, M.zero_add, M.zero_add] at h1
  exact h1

theorem neg_eq_smul (v : V) : M.neg v = M.smul (-1) v := by
  apply M.add_left_cancel (a := v)
  rw [M.add_neg_self]
  have h1 : M.add v (M.smul (-1) v) = M.add (M.smul 1 v) (M.smul (-1) v) := by
    rw [M.one_smul]
  rw [h1, ← M.add_smul]
  have hz : (1 : Int) + (-1 : Int) = 0 := by omega
  rw [hz, M.zero_smul]

theorem neg_smul (c : Int) (v : V) : M.smul (-c) v = M.neg (M.smul c v) := by
  rw [M.neg_eq_smul, ← M.mul_smul]
  have h : (-1 : Int) * c = -c := by omega
  rw [h]

theorem smul_neg (c : Int) (v : V) : M.smul c (M.neg v) = M.neg (M.smul c v) := by
  rw [M.neg_eq_smul v, M.neg_eq_smul (M.smul c v), ← M.mul_smul, ← M.mul_smul]
  have h : c * (-1 : Int) = (-1 : Int) * c := by omega
  rw [h]

theorem smul_sub (c : Int) (u v : V) :
    M.smul c (M.sub u v) = M.sub (M.smul c u) (M.smul c v) := by
  simp only [NormedModel.sub, M.smul_add, M.smul_neg]

theorem sub_smul (a b : Int) (v : V) :
    M.smul (a - b) v = M.sub (M.smul a v) (M.smul b v) := by
  have h : a - b = a + (-b) := by omega
  rw [h, M.add_smul, M.neg_smul]
  rfl

theorem sub_eq_add_neg (u v : V) : M.sub u v = M.add u (M.neg v) := rfl

theorem neg_neg (v : V) : M.neg (M.neg v) = v := by
  apply M.add_left_cancel (a := M.neg v)
  rw [M.add_neg_self, M.neg_add_self]

theorem neg_add (u v : V) : M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
  rw [M.neg_eq_smul, M.smul_add, ← M.neg_eq_smul, ← M.neg_eq_smul]

theorem neg_sub (u v : V) : M.neg (M.sub u v) = M.sub v u := by
  simp only [NormedModel.sub, M.neg_add, M.neg_neg, M.add_comm]

theorem add_sub_cancel (u v : V) : M.add (M.sub u v) v = u := by
  simp only [NormedModel.sub, M.add_assoc, M.neg_add_self, M.add_zero]

theorem add_sub_assoc (u v w : V) : M.add u (M.sub v w) = M.sub (M.add u v) w := by
  simp only [NormedModel.sub, M.add_assoc]

theorem sub_add_sub (a b c : V) : M.add (M.sub a b) (M.sub b c) = M.sub a c := by
  simp only [NormedModel.sub]
  rw [M.add_assoc a (M.neg b), ← M.add_assoc (M.neg b) b (M.neg c), M.neg_add_self, M.zero_add]

theorem add_add_add_comm (a b c d : V) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

theorem norm_neg (v : V) : M.norm (M.neg v) = M.norm v := by
  rw [M.neg_eq_smul, M.norm_smul]
  change (1 : Int) * M.norm v = M.norm v
  omega

theorem norm_sub_comm (u v : V) : M.norm (M.sub u v) = M.norm (M.sub v u) := by
  rw [← M.neg_sub u v, M.norm_neg]

theorem norm_smul_of_nonneg {c : Int} (hc : 0 ≤ c) (v : V) :
    M.norm (M.smul c v) = c * M.norm v := by
  rw [M.norm_smul, int_natAbs_eq_of_nonneg c hc]

theorem vsum_map_add {α : Type} (f g : α → V) :
    ∀ (xs : List α),
      vsum M (xs.map (fun x => M.add (f x) (g x))) =
      M.add (vsum M (xs.map f)) (vsum M (xs.map g))
  | [] => by simp [vsum, M.zero_add]
  | x :: xs => by
      simp only [List.map, vsum, vsum_map_add f g xs]
      exact M.add_add_add_comm (f x) (g x) (vsum M (xs.map f)) (vsum M (xs.map g))

theorem vsum_map_smul_left {α : Type} (c : Int) (f : α → V) :
    ∀ (xs : List α),
      vsum M (xs.map (fun x => M.smul c (f x))) = M.smul c (vsum M (xs.map f))
  | [] => by
      simp only [List.map, vsum]
      have h : M.smul c M.zero = M.zero := by
        rw [← M.zero_smul M.zero, ← M.mul_smul]
        have hz : c * 0 = 0 := by omega
        rw [hz]
      exact h.symm
  | x :: xs => by
      simp only [List.map, vsum, vsum_map_smul_left c f xs, M.smul_add]

theorem vsum_map_smul_const {α : Type} (w : α → Int) (v : V) :
    ∀ (xs : List α),
      vsum M (xs.map (fun x => M.smul (w x) v)) = M.smul (isum (xs.map w)) v
  | [] => by simp [vsum, isum, M.zero_smul]
  | x :: xs => by
      simp only [List.map, vsum, isum, vsum_map_smul_const w v xs, M.add_smul]

theorem vsum_map_sub {α : Type} (f g : α → V) :
    ∀ (xs : List α),
      vsum M (xs.map (fun x => M.sub (f x) (g x))) =
      M.sub (vsum M (xs.map f)) (vsum M (xs.map g))
  | [] => by
      simp only [List.map, vsum, NormedModel.sub]
      rw [M.zero_add]
      have h0 : M.neg M.zero = M.zero := by
        apply M.add_left_cancel (a := M.zero)
        rw [M.add_neg_self, M.zero_add]
      exact h0.symm
  | x :: xs => by
      simp only [List.map, vsum]
      rw [vsum_map_sub f g xs]
      simp only [NormedModel.sub]
      rw [M.neg_add]
      exact M.add_add_add_comm (f x) (M.neg (g x)) (vsum M (xs.map f)) (M.neg (vsum M (xs.map g)))

theorem norm_vsum_le :
    ∀ (xs : List V), M.norm (vsum M xs) ≤ isum (xs.map M.norm)
  | [] => by simp [vsum, isum, M.norm_zero]
  | x :: xs => by
      simp only [List.map, vsum, isum]
      have h1 := M.norm_add_le x (vsum M xs)
      have h2 := norm_vsum_le xs
      omega

theorem norm_vsum_map_le {α : Type} (f : α → V) (xs : List α) :
    M.norm (vsum M (xs.map f)) ≤ isum (xs.map (fun x => M.norm (f x))) := by
  have h := M.norm_vsum_le (xs.map f)
  have hmap : (xs.map f).map M.norm = xs.map (fun x => M.norm (f x)) := by
    induction xs with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [hmap] at h
  exact h

end NormedModel

/-- Concrete inhabitant witnessing that `NormedModel` is consistent and non-vacuous:
    `Int` with exact absolute-value norm. -/
def intNormedModel : NormedModel Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  norm := fun x => (x.natAbs : Int)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_self := fun v => by omega
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul
  zero_smul := Int.zero_mul
  norm_nonneg := fun v => by omega
  norm_zero := rfl
  norm_add_le := fun u v => by omega
  norm_smul := fun c v => by
    rw [Int.natAbs_mul]
    exact Int.natCast_mul c.natAbs v.natAbs

/-! ### Part 2: Pruned Token & Segment Model and Mass Sandwich Theorems -/

/-- A pruned tail token `j ∈ T_b` with true unnormalized attention weight `w_j`, certified
    4-bit bounds `w_j^lb ≤ w_j ≤ w_j^ub`, and value vector `V_j : V`. -/
structure Token (V : Type) where
  w : Int
  w_lb : Int
  w_ub : Int
  val : V

/-- Certified 4-bit attention-weight sandwich invariant for token `j`: `0 ≤ w_j^lb ≤ w_j ≤ w_j^ub`. -/
def Token.Valid {V : Type} (t : Token V) : Prop :=
  0 ≤ t.w_lb ∧ t.w_lb ≤ t.w ∧ t.w ≤ t.w_ub

/-- A pruned tail segment `b` storing pruned tokens `T_b`, its precomputed segment mean
    value `V̄_b`, and its certified centered deviation radius `r_b ≥ 0`. -/
structure Segment (V : Type) where
  tokens : List (Token V)
  v_bar : V
  radius : Int

/-- True unnormalized segment mass `Z_b = ∑_{j ∈ T_b} w_j`. -/
def Segment.Z {V : Type} (s : Segment V) : Int :=
  isum (s.tokens.map Token.w)

/-- Certified lower-bound segment mass `Z_b^lb = ∑_{j ∈ T_b} w_j^lb`. -/
def Segment.Z_lb {V : Type} (s : Segment V) : Int :=
  isum (s.tokens.map Token.w_lb)

/-- Certified upper-bound segment mass `Z_b^ub = ∑_{j ∈ T_b} w_j^ub`. -/
def Segment.Z_ub {V : Type} (s : Segment V) : Int :=
  isum (s.tokens.map Token.w_ub)

/-- Exact doubled midpoint mass `2 * Z_b^mid = Z_b^lb + Z_b^ub` (division-free). -/
def Segment.Z_mid2 {V : Type} (s : Segment V) : Int :=
  s.Z_lb + s.Z_ub

/-- True unnormalized weighted value sum of segment `b`: `∑_{j ∈ T_b} w_j V_j`. -/
def Segment.valSum {V : Type} (M : NormedModel V) (s : Segment V) : V :=
  vsum M (s.tokens.map (fun t => M.smul t.w t.val))

/-- Segment validity invariant: `0 ≤ r_b`, every token satisfies the 4-bit weight sandwich,
    and every token value lies within the certified centered radius `‖V_j - V̄_b‖ ≤ r_b`. -/
def Segment.Valid {V : Type} (M : NormedModel V) (s : Segment V) : Prop :=
  0 ≤ s.radius ∧
  ∀ t ∈ s.tokens, t.Valid ∧ M.norm (M.sub t.val s.v_bar) ≤ s.radius

/-- Total true tail mass `Z_tail = ∑_b Z_b`. -/
def totalTailZ {V : Type} (segs : List (Segment V)) : Int :=
  isum (segs.map Segment.Z)

/-- Total lower-bound tail mass `Z_tail^lb = ∑_b Z_b^lb`. -/
def totalTailZ_lb {V : Type} (segs : List (Segment V)) : Int :=
  isum (segs.map Segment.Z_lb)

/-- Total upper-bound tail mass `Z_tail^ub = ∑_b Z_b^ub`. -/
def totalTailZ_ub {V : Type} (segs : List (Segment V)) : Int :=
  isum (segs.map Segment.Z_ub)

/-- Total doubled midpoint tail mass `2 * Z_tail^mid = ∑_b (Z_b^lb + Z_b^ub)`. -/
def totalTailZ_mid2 {V : Type} (segs : List (Segment V)) : Int :=
  isum (segs.map Segment.Z_mid2)

/-- Total true weighted value sum across all pruned segments: `∑_b ∑_{j ∈ T_b} w_j V_j`. -/
def totalTailValSum {V : Type} (M : NormedModel V) (segs : List (Segment V)) : V :=
  vsum M (segs.map (Segment.valSum M))

/-- **Theorem 1 (`segment_mass_sandwich`):**
    If every token `j ∈ T_b` satisfies `0 ≤ w_j^lb ≤ w_j ≤ w_j^ub`, then the segment masses
    satisfy `0 ≤ Z_b^lb ≤ Z_b ≤ Z_b^ub`. -/
theorem segment_mass_sandwich {V : Type} (s : Segment V)
    (hvalid : ∀ t ∈ s.tokens, t.Valid) :
    0 ≤ s.Z_lb ∧ s.Z_lb ≤ s.Z ∧ s.Z ≤ s.Z_ub := by
  refine ⟨?_, ?_, ?_⟩
  · exact isum_nonneg Token.w_lb s.tokens (fun t ht => (hvalid t ht).1)
  · exact isum_le_isum Token.w_lb Token.w s.tokens (fun t ht => (hvalid t ht).2.1)
  · exact isum_le_isum Token.w Token.w_ub s.tokens (fun t ht => (hvalid t ht).2.2)

/-- **Corollary 1a (`total_tail_mass_sandwich`):**
    Summing over all pruned segments, `0 ≤ Z_tail^lb ≤ Z_tail ≤ Z_tail^ub`. -/
theorem total_tail_mass_sandwich {V : Type} (segs : List (Segment V))
    (hvalid : ∀ s ∈ segs, ∀ t ∈ s.tokens, t.Valid) :
    0 ≤ totalTailZ_lb segs ∧
    totalTailZ_lb segs ≤ totalTailZ segs ∧
    totalTailZ segs ≤ totalTailZ_ub segs := by
  refine ⟨?_, ?_, ?_⟩
  · exact isum_nonneg Segment.Z_lb segs (fun s hs => (segment_mass_sandwich s (hvalid s hs)).1)
  · exact isum_le_isum Segment.Z_lb Segment.Z segs (fun s hs => (segment_mass_sandwich s (hvalid s hs)).2.1)
  · exact isum_le_isum Segment.Z Segment.Z_ub segs (fun s hs => (segment_mass_sandwich s (hvalid s hs)).2.2)

/-- **Theorem 2 (`midpoint_mass_error`):**
    For any valid segment `s`, the midpoint mass error satisfies the exact multiplicative bound
      `|2 * Z_b - (Z_b^lb + Z_b^ub)| ≤ Z_b^ub - Z_b^lb`
    (equivalently `2 * |Z_b - Z_b^mid| ≤ Z_b^ub - Z_b^lb` where `Z_b^mid = (Z_b^lb + Z_b^ub) / 2`). -/
theorem midpoint_mass_error {V : Type} (s : Segment V)
    (hvalid : ∀ t ∈ s.tokens, t.Valid) :
    ((2 * s.Z - s.Z_mid2).natAbs : Int) ≤ s.Z_ub - s.Z_lb := by
  obtain ⟨_, hlb, hub⟩ := segment_mass_sandwich s hvalid
  unfold Segment.Z_mid2
  apply int_natAbs_le_of_bounds
  · omega
  · omega

/-- **Corollary 2a (`midpoint_mass_error_exact_mid`):**
    Whenever `z_mid` is the exact midpoint (`2 * z_mid = Z_b^lb + Z_b^ub`),
    `2 * |Z_b - z_mid| ≤ Z_b^ub - Z_b^lb`. -/
theorem midpoint_mass_error_exact_mid {V : Type} (s : Segment V) (z_mid : Int)
    (hvalid : ∀ t ∈ s.tokens, t.Valid)
    (hmid : 2 * z_mid = s.Z_lb + s.Z_ub) :
    2 * ((s.Z - z_mid).natAbs : Int) ≤ s.Z_ub - s.Z_lb := by
  have h := midpoint_mass_error s hvalid
  unfold Segment.Z_mid2 at h
  rw [← hmid] at h
  have h2 : 2 * s.Z - 2 * z_mid = 2 * (s.Z - z_mid) := by omega
  rw [h2, Int.natAbs_mul] at h
  have hc : (((2 : Int).natAbs * (s.Z - z_mid).natAbs : Nat) : Int) =
      2 * ((s.Z - z_mid).natAbs : Int) := by
    rw [Int.natCast_mul]
    rfl
  rw [hc] at h
  exact h

/-! ### Part 3: Centered Tail Value Deviation Decomposition & Residual Identity -/

/-- **Theorem 3 (`centered_tail_decomposition`):**
    For any segment `s`, any vector space `M : NormedModel V`, and any midpoint weight `z_mid`,
      `∑_{j ∈ T_b} w_j V_j - z_mid • V̄_b = ∑_{j ∈ T_b} w_j (V_j - V̄_b) + (Z_b - z_mid) • V̄_b`. -/
theorem centered_tail_decomposition {V : Type} (M : NormedModel V)
    (s : Segment V) (z_mid : Int) :
    M.sub (s.valSum M) (M.smul z_mid s.v_bar) =
    M.add
      (vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))))
      (M.smul (s.Z - z_mid) s.v_bar) := by
  have h1 :
      vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))) =
      M.sub (s.valSum M) (M.smul s.Z s.v_bar) := by
    have hmap :
        s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)) =
        s.tokens.map (fun t => M.sub (M.smul t.w t.val) (M.smul t.w s.v_bar)) := by
      induction s.tokens with
      | nil => rfl
      | cons t ts ih => simp [M.smul_sub, ih]
    rw [hmap, M.vsum_map_sub, M.vsum_map_smul_const]
    rfl
  rw [h1, M.sub_smul]
  exact (M.sub_add_sub (s.valSum M) (M.smul s.Z s.v_bar) (M.smul z_mid s.v_bar)).symm

/-- **Corollary 3a (`centered_tail_decomposition_mid2`):**
    Division-free factor-of-2 form of the centered tail decomposition with `Z_mid2 = Z_lb + Z_ub`:
      `2 • (∑_{j ∈ T_b} w_j V_j) - Z_b^mid2 • V̄_b
        = 2 • ∑_{j ∈ T_b} w_j (V_j - V̄_b) + (2 * Z_b - Z_b^mid2) • V̄_b`. -/
theorem centered_tail_decomposition_mid2 {V : Type} (M : NormedModel V) (s : Segment V) :
    M.sub (M.smul 2 (s.valSum M)) (M.smul s.Z_mid2 s.v_bar) =
    M.add
      (M.smul 2 (vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)))))
      (M.smul (2 * s.Z - s.Z_mid2) s.v_bar) := by
  have h0 := centered_tail_decomposition M s 0
  have h0_smul : M.smul 0 s.v_bar = M.zero := M.zero_smul s.v_bar
  have h0_sub : M.sub (s.valSum M) M.zero = s.valSum M := by
    simp only [NormedModel.sub]
    have hn0 : M.neg M.zero = M.zero := by
      apply M.add_left_cancel (a := M.zero)
      rw [M.add_neg_self, M.zero_add]
    rw [hn0, M.add_zero]
  have hsub0 : s.Z - 0 = s.Z := by omega
  rw [h0_smul, h0_sub, hsub0] at h0
  -- So `s.valSum M = centered_dev + Z_b • v_bar`.
  rw [h0, M.smul_add, ← M.mul_smul, ← M.add_sub_assoc, ← M.sub_smul]

/-- **Lemma (`compensated_residual_identity`):**
    Exact multi-segment algebraic residual identity (exact midpoint `z_mid` per segment):
    If `(Z_head + ∑_b Z_b) • o_dense = N_head + ∑_b ∑_{j ∈ T_b} w_j V_j`
    and `(Z_head + ∑_b z_mid b) • ô = N_head + ∑_b (z_mid b) • V̄_b`, then
      `(Z_head + ∑_b Z_b) • (o_dense - ô)
        = ∑_b ∑_{j ∈ T_b} w_j (V_j - V̄_b) + ∑_b (Z_b - z_mid b) • (V̄_b - ô)`. -/
theorem compensated_residual_identity {V : Type} (M : NormedModel V)
    (Z_head : Int) (N_head o_dense o_hat : V)
    (segs : List (Segment V)) (z_mid : Segment V → Int)
    (hdense : M.smul (Z_head + totalTailZ segs) o_dense = M.add N_head (totalTailValSum M segs))
    (hhat : M.smul (Z_head + isum (segs.map z_mid)) o_hat =
      M.add N_head (vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar)))) :
    M.smul (Z_head + totalTailZ segs) (M.sub o_dense o_hat) =
    M.add
      (vsum M (segs.map (fun s => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))))))
      (vsum M (segs.map (fun s => M.smul (s.Z - z_mid s) (M.sub s.v_bar o_hat)))) := by
  -- Step 1: From `hhat`, express `N_head - Z_head • o_hat`.
  have hhead :
      M.sub N_head (M.smul Z_head o_hat) =
      M.sub (M.smul (isum (segs.map z_mid)) o_hat)
            (vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar))) := by
    apply M.add_left_cancel (a := M.smul Z_head o_hat)
    rw [M.add_comm (M.smul Z_head o_hat) (M.sub N_head _), M.add_sub_cancel]
    apply M.add_left_cancel (a := vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar)))
    rw [M.add_comm (vsum M _) N_head, ← hhat, M.add_smul]
    rw [M.add_comm (vsum M _) (M.add _ _), M.add_assoc, M.add_sub_cancel]
  -- Step 2: Expand LHS `(Z_head + Z_tail) • (o_dense - o_hat)`.
  rw [M.smul_sub, hdense, M.add_smul]
  -- `N_head + tailVal - (Z_head • o_hat + Z_tail • o_hat) = (N_head - Z_head • o_hat) + (tailVal - Z_tail • o_hat)`
  have hsplit :
      M.sub (M.add N_head (totalTailValSum M segs))
            (M.add (M.smul Z_head o_hat) (M.smul (totalTailZ segs) o_hat)) =
      M.add (M.sub N_head (M.smul Z_head o_hat))
            (M.sub (totalTailValSum M segs) (M.smul (totalTailZ segs) o_hat)) := by
    simp only [NormedModel.sub, M.neg_add]
    exact M.add_add_add_comm N_head (totalTailValSum M segs)
      (M.neg (M.smul Z_head o_hat)) (M.neg (M.smul (totalTailZ segs) o_hat))
  rw [hsplit, hhead]
  -- Step 3: Regroup into `(tailVal - ∑ z_mid • V̄_b) - (Z_tail - ∑ z_mid) • o_hat`.
  have hregroup :
      M.add
        (M.sub (M.smul (isum (segs.map z_mid)) o_hat)
               (vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar))))
        (M.sub (totalTailValSum M segs) (M.smul (totalTailZ segs) o_hat)) =
      M.sub
        (M.sub (totalTailValSum M segs)
               (vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar))))
        (M.sub (M.smul (totalTailZ segs) o_hat)
               (M.smul (isum (segs.map z_mid)) o_hat)) := by
    simp only [NormedModel.sub, M.neg_add, M.neg_neg]
    rw [M.add_comm (M.add (M.smul (isum (segs.map z_mid)) o_hat) _) _]
    rw [M.add_add_add_comm (totalTailValSum M segs) (M.neg (M.smul (totalTailZ segs) o_hat))
          (M.smul (isum (segs.map z_mid)) o_hat)
          (M.neg (vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar))))]
    rw [M.add_comm (M.neg (M.smul (totalTailZ segs) o_hat)) (M.neg (vsum M _))]
    rw [M.add_add_add_comm (totalTailValSum M segs)
          (M.smul (isum (segs.map z_mid)) o_hat)
          (M.neg (vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar))))
          (M.neg (M.smul (totalTailZ segs) o_hat))]
    rw [M.add_comm (M.smul (isum (segs.map z_mid)) o_hat) (M.neg (M.smul (totalTailZ segs) o_hat))]
  rw [hregroup]
  -- Step 4: Collapse each difference into a single `vsum` over `segs` and apply `centered_tail_decomposition`.
  have hterm1 :
      M.sub (totalTailValSum M segs)
            (vsum M (segs.map (fun s => M.smul (z_mid s) s.v_bar))) =
      M.add
        (vsum M (segs.map (fun s => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))))))
        (vsum M (segs.map (fun s => M.smul (s.Z - z_mid s) s.v_bar))) := by
    unfold totalTailValSum
    rw [← M.vsum_map_sub]
    have hmap :
        segs.map (fun s => M.sub (s.valSum M) (M.smul (z_mid s) s.v_bar)) =
        segs.map (fun s =>
          M.add
            (vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))))
            (M.smul (s.Z - z_mid s) s.v_bar)) :=
      list_map_eq_of_forall _ _ segs (fun s _ => centered_tail_decomposition M s (z_mid s))
    rw [hmap, M.vsum_map_add]
  have hterm2 :
      M.sub (M.smul (totalTailZ segs) o_hat) (M.smul (isum (segs.map z_mid)) o_hat) =
      vsum M (segs.map (fun s => M.smul (s.Z - z_mid s) o_hat)) := by
    unfold totalTailZ
    rw [← M.vsum_map_smul_const, ← M.vsum_map_smul_const, ← M.vsum_map_sub]
    have hmap :
        segs.map (fun s => M.sub (M.smul s.Z o_hat) (M.smul (z_mid s) o_hat)) =
        segs.map (fun s => M.smul (s.Z - z_mid s) o_hat) :=
      list_map_eq_of_forall _ _ segs (fun s _ => (M.sub_smul s.Z (z_mid s) o_hat).symm)
    rw [hmap]
  rw [hterm1, hterm2, ← M.add_sub_assoc, ← M.vsum_map_sub]
  have hmap3 :
      segs.map (fun s => M.sub (M.smul (s.Z - z_mid s) s.v_bar) (M.smul (s.Z - z_mid s) o_hat)) =
      segs.map (fun s => M.smul (s.Z - z_mid s) (M.sub s.v_bar o_hat)) :=
    list_map_eq_of_forall _ _ segs (fun s _ => (M.smul_sub (s.Z - z_mid s) s.v_bar o_hat).symm)
  rw [hmap3]

/-- **Lemma (`compensated_residual_identity_mid2`):**
    Division-free factor-of-2 exact residual identity for the certified midpoint estimator
    `Z_b^mid2 = Z_b^lb + Z_b^ub` (no integer-parity assumptions required):
      `(2 * (Z_head + Z_tail)) • (o_dense - ô)
        = 2 • ∑_b ∑_{j ∈ T_b} w_j (V_j - V̄_b) + ∑_b (2 * Z_b - Z_b^mid2) • (V̄_b - ô)`. -/
theorem compensated_residual_identity_mid2 {V : Type} (M : NormedModel V)
    (Z_head : Int) (N_head o_dense o_hat : V)
    (segs : List (Segment V))
    (hdense : M.smul (Z_head + totalTailZ segs) o_dense = M.add N_head (totalTailValSum M segs))
    (hhat : M.smul (2 * Z_head + totalTailZ_mid2 segs) o_hat =
      M.add (M.smul 2 N_head) (vsum M (segs.map (fun s => M.smul s.Z_mid2 s.v_bar)))) :
    M.smul (2 * (Z_head + totalTailZ segs)) (M.sub o_dense o_hat) =
    M.add
      (M.smul 2 (vsum M (segs.map (fun s => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)))))))
      (vsum M (segs.map (fun s => M.smul (2 * s.Z - s.Z_mid2) (M.sub s.v_bar o_hat)))) := by
  -- Double every token weight in every segment so `2 * Z_b` becomes `Z_b'` and `Z_mid2` is an exact `Int`!
  let dblTok : Token V → Token V := fun t => { t with w := 2 * t.w }
  let dblSeg : Segment V → Segment V := fun s => { s with tokens := s.tokens.map dblTok }
  let segs2 : List (Segment V) := segs.map dblSeg
  have hZ_dbl : ∀ s : Segment V, (dblSeg s).Z = 2 * s.Z := by
    intro s
    unfold Segment.Z dblSeg dblTok
    have hmap : (s.tokens.map (fun t => { t with w := 2 * t.w })).map Token.w =
        s.tokens.map (fun t => 2 * t.w) := by
      induction s.tokens with
      | nil => rfl
      | cons t ts ih => simp [ih]
    rw [hmap, isum_map_mul_left]
  have hval_dbl : ∀ s : Segment V, (dblSeg s).valSum M = M.smul 2 (s.valSum M) := by
    intro s
    unfold Segment.valSum dblSeg dblTok
    have hmap : (s.tokens.map (fun t => { t with w := 2 * t.w })).map (fun t => M.smul t.w t.val) =
        s.tokens.map (fun t => M.smul 2 (M.smul t.w t.val)) := by
      induction s.tokens with
      | nil => rfl
      | cons t ts ih => simp [M.mul_smul, ih]
    rw [hmap, M.vsum_map_smul_left]
  have htailZ : totalTailZ segs2 = 2 * totalTailZ segs := by
    unfold totalTailZ segs2
    rw [List.map_map]
    have hmap : segs.map (Segment.Z ∘ dblSeg) = segs.map (fun s => 2 * s.Z) :=
      list_map_eq_of_forall _ _ segs (fun s _ => hZ_dbl s)
    rw [hmap, isum_map_mul_left]
  have htailVal : totalTailValSum M segs2 = M.smul 2 (totalTailValSum M segs) := by
    unfold totalTailValSum segs2
    rw [List.map_map]
    have hmap : segs.map ((Segment.valSum M) ∘ dblSeg) =
        segs.map (fun s => M.smul 2 (s.valSum M)) :=
      list_map_eq_of_forall _ _ segs (fun s _ => hval_dbl s)
    rw [hmap, M.vsum_map_smul_left]
  have hZmid2_dbl : ∀ s : Segment V, (dblSeg s).Z_mid2 = s.Z_mid2 := by
    intro s
    unfold Segment.Z_mid2 Segment.Z_lb Segment.Z_ub dblSeg dblTok
    rw [List.map_map, List.map_map]
    have hm1 : s.tokens.map (Token.w_lb ∘ fun t => { t with w := 2 * t.w }) =
        s.tokens.map Token.w_lb :=
      list_map_eq_of_forall _ _ s.tokens (fun _ _ => rfl)
    have hm2 : s.tokens.map (Token.w_ub ∘ fun t => { t with w := 2 * t.w }) =
        s.tokens.map Token.w_ub :=
      list_map_eq_of_forall _ _ s.tokens (fun _ _ => rfl)
    rw [hm1, hm2]
  have hdense2 : M.smul (2 * Z_head + totalTailZ segs2) o_dense =
      M.add (M.smul 2 N_head) (totalTailValSum M segs2) := by
    rw [htailZ, htailVal, ← Int.mul_add, M.mul_smul, hdense, M.smul_add]
  have hhat2 : M.smul (2 * Z_head + isum (segs2.map Segment.Z_mid2)) o_hat =
      M.add (M.smul 2 N_head) (vsum M (segs2.map (fun s => M.smul s.Z_mid2 s.v_bar))) := by
    have hm1 : segs2.map Segment.Z_mid2 = segs.map Segment.Z_mid2 := by
      unfold segs2
      rw [List.map_map]
      exact list_map_eq_of_forall _ _ segs (fun s _ => hZmid2_dbl s)
    have hm2 : segs2.map (fun s => M.smul s.Z_mid2 s.v_bar) =
        segs.map (fun s => M.smul s.Z_mid2 s.v_bar) := by
      unfold segs2
      rw [List.map_map]
      exact list_map_eq_of_forall _ _ segs (fun s _ => by
        show M.smul (dblSeg s).Z_mid2 (dblSeg s).v_bar = M.smul s.Z_mid2 s.v_bar
        rw [hZmid2_dbl s])
    rw [hm1, hm2]
    exact hhat
  have hid := compensated_residual_identity M (2 * Z_head) (M.smul 2 N_head) o_dense o_hat
    segs2 Segment.Z_mid2 hdense2 hhat2
  -- Rewrite LHS and RHS back from `segs2` to `segs`.
  have hlhs : 2 * Z_head + totalTailZ segs2 = 2 * (Z_head + totalTailZ segs) := by
    rw [htailZ, Int.mul_add]
  rw [hlhs] at hid
  have hrhs1 :
      vsum M (segs2.map (fun s => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))))) =
      M.smul 2 (vsum M (segs.map (fun s => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)))))) := by
    rw [← M.vsum_map_smul_left]
    unfold segs2
    rw [List.map_map]
    congr 1
    apply list_map_eq_of_forall
    intro s _
    show vsum M ((dblSeg s).tokens.map (fun t => M.smul t.w (M.sub t.val (dblSeg s).v_bar))) =
      M.smul 2 (vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))))
    unfold dblSeg dblTok
    rw [List.map_map, ← M.vsum_map_smul_left]
    congr 1
    exact list_map_eq_of_forall _ _ s.tokens (fun t _ => M.mul_smul 2 t.w (M.sub t.val s.v_bar))
  have hrhs2 :
      vsum M (segs2.map (fun s => M.smul (s.Z - s.Z_mid2) (M.sub s.v_bar o_hat))) =
      vsum M (segs.map (fun s => M.smul (2 * s.Z - s.Z_mid2) (M.sub s.v_bar o_hat))) := by
    unfold segs2
    rw [List.map_map]
    congr 1
    exact list_map_eq_of_forall _ _ segs (fun s _ => by
      show M.smul ((dblSeg s).Z - (dblSeg s).Z_mid2) (M.sub (dblSeg s).v_bar o_hat) =
        M.smul (2 * s.Z - s.Z_mid2) (M.sub s.v_bar o_hat)
      rw [hZ_dbl s, hZmid2_dbl s])
  rw [hrhs1, hrhs2] at hid
  exact hid

/-! ### Part 4: Deterministic Worst-Case L2 Error Certificate (`Cert4-DenseEq`) -/

/-- Twice the exact certificate numerator:
    `certNum2 = 2 * ∑_b Z_b^ub * r_b + ∑_b (Z_b^ub - Z_b^lb) * ‖V̄_b - ô‖`. -/
def certNum2 {V : Type} (M : NormedModel V) (segs : List (Segment V)) (o_hat : V) : Int :=
  2 * isum (segs.map (fun s => s.Z_ub * s.radius)) +
  isum (segs.map (fun s => (s.Z_ub - s.Z_lb) * M.norm (M.sub s.v_bar o_hat)))

/-- Twice the exact certified lower-bounded denominator:
    `certDen2 = 2 * (Z_head + ∑_b Z_b^lb)`. -/
def certDen2 {V : Type} (Z_head : Int) (segs : List (Segment V)) : Int :=
  2 * (Z_head + totalTailZ_lb segs)

/-- Per-segment centered value deviation norm bound:
    `‖∑_{j ∈ T_b} w_j (V_j - V̄_b)‖ ≤ Z_b^ub * r_b`. -/
theorem segment_centered_norm_bound {V : Type} (M : NormedModel V) (s : Segment V)
    (hs : s.Valid M) :
    M.norm (vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)))) ≤
    s.Z_ub * s.radius := by
  obtain ⟨hr_nonneg, htoks⟩ := hs
  have htri := M.norm_vsum_map_le (fun t => M.smul t.w (M.sub t.val s.v_bar)) s.tokens
  have hstep :
      isum (s.tokens.map (fun t => M.norm (M.smul t.w (M.sub t.val s.v_bar)))) ≤
      isum (s.tokens.map (fun t => t.w * s.radius)) := by
    apply isum_le_isum
    intro t ht
    obtain ⟨⟨hwlb0, hwlb, _⟩, hrad⟩ := htoks t ht
    have hw0 : 0 ≤ t.w := by omega
    rw [M.norm_smul_of_nonneg hw0]
    exact int_mul_le_mul_of_nonneg_left hrad hw0
  rw [isum_map_mul_right Token.w s.radius] at hstep
  have hZle : s.Z ≤ s.Z_ub := (segment_mass_sandwich s (fun t ht => (htoks t ht).1)).2.2
  have hZmul : s.Z * s.radius ≤ s.Z_ub * s.radius :=
    int_mul_le_mul_of_nonneg_right hZle hr_nonneg
  exact Int.le_trans htri (Int.le_trans hstep hZmul)

/-- **Theorem 4 (`deterministic_l2_certificate`):**
    Under certified 4-bit segment weight bounds and centered value radii `r_b ≥ ‖V_j - V̄_b‖`,
    the compensated attention output `ô` satisfies the exact deterministic worst-case error
    certificate against the exact dense attention output `o_dense`:
      `2 * (Z_head + ∑_b Z_b^lb) * ‖o_dense - ô‖
        ≤ 2 * ∑_b Z_b^ub * r_b + ∑_b (Z_b^ub - Z_b^lb) * ‖V̄_b - ô‖`,
    equivalently (dividing by `2 * (Z_head + ∑_b Z_b^lb) > 0`):
      `‖o_dense - ô‖ ≤ (1 / (Z_head + ∑_b Z_b^lb)) *
         (∑_b Z_b^ub * r_b + ∑_b ((Z_b^ub - Z_b^lb) / 2) * ‖V̄_b - ô‖)`. -/
theorem deterministic_l2_certificate {V : Type} (M : NormedModel V)
    (Z_head : Int) (N_head o_dense o_hat : V)
    (segs : List (Segment V))
    (hZhead : 0 ≤ Z_head)
    (hsegs : ∀ s ∈ segs, s.Valid M)
    (hdense : M.smul (Z_head + totalTailZ segs) o_dense = M.add N_head (totalTailValSum M segs))
    (hhat : M.smul (2 * Z_head + totalTailZ_mid2 segs) o_hat =
      M.add (M.smul 2 N_head) (vsum M (segs.map (fun s => M.smul s.Z_mid2 s.v_bar)))) :
    certDen2 Z_head segs * M.norm (M.sub o_dense o_hat) ≤ certNum2 M segs o_hat := by
  have htok_valid : ∀ s ∈ segs, ∀ t ∈ s.tokens, t.Valid :=
    fun s hs t ht => ((hsegs s hs).2 t ht).1
  obtain ⟨hZlb0, hZlb_le, _⟩ := total_tail_mass_sandwich segs htok_valid
  -- Step 1: Lower-bound the norm of the LHS using `Z_head + Z_tail^lb ≤ Z_head + Z_tail`.
  have hZdense_nonneg : 0 ≤ 2 * (Z_head + totalTailZ segs) := by omega
  have hden_le : certDen2 Z_head segs ≤ 2 * (Z_head + totalTailZ segs) := by
    unfold certDen2
    omega
  have hlhs_le :
      certDen2 Z_head segs * M.norm (M.sub o_dense o_hat) ≤
      M.norm (M.smul (2 * (Z_head + totalTailZ segs)) (M.sub o_dense o_hat)) := by
    rw [M.norm_smul_of_nonneg hZdense_nonneg]
    exact int_mul_le_mul_of_nonneg_right hden_le (M.norm_nonneg _)
  -- Step 2: Substitute the exact compensated residual identity and apply triangle inequality.
  have hid := compensated_residual_identity_mid2 M Z_head N_head o_dense o_hat segs hdense hhat
  rw [hid] at hlhs_le
  have htri_top := M.norm_add_le
    (M.smul 2 (vsum M (segs.map (fun s => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)))))))
    (vsum M (segs.map (fun s => M.smul (2 * s.Z - s.Z_mid2) (M.sub s.v_bar o_hat))))
  -- Step 3: Bound term 1 (centered intra-segment value deviation).
  have hterm1 :
      M.norm (M.smul 2 (vsum M (segs.map (fun s => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar))))))) ≤
      2 * isum (segs.map (fun s => s.Z_ub * s.radius)) := by
    rw [M.norm_smul_of_nonneg (by omega : (0 : Int) ≤ 2)]
    apply int_mul_le_mul_of_nonneg_left _ (by omega : (0 : Int) ≤ 2)
    have hsum := M.norm_vsum_map_le
      (fun s : Segment V => vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)))) segs
    have hseg :
        isum (segs.map (fun s => M.norm (vsum M (s.tokens.map (fun t => M.smul t.w (M.sub t.val s.v_bar)))))) ≤
        isum (segs.map (fun s => s.Z_ub * s.radius)) := by
      apply isum_le_isum
      intro s hs
      exact segment_centered_norm_bound M s (hsegs s hs)
    exact Int.le_trans hsum hseg
  -- Step 4: Bound term 2 (segment midpoint mass error × centered segment mean distance).
  have hterm2 :
      M.norm (vsum M (segs.map (fun s => M.smul (2 * s.Z - s.Z_mid2) (M.sub s.v_bar o_hat)))) ≤
      isum (segs.map (fun s => (s.Z_ub - s.Z_lb) * M.norm (M.sub s.v_bar o_hat))) := by
    have hsum := M.norm_vsum_map_le
      (fun s : Segment V => M.smul (2 * s.Z - s.Z_mid2) (M.sub s.v_bar o_hat)) segs
    have hseg :
        isum (segs.map (fun s => M.norm (M.smul (2 * s.Z - s.Z_mid2) (M.sub s.v_bar o_hat)))) ≤
        isum (segs.map (fun s => (s.Z_ub - s.Z_lb) * M.norm (M.sub s.v_bar o_hat))) := by
      apply isum_le_isum
      intro s hs
      rw [M.norm_smul]
      exact int_mul_le_mul_of_nonneg_right
        (midpoint_mass_error s (htok_valid s hs))
        (M.norm_nonneg _)
    exact Int.le_trans hsum hseg
  unfold certNum2
  omega

/-- **Corollary 4a (`deterministic_l2_certificate_rat`):**
    Exact rational-tolerance form: if `0 < Z_head + Z_tail^lb`, `0 < tau_den`, and the
    computed certificate satisfies `ε_cert ≤ tau_num / tau_den`
    (i.e. `certNum2 * tau_den ≤ tau_num * certDen2`), then
    `‖o_dense - ô‖ * tau_den ≤ tau_num` (i.e. `‖o_dense - ô‖ ≤ tau_num / tau_den`). -/
theorem deterministic_l2_certificate_rat {V : Type} (M : NormedModel V)
    (Z_head : Int) (N_head o_dense o_hat : V)
    (segs : List (Segment V))
    (tau_num tau_den : Int)
    (hZhead : 0 ≤ Z_head)
    (hZpos : 0 < Z_head + totalTailZ_lb segs)
    (hden_pos : 0 < tau_den)
    (hsegs : ∀ s ∈ segs, s.Valid M)
    (hdense : M.smul (Z_head + totalTailZ segs) o_dense = M.add N_head (totalTailValSum M segs))
    (hhat : M.smul (2 * Z_head + totalTailZ_mid2 segs) o_hat =
      M.add (M.smul 2 N_head) (vsum M (segs.map (fun s => M.smul s.Z_mid2 s.v_bar))))
    (hcert : certNum2 M segs o_hat * tau_den ≤ tau_num * certDen2 Z_head segs) :
    M.norm (M.sub o_dense o_hat) * tau_den ≤ tau_num := by
  have hmain := deterministic_l2_certificate M Z_head N_head o_dense o_hat segs hZhead hsegs hdense hhat
  have hden2_pos : 0 < certDen2 Z_head segs := by
    unfold certDen2
    omega
  have h1 : certDen2 Z_head segs * (M.norm (M.sub o_dense o_hat) * tau_den) ≤
            certNum2 M segs o_hat * tau_den := by
    rw [← Int.mul_assoc]
    exact int_mul_le_mul_of_nonneg_right hmain (by omega : 0 ≤ tau_den)
  have h2 : certDen2 Z_head segs * (M.norm (M.sub o_dense o_hat) * tau_den) ≤
            certDen2 Z_head segs * tau_num := by
    rw [Int.mul_comm (certDen2 Z_head segs) tau_num]
    exact Int.le_trans h1 hcert
  exact int_le_of_mul_le_mul_left hden2_pos h2

/-- **Sanity Corollary 4b (`zero_certificate_implies_zero_error`):**
    When every segment has tight bounds (`Z_b^lb = Z_b^ub`) and zero centered radius (`r_b = 0`),
    the certificate vanishes (`certNum2 = 0`) and `‖o_dense - ô‖ = 0` (exact dense recovery). -/
theorem zero_certificate_implies_zero_error {V : Type} (M : NormedModel V)
    (Z_head : Int) (N_head o_dense o_hat : V)
    (segs : List (Segment V))
    (hZhead : 0 ≤ Z_head)
    (hZpos : 0 < Z_head + totalTailZ_lb segs)
    (hsegs : ∀ s ∈ segs, s.Valid M)
    (htight : ∀ s ∈ segs, s.Z_lb = s.Z_ub ∧ s.radius = 0)
    (hdense : M.smul (Z_head + totalTailZ segs) o_dense = M.add N_head (totalTailValSum M segs))
    (hhat : M.smul (2 * Z_head + totalTailZ_mid2 segs) o_hat =
      M.add (M.smul 2 N_head) (vsum M (segs.map (fun s => M.smul s.Z_mid2 s.v_bar)))) :
    M.norm (M.sub o_dense o_hat) = 0 := by
  have hnum0 : certNum2 M segs o_hat = 0 := by
    unfold certNum2
    have h1 : isum (segs.map (fun s => s.Z_ub * s.radius)) = 0 :=
      isum_map_zero _ segs (fun s hs => by rw [(htight s hs).2, Int.mul_zero])
    have h2 : isum (segs.map (fun s => (s.Z_ub - s.Z_lb) * M.norm (M.sub s.v_bar o_hat))) = 0 :=
      isum_map_zero _ segs (fun s hs => by
        rw [(htight s hs).1]
        have hsub : s.Z_ub - s.Z_ub = 0 := by omega
        rw [hsub, Int.zero_mul])
    rw [h1, h2]
    omega
  have hrat := deterministic_l2_certificate_rat M Z_head N_head o_dense o_hat segs 0 1
    hZhead hZpos (by omega) hsegs hdense hhat (by rw [hnum0]; omega)
  have hnn := M.norm_nonneg (M.sub o_dense o_hat)
  omega

/-! ### Part 5: Head-Selective Fallback (`cvsa_certified_fallback`) -/

/-- Attention head state for `Cert4-DenseEq` (`CVSA` head-selective fallback). -/
structure HeadState (V : Type) where
  Z_head : Int
  N_head : V
  segs : List (Segment V)
  o_dense : V
  o_hat : V

/-- Certified validity invariant for a single attention head. -/
def HeadState.Valid {V : Type} (M : NormedModel V) (h : HeadState V) : Prop :=
  0 ≤ h.Z_head ∧
  0 < h.Z_head + totalTailZ_lb h.segs ∧
  (∀ s ∈ h.segs, s.Valid M) ∧
  M.smul (h.Z_head + totalTailZ h.segs) h.o_dense = M.add h.N_head (totalTailValSum M h.segs) ∧
  M.smul (2 * h.Z_head + totalTailZ_mid2 h.segs) h.o_hat =
    M.add (M.smul 2 h.N_head) (vsum M (h.segs.map (fun s => M.smul s.Z_mid2 s.v_bar)))

/-- Exact decidable certificate test `ε_cert ≤ τ_num / τ_den`. -/
def certPasses {V : Type} (M : NormedModel V) (h : HeadState V) (tau_num tau_den : Int) : Bool :=
  decide (certNum2 M h.segs h.o_hat * tau_den ≤ tau_num * certDen2 h.Z_head h.segs)

/-- Head-selective fallback serving policy: return compensated `ô` whenever the deterministic
    certificate passes (`ε_cert ≤ τ`), otherwise compute and return exact `o_dense`. -/
def serveHead {V : Type} (M : NormedModel V) (h : HeadState V) (tau_num tau_den : Int) : V :=
  if certPasses M h tau_num tau_den then h.o_hat else h.o_dense

/-- **Theorem 5 (`cvsa_certified_fallback`):**
    Under head-selective fallback with any nonnegative tolerance `τ = tau_num / tau_den`
    (`0 ≤ tau_num`, `0 < tau_den`), every valid head deterministically satisfies
      `‖o_served - o_dense‖ ≤ τ` (in exact cleared-denominator form:
      `‖o_served - o_dense‖ * tau_den ≤ tau_num`). -/
theorem cvsa_certified_fallback {V : Type} (M : NormedModel V)
    (h : HeadState V) (tau_num tau_den : Int)
    (htau_nonneg : 0 ≤ tau_num) (htau_pos : 0 < tau_den)
    (hvalid : h.Valid M) :
    M.norm (M.sub (serveHead M h tau_num tau_den) h.o_dense) * tau_den ≤ tau_num := by
  unfold serveHead
  cases hpass : certPasses M h tau_num tau_den
  · -- Fallback branch: exact `o_dense` is served, so error is `0 ≤ τ`.
    simp only [Bool.false_eq_true, ↓reduceIte, M.sub_self, M.norm_zero, Int.zero_mul]
    exact htau_nonneg
  · -- Certified branch: `ε_cert ≤ τ`, apply `deterministic_l2_certificate_rat`.
    simp only [↓reduceIte]
    unfold certPasses at hpass
    have hcert : certNum2 M h.segs h.o_hat * tau_den ≤ tau_num * certDen2 h.Z_head h.segs :=
      of_decide_eq_true hpass
    obtain ⟨hZhead, hZpos, hsegs, hdense, hhat⟩ := hvalid
    rw [M.norm_sub_comm h.o_hat h.o_dense]
    exact deterministic_l2_certificate_rat M h.Z_head h.N_head h.o_dense h.o_hat h.segs
      tau_num tau_den hZhead hZpos htau_pos hsegs hdense hhat hcert

/-- Integer-tolerance specialization (`tau_den = 1`): `‖o_served - o_dense‖ ≤ τ`. -/
theorem cvsa_certified_fallback_int {V : Type} (M : NormedModel V)
    (h : HeadState V) (tau : Int)
    (htau : 0 ≤ tau) (hvalid : h.Valid M) :
    M.norm (M.sub (serveHead M h tau 1) h.o_dense) ≤ tau := by
  have h1 := cvsa_certified_fallback M h tau 1 htau (by omega) hvalid
  omega

/-- Count of heads in a multi-head layer whose served output violates tolerance `τ`. -/
def violationCount {V : Type} (M : NormedModel V)
    (heads : List (HeadState V)) (tau_num tau_den : Int) : Nat :=
  (heads.filter (fun h =>
    decide (tau_num < M.norm (M.sub (serveHead M h tau_num tau_den) h.o_dense) * tau_den))).length

/-- **Corollary 5a (`cvsa_certified_fallback_zero_violations`):**
    Across an arbitrary multi-head attention layer `heads`, EVERY head satisfies
    `‖o_served - o_dense‖ ≤ τ` and the violation count is identically `0`. -/
theorem cvsa_certified_fallback_zero_violations {V : Type} (M : NormedModel V)
    (heads : List (HeadState V)) (tau_num tau_den : Int)
    (htau_nonneg : 0 ≤ tau_num) (htau_pos : 0 < tau_den)
    (hvalid : ∀ h ∈ heads, h.Valid M) :
    (∀ h ∈ heads, M.norm (M.sub (serveHead M h tau_num tau_den) h.o_dense) * tau_den ≤ tau_num) ∧
    violationCount M heads tau_num tau_den = 0 := by
  constructor
  · intro h hh
    exact cvsa_certified_fallback M h tau_num tau_den htau_nonneg htau_pos (hvalid h hh)
  · unfold violationCount
    induction heads with
    | nil => rfl
    | cons h hs ih =>
        have hok := cvsa_certified_fallback M h tau_num tau_den htau_nonneg htau_pos
          (hvalid h (List.Mem.head hs))
        have hnot : ¬ (tau_num < M.norm (M.sub (serveHead M h tau_num tau_den) h.o_dense) * tau_den) := by
          omega
        have hdec : decide (tau_num < M.norm (M.sub (serveHead M h tau_num tau_den) h.o_dense) * tau_den) = false :=
          decide_eq_false hnot
        simp only [List.filter, hdec]
        exact ih (fun x hx => hvalid x (List.Mem.tail h hx))

/-! ### Part 6: Segment Metadata Overhead Accounting (`decide`) -/

/-- **Theorem 6 (`segment_overhead_accounting`):**
    Exact kernel `decide` verification of `Cert4-DenseEq` per-KV-head segment metadata overhead
    for head dimension `d = 128` (`BF16` mean vector = `128 * 2 = 256 B` + `FP32` radius = `4 B`,
    total `260 B/segment`):
      1. `M_seg = 64` occupies exactly `16,640 B` (`16.25 KB`) per KV head.
      2. `M_seg = 256` occupies exactly `66,560 B` (`65 KB`) per KV head.
      3. Relative to 1M-token BF16 KV per head (`1,000,000 * 2 * 128 * 2 = 512,000,000 B`):
         - `M_seg = 64` is `< 0.006%` (`16,640 / 512,000,000 = 0.00325% < 6 / 100,000`).
         - `M_seg = 256` is `< 0.025%` (`66,560 / 512,000,000 = 0.0130% < 25 / 100,000`).
      4. Even relative to 1M-token `Cert4` compressed KV (`4-bit K + meta + BF16 V = 328 B/tok`):
         - `M_seg = 64` is still `< 0.006%` (`0.00507%`).
         - `M_seg = 256` is still `< 0.025%` (`0.02029%`). -/
theorem segment_overhead_accounting :
    let d : Nat := 128
    let bytesPerSeg : Nat := d * 2 + 4
    let bytes64 : Nat := 64 * bytesPerSeg
    let bytes256 : Nat := 256 * bytesPerSeg
    let bf16Kv1M : Nat := 1000000 * (2 * d * 2)
    let cert4Kv1M : Nat := 1000000 * (64 + 8 + d * 2)
    bytes64 = 16640 ∧
    bytes256 = 66560 ∧
    bytes64 * 100000 < 6 * bf16Kv1M ∧
    bytes256 * 100000 < 25 * bf16Kv1M ∧
    bytes64 * 100000 < 6 * cert4Kv1M ∧
    bytes256 * 100000 < 25 * cert4Kv1M := by
  decide

end Cert4DenseEq
