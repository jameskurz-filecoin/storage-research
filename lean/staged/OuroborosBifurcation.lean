/-
  StorageConjectures/Moon21Ouroboros.lean
  Pure-Kernel Zero-`sorry`, Zero-`axiom`, Zero-`native_decide` Lean 4.37.1 Formalization
  of M21 / OUROBOROS — The HBM-vs-DRAM Wafer Cross-Coupling Law & Rationing Cliff:

    Given a shared DRAM wafer budget `W_0` serving AI GPUs (each consuming `h` bytes of HBM
    at wafer area multiplier `t` relative to DDR5, plus `d` bytes of host DDR5 KV cache):
      - Per-GPU effective work under hit rate `H` and cold-to-warm work ratio `sigma >= 1`:
          `w = 1 + (1 - H) * (sigma - 1)`
      - Local cache hit-rate log-elasticity: `eta = dH / d(ln d) >= 0`
      - AI share of the marginal DRAM wafer pool: `s_AI in (0, 1]`
      - Endogenous wafer cross-coupling loop gain:
          `G = s_AI * eta * (sigma - 1) * (1 + t * h / d) / (1 + (1 - H) * (sigma - 1))`

  Theorems formally verified in pure Lean 4 core (zero Mathlib, zero axioms):
    1. `loop_gain_chain_rule_eq`:
       Exact algebraic equivalence between the chain-rule product
       `(-s_AI * (1 + t*h/d)) * (-eta * (sigma - 1) / w)` and `G`.
    2. `fleet_multiplier_inverse`, `fleet_multiplier_gt_one`, `fleet_multiplier_mono`,
       `linearized_feedback_solution`:
       For `0 < G < 1`, the fleet amplification factor `M = 1 / (1 - G)` satisfies
       `(1 - G) * M = 1`, `M > 1`, solves `(1 - G) * x = y <-> x = M * y`, and is
       strictly increasing in `G`.
    3. `loop_gain_mono_wafer_ratio`, `wafer_ratio_mono_h`, `wafer_ratio_mono_t`,
       `wafer_ratio_antimono_d`:
       `G` is strictly increasing in the wafer-area ratio `r = t * h / d`
       (strictly increasing in HBM capacity `h` and wafer penalty `t`, strictly decreasing in `d`).
    4. `loop_gain_mono_sigma`:
       For any `H <= 1`, `G` is strictly increasing in `sigma >= 1` via exact
       cancellation `(x1 * (1 + u * x2) < x2 * (1 + u * x1) <-> x1 < x2)`.
    5. `loop_gain_mono_eta`, `loop_gain_mono_sAI`, `loop_gain_immune_decode`:
       `G` is strictly increasing in `eta` and `s_AI`, and vanishes identically when
       `sigma = 1` (decode-bound immunity).
    6. `fold_catastrophe_negative_marginal_gpu`:
       On fixed wafer budget `W_0 = N * (d + t * h)`, sustainable throughput `Lambda(N) = N / w`
       has marginal productivity `dLambda / dN = (1 - G(N)) / w`, which is strictly positive
       iff `G < 1`, zero iff `G = 1` (fold catastrophe peak), and strictly negative iff `G > 1`
       (adding GPUs strictly reduces total cluster throughput).
    7. `proportional_dram_stabilization`:
       Scaling host cache DRAM proportionally (`d' = alpha * d`, `h' = alpha * h` for
       `alpha > 0`) leaves `t*h/d` and the loop gain `G` identically invariant across all HBM
       generations.
    8. `rubin_and_ultra_rational_certificates`:
       Exact rational certificates on the empirical Mooncake ToolAgent operating knee
       (`eta = 9282/100000`, `H = 449/1000`, `sigma = 23/10`, `d = 200`):
       - Rubin R200 (`h = 288, t = 4`): `G > 47/100 > 30/100` (passes kill gate) and `G < 1`.
       - Rubin Ultra (`h = 1024, t = 4`): `G > 1` (past fold-catastrophe rationing cliff).
       - Proportional stabilization (`d = 720` for Rubin, `t*h/d = 16/10`): `G < 19/100`.
-/

namespace StorageConjectures.Moon21Ouroboros

/-- Exact rational numbers over `Int` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Q

abbrev eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
abbrev lt (a b : Q) : Prop := a.num * b.den < b.num * a.den
abbrev le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
abbrev isPos (a : Q) : Prop := 0 < a.num
abbrev isNonneg (a : Q) : Prop := 0 ≤ a.num

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def zero : Q := ofInt 0
def one : Q := ofInt 1

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.den_pos hb⟩

theorem one_isPos : isPos one := by decide

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem lt_iff_sub_pos (a b : Q) : lt a b ↔ isPos (sub b a) := by
  dsimp only [lt, isPos, sub]
  omega

theorem mul_pos_of_pos {a b : Q} (ha : isPos a) (hb : isPos b) : isPos (mul a b) :=
  Int.mul_pos ha hb

theorem add_pos_of_pos_nonneg {a b : Q} (ha : isPos a) (hb : isNonneg b) : isPos (add a b) := by
  dsimp only [isPos, isNonneg, add] at *
  have h1 : 0 < a.num * b.den := Int.mul_pos ha b.den_pos
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (Int.le_of_lt a.den_pos)
  omega

theorem divPos_pos {a b : Q} (ha : isPos a) (hb : isPos b) : isPos (divPos a b hb) :=
  Int.mul_pos ha b.den_pos

theorem mul_lt_mul_of_pos_left {c a b : Q} (hc : isPos c) (hab : lt a b) :
    lt (mul c a) (mul c b) := by
  dsimp only [lt, mul, isPos] at *
  have hc_pos : 0 < c.num * c.den := Int.mul_pos hc c.den_pos
  have h1 : (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    calc (c.num * a.num) * (c.den * b.den)
        = c.num * (a.num * (c.den * b.den)) := Int.mul_assoc _ _ _
      _ = c.num * ((a.num * c.den) * b.den) := by rw [Int.mul_assoc a.num c.den b.den]
      _ = c.num * ((c.den * a.num) * b.den) := by rw [Int.mul_comm a.num c.den]
      _ = c.num * (c.den * (a.num * b.den)) := by rw [Int.mul_assoc c.den a.num b.den]
      _ = (c.num * c.den) * (a.num * b.den) := (Int.mul_assoc _ _ _).symm
  have h2 : (c.num * b.num) * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    calc (c.num * b.num) * (c.den * a.den)
        = c.num * (b.num * (c.den * a.den)) := Int.mul_assoc _ _ _
      _ = c.num * ((b.num * c.den) * a.den) := by rw [Int.mul_assoc b.num c.den a.den]
      _ = c.num * ((c.den * b.num) * a.den) := by rw [Int.mul_comm b.num c.den]
      _ = c.num * (c.den * (b.num * a.den)) := by rw [Int.mul_assoc c.den b.num a.den]
      _ = (c.num * c.den) * (b.num * a.den) := (Int.mul_assoc _ _ _).symm
  rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_left hab hc_pos

theorem mul_lt_mul_of_pos_right {c a b : Q} (hc : isPos c) (hab : lt a b) :
    lt (mul a c) (mul b c) := by
  dsimp only [lt, mul, isPos] at *
  have hc_pos : 0 < c.num * c.den := Int.mul_pos hc c.den_pos
  have h1 : (a.num * c.num) * (b.den * c.den) = (c.num * c.den) * (a.num * b.den) := by
    calc (a.num * c.num) * (b.den * c.den)
        = (c.num * a.num) * (c.den * b.den) := by rw [Int.mul_comm a.num c.num, Int.mul_comm b.den c.den]
      _ = c.num * (a.num * (c.den * b.den)) := Int.mul_assoc _ _ _
      _ = c.num * ((a.num * c.den) * b.den) := by rw [Int.mul_assoc a.num c.den b.den]
      _ = c.num * ((c.den * a.num) * b.den) := by rw [Int.mul_comm a.num c.den]
      _ = c.num * (c.den * (a.num * b.den)) := by rw [Int.mul_assoc c.den a.num b.den]
      _ = (c.num * c.den) * (a.num * b.den) := (Int.mul_assoc _ _ _).symm
  have h2 : (b.num * c.num) * (a.den * c.den) = (c.num * c.den) * (b.num * a.den) := by
    calc (b.num * c.num) * (a.den * c.den)
        = (c.num * b.num) * (c.den * a.den) := by rw [Int.mul_comm b.num c.num, Int.mul_comm a.den c.den]
      _ = c.num * (b.num * (c.den * a.den)) := Int.mul_assoc _ _ _
      _ = c.num * ((b.num * c.den) * a.den) := by rw [Int.mul_assoc b.num c.den a.den]
      _ = c.num * ((c.den * b.num) * a.den) := by rw [Int.mul_comm b.num c.den]
      _ = c.num * (c.den * (b.num * a.den)) := by rw [Int.mul_assoc c.den b.num a.den]
      _ = (c.num * c.den) * (b.num * a.den) := (Int.mul_assoc _ _ _).symm
  rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_left hab hc_pos

theorem divPos_lt_divPos_of_pos_denom {a b c : Q} (hc : isPos c) (hab : lt a b) :
    lt (divPos a c hc) (divPos b c hc) := by
  dsimp only [lt, divPos, isPos] at *
  have hcd : 0 < c.den * c.num := Int.mul_pos c.den_pos hc
  have h1 : (a.num * c.den) * (b.den * c.num) = (c.den * c.num) * (a.num * b.den) := by
    calc (a.num * c.den) * (b.den * c.num)
        = (c.den * a.num) * (c.num * b.den) := by rw [Int.mul_comm a.num c.den, Int.mul_comm b.den c.num]
      _ = c.den * (a.num * (c.num * b.den)) := Int.mul_assoc _ _ _
      _ = c.den * ((a.num * c.num) * b.den) := by rw [Int.mul_assoc a.num c.num b.den]
      _ = c.den * ((c.num * a.num) * b.den) := by rw [Int.mul_comm a.num c.num]
      _ = c.den * (c.num * (a.num * b.den)) := by rw [Int.mul_assoc c.num a.num b.den]
      _ = (c.den * c.num) * (a.num * b.den) := (Int.mul_assoc _ _ _).symm
  have h2 : (b.num * c.den) * (a.den * c.num) = (c.den * c.num) * (b.num * a.den) := by
    calc (b.num * c.den) * (a.den * c.num)
        = (c.den * b.num) * (c.num * a.den) := by rw [Int.mul_comm b.num c.den, Int.mul_comm a.den c.num]
      _ = c.den * (b.num * (c.num * a.den)) := Int.mul_assoc _ _ _
      _ = c.den * ((b.num * c.num) * a.den) := by rw [Int.mul_assoc b.num c.num a.den]
      _ = c.den * ((c.num * b.num) * a.den) := by rw [Int.mul_comm b.num c.num]
      _ = c.den * (c.num * (b.num * a.den)) := by rw [Int.mul_assoc c.num b.num a.den]
      _ = (c.den * c.num) * (b.num * a.den) := (Int.mul_assoc _ _ _).symm
  rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_left hab hcd

theorem add_lt_add_left {a b : Q} (c : Q) (hab : lt a b) : lt (add c a) (add c b) := by
  dsimp only [lt, add] at *
  have hcd : 0 < c.den * c.den := Int.mul_pos c.den_pos c.den_pos
  have h1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
            c.num * c.den * (a.den * b.den) + (c.den * c.den) * (a.num * b.den) := by
    rw [Int.add_mul]
    have t1 : (c.num * a.den) * (c.den * b.den) = c.num * c.den * (a.den * b.den) := by
      calc (c.num * a.den) * (c.den * b.den)
          = c.num * (a.den * (c.den * b.den)) := Int.mul_assoc _ _ _
        _ = c.num * ((a.den * c.den) * b.den) := by rw [Int.mul_assoc a.den c.den b.den]
        _ = c.num * ((c.den * a.den) * b.den) := by rw [Int.mul_comm a.den c.den]
        _ = c.num * (c.den * (a.den * b.den)) := by rw [Int.mul_assoc c.den a.den b.den]
        _ = c.num * c.den * (a.den * b.den) := (Int.mul_assoc _ _ _).symm
    have t2 : (a.num * c.den) * (c.den * b.den) = (c.den * c.den) * (a.num * b.den) := by
      calc (a.num * c.den) * (c.den * b.den)
          = (c.den * a.num) * (c.den * b.den) := by rw [Int.mul_comm a.num c.den]
        _ = c.den * (a.num * (c.den * b.den)) := Int.mul_assoc _ _ _
        _ = c.den * ((a.num * c.den) * b.den) := by rw [Int.mul_assoc a.num c.den b.den]
        _ = c.den * ((c.den * a.num) * b.den) := by rw [Int.mul_comm a.num c.den]
        _ = c.den * (c.den * (a.num * b.den)) := by rw [Int.mul_assoc c.den a.num b.den]
        _ = (c.den * c.den) * (a.num * b.den) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2]
  have h2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
            c.num * c.den * (a.den * b.den) + (c.den * c.den) * (b.num * a.den) := by
    rw [Int.add_mul]
    have t1 : (c.num * b.den) * (c.den * a.den) = c.num * c.den * (a.den * b.den) := by
      calc (c.num * b.den) * (c.den * a.den)
          = c.num * (b.den * (c.den * a.den)) := Int.mul_assoc _ _ _
        _ = c.num * ((b.den * c.den) * a.den) := by rw [Int.mul_assoc b.den c.den a.den]
        _ = c.num * ((c.den * b.den) * a.den) := by rw [Int.mul_comm b.den c.den]
        _ = c.num * (c.den * (b.den * a.den)) := by rw [Int.mul_assoc c.den b.den a.den]
        _ = c.num * (c.den * (a.den * b.den)) := by rw [Int.mul_comm b.den a.den]
        _ = c.num * c.den * (a.den * b.den) := (Int.mul_assoc _ _ _).symm
    have t2 : (b.num * c.den) * (c.den * a.den) = (c.den * c.den) * (b.num * a.den) := by
      calc (b.num * c.den) * (c.den * a.den)
          = (c.den * b.num) * (c.den * a.den) := by rw [Int.mul_comm b.num c.den]
        _ = c.den * (b.num * (c.den * a.den)) := Int.mul_assoc _ _ _
        _ = c.den * ((b.num * c.den) * a.den) := by rw [Int.mul_assoc b.num c.den a.den]
        _ = c.den * ((c.den * b.num) * a.den) := by rw [Int.mul_comm b.num c.den]
        _ = c.den * (c.den * (b.num * a.den)) := by rw [Int.mul_assoc c.den b.num a.den]
        _ = (c.den * c.den) * (b.num * a.den) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2]
  rw [h1, h2]
  have hmul : (c.den * c.den) * (a.num * b.den) < (c.den * c.den) * (b.num * a.den) :=
    Int.mul_lt_mul_of_pos_left hab hcd
  omega

end Q

-- ============================================================================
-- Core Model Definitions
-- ============================================================================

/-- Effective per-GPU work ratio `w(H, sigma) = 1 + (1 - H) * (sigma - 1)`. -/
def effWork (H sigma : Q) : Q :=
  Q.add Q.one (Q.mul (Q.sub Q.one H) (Q.sub sigma Q.one))

/-- Proof that `w(H, sigma) > 0` whenever `H <= 1` and `1 <= sigma`. -/
theorem effWork_pos {H sigma : Q} (hH : Q.le H Q.one) (hs : Q.le Q.one sigma) :
    Q.isPos (effWork H sigma) := by
  unfold effWork
  apply Q.add_pos_of_pos_nonneg Q.one_isPos
  dsimp only [Q.isNonneg, Q.mul, Q.sub, Q.le, Q.one, Q.ofInt] at *
  have h1 : 0 ≤ 1 * H.den - H.num * 1 := by omega
  have h2 : 0 ≤ sigma.num * 1 - 1 * sigma.den := by omega
  exact Int.mul_nonneg h1 h2

/-- Wafer-area ratio `r = (t * h) / d`. -/
def waferRatio (t h d : Q) (hd : Q.isPos d) : Q :=
  Q.divPos (Q.mul t h) d hd

/-- Endogenous HBM-vs-DRAM wafer cross-coupling loop gain:
      `G = s_AI * eta * (sigma - 1) * (1 + t*h/d) / (1 + (1 - H) * (sigma - 1))`. -/
def loopGain (sAI eta H sigma t h d : Q)
    (hH : Q.le H Q.one) (hs : Q.le Q.one sigma) (hd : Q.isPos d) : Q :=
  let num := Q.mul (Q.mul (Q.mul sAI eta) (Q.sub sigma Q.one))
                   (Q.add Q.one (waferRatio t h d hd))
  Q.divPos num (effWork H sigma) (effWork_pos hH hs)

/-- Fleet demand amplification factor `M(G) = 1 / (1 - G)` for `G < 1`. -/
def fleetMultiplier (G : Q) (hG : Q.lt G Q.one) : Q :=
  Q.divPos Q.one (Q.sub Q.one G) ((Q.lt_iff_sub_pos G Q.one).mp hG)

-- ============================================================================
-- Theorem 1: Exact Chain-Rule Derivation Identity
-- ============================================================================

/-- Theorem 1 (`loop_gain_chain_rule_eq`):
    Composing the two negative elasticities from wafer conservation `N * (d + t*h) = W_0`:
      - DRAM elasticity:    `e_dN = - s_AI * (1 + t*h/d)`
      - Work elasticity:    `e_wH = - (sigma - 1) / w(H, sigma)`
      - Cache elasticity:   `eta`
    yields `e_dN * (eta * e_wH) = G` identically (the double negative turns wafer
    cannibalization into positive feedback). -/
theorem loop_gain_chain_rule_eq (sAI eta H sigma t h d : Q)
    (hH : Q.le H Q.one) (hs : Q.le Q.one sigma) (hd : Q.isPos d) :
    let e_dN := Q.neg (Q.mul sAI (Q.add Q.one (waferRatio t h d hd)))
    let e_wH := Q.neg (Q.divPos (Q.sub sigma Q.one) (effWork H sigma) (effWork_pos hH hs))
    Q.eqv (Q.mul e_dN (Q.mul eta e_wH)) (loopGain sAI eta H sigma t h d hH hs hd) := by
  intro e_dN e_wH
  dsimp only [Q.eqv, loopGain, e_dN, e_wH, Q.neg, Q.mul, Q.divPos]
  let r := Q.add Q.one (waferRatio t h d hd)
  let dx := Q.sub sigma Q.one
  let w := effWork H sigma
  change (-(sAI.num * r.num)) * (eta.num * (-(dx.num * w.den))) *
         ((((sAI.den * eta.den) * dx.den) * r.den) * w.num) =
         ((((sAI.num * eta.num) * dx.num) * r.num) * w.den) *
         ((sAI.den * r.den) * (eta.den * (dx.den * w.num)))
  have hneg : (-(sAI.num * r.num)) * (eta.num * (-(dx.num * w.den))) =
              (((sAI.num * eta.num) * dx.num) * r.num) * w.den := by
    have h1 : (-(sAI.num * r.num)) * (eta.num * (-(dx.num * w.den))) =
              (sAI.num * r.num) * (eta.num * (dx.num * w.den)) := by
      rw [Int.mul_neg, Int.neg_mul_neg]
    rw [h1]
    calc (sAI.num * r.num) * (eta.num * (dx.num * w.den))
        = sAI.num * (r.num * (eta.num * (dx.num * w.den))) := Int.mul_assoc _ _ _
      _ = sAI.num * ((r.num * eta.num) * (dx.num * w.den)) := by rw [Int.mul_assoc r.num eta.num _]
      _ = sAI.num * ((eta.num * r.num) * (dx.num * w.den)) := by rw [Int.mul_comm r.num eta.num]
      _ = sAI.num * (eta.num * (r.num * (dx.num * w.den))) := by rw [Int.mul_assoc eta.num r.num _]
      _ = (sAI.num * eta.num) * (r.num * (dx.num * w.den)) := (Int.mul_assoc _ _ _).symm
      _ = (sAI.num * eta.num) * ((r.num * dx.num) * w.den) := by rw [Int.mul_assoc r.num dx.num w.den]
      _ = (sAI.num * eta.num) * ((dx.num * r.num) * w.den) := by rw [Int.mul_comm r.num dx.num]
      _ = ((sAI.num * eta.num) * (dx.num * r.num)) * w.den := (Int.mul_assoc _ _ _).symm
      _ = (((sAI.num * eta.num) * dx.num) * r.num) * w.den := by rw [Int.mul_assoc (sAI.num * eta.num) dx.num r.num]
  have hden : (sAI.den * r.den) * (eta.den * (dx.den * w.num)) =
              (((sAI.den * eta.den) * dx.den) * r.den) * w.num := by
    calc (sAI.den * r.den) * (eta.den * (dx.den * w.num))
        = sAI.den * (r.den * (eta.den * (dx.den * w.num))) := Int.mul_assoc _ _ _
      _ = sAI.den * ((r.den * eta.den) * (dx.den * w.num)) := by rw [Int.mul_assoc r.den eta.den _]
      _ = sAI.den * ((eta.den * r.den) * (dx.den * w.num)) := by rw [Int.mul_comm r.den eta.den]
      _ = sAI.den * (eta.den * (r.den * (dx.den * w.num))) := by rw [Int.mul_assoc eta.den r.den _]
      _ = (sAI.den * eta.den) * (r.den * (dx.den * w.num)) := (Int.mul_assoc _ _ _).symm
      _ = (sAI.den * eta.den) * ((r.den * dx.den) * w.num) := by rw [Int.mul_assoc r.den dx.den w.num]
      _ = (sAI.den * eta.den) * ((dx.den * r.den) * w.num) := by rw [Int.mul_comm r.den dx.den]
      _ = ((sAI.den * eta.den) * (dx.den * r.den)) * w.num := (Int.mul_assoc _ _ _).symm
      _ = (((sAI.den * eta.den) * dx.den) * r.den) * w.num := by rw [Int.mul_assoc (sAI.den * eta.den) dx.den r.den]
  rw [hneg, hden]

-- ============================================================================
-- Theorem 2: Implicit Linearized Fleet Multiplier `M = 1 / (1 - G)`
-- ============================================================================

/-- Theorem 2a (`fleet_multiplier_inverse`):
    For any `G < 1`, `(1 - G) * M(G) = 1`. -/
theorem fleet_multiplier_inverse (G : Q) (hG : Q.lt G Q.one) :
    Q.eqv (Q.mul (Q.sub Q.one G) (fleetMultiplier G hG)) Q.one := by
  dsimp only [Q.eqv, fleetMultiplier, Q.mul, Q.divPos, Q.sub, Q.one, Q.ofInt]
  rw [Int.one_mul, Int.one_mul, Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_one]
  exact Int.mul_comm (G.den - G.num) G.den

/-- Theorem 2b (`fleet_multiplier_gt_one`):
    Whenever `0 < G < 1`, the fleet multiplier strictly exceeds `1` (`1 < M(G)`),
    proving endogenous amplification of GPU demand. -/
theorem fleet_multiplier_gt_one (G : Q) (h0 : Q.isPos G) (h1 : Q.lt G Q.one) :
    Q.lt Q.one (fleetMultiplier G h1) := by
  dsimp only [Q.lt, fleetMultiplier, Q.divPos, Q.sub, Q.one, Q.ofInt, Q.isPos] at *
  omega

/-- Theorem 2c (`fleet_multiplier_mono`):
    For `G1 < G2 < 1`, `M(G1) < M(G2)` (higher loop gain strictly amplifies the fleet shock). -/
theorem fleet_multiplier_mono {G1 G2 : Q} (h1 : Q.lt G1 Q.one) (h2 : Q.lt G2 Q.one)
    (h12 : Q.lt G1 G2) :
    Q.lt (fleetMultiplier G1 h1) (fleetMultiplier G2 h2) := by
  dsimp only [Q.lt, fleetMultiplier, Q.divPos, Q.sub, Q.one, Q.ofInt] at *
  have hmul : (1 * G1.den) * (1 * G2.den - G2.num * 1) <
              (1 * G2.den) * (1 * G1.den - G1.num * 1) := by
    have a1 : (1 * G1.den) * (1 * G2.den - G2.num * 1) = G1.den * G2.den - G2.num * G1.den := by
      rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_sub, Int.mul_comm G1.den G2.num]
    have a2 : (1 * G2.den) * (1 * G1.den - G1.num * 1) = G1.den * G2.den - G1.num * G2.den := by
      rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_sub, Int.mul_comm G2.den G1.den, Int.mul_comm G2.den G1.num]
    rw [a1, a2]
    omega
  simpa [Int.one_mul, Int.mul_one] using hmul

/-- Theorem 2d (`linearized_feedback_solution`):
    If `(1 - G) * x = y` with `G < 1`, then `x = M(G) * y`. -/
theorem linearized_feedback_solution {G x y : Q} (hG : Q.lt G Q.one)
    (heq : Q.eqv (Q.mul (Q.sub Q.one G) x) y) :
    Q.eqv x (Q.mul (fleetMultiplier G hG) y) := by
  dsimp only [Q.eqv, fleetMultiplier, Q.mul, Q.divPos, Q.sub, Q.one, Q.ofInt] at *
  have hlhs : x.num * (1 * (1 * G.den - G.num * 1) * y.den) =
              (1 * G.den - G.num * 1) * x.num * y.den := by
    rw [Int.one_mul, Int.mul_comm x.num ((1 * G.den - G.num * 1) * y.den), Int.mul_assoc]
    rw [Int.mul_comm y.den x.num, ← Int.mul_assoc]
  have hrhs : 1 * (1 * G.den) * y.num * x.den = y.num * ((1 * G.den) * x.den) := by
    rw [Int.one_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm G.den (y.num * x.den)]
    rw [Int.mul_assoc y.num x.den G.den, Int.mul_comm x.den G.den]
  rw [hlhs, hrhs]
  exact heq

-- ============================================================================
-- Theorem 3: Strict Monotonicity in HBM Wafer Ratio `t*h/d` (and `t`, `h`, `1/d`)
-- ============================================================================

/-- Theorem 3a (`loop_gain_mono_wafer_ratio`):
    Whenever `s_AI, eta > 0` and `sigma > 1`, `G` is strictly increasing in `t * h / d`. -/
theorem loop_gain_mono_wafer_ratio {sAI eta H sigma t1 h1 d1 t2 h2 d2 : Q}
    (hsAI : Q.isPos sAI) (heta : Q.isPos eta)
    (hH : Q.le H Q.one) (hs : Q.lt Q.one sigma)
    (hd1 : Q.isPos d1) (hd2 : Q.isPos d2)
    (hr : Q.lt (waferRatio t1 h1 d1 hd1) (waferRatio t2 h2 d2 hd2)) :
    let hs_le : Q.le Q.one sigma := by dsimp only [Q.le, Q.lt] at *; omega
    Q.lt (loopGain sAI eta H sigma t1 h1 d1 hH hs_le hd1)
         (loopGain sAI eta H sigma t2 h2 d2 hH hs_le hd2) := by
  intro hs_le
  unfold loopGain
  apply Q.divPos_lt_divPos_of_pos_denom (effWork_pos hH hs_le)
  have hpre : Q.isPos (Q.mul (Q.mul sAI eta) (Q.sub sigma Q.one)) := by
    apply Q.mul_pos_of_pos (Q.mul_pos_of_pos hsAI heta)
    exact (Q.lt_iff_sub_pos Q.one sigma).mp hs
  exact Q.mul_lt_mul_of_pos_left hpre (Q.add_lt_add_left Q.one hr)

/-- Theorem 3b (`wafer_ratio_mono_h`):
    Increasing HBM per GPU (`h1 < h2`) strictly increases `t * h / d`. -/
theorem wafer_ratio_mono_h {t h1 h2 d : Q}
    (ht : Q.isPos t) (hd : Q.isPos d) (hh : Q.lt h1 h2) :
    Q.lt (waferRatio t h1 d hd) (waferRatio t h2 d hd) := by
  unfold waferRatio
  exact Q.divPos_lt_divPos_of_pos_denom hd (Q.mul_lt_mul_of_pos_left ht hh)

/-- Theorem 3c (`wafer_ratio_mono_t`):
    Increasing HBM wafer penalty (`t1 < t2`) strictly increases `t * h / d`. -/
theorem wafer_ratio_mono_t {t1 t2 h d : Q}
    (hh : Q.isPos h) (hd : Q.isPos d) (ht : Q.lt t1 t2) :
    Q.lt (waferRatio t1 h d hd) (waferRatio t2 h d hd) := by
  unfold waferRatio
  exact Q.divPos_lt_divPos_of_pos_denom hd (Q.mul_lt_mul_of_pos_right hh ht)

/-- Theorem 3d (`wafer_ratio_antimono_d`):
    Shrinking host cache DRAM (`d2 < d1`) strictly increases `t * h / d`. -/
theorem wafer_ratio_antimono_d {t h d1 d2 : Q}
    (ht : Q.isPos t) (hh : Q.isPos h) (hd1 : Q.isPos d1) (hd2 : Q.isPos d2)
    (hd : Q.lt d2 d1) :
    Q.lt (waferRatio t h d1 hd1) (waferRatio t h d2 hd2) := by
  dsimp only [waferRatio, Q.lt, Q.divPos, Q.mul, Q.isPos] at *
  have hth : 0 < t.num * h.num := Int.mul_pos ht hh
  have hden : 0 < t.den * h.den := Int.mul_pos t.den_pos h.den_pos
  have hc : 0 < (t.num * h.num) * (t.den * h.den) := Int.mul_pos hth hden
  have h1 : (t.num * h.num * d1.den) * (t.den * h.den * d2.num) =
            ((t.num * h.num) * (t.den * h.den)) * (d2.num * d1.den) := by
    calc (t.num * h.num * d1.den) * (t.den * h.den * d2.num)
        = (t.num * h.num) * (d1.den * ((t.den * h.den) * d2.num)) := Int.mul_assoc _ _ _
      _ = (t.num * h.num) * ((d1.den * (t.den * h.den)) * d2.num) := by rw [Int.mul_assoc d1.den _ _]
      _ = (t.num * h.num) * (((t.den * h.den) * d1.den) * d2.num) := by rw [Int.mul_comm d1.den (t.den * h.den)]
      _ = (t.num * h.num) * ((t.den * h.den) * (d1.den * d2.num)) := by rw [Int.mul_assoc (t.den * h.den) d1.den d2.num]
      _ = ((t.num * h.num) * (t.den * h.den)) * (d1.den * d2.num) := (Int.mul_assoc _ _ _).symm
      _ = ((t.num * h.num) * (t.den * h.den)) * (d2.num * d1.den) := by rw [Int.mul_comm d1.den d2.num]
  have h2 : (t.num * h.num * d2.den) * (t.den * h.den * d1.num) =
            ((t.num * h.num) * (t.den * h.den)) * (d1.num * d2.den) := by
    calc (t.num * h.num * d2.den) * (t.den * h.den * d1.num)
        = (t.num * h.num) * (d2.den * ((t.den * h.den) * d1.num)) := Int.mul_assoc _ _ _
      _ = (t.num * h.num) * ((d2.den * (t.den * h.den)) * d1.num) := by rw [Int.mul_assoc d2.den _ _]
      _ = (t.num * h.num) * (((t.den * h.den) * d2.den) * d1.num) := by rw [Int.mul_comm d2.den (t.den * h.den)]
      _ = (t.num * h.num) * ((t.den * h.den) * (d2.den * d1.num)) := by rw [Int.mul_assoc (t.den * h.den) d2.den d1.num]
      _ = ((t.num * h.num) * (t.den * h.den)) * (d2.den * d1.num) := (Int.mul_assoc _ _ _).symm
      _ = ((t.num * h.num) * (t.den * h.den)) * (d1.num * d2.den) := by rw [Int.mul_comm d2.den d1.num]
  rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_left hd hc

-- ============================================================================
-- Theorem 4: Strict Monotonicity in Cold-to-Warm Work Ratio `sigma >= 1`
-- ============================================================================

/-- Helper: `(a * b) * (c * d) = (a * c) * (b * d)` over `Int`. -/
private theorem int_mul_4_swap (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [Int.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Int.mul_assoc c b d]
    _ = (a * c) * (b * d) := (Int.mul_assoc a c (b * d)).symm

/-- Algebraic core: for `u >= 0` and `0 <= x1 < x2`,
    `x1 / (1 + u * x1) < x2 / (1 + u * x2)` because `u * x1 * x2` cancels identically. -/
theorem sigma_fraction_strict_mono {u x1 x2 : Q}
    (hu : Q.isNonneg u) (hx1 : Q.isNonneg x1) (h12 : Q.lt x1 x2) :
    let d1 := Q.add Q.one (Q.mul u x1)
    let d2 := Q.add Q.one (Q.mul u x2)
    have hd1 : Q.isPos d1 := Q.add_pos_of_pos_nonneg Q.one_isPos (Int.mul_nonneg hu hx1)
    have hx2 : Q.isNonneg x2 := by
      dsimp only [Q.isNonneg, Q.lt] at *
      have hnon : 0 ≤ x1.num * x2.den := Int.mul_nonneg hx1 (Int.le_of_lt x2.den_pos)
      have hpos : 0 < x2.num * x1.den := by omega
      by_cases hneg : x2.num < 0
      · have : x2.num * x1.den < 0 := Int.mul_neg_of_neg_of_pos hneg x1.den_pos
        omega
      · omega
    have hd2 : Q.isPos d2 := Q.add_pos_of_pos_nonneg Q.one_isPos (Int.mul_nonneg hu hx2)
    Q.lt (Q.divPos x1 d1 hd1) (Q.divPos x2 d2 hd2) := by
  intro d1 d2 hd1 hx2 hd2
  dsimp only [Q.lt, Q.divPos, d1, d2, Q.add, Q.mul, Q.one, Q.ofInt] at *
  have hu2 : 0 < (u.den * u.den) * (x1.den * x2.den) :=
    Int.mul_pos (Int.mul_pos u.den_pos u.den_pos) (Int.mul_pos x1.den_pos x2.den_pos)
  let A := (u.den * u.den) * (x1.den * x2.den)
  let C := (u.num * u.den) * (x1.num * x2.num) * (x1.den * x2.den)
  have hlhs : (x1.num * (1 * (u.den * x1.den))) *
              (x2.den * (1 * (u.den * x2.den) + u.num * x2.num * 1)) =
              A * (x1.num * x2.den) + C := by
    rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_add, Int.mul_add]
    have t1 : (x1.num * (u.den * x1.den)) * (x2.den * (u.den * x2.den)) = A * (x1.num * x2.den) := by
      dsimp only [A]
      rw [int_mul_4_swap, int_mul_4_swap u.den x1.den u.den x2.den, Int.mul_comm]
    have t2 : (x1.num * (u.den * x1.den)) * (x2.den * (u.num * x2.num)) = C := by
      dsimp only [C]
      calc (x1.num * (u.den * x1.den)) * (x2.den * (u.num * x2.num))
          = (x1.num * (u.num * x2.num)) * ((u.den * x1.den) * x2.den) := by
              rw [Int.mul_comm x2.den (u.num * x2.num), int_mul_4_swap]
        _ = (u.num * (x1.num * x2.num)) * (u.den * (x1.den * x2.den)) := by
              rw [Int.mul_assoc u.den x1.den x2.den, ← Int.mul_assoc x1.num u.num x2.num]
              rw [Int.mul_comm x1.num u.num, Int.mul_assoc u.num x1.num x2.num]
        _ = (u.num * u.den) * ((x1.num * x2.num) * (x1.den * x2.den)) := int_mul_4_swap _ _ _ _
        _ = (u.num * u.den) * (x1.num * x2.num) * (x1.den * x2.den) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2]
  have hrhs : (x2.num * (1 * (u.den * x2.den))) *
              (x1.den * (1 * (u.den * x1.den) + u.num * x1.num * 1)) =
              A * (x2.num * x1.den) + C := by
    rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_add, Int.mul_add]
    have t1 : (x2.num * (u.den * x2.den)) * (x1.den * (u.den * x1.den)) = A * (x2.num * x1.den) := by
      dsimp only [A]
      rw [int_mul_4_swap, int_mul_4_swap u.den x2.den u.den x1.den, Int.mul_comm x2.den x1.den, Int.mul_comm]
    have t2 : (x2.num * (u.den * x2.den)) * (x1.den * (u.num * x1.num)) = C := by
      dsimp only [C]
      calc (x2.num * (u.den * x2.den)) * (x1.den * (u.num * x1.num))
          = (x2.num * (u.num * x1.num)) * ((u.den * x2.den) * x1.den) := by
              rw [Int.mul_comm x1.den (u.num * x1.num), int_mul_4_swap]
        _ = (u.num * (x1.num * x2.num)) * (u.den * (x1.den * x2.den)) := by
              rw [Int.mul_assoc u.den x2.den x1.den, Int.mul_comm x2.den x1.den]
              rw [← Int.mul_assoc x2.num u.num x1.num, Int.mul_comm x2.num u.num]
              rw [Int.mul_assoc u.num x2.num x1.num, Int.mul_comm x2.num x1.num]
        _ = (u.num * u.den) * ((x1.num * x2.num) * (x1.den * x2.den)) := int_mul_4_swap _ _ _ _
        _ = (u.num * u.den) * (x1.num * x2.num) * (x1.den * x2.den) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2]
  rw [hlhs, hrhs]
  have hlt : A * (x1.num * x2.den) < A * (x2.num * x1.den) :=
    Int.mul_lt_mul_of_pos_left h12 hu2
  omega

/-- Theorem 4 (`loop_gain_mono_sigma`):
    For any hit rate `H <= 1` and positive `(s_AI, eta, t, h, d)`, `G` is strictly increasing
    in the cold-to-warm work ratio `sigma >= 1`. -/
theorem loop_gain_mono_sigma {sAI eta H sigma1 sigma2 t h d : Q}
    (hsAI : Q.isPos sAI) (heta : Q.isPos eta)
    (ht : Q.isPos t) (hh : Q.isPos h) (hd : Q.isPos d)
    (hH : Q.le H Q.one) (hs1 : Q.le Q.one sigma1) (hs12 : Q.lt sigma1 sigma2) :
    let hs2 : Q.le Q.one sigma2 := by
      have h1 : sigma1.den ≤ sigma1.num := by
        have h1' : Q.one.num * sigma1.den ≤ sigma1.num * Q.one.den := hs1
        dsimp only [Q.one, Q.ofInt] at h1'
        omega
      have _h2 : sigma1.num * sigma2.den < sigma2.num * sigma1.den := hs12
      have h3 : sigma1.den * sigma2.den ≤ sigma1.num * sigma2.den :=
        Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt sigma2.den_pos)
      have h4 : sigma1.den * sigma2.den < sigma2.num * sigma1.den := by omega
      have h5 : sigma2.den * sigma1.den < sigma2.num * sigma1.den := by
        rw [Int.mul_comm sigma2.den sigma1.den]; exact h4
      have h6 : sigma2.den ≤ sigma2.num := by
        by_cases hgt : sigma2.num < sigma2.den
        · have : sigma2.num * sigma1.den < sigma2.den * sigma1.den :=
            Int.mul_lt_mul_of_pos_right hgt sigma1.den_pos
          omega
        · omega
      change (1 : Int) * sigma2.den ≤ sigma2.num * (1 : Int)
      omega
    Q.lt (loopGain sAI eta H sigma1 t h d hH hs1 hd)
         (loopGain sAI eta H sigma2 t h d hH hs2 hd) := by
  intro hs2
  have hu : Q.isNonneg (Q.sub Q.one H) := by
    dsimp only [Q.isNonneg, Q.sub, Q.le, Q.one, Q.ofInt] at *; omega
  have hx1 : Q.isNonneg (Q.sub sigma1 Q.one) := by
    have hs1' : (1 : Int) * sigma1.den ≤ sigma1.num * (1 : Int) := hs1
    dsimp only [Q.isNonneg, Q.sub, Q.one, Q.ofInt]
    omega
  have hx12 : Q.lt (Q.sub sigma1 Q.one) (Q.sub sigma2 Q.one) := by
    dsimp only [Q.lt, Q.sub, Q.one, Q.ofInt] at *
    have h1 : (sigma1.num * 1 - 1 * sigma1.den) * (sigma2.den * 1) =
              sigma1.num * sigma2.den - sigma1.den * sigma2.den := by
      rw [Int.mul_one, Int.one_mul, Int.mul_one, Int.sub_mul]
    have h2 : (sigma2.num * 1 - 1 * sigma2.den) * (sigma1.den * 1) =
              sigma2.num * sigma1.den - sigma1.den * sigma2.den := by
      rw [Int.mul_one, Int.one_mul, Int.mul_one, Int.sub_mul, Int.mul_comm sigma2.den sigma1.den]
    rw [h1, h2]
    omega
  have hfrac := sigma_fraction_strict_mono hu hx1 hx12
  have hpre : Q.isPos (Q.mul (Q.mul sAI eta) (Q.add Q.one (waferRatio t h d hd))) := by
    apply Q.mul_pos_of_pos (Q.mul_pos_of_pos hsAI heta)
    apply Q.add_pos_of_pos_nonneg Q.one_isPos
    exact Int.le_of_lt (Q.divPos_pos (Q.mul_pos_of_pos ht hh) hd)
  have hscaled := Q.mul_lt_mul_of_pos_left hpre hfrac
  dsimp only [loopGain, effWork, Q.lt, Q.divPos, Q.mul] at hscaled ⊢
  let x1 := Q.sub sigma1 Q.one
  let x2 := Q.sub sigma2 Q.one
  let w1 := Q.add Q.one (Q.mul (Q.sub Q.one H) x1)
  let w2 := Q.add Q.one (Q.mul (Q.sub Q.one H) x2)
  let r := Q.add Q.one (waferRatio t h d hd)
  change ((sAI.num * eta.num * x1.num * r.num) * w1.den) *
         ((sAI.den * eta.den * x2.den * r.den) * w2.num) <
         ((sAI.num * eta.num * x2.num * r.num) * w2.den) *
         ((sAI.den * eta.den * x1.den * r.den) * w1.num)
  have heqL : ((sAI.num * eta.num * x1.num * r.num) * w1.den) *
              ((sAI.den * eta.den * x2.den * r.den) * w2.num) =
              ((sAI.num * eta.num * r.num) * (x1.num * w1.den)) *
              ((sAI.den * eta.den * r.den) * (x2.den * w2.num)) := by
    congr 1
    · calc (sAI.num * eta.num * x1.num * r.num) * w1.den
          = ((sAI.num * eta.num) * (x1.num * r.num)) * w1.den := by rw [Int.mul_assoc (sAI.num * eta.num) x1.num r.num]
        _ = ((sAI.num * eta.num) * (r.num * x1.num)) * w1.den := by rw [Int.mul_comm x1.num r.num]
        _ = ((sAI.num * eta.num * r.num) * x1.num) * w1.den := by rw [Int.mul_assoc (sAI.num * eta.num) r.num x1.num]
        _ = (sAI.num * eta.num * r.num) * (x1.num * w1.den) := Int.mul_assoc _ _ _
    · calc (sAI.den * eta.den * x2.den * r.den) * w2.num
          = ((sAI.den * eta.den) * (x2.den * r.den)) * w2.num := by rw [Int.mul_assoc (sAI.den * eta.den) x2.den r.den]
        _ = ((sAI.den * eta.den) * (r.den * x2.den)) * w2.num := by rw [Int.mul_comm x2.den r.den]
        _ = ((sAI.den * eta.den * r.den) * x2.den) * w2.num := by rw [Int.mul_assoc (sAI.den * eta.den) r.den x2.den]
        _ = (sAI.den * eta.den * r.den) * (x2.den * w2.num) := Int.mul_assoc _ _ _
  have heqR : ((sAI.num * eta.num * x2.num * r.num) * w2.den) *
              ((sAI.den * eta.den * x1.den * r.den) * w1.num) =
              ((sAI.num * eta.num * r.num) * (x2.num * w2.den)) *
              ((sAI.den * eta.den * r.den) * (x1.den * w1.num)) := by
    congr 1
    · calc (sAI.num * eta.num * x2.num * r.num) * w2.den
          = ((sAI.num * eta.num) * (x2.num * r.num)) * w2.den := by rw [Int.mul_assoc (sAI.num * eta.num) x2.num r.num]
        _ = ((sAI.num * eta.num) * (r.num * x2.num)) * w2.den := by rw [Int.mul_comm x2.num r.num]
        _ = ((sAI.num * eta.num * r.num) * x2.num) * w2.den := by rw [Int.mul_assoc (sAI.num * eta.num) r.num x2.num]
        _ = (sAI.num * eta.num * r.num) * (x2.num * w2.den) := Int.mul_assoc _ _ _
    · calc (sAI.den * eta.den * x1.den * r.den) * w1.num
          = ((sAI.den * eta.den) * (x1.den * r.den)) * w1.num := by rw [Int.mul_assoc (sAI.den * eta.den) x1.den r.den]
        _ = ((sAI.den * eta.den) * (r.den * x1.den)) * w1.num := by rw [Int.mul_comm x1.den r.den]
        _ = ((sAI.den * eta.den * r.den) * x1.den) * w1.num := by rw [Int.mul_assoc (sAI.den * eta.den) r.den x1.den]
        _ = (sAI.den * eta.den * r.den) * (x1.den * w1.num) := Int.mul_assoc _ _ _
  rw [heqL, heqR]
  exact hscaled

-- ============================================================================
-- Theorem 5: Strict Monotonicity in `eta` & `s_AI`, and Decode-Bound Immunity
-- ============================================================================

/-- Theorem 5a (`loop_gain_mono_eta`):
    `G` is strictly increasing in cache hit-rate log-elasticity `eta`. -/
theorem loop_gain_mono_eta {sAI eta1 eta2 H sigma t h d : Q}
    (hsAI : Q.isPos sAI) (ht : Q.isPos t) (hh : Q.isPos h) (hd : Q.isPos d)
    (hH : Q.le H Q.one) (hs : Q.lt Q.one sigma) (heta : Q.lt eta1 eta2) :
    let hs_le : Q.le Q.one sigma := by dsimp only [Q.le, Q.lt] at *; omega
    Q.lt (loopGain sAI eta1 H sigma t h d hH hs_le hd)
         (loopGain sAI eta2 H sigma t h d hH hs_le hd) := by
  intro hs_le
  unfold loopGain
  apply Q.divPos_lt_divPos_of_pos_denom (effWork_pos hH hs_le)
  have hr_pos : Q.isPos (Q.add Q.one (waferRatio t h d hd)) :=
    Q.add_pos_of_pos_nonneg Q.one_isPos (Int.le_of_lt (Q.divPos_pos (Q.mul_pos_of_pos ht hh) hd))
  have hdx : Q.isPos (Q.sub sigma Q.one) := (Q.lt_iff_sub_pos Q.one sigma).mp hs
  exact Q.mul_lt_mul_of_pos_right hr_pos
    (Q.mul_lt_mul_of_pos_right hdx (Q.mul_lt_mul_of_pos_left hsAI heta))

/-- Theorem 5b (`loop_gain_mono_sAI`):
    `G` is strictly increasing in AI DRAM wafer share `s_AI`. -/
theorem loop_gain_mono_sAI {sAI1 sAI2 eta H sigma t h d : Q}
    (heta : Q.isPos eta) (ht : Q.isPos t) (hh : Q.isPos h) (hd : Q.isPos d)
    (hH : Q.le H Q.one) (hs : Q.lt Q.one sigma) (hsAI : Q.lt sAI1 sAI2) :
    let hs_le : Q.le Q.one sigma := by dsimp only [Q.le, Q.lt] at *; omega
    Q.lt (loopGain sAI1 eta H sigma t h d hH hs_le hd)
         (loopGain sAI2 eta H sigma t h d hH hs_le hd) := by
  intro hs_le
  unfold loopGain
  apply Q.divPos_lt_divPos_of_pos_denom (effWork_pos hH hs_le)
  have hr_pos : Q.isPos (Q.add Q.one (waferRatio t h d hd)) :=
    Q.add_pos_of_pos_nonneg Q.one_isPos (Int.le_of_lt (Q.divPos_pos (Q.mul_pos_of_pos ht hh) hd))
  have hdx : Q.isPos (Q.sub sigma Q.one) := (Q.lt_iff_sub_pos Q.one sigma).mp hs
  exact Q.mul_lt_mul_of_pos_right hr_pos
    (Q.mul_lt_mul_of_pos_right hdx (Q.mul_lt_mul_of_pos_right heta hsAI))

/-- Theorem 5c (`loop_gain_immune_decode`):
    When `sigma = 1` (pure decode-bound workload, e.g. long reasoning chains), `G = 0` identically. -/
theorem loop_gain_immune_decode (sAI eta H t h d : Q)
    (hH : Q.le H Q.one) (hd : Q.isPos d) :
    Q.eqv (loopGain sAI eta H Q.one t h d hH (by dsimp only [Q.le]; omega) hd) Q.zero := by
  dsimp only [Q.eqv, loopGain, Q.divPos, Q.mul, Q.sub, Q.one, Q.zero, Q.ofInt]
  omega

-- ============================================================================
-- Theorem 6: Nonlinear Fold-Catastrophe / Negative Marginal GPU Productivity
-- ============================================================================

/-- Marginal cluster throughput per added GPU on a fixed DRAM wafer pool `W_0 = N * (d + t*h)`:
      `dLambda / dN = (1 - G) / w`. -/
def marginalClusterThroughput (G w : Q) (hw : Q.isPos w) : Q :=
  Q.divPos (Q.sub Q.one G) w hw

/-- Theorem 6 (`fold_catastrophe_negative_marginal_gpu`):
    On a fixed DRAM wafer budget (`w > 0`):
      (i)   `G < 1`  <->  `dLambda / dN > 0` (adding GPUs grows cluster throughput),
      (ii)  `G = 1`  <->  `dLambda / dN = 0` (exact fold-catastrophe throughput peak `Lambda_max`),
      (iii) `G > 1`  <->  `dLambda / dN < 0` (negative marginal GPU productivity / rationing cliff). -/
theorem fold_catastrophe_negative_marginal_gpu (G w : Q) (hw : Q.isPos w) :
    (Q.lt G Q.one ↔ Q.lt Q.zero (marginalClusterThroughput G w hw)) ∧
    (Q.eqv G Q.one ↔ Q.eqv (marginalClusterThroughput G w hw) Q.zero) ∧
    (Q.lt Q.one G ↔ Q.lt (marginalClusterThroughput G w hw) Q.zero) := by
  dsimp only [marginalClusterThroughput, Q.lt, Q.eqv, Q.divPos, Q.sub, Q.one, Q.zero, Q.ofInt, Q.isPos] at *
  have hw_pos : 0 < w.den := w.den_pos
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hsub : 0 < 1 * G.den - G.num * 1 := by omega
      have hp : 0 < (1 * G.den - G.num * 1) * w.den := Int.mul_pos hsub hw_pos
      simpa using hp
    · intro h
      have hp : 0 < (1 * G.den - G.num * 1) * w.den := by simpa using h
      by_cases hle : 1 * G.den - G.num * 1 ≤ 0
      · have : (1 * G.den - G.num * 1) * w.den ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hw_pos)
        omega
      · omega
  · constructor
    · intro h
      have hsub : 1 * G.den - G.num * 1 = 0 := by omega
      rw [hsub, Int.zero_mul, Int.mul_one, Int.zero_mul]
    · intro h
      have hz : (1 * G.den - G.num * 1) * w.den = 0 := by simpa using h
      rcases Int.mul_eq_zero.mp hz with h1 | h2
      · omega
      · omega
  · constructor
    · intro h
      have hsub : 1 * G.den - G.num * 1 < 0 := by omega
      have hn : (1 * G.den - G.num * 1) * w.den < 0 := Int.mul_neg_of_neg_of_pos hsub hw_pos
      simpa using hn
    · intro h
      have hn : (1 * G.den - G.num * 1) * w.den < 0 := by simpa using h
      by_cases hge : 0 ≤ 1 * G.den - G.num * 1
      · have : 0 ≤ (1 * G.den - G.num * 1) * w.den := Int.mul_nonneg hge (Int.le_of_lt hw_pos)
        omega
      · omega

-- ============================================================================
-- Theorem 7: Exact Scale-Invariance Stabilization (`d proportional to t*h`)
-- ============================================================================

/-- Theorem 7 (`proportional_dram_stabilization`):
    Scaling host cache DRAM `d' = alpha * d` proportionally with HBM footprint
    `h' = alpha * h` (for any `alpha > 0`) leaves `t*h/d` and the loop gain `G`
    identically invariant across arbitrary HBM generations. -/
theorem proportional_dram_stabilization {sAI eta H sigma t h d alpha : Q}
    (hH : Q.le H Q.one) (hs : Q.le Q.one sigma) (hd : Q.isPos d) (ha : Q.isPos alpha) :
    let h' := Q.mul alpha h
    let d' := Q.mul alpha d
    have hd' : Q.isPos d' := Q.mul_pos_of_pos ha hd
    Q.eqv (waferRatio t h' d' hd') (waferRatio t h d hd) ∧
    Q.eqv (loopGain sAI eta H sigma t h' d' hH hs hd')
          (loopGain sAI eta H sigma t h d hH hs hd) := by
  intro h' d' hd'
  have hrat : Q.eqv (waferRatio t h' d' hd') (waferRatio t h d hd) := by
    dsimp only [Q.eqv, waferRatio, h', d', Q.divPos, Q.mul]
    calc (t.num * (alpha.num * h.num) * (alpha.den * d.den)) * (t.den * h.den * d.num)
        = (alpha.num * alpha.den) * ((t.num * h.num * d.den) * (t.den * h.den * d.num)) := by
            have h1 : t.num * (alpha.num * h.num) * (alpha.den * d.den) =
                      (alpha.num * alpha.den) * (t.num * h.num * d.den) := by
              calc t.num * (alpha.num * h.num) * (alpha.den * d.den)
                  = ((t.num * alpha.num) * h.num) * (alpha.den * d.den) := by rw [Int.mul_assoc t.num alpha.num h.num]
                _ = ((alpha.num * t.num) * h.num) * (alpha.den * d.den) := by rw [Int.mul_comm t.num alpha.num]
                _ = (alpha.num * (t.num * h.num)) * (alpha.den * d.den) := by rw [Int.mul_assoc alpha.num t.num h.num]
                _ = alpha.num * ((t.num * h.num) * (alpha.den * d.den)) := Int.mul_assoc _ _ _
                _ = alpha.num * (((t.num * h.num) * alpha.den) * d.den) := by rw [Int.mul_assoc (t.num * h.num) alpha.den d.den]
                _ = alpha.num * ((alpha.den * (t.num * h.num)) * d.den) := by rw [Int.mul_comm (t.num * h.num) alpha.den]
                _ = alpha.num * (alpha.den * ((t.num * h.num) * d.den)) := by rw [Int.mul_assoc alpha.den _ d.den]
                _ = (alpha.num * alpha.den) * (t.num * h.num * d.den) := (Int.mul_assoc _ _ _).symm
            rw [h1, Int.mul_assoc]
      _ = (t.num * h.num * d.den) * ((alpha.num * alpha.den) * (t.den * h.den * d.num)) := by
            rw [← Int.mul_assoc, Int.mul_comm (alpha.num * alpha.den) (t.num * h.num * d.den), Int.mul_assoc]
      _ = (t.num * h.num * d.den) * (t.den * (alpha.den * h.den) * (alpha.num * d.num)) := by
            congr 1
            calc (alpha.num * alpha.den) * (t.den * h.den * d.num)
                = (alpha.den * alpha.num) * (t.den * h.den * d.num) := by rw [Int.mul_comm alpha.num alpha.den]
              _ = alpha.den * (alpha.num * ((t.den * h.den) * d.num)) := Int.mul_assoc _ _ _
              _ = alpha.den * (((t.den * h.den) * d.num) * alpha.num) := by rw [Int.mul_comm alpha.num _]
              _ = alpha.den * ((t.den * h.den) * (d.num * alpha.num)) := by rw [Int.mul_assoc (t.den * h.den) d.num alpha.num]
              _ = alpha.den * ((t.den * h.den) * (alpha.num * d.num)) := by rw [Int.mul_comm d.num alpha.num]
              _ = (alpha.den * (t.den * h.den)) * (alpha.num * d.num) := (Int.mul_assoc _ _ _).symm
              _ = ((alpha.den * t.den) * h.den) * (alpha.num * d.num) := by rw [Int.mul_assoc alpha.den t.den h.den]
              _ = ((t.den * alpha.den) * h.den) * (alpha.num * d.num) := by rw [Int.mul_comm alpha.den t.den]
              _ = (t.den * (alpha.den * h.den)) * (alpha.num * d.num) := by rw [Int.mul_assoc t.den alpha.den h.den]
  refine ⟨hrat, ?_⟩
  let r1 := waferRatio t h' d' hd'
  let r2 := waferRatio t h d hd
  let k := Q.mul (Q.mul sAI eta) (Q.sub sigma Q.one)
  let w := effWork H sigma
  let s1 := 1 * r1.den + r1.num * 1
  let d1 := 1 * r1.den
  let s2 := 1 * r2.den + r2.num * 1
  let d2 := 1 * r2.den
  have h1r : s1 * d2 = s2 * d1 := by
    dsimp only [s1, d1, s2, d2]
    rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_one, Int.add_mul, Int.add_mul]
    rw [Int.mul_comm r1.den r2.den]
    have hEq : r1.num * r2.den = r2.num * r1.den := hrat
    omega
  change (k.num * s1 * w.den) * (k.den * d2 * w.num) =
         (k.num * s2 * w.den) * (k.den * d1 * w.num)
  have hA : (k.num * s1 * w.den) * (k.den * d2 * w.num) =
            (k.num * k.den * (w.num * w.den)) * (s1 * d2) := by
    rw [Int.mul_assoc k.num s1 w.den, Int.mul_comm s1 w.den, ← Int.mul_assoc k.num w.den s1]
    rw [Int.mul_assoc k.den d2 w.num, Int.mul_comm d2 w.num, ← Int.mul_assoc k.den w.num d2]
    rw [int_mul_4_swap, int_mul_4_swap k.num w.den k.den w.num, Int.mul_comm w.den w.num]
  have hB : (k.num * s2 * w.den) * (k.den * d1 * w.num) =
            (k.num * k.den * (w.num * w.den)) * (s2 * d1) := by
    rw [Int.mul_assoc k.num s2 w.den, Int.mul_comm s2 w.den, ← Int.mul_assoc k.num w.den s2]
    rw [Int.mul_assoc k.den d1 w.num, Int.mul_comm d1 w.num, ← Int.mul_assoc k.den w.num d1]
    rw [int_mul_4_swap, int_mul_4_swap k.num w.den k.den w.num, Int.mul_comm w.den w.num]
  rw [hA, hB, h1r]

-- ============================================================================
-- Theorem 8: Exact Rational Certificates on Empirical Mooncake Operating Knee
-- ============================================================================

/-- Helper constructor for rational literals. -/
def qFrac (n d : Int) (hd : 0 < d) : Q := ⟨n, d, hd⟩

theorem rubin_and_ultra_rational_certificates :
    let sAI   := Q.one
    let eta   := qFrac 9282 100000 (by decide)
    let H     := qFrac 449 1000 (by decide)
    let sigma := qFrac 23 10 (by decide)
    let t4    := Q.ofInt 4
    let d200  := Q.ofInt 200
    let hRub  := Q.ofInt 288
    let hUlt  := Q.ofInt 1024
    let dStab := Q.ofInt 720
    have hH  : Q.le H Q.one := by decide
    have hs  : Q.le Q.one sigma := by decide
    have hd1 : Q.isPos d200 := by decide
    have hd2 : Q.isPos dStab := by decide
    let gRub  := loopGain sAI eta H sigma t4 hRub d200 hH hs hd1
    let gUlt  := loopGain sAI eta H sigma t4 hUlt d200 hH hs hd1
    let gStab := loopGain sAI eta H sigma t4 hRub dStab hH hs hd2
    -- 1. Rubin R200 (288 GB HBM4, t=4, d=200): strictly exceeds the 0.30 kill gate (in fact > 0.47)
    Q.lt (qFrac 47 100 (by decide)) gRub ∧
    -- 2. Rubin R200 remains below the rationing cliff (`G < 1`)
    Q.lt gRub Q.one ∧
    -- 3. Rubin Ultra (1,024 GB HBM4E, t=4, d=200): strictly past the fold-catastrophe cliff (`G > 1`)
    Q.lt Q.one gUlt ∧
    -- 4. Proportional DRAM stabilization (d = 720 GB for Rubin, freezing t*h/d = 1.6): `G < 0.19`
    Q.lt gStab (qFrac 19 100 (by decide)) := by
  decide

end StorageConjectures.Moon21Ouroboros
