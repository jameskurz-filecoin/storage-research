import StorageConjectures.Brief10MooreBridge
import Std

/-!
The field construction uses b+1 rows. The coefficients of a nonempty
Eulerian support live in the fixed field of b-fold squaring. Work directly
over characteristic-two domains, without assuming division or a unit.
Pairs in a moment list are (abscissa, coefficient).
-/
namespace StorageConjectures.Moon05

open StorageConjectures.Brief10DegreeSensitive
open StorageConjectures.Brief10MooreBridge

def parity : {b : Nat} → (Fin b → Bool) → Bool
  | 0, _ => false
  | n+1, v => xor (parity (fun i : Fin n => v i.castSucc)) (v (Fin.last n))

/-- Lift the b free bits by appending their parity as the distinguished row. -/
structure EvenColumn (b : Nat) where
  tag : Bool
  tail : Fin b → Bool
  even : xor tag (parity tail) = false

def lift {b : Nat} (v : Fin b → Bool) : EvenColumn b :=
  ⟨parity v,v,by simp⟩

theorem lift_tail {b : Nat} (v : EvenColumn b) : lift v.tail = v := by
  rcases v with ⟨tag,w,h⟩
  have ht : parity w = tag := by
    cases tag <;> cases hw : parity w <;> simp_all
  subst tag
  rfl

theorem parity_nil {b : Nat} (v : Fin b → Bool) (h : ∀ i, v i = false) :
    parity v = false := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [parity,ih (fun i : Fin k => v i.castSucc) (fun i => h _),h]
    rfl

/-- The graph reduction needs only the edge count and the cycle-rank bound.
A four-row column of degree four does not break it. -/
theorem support_size {m e r c components h : Nat} (nonempty : components ≥ 1)
    (rows : r ≤ m) (degree : 2*c ≤ e) (rank : e+components ≤ h+r+c) :
    c+1 ≤ h+m := by omega

def dimension (q M : Nat) := M - M/q

theorem dimension_exact (q M : Nat) (hq : 1 < q) :
    q * dimension q M = (q-1)*M + M%q := by
  have h := Nat.mod_add_div M q
  have h₁ := Nat.div_le_self M q
  have h₂ : q*(M-M/q)+q*(M/q) = q*M := by rw [← Nat.mul_add, Nat.sub_add_cancel h₁]
  have h₃ : (q-1)*M+M = q*M := by
    rw [← Nat.succ_mul]
    have : (q-1).succ = q := by omega
    rw [this]
  unfold dimension
  omega

section
variable {K : Type} [D : Char2Domain K]
local notation "𝟎" => Char2Domain.zero (R := K)
local infixl:65 " ⊞ " => Char2Domain.add
local infixl:70 " ⊠ " => Char2Domain.mul

private theorem addZero (a : K) : a ⊞ 𝟎 = a := by rw [D.add_comm,D.zero_add]
private theorem zeroMul (a : K) : 𝟎 ⊠ a = 𝟎 := by
  have h := D.left_distrib a 𝟎 𝟎
  rw [D.zero_add,D.add_self] at h
  rw [D.mul_comm,h]
private theorem addMul (x y z : K) : (x ⊞ y) ⊠ z = (x ⊠ z) ⊞ (y ⊠ z) := by
  rw [D.mul_comm,D.left_distrib,D.mul_comm z x,D.mul_comm z y]
private theorem fourAdd (a b c d : K) :
    (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [D.add_assoc, ← D.add_assoc b c d, D.add_comm b c, D.add_assoc c b d, ← D.add_assoc]
private theorem fourMul (a b c d : K) :
    (a ⊠ b) ⊠ (c ⊠ d) = (a ⊠ c) ⊠ (b ⊠ d) := by
  rw [D.mul_assoc, ← D.mul_assoc b c d, D.mul_comm b c, D.mul_assoc c b d, ← D.mul_assoc]
private theorem sqAdd (a b : K) : sq (a ⊞ b) = sq a ⊞ sq b := by
  unfold sq
  rw [D.left_distrib,addMul,addMul,D.mul_comm b a,D.add_assoc,
      ← D.add_assoc (a ⊠ b) (a ⊠ b) (b ⊠ b),D.add_self,D.zero_add]
private theorem frobAdd (b : Nat) (x y : K) :
    frobPow b (x ⊞ y) = frobPow b x ⊞ frobPow b y := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [frobPow,ih,sqAdd]
private theorem frobZero (b : Nat) : frobPow b (𝟎 : K) = 𝟎 := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [frobPow,ih,sq,zeroMul]

/-- All nonzero even-weight columns, including weights above two, have
nonzero label sums when the undistinguished labels are independent. -/
theorem encode_nonzero {b : Nat} (labels : Fin b → K) (basis : F2LinearIndep labels)
    (v : EvenColumn b) (active : v.tag = true ∨ ∃ i, v.tail i = true) :
    binSum v.tail labels ≠ 𝟎 := by
  intro h
  have empty := basis v.tail h
  rcases active with ht | ⟨i,hi⟩
  · have h0 := v.even
    rw [parity_nil v.tail empty,ht] at h0
    contradiction
  · simp [empty] at hi

private theorem fixedSum {n : Nat} (b : Nat) (f : Fin n → K)
    (h : ∀ i, frobPow b (f i) = f i) : frobPow b (sumFin f) = sumFin f := by
  induction n with
  | zero => exact frobZero b
  | succ n ih =>
    unfold sumFin
    rw [frobAdd,ih (fun i : Fin n => f i.castSucc) (fun i => h _),h]

theorem encode_fixed {b : Nat} (labels : Fin b → K)
    (hf : ∀ i, frobPow b (labels i) = labels i) (v : EvenColumn b) :
    frobPow b (binSum v.tail labels) = binSum v.tail labels := by
  apply fixedSum
  intro i
  split
  · exact hf i
  · exact frobZero b

def term (a x : K) : Nat → K
  | 0 => a
  | d+1 => term a x d ⊠ x

def moment : List (K × K) → Nat → K
  | [],_ => 𝟎
  | p::ps,d => term p.2 p.1 d ⊞ moment ps d

private theorem mulTerm (a b x : K) (d : Nat) :
    term (a ⊠ b) x d = term a x d ⊠ b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [term,ih]
    rw [D.mul_assoc,D.mul_comm b x,← D.mul_assoc]

private theorem termSquare (a x : K) (d : Nat) :
    sq (term a x d) = term (sq a) x (2*d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (term a x d ⊠ x) ⊠ (term a x d ⊠ x) = _
    rw [fourMul, show 2*(d+1)=2*d+1+1 by omega, term,term]
    unfold sq at ih
    rw [ih, ← D.mul_assoc]
    rfl

private theorem lifted (b : Nat) (a x : K) (d : Nat) :
    frobPow b (term a x d) = term (frobPow b a) x (2^b*d) := by
  induction b with
  | zero => simp [frobPow]
  | succ b ih =>
    rw [frobPow,ih,termSquare,frobPow,Nat.pow_succ,Nat.mul_comm (2^b) 2,Nat.mul_assoc]

theorem step (b : Nat) (ps : List (K × K))
    (fixed : ∀ p ∈ ps, frobPow b p.2 = p.2) (d : Nat) :
    frobPow b (moment ps d) = moment ps (2^b*d) := by
  induction ps with
  | nil => exact frobZero b
  | cons p ps ih =>
    rw [moment,frobAdd,lifted,fixed p (by simp),ih (fun u hu => fixed u (by simp [hu])),moment]

theorem closure {b M : Nat} (hb : 0 < b) (ps : List (K × K))
    (fixed : ∀ p ∈ ps, frobPow b p.2 = p.2) (zeroth : moment ps 0 = 𝟎)
    (kept : ∀ d, d ≤ M → ¬2^b ∣ d → moment ps d = 𝟎) :
    ∀ d, d ≤ M → moment ps d = 𝟎 := by
  intro d hd
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hz : d = 0
    · rw [hz,zeroth]
    by_cases mult : 2^b ∣ d
    · have less := Nat.div_lt_self (by omega : 0 < d) (Nat.one_lt_two_pow (by omega : b ≠ 0))
      have hs := step b ps fixed (d/2^b)
      rw [Nat.mul_div_cancel' mult,ih _ less (by omega),frobZero] at hs
      exact hs.symm
    · exact kept d hd mult

private def remove (x : K) (p : K × K) : K × K := (p.1,p.2 ⊠ (p.1 ⊞ x))

private theorem reduced (x : K) (ps : List (K × K)) (d : Nat) :
    moment (ps.map (remove x)) d = moment ps (d+1) ⊞ (moment ps d ⊠ x) := by
  induction ps with
  | nil => simp [moment,zeroMul,D.zero_add]
  | cons p ps ih =>
    simp only [List.map_cons,moment,remove] at *
    rw [mulTerm, D.left_distrib, ih,addMul (term p.2 p.1 d),term]
    exact fourAdd _ _ _ _

private theorem tailZero (ps : List (K × K)) (h : ∀ p ∈ ps, p.2 = 𝟎) :
    moment ps 0 = 𝟎 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [moment,term,h p (by simp),D.zero_add]
    exact ih (fun q hq => h q (by simp [hq]))

/-- Vandermonde uniqueness by elimination. No determinant library or field
inversion is required. Multiply at each remaining point by (x - x₀). -/
theorem vandermonde (ps : List (K × K)) (distinct : (ps.map Prod.fst).Nodup)
    (zero : ∀ d, d < ps.length → moment ps d = 𝟎) : ∀ p ∈ ps, p.2 = 𝟎 := by
  generalize hl : ps.length = len at *
  induction len generalizing ps with
  | zero =>
    have : ps = [] := List.eq_nil_of_length_eq_zero hl
    simp [this]
  | succ n ih =>
    cases ps with
    | nil => simp at hl
    | cons a rest =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.map_cons,List.nodup_cons] at distinct
      have distinct₂ : ((rest.map (remove a.1)).map Prod.fst).Nodup := by
        simpa [List.map_map,Function.comp_def,remove] using distinct.2
      have next : ∀ d, d < n → moment (rest.map (remove a.1)) d = 𝟎 := by
        intro d hd
        have hu : moment ((a::rest).map (remove a.1)) d = 𝟎 := by
          rw [reduced,zero _ (by omega),zero _ (by omega),zeroMul,D.zero_add]
        rw [List.map_cons,moment] at hu
        simp only [remove,mulTerm,D.add_self] at hu
        rw [D.mul_comm,zeroMul,D.zero_add] at hu
        exact hu
      have recStep := ih (rest.map (remove a.1)) distinct₂ (by simp [hl]) next
      have tail : ∀ p ∈ rest, p.2 = 𝟎 := by
        intro p hp
        have h := recStep (remove a.1 p) (List.mem_map_of_mem hp)
        exact (D.mul_eq_zero p.2 (p.1 ⊞ a.1) h).resolve_right (by
          intro same
          have h' := congrArg (fun z => p.1 ⊞ z) same
          rw [← D.add_assoc,D.add_self,D.zero_add,addZero] at h'
          exact distinct.1 (List.mem_map.mpr ⟨p,hp,h'.symm⟩))
      have first := zero 0 (by omega)
      rw [moment,term,tailZero rest tail,addZero] at first
      intro p hp
      rcases List.mem_cons.mp hp with eq | inside
      · rw [eq,first]
      · exact tail p inside

/-- Detection of a nonempty support from the retained moments alone. -/
theorem detects {b h : Nat} (hb : b > 0) (hh : h > 0) (ps : List (K × K))
    (enough : ps.length ≤ h+b) (distinct : (ps.map Prod.fst).Nodup)
    (fixed : ∀ p ∈ ps, frobPow b p.2 = p.2)
    (active : ∃ p ∈ ps, p.2 ≠ 𝟎) (zeroth : moment ps 0 = 𝟎) :
    ∃ d, 1 ≤ d ∧ d ≤ h+b-1 ∧ ¬2^b ∣ d ∧ moment ps d ≠ 𝟎 := by
  by_cases hw : ∃ d, 1 ≤ d ∧ d ≤ h+b-1 ∧ ¬2^b ∣ d ∧ moment ps d ≠ 𝟎
  · exact hw
  have kept : ∀ d, d ≤ h+b-1 → ¬2^b ∣ d → moment ps d = 𝟎 := by
    intro d hd hn
    by_cases hd' : d = 0
    · rw [hd',zeroth]
    by_cases hz : moment ps d = 𝟎
    · exact hz
    · exact (hw ⟨d,by omega,hd,hn,hz⟩).elim
  have hall := closure hb ps fixed zeroth kept
  obtain ⟨p,hp,ha⟩ := active
  exact (ha (vandermonde ps distinct (fun d hd => hall d (by omega)) p hp)).elim

/-- The interface from graph and field construction to the kernel argument.
For each nonempty binary combination of the cycle basis, give its distinct
abscissas and column sums. A zero packed label implies zero in every retained
coordinate. Actual field existence and this representation are inputs. -/
theorem recover {L : Type} [E : Char2Domain L] {b k h : Nat}
    (hb : b > 0) (hh : h > 0) (size : k ≤ h)
    (g : Fin k → L)
    (present : ∀ u : Fin k → Bool, (∃ i, u i = true) →
      ∃ ps : List (K × K), ps.length ≤ h+b ∧ (ps.map Prod.fst).Nodup ∧
        (∀ p ∈ ps, frobPow b p.2 = p.2) ∧ (∃ p ∈ ps, p.2 ≠ 𝟎) ∧
        moment ps 0 = 𝟎 ∧ (binSum u g = E.zero →
          ∀ d, 1 ≤ d → d ≤ h+b-1 → ¬2^b ∣ d → moment ps d = 𝟎))
    (weights : Fin k → L)
    (checks : ∀ p : Fin h,
      sumFin (fun j => E.mul (weights j) (frobPow p.val (g j))) = E.zero) :
    ∀ j, weights j = E.zero := by
  apply erasure_unique_recovery_from_eulerian_nonvanishing size g _ weights checks
  intro u hg i
  cases hi : u i with
  | false => rfl
  | true =>
    obtain ⟨ps,len,uniq,fix,nonzero,total,packed⟩ := present u ⟨i,hi⟩
    obtain ⟨d,hd,hM,hn,witness⟩ := detects hb hh ps len uniq fix nonzero total
    exact (witness (packed hg d hd hM hn)).elim
end

structure Direction where
  orderedChords : Nat
  hexagons : Nat

/-- Per direction, project a hexagon onto the endpoint from the only chord
colour present and one other index. The projected pairs form an injection
into (n − orderedChords) × (n − 1). This lemma sums those capacities. -/
theorem aggregate (rows : List Direction) (n : Nat)
    (capacity : ∀ r ∈ rows, r.hexagons + r.orderedChords*(n-1) ≤ n*(n-1)) :
    (rows.map Direction.hexagons).sum + (rows.map Direction.orderedChords).sum*(n-1)
      ≤ rows.length*(n*(n-1)) := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    have front := capacity a (by simp)
    have rest := ih (fun r hr => capacity r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul]
    omega

theorem direction_bound (rows : List Direction) (n q : Nat) (hn : 2 ≤ n)
    (directions : rows.length = q+1)
    (chords : (rows.map Direction.orderedChords).sum = 3*(n*(n-1)))
    (hexes : (rows.map Direction.hexagons).sum = n*(n-1)*(n-2))
    (capacity : ∀ r ∈ rows, r.hexagons + r.orderedChords*(n-1) ≤ n*(n-1)) :
    4*n ≤ q+6 := by
  have h := aggregate rows n capacity
  rw [directions,chords,hexes,Nat.mul_comm 3, Nat.mul_assoc (n*(n-1)) 3,
    ← Nat.mul_add, Nat.mul_comm (q+1)] at h
  have hh := Nat.le_of_mul_le_mul_left h
    (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n-1))
  omega

example (n : Nat) (h : 4*n ≤ 16+6) : n ≤ 5 := by omega
end StorageConjectures.Moon05
