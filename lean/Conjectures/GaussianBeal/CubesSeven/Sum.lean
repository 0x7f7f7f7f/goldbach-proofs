import Conjectures.GaussianBeal.CubesSeven.Split

noncomputable section
namespace CubesSeven
open Real SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

def spin {K : Type*} [Field K] (w : K) (j : Bool) := if j then w else -w-1

lemma spin_root {K : Type*} [Field K] {w : K} (hw : hex.Root w) (j : Bool) :
    hex.Root (spin w j) := by
  cases j
  · simp [Root,Shape.e,spin] at *
    linear_combination hw
  · exact hw

def turn {K : Type*} [Field K] (i : K) (j : Bool) := if j then i else -i

lemma turn_sq {K : Type*} [Field K] {i : K} (hi : i^2 = -1) (j : Bool) :
    (turn i j)^2 = -1 := by cases j <;> simp [turn,hi]

abbrev Ix := Bool × Bool

namespace Data
variable (s : Data)
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

def A (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :=
  s.lhs b (embG (turn i j.1) (turn_sq hi j.1)) (spin w j.2)

def B (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :=
  s.rhs b (embG (turn i j.1) (turn_sq hi j.1)) (spin w j.2)

lemma transport (σ : K →+* L) (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :
    let hi' : (σ i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
    σ (s.A b hi w j) = s.A b hi' (σ w) j ∧ σ (s.B b hi w j) = s.B b hi' (σ w) j := by
  obtain ⟨j,l⟩ := j
  cases b <;> cases j <;> cases l <;>
    simp [A,B,lhs,rhs,X,Y,Z,turn,spin,det,vel,Shape.e,embG_apply]

def level (b : Bool) : ℝ :=
  if b then log (gN (s.d^s.r) : ℝ)/2 - (s.k:ℝ)*(3*(log 3/2))
  else log (gN (s.e^s.r) : ℝ)/4

def price (b : Bool) (p : Nat.Primes) : ℝ :=
  0.2168 * (if b then ((gN (s.d^s.r)).factorization p.val : ℝ)/2 - correction s.k p.val
    else ((gN (s.e^s.r)).factorization p.val : ℝ)/4) - taxPN p.val

lemma price_sum (b : Bool) :
    HasPrimeSum (s.price b) (0.2168 * s.level b - (38/55 * log 2 + 19/55 * log 3)) := by
  have h3 : HasPrimeSum (fun p => hex.vd p.val) (log 3/2) :=
    HasPrimeSum.three.div_const 2
  have ht : HasPrimeSum (fun p => taxPN p.val) (38/55 * log 2 + 19/55 * log 3) :=
    ((HasPrimeSum.two.const_mul (38/55)).add (HasPrimeSum.three.const_mul (19/55))).congr
      (fun p => by simp [taxPN,mul_ite])
  cases b
  · exact (((HasPrimeSum.factorization (gN (s.e^s.r))).div_const 4).const_mul _).sub ht
  · exact ((((HasPrimeSum.factorization (gN (s.d^s.r))).div_const 2).sub
      ((h3.const_mul 3).const_mul s.k)).const_mul _).sub ht

variable {p : Nat.Primes} {i w : PadicAlgCl p.val}

private lemma both_weights (hi : i^2 = -1) (z : GaussianInt) (hz : z ≠ 0) (r : ℕ) :
    weight r (embG i hi z) + weight r (embG (-i) (by rw [neg_sq]; exact hi) z) =
      ((gN (z^r)).factorization p.val : ℝ) := by
  have a := exact_weight r (embG_ne_zero i hi hz)
  have b := exact_weight r (embG_ne_zero (-i) (by rw [neg_sq]; exact hi) hz)
  have h := a.mul b
  rw [← map_pow,← map_pow,embG_mul_conj] at h
  have v := OrderTriple.int_jet (p:=p.val) (X:=gN (z^r)) (Int.natAbs_natCast _)
    (gN_pos_iff.mpr (pow_ne_zero _ hz))
  rw [Int.cast_natCast] at v
  exact h.unique v.val

private lemma x_total (hi : i^2 = -1) (hw : hex.Root w) :
    padVal (s.X (embG i hi) w) + padVal (s.X (embG i hi) (-w-1)) =
      weight s.r (embG i hi s.e) := by
  obtain ⟨_,_,_,_,_,tot⟩ := s.split hi hw
  rw [s.X_flip]
  have eq : ∀ z : PadicAlgCl p.val, padVal ((-1:PadicAlgCl p.val)^s.k * z) = padVal z :=
    fun z => by simp [padVal,norm_mul]
  rw [eq]
  exact tot

def reward (b : Bool) (hi : i^2 = -1) (w : PadicAlgCl p.val) (j : Ix) :=
  0.2168*s.earning b (embG _ (turn_sq hi j.1)) (spin w j.2) - taxPN p.val

lemma total (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) :
    Fintype.card Ix * s.price b p ≤ ∑ j, s.reward b hi w j := by
  have card : (Fintype.card Ix : ℝ) = 4 := by norm_num [Ix]
  rw [card,Fintype.sum_prod_type]
  cases b
  · simp only [Fintype.sum_bool,reward,earning,price,turn,spin,Bool.false_eq_true,↓reduceIte]
    linarith only [s.x_total hi hw,s.x_total (by rw [neg_sq]; exact hi : (-i)^2 = -1) hw,
      both_weights hi s.e s.he0 s.r]
  · simp only [Fintype.sum_bool,reward,earning,price,turn,vy,Bool.false_eq_true,↓reduceIte]
    linarith only [both_weights hi s.d s.hd0 s.r]

abbrev J := Ix × Bool

def signedRoot (x : Ix → K) (j : J) := if j.2 then x j.1 else -x j.1

lemma signedRoot_sq (x : Ix → K) (j : J) :
    signedRoot x j ^ 2 = x j.1 ^ 2 := by unfold signedRoot; split <;> simp

lemma finite (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) (x y : Ix → PadicAlgCl p.val)
    (hx : ∀ j, x j ^ 2 = s.A b hi w j) (hy : ∀ j, y j ^ 2 = s.B b hi w j) :
    ∃ d : J → ℝ, (∀ j, LocalPN p w (signedRoot x j) (y j.1) (d j)) ∧
      Fintype.card J * s.price b p ≤ ∑ j, d j := by
  have pair (j : Ix) : ∃ g h, LocalPN p w (x j) (y j) g ∧ LocalPN p w (-(x j)) (y j) h ∧
      2*s.reward b hi w j ≤ g+h :=
    s.at_place hw b (turn_sq hi j.1) (spin_root hw j.2) (hx j) (hy j)
  choose g h hg hh gain using pair
  refine ⟨fun j => if j.2 then g j.1 else h j.1,?_,?_⟩
  · rintro ⟨j,t⟩
    cases t
    · exact hh j
    · exact hg j
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => gain j)
  rw [← Finset.mul_sum] at hs
  have ht := s.total hi hw b
  rw [show Fintype.card J = 2 * Fintype.card Ix by norm_num [J,Ix]]
  push_cast
  linarith

end Data
end CubesSeven
