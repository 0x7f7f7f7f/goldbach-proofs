import Conjectures.GaussianBeal.CubesFive.Split

noncomputable section
namespace CubesFive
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

def mass (b : Bool) (p : Nat.Primes) : ℝ :=
  if b then ((gN (s.d^s.r)).factorization p.val : ℝ)/2 - correction s.k p.val
  else ((gN (s.e^s.r)).factorization p.val : ℝ)/4

lemma mass_sum (b : Bool) : HasPrimeSum (s.mass b) (s.level b) := by
  have h3 : HasPrimeSum (fun p => hex.vd p.val) (log 3/2) :=
    HasPrimeSum.three.div_const 2
  cases b
  · exact (HasPrimeSum.factorization (gN (s.e^s.r))).div_const 4
  · exact ((HasPrimeSum.factorization (gN (s.d^s.r))).div_const 2).sub
      ((h3.const_mul 3).const_mul s.k)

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

def earn (b : Bool) (hi : i^2 = -1) (w : PadicAlgCl p.val) (j : Ix) :=
  s.earning b (embG _ (turn_sq hi j.1)) (spin w j.2)

lemma total (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) :
    ∑ j, s.earn b hi w j = 4 * s.mass b p := by
  rw [Fintype.sum_prod_type]
  cases b
  · simp only [Fintype.sum_bool,earn,earning,mass,turn,spin,Bool.false_eq_true,↓reduceIte]
    linarith only [s.x_total hi hw,s.x_total (by rw [neg_sq]; exact hi : (-i)^2 = -1) hw,
      both_weights hi s.e s.he0 s.r]
  · simp only [Fintype.sum_bool,earn,earning,mass,turn,vy,Bool.false_eq_true,↓reduceIte]
    linarith only [both_weights hi s.d s.hd0 s.r]

lemma total_whole (hi : i^2 = -1) :
    ∑ j : Ix, s.whole (embG _ (turn_sq hi j.1)) =
      4 * (s.mass true p + 2 * s.mass false p) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,whole,mass,turn,vy,Bool.false_eq_true,↓reduceIte]
  linarith only [both_weights hi s.d s.hd0 s.r, both_weights hi s.e s.he0 s.r]

def cost3 (x y : ℝ) := if s.k = 0 then x else y

def duty (u x y : ℝ) (p : Nat.Primes) :=
  (if p.val=2 then u else 0) + (if p.val=3 then s.cost3 x y else 0)

lemma duty_sum (u x y : ℝ) : HasPrimeSum (s.duty u x y) (u*log 2+s.cost3 x y*log 3) :=
  (HasPrimeSum.single Nat.prime_two u).add (HasPrimeSum.single Nat.prime_three (s.cost3 x y))

lemma duty_le {p : Nat.Primes} (u x y t : ℝ) (hy : y ≤ x)
    (h : p.val=3 → s.k=1 → 0<t) :
    (if p.val=2 then u else 0) + (if p.val=3 then if t=0 then x else y else 0) ≤
      s.duty u x y p := by
  unfold duty cost3
  apply add_le_add le_rfl
  by_cases hp : p.val = 3
  · rw [if_pos hp, if_pos hp]
    by_cases hk : s.k=0
    · rw [if_pos hk]; split <;> linarith
    · rw [if_neg hk,if_neg (h hp (by have := s.hk; omega)).ne']
  simp [hp]

def price2 (b : Bool) (p : Nat.Primes) :=
  0.08335*((s.mass true p + 2*s.mass false p) - s.mass b p) -
    0.13752*s.mass b p - s.duty 0.241 0.1963 0.105 p

def price4 (b : Bool) (p : Nat.Primes) :=
  0.02866*s.mass b p - s.duty 0.579 0.1843 0.110 p

lemma price2_sum (b : Bool) : HasPrimeSum (s.price2 b)
    (0.08335*((s.level true + 2*s.level false) - s.level b) -
      0.13752*s.level b - (0.241*log 2 + s.cost3 0.1963 0.105*log 3)) :=
  (((((s.mass_sum true).add ((s.mass_sum false).const_mul 2)).sub (s.mass_sum b)).const_mul
    0.08335).sub ((s.mass_sum b).const_mul 0.13752)).sub (s.duty_sum _ _ _)

lemma price4_sum (b : Bool) : HasPrimeSum (s.price4 b)
    (0.02866*s.level b - (0.579*log 2 + s.cost3 0.1843 0.110*log 3)) :=
  ((s.mass_sum b).const_mul 0.02866).sub (s.duty_sum _ _ _)

end Data
end CubesFive
