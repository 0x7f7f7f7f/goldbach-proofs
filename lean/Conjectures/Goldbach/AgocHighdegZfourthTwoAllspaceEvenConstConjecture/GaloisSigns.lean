import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Saturation
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.MixedPlaces
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticWaves

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from Separation in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Explicit units, their two real embeddings and one complex pair, and coordinates for the logarithmic lattice. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer

open Qrt2.Field

abbrev Expo := Multiplicative (ℤ × ℤ × ZMod 2)

def expo (a b : ℤ) (s : ZMod 2) : Expo := Multiplicative.ofAdd (a,b,s)

def grow := expo 1 0 0
def turn := expo 0 1 0
def flip := expo 0 0 1

theorem expo_mul (a b c d : ℤ) (s t : ZMod 2) :
    expo a b s * expo c d t = expo (a+c) (b+d) (s+t) := rfl

theorem expo_zero : expo 0 0 0 = 1 := rfl

theorem expo_inv (a b : ℤ) (s : ZMod 2) :
    (expo a b s)⁻¹ = expo (-a) (-b) (-s) := rfl

def fromPair (x y : Triple) (h : prod x y = one) : Oˣ :=
  Units.mkOfMulEqOne (ofTriple x) (ofTriple y) (by
    rw [←ofTriple_mul, h, ofTriple_one])

def growU : Oˣ := fromPair (1,1,1,1) (-1,1,0,0) (by decide)
def turnU : Oˣ := fromPair (1,1,0,0) (-1,1,-1,1) (by decide)
def parityU (s : ZMod 2) : Oˣ := if s = 0 then 1 else -1

theorem parityU_add (s t : ZMod 2) :
    parityU (s+t) = parityU s * parityU t := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases h s with rfl|rfl <;> rcases h t with rfl|rfl <;>
    simp [parityU, show (1 : ZMod 2)+1=0 by decide]

def unitMap : Expo →* Oˣ where
  toFun x := growU ^ x.toAdd.1 * turnU ^ x.toAdd.2.1 * parityU x.toAdd.2.2
  map_one' := by
    change growU ^ (0 : ℤ) * turnU ^ (0 : ℤ) * parityU 0 = 1
    simp [parityU]
  map_mul' := by
    intro x y
    rw [show (x*y).toAdd = x.toAdd + y.toAdd from rfl]
    simp only [Prod.fst_add, Prod.snd_add, zpow_add, parityU_add]
    ac_rfl

def unitVec (x : Expo) : Triple := coords.symm (unitMap x : O)

theorem unitVec_eval (x : Expo) : ofTriple (unitVec x) = (unitMap x : O) :=
  coords.apply_symm_apply _

theorem unitVec_mul (x y : Expo) : unitVec (x*y) = prod (unitVec x) (unitVec y) := by
  apply ofTriple_inj
  rw [unitVec_eval, ofTriple_mul, unitVec_eval, unitVec_eval, map_mul, Units.val_mul]

theorem unitVec_one : unitVec 1 = one := by
  apply ofTriple_inj
  rw [unitVec_eval, map_one, Units.val_one, ofTriple_one]

theorem unitVec_ne (x : Expo) : unitVec x ≠ 0 := by
  intro h
  have hp := unitVec_eval x
  rw [h, map_zero] at hp
  exact Units.ne_zero _ hp.symm

theorem unitVec_norm (x : Expo) : (normForm (unitVec x)).natAbs = 1 := by
  have h := congrArg (fun z => (normForm (unitVec z)).natAbs) (mul_inv_cancel x)
  rw [unitVec_mul, norm_prod, Int.natAbs_mul, unitVec_one, norm_one] at h
  exact Nat.eq_one_of_mul_eq_one_right h

theorem unitVec_grow : unitVec grow = (1,1,1,1) := by
  apply ofTriple_inj
  rw [unitVec_eval]
  change ((growU ^ (1:ℤ) * turnU ^ (0:ℤ) * parityU 0 : Oˣ) : O) = _
  simp only [parityU, ite_true, zpow_zero, mul_one, zpow_one]
  rfl

theorem unitVec_turn : unitVec turn = (1,1,0,0) := by
  apply ofTriple_inj
  rw [unitVec_eval]
  change ((growU ^ (0:ℤ) * turnU ^ (1:ℤ) * parityU 0 : Oˣ) : O) = _
  simp only [parityU, ite_true, zpow_zero, one_mul, mul_one, zpow_one]
  rfl

theorem unitVec_flip : unitVec flip = -one := by
  apply ofTriple_inj
  rw [unitVec_eval, map_neg, ofTriple_one]
  change ((growU ^ (0:ℤ) * turnU ^ (0:ℤ) * parityU 1 : Oˣ) : O) = _
  simp [parityU]

def place (t : ℝ) (g : Expo) (i : Axis) : ℝ := values t (unitVec g) i

def logPlace (t : ℝ) (g : Expo) (i : Axis) : ℝ := Real.log |place t g i|

structure Root (t : ℝ) : Prop where
  lo : 1 < t
  hi : t < 2
  cubic : t^4 = 2
  fineLo : 1189207/1000000 ≤ t
  fineHi : t ≤ 1189208/1000000

theorem root_exists : ∃ t, Root t := by
  let f := fun t : ℝ => t^4 - 2
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (1189207/1000000:ℝ) ≤ 1189208/1000000 by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc (f (1189207/1000000)) (f (1189208/1000000)) by norm_num [f])
  exact ⟨t,lt_of_lt_of_le (by norm_num) ht.1,lt_of_le_of_lt ht.2 (by norm_num),
    sub_eq_zero.mp he,ht.1,ht.2⟩

variable {t : ℝ}

theorem place_one (t : ℝ) (i : Axis) : place t 1 i = 1 := by
  rw [place, unitVec_one, places_one]

theorem Root.place_mul (h : Root t) (x y : Expo) (i : Axis) :
    place t (x*y) i = place t x i * place t y i := by
  rw [place, unitVec_mul, places_mul h.cubic]
  rfl

theorem Root.place_ne (h : Root t) (x : Expo) (i : Axis) : place t x i ≠ 0 := by
  have hm := h.place_mul x x⁻¹ i
  rw [mul_inv_cancel, place_one] at hm
  exact left_ne_zero_of_mul (hm.symm ▸ one_ne_zero)

theorem Root.place_sum (h : Root t) (x : Expo) :
    ∑ i, logPlace t x i = 0 := by
  have h₁ (i : Axis) := abs_pos.mpr (h.place_ne x i)
  have hm : ∏ i, |place t x i| = 1 := places_unit h.cubic (unitVec_norm x)
  unfold logPlace
  rw [←Real.log_prod (fun i _ => (h₁ i).ne'), hm, Real.log_one]

theorem Root.place_zpow (h : Root t) (x : Expo) (n : ℤ) (i : Axis) :
    place t (x^n) i = place t x i ^ n := by
  have hp (k : ℕ) : place t (x^k) i = place t x i ^ k := by
    induction k with
    | zero => rw [pow_zero,pow_zero,place_one]
    | succ k ih => rw [pow_succ,pow_succ,h.place_mul,ih]
  have hi (y : Expo) : place t y⁻¹ i = (place t y i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←h.place_mul, inv_mul_cancel, place_one]
  cases n with
  | ofNat k => simpa using hp k
  | negSucc k => simp [hi, hp]

theorem Root.log_mul (h : Root t) (x y : Expo) (i : Axis) :
    logPlace t (x*y) i = logPlace t x i + logPlace t y i := by
  unfold logPlace
  rw [h.place_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr (h.place_ne x i))
    (abs_ne_zero.mpr (h.place_ne y i))]

theorem Root.log_zpow (h : Root t) (x : Expo) (n : ℤ) (i : Axis) :
    logPlace t (x^n) i = n * logPlace t x i := by
  unfold logPlace
  rw [h.place_zpow, abs_zpow, Real.log_zpow]

end Qrt2.Fejer

end
end

section

/-! Signs of both unit generators and faithfulness of the exponent coordinates. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


variable {t : ℝ}

theorem expo_split (x : Expo) : ∃ (a b : ℤ) (s : ZMod 2), x = expo a b s :=
  ⟨x.toAdd.1, x.toAdd.2.1, x.toAdd.2.2, rfl⟩

theorem expo_pow (a b : ℤ) (s : ZMod 2) :
    expo a b s = grow^a * turn^b * expo 0 0 s := by
  apply Multiplicative.toAdd.injective
  simp [grow, turn, expo]

theorem unitVec_neg (x : Expo) : unitVec (flip * x) = -unitVec x := by
  rw [unitVec_mul, unitVec_flip]
  have h (y : Triple) : prod (-one) y = -y := by
    rcases y with ⟨a,b,c,d⟩
    simp [prod, one]
  exact h _

theorem place_flip (t : ℝ) (i : Axis) : |place t flip i| = 1 := by
  rw [place, unitVec_flip, places_neg,places_one,abs_one]

theorem Root.log_expo (h : Root t) (a b : ℤ) (s : ZMod 2) (i : Axis) :
    logPlace t (expo a b s) i =
      (a : ℝ)*logPlace t grow i + (b : ℝ)*logPlace t turn i := by
  have hs : logPlace t (expo 0 0 s) i = 0 := by
    have hor : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    rcases hor s with rfl|rfl
    · rw [logPlace, expo_zero, place_one, abs_one, Real.log_one]
    · change logPlace t flip i = 0
      rw [logPlace, place_flip, Real.log_one]
  rw [expo_pow, h.log_mul, hs, add_zero, h.log_mul, h.log_zpow, h.log_zpow]

theorem Root.place_prod (h : Root t) (x : Expo) :
    ∏ i, |place t x i| = 1 := places_unit h.cubic (unitVec_norm x)

lemma Root.sq_bounds (h : Root t) : (1189207/1000000 : ℝ)^2 ≤ t^2 ∧ t^2 ≤ (1189208/1000000 : ℝ)^2 := by
  exact ⟨pow_le_pow_left₀ (by norm_num) h.fineLo _,pow_le_pow_left₀ (by linarith [h.lo]) h.fineHi _⟩

lemma Root.cu_bounds (h : Root t) : (1189207/1000000 : ℝ)^3 ≤ t^3 ∧ t^3 ≤ (1189208/1000000 : ℝ)^3 := by
  exact ⟨pow_le_pow_left₀ (by norm_num) h.fineLo _,pow_le_pow_left₀ (by linarith [h.lo]) h.fineHi _⟩

theorem Root.grow0 (h : Root t) : 1 < place t grow 0 := by
  rw [place,unitVec_grow]
  norm_num [values,ev_def]
  linarith [h.fineLo,h.sq_bounds.1,h.cu_bounds.1]

theorem Root.turn0 (h : Root t) : 1 < place t turn 0 := by
  rw [place,unitVec_turn]
  norm_num [values,ev_def]
  linarith [h.fineLo,h.fineHi,h.sq_bounds.1,h.sq_bounds.2,h.cu_bounds.1,h.cu_bounds.2]

theorem Root.grow1 (h : Root t) : |place t grow 1| < 1 := by
  rw [place,unitVec_grow,abs_lt]
  norm_num [values,ev_def]
  constructor <;> linarith [h.fineLo,h.fineHi,h.sq_bounds.1,h.sq_bounds.2,h.cu_bounds.1,h.cu_bounds.2]

theorem Root.grow2 (h : Root t) : |place t grow 2| < 1 := by
  rw [place,unitVec_grow]
  change |Complex.normSq (imPlace t _)| < 1
  rw [abs_of_nonneg (Complex.normSq_nonneg _)]
  simp only [im_def,Complex.normSq_apply]
  push_cast
  let a := 1 - 1*t^2
  let b := 1*t - 1*t^3
  have ha : -69/100 < a ∧ a < 69/100 := by
    unfold a
    constructor <;> linarith [h.sq_bounds.1,h.sq_bounds.2]
  have hb : -69/100 < b ∧ b < 69/100 := by
    unfold b
    constructor <;> linarith [h.fineLo,h.fineHi,h.cu_bounds.1,h.cu_bounds.2]
  have hc : a*a+b*b < 1 := by nlinarith [mul_pos (sub_pos.mpr ha.1) (sub_pos.mpr ha.2),mul_pos (sub_pos.mpr hb.1) (sub_pos.mpr hb.2)]
  simpa [a,b] using hc

theorem Root.turn2 (h : Root t) : 1 < |place t turn 2| := by
  have hf : |place t turn 2| * |place t grow 2| = 1 := by
    have he : values t (unitVec grow) 2 = values t (-1,1,-1,1) 2 := by
      rw [unitVec_grow]
      change Complex.normSq (imPlace t _) = Complex.normSq (imPlace t _)
      simp only [im_def,Complex.normSq_apply]
      push_cast
      ring
    rw [place,place,he,unitVec_turn,← abs_mul,← places_mul h.cubic,
      (by decide : prod (1,1,0,0) (-1,1,-1,1) = one),places_one,abs_one]
  exact lt_of_mul_lt_mul_right (by rw [hf,one_mul];exact h.grow2) (abs_nonneg _)

theorem Root.log_grow0 (h : Root t) : 0 < logPlace t grow 0 := Real.log_pos (h.grow0.trans_le (le_abs_self _))

theorem Root.log_grow1 (h : Root t) : logPlace t grow 1 < 0 :=
  Real.log_neg (abs_pos.mpr (h.place_ne grow 1)) h.grow1

theorem Root.log_grow2 (h : Root t) : logPlace t grow 2 < 0 :=
  Real.log_neg (abs_pos.mpr (h.place_ne grow 2)) h.grow2

theorem Root.log_turn0 (h : Root t) : 0 < logPlace t turn 0 :=
  Real.log_pos (h.turn0.trans_le (le_abs_self _))

theorem Root.log_turn2 (h : Root t) : 0 < logPlace t turn 2 :=
  Real.log_pos h.turn2

theorem Root.det_pos (h : Root t) : 0 <
    logPlace t grow 0 * logPlace t turn 2 - logPlace t grow 2 * logPlace t turn 0 :=
  sub_pos.mpr ((mul_neg_of_neg_of_pos h.log_grow2 h.log_turn0).trans
    (mul_pos h.log_grow0 h.log_turn2))

theorem Root.unitVec_eq (h : Root t) (x : Expo) (he : unitVec x = one) : x = 1 := by
  obtain ⟨a,b,s,rfl⟩ := expo_split x
  have hz (i : Axis) :
      (a : ℝ)*logPlace t grow i + (b : ℝ)*logPlace t turn i = 0 := by
    rw [← h.log_expo a b s, logPlace, place, he, places_one, abs_one, Real.log_one]
  have hb : (b : ℝ) = 0 := by
    apply mul_left_cancel₀ h.det_pos.ne'
    rw [mul_zero]
    linear_combination (logPlace t grow 0) * hz 2 - (logPlace t grow 2) * hz 0
  have ha : (a : ℝ) = 0 := by
    apply mul_right_cancel₀ h.log_grow0.ne'
    simpa [hb] using hz 0
  obtain rfl := Int.cast_eq_zero.mp ha
  obtain rfl := Int.cast_eq_zero.mp hb
  have hor : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  rcases hor s with rfl|rfl
  · rfl
  · change unitVec flip = one at he
    rw [unitVec_flip] at he
    exact (show -one ≠ one by decide).elim he

theorem unitVec_inj : Function.Injective unitVec := by
  obtain ⟨t,h⟩ := root_exists
  intro x y he
  apply mul_right_cancel (b := y⁻¹)
  rw [mul_inv_cancel]
  apply h.unitVec_eq
  rw [unitVec_mul, he, ←unitVec_mul, mul_inv_cancel, unitVec_one]

theorem Root.places_inj (h : Root t) (i : Fin 2) :
    Function.Injective (realPlaces t i) := by
  apply ev_inj
  split
  · exact h.cubic
  · exact (show (-t)^4 = t^4 by ring).trans h.cubic

theorem Root.place_inj (h : Root t) (i : Fin 2) :
    Function.Injective (fun x => place t x i.castSucc) := by
  fin_cases i
  · exact (h.places_inj 0).comp unitVec_inj
  · exact (h.places_inj 1).comp unitVec_inj

end Qrt2.Fejer
end
end
