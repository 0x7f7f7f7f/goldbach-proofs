import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.EntropyBasics
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.FourierTools

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AgocHighdegZfourthTwoAllspaceEvenConstConjecture development.
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Explicit units, their mixed embeddings, and coordinates for the logarithmic lattice. -/

noncomputable section
open Finset Filter Quartic7.Rank
open scoped Classical BigOperators Topology
namespace Quartic7.Fejer

open Quartic7.Field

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

def fromPair (x y : Quad) (h : prod x y = one) : Oˣ :=
  Units.mkOfMulEqOne (ofQuad x) (ofQuad y) (by
    rw [←ofQuad_mul, h, ofQuad_one])

def growU : Oˣ := fromPair (13,8,5,3) (-1,-1,1,0) (by decide)
def turnU : Oˣ := fromPair (-1,1,1,0) (13,-8,5,-3) (by decide)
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

def unitVec (x : Expo) : Quad := coords.symm (unitMap x : O)

theorem unitVec_eval (x : Expo) : ofQuad (unitVec x) = (unitMap x : O) :=
  coords.apply_symm_apply _

theorem unitVec_mul (x y : Expo) : unitVec (x*y) = prod (unitVec x) (unitVec y) := by
  apply ofQuad_inj
  rw [unitVec_eval, ofQuad_mul, unitVec_eval, unitVec_eval, map_mul, Units.val_mul]

theorem unitVec_one : unitVec 1 = one := by
  apply ofQuad_inj
  rw [unitVec_eval, map_one, Units.val_one, ofQuad_one]

theorem unitVec_ne (x : Expo) : unitVec x ≠ 0 := by
  intro h
  have hp := unitVec_eval x
  rw [h, map_zero] at hp
  exact Units.ne_zero _ hp.symm

theorem unitVec_norm (x : Expo) : (normForm (unitVec x)).natAbs = 1 := by
  have h := congrArg (fun z => (normForm (unitVec z)).natAbs) (mul_inv_cancel x)
  rw [unitVec_mul, norm_prod, Int.natAbs_mul, unitVec_one, norm_one] at h
  exact Nat.eq_one_of_mul_eq_one_right h

theorem unitVec_grow : unitVec grow = (13,8,5,3) := by
  apply ofQuad_inj
  rw [unitVec_eval]
  change ((growU ^ (1:ℤ) * turnU ^ (0:ℤ) * parityU 0 : Oˣ) : O) = _
  simp only [parityU, ite_true, zpow_zero, mul_one, zpow_one]
  rfl

theorem unitVec_turn : unitVec turn = (-1,1,1,0) := by
  apply ofQuad_inj
  rw [unitVec_eval]
  change ((growU ^ (0:ℤ) * turnU ^ (1:ℤ) * parityU 0 : Oˣ) : O) = _
  simp only [parityU, ite_true, zpow_zero, one_mul, mul_one, zpow_one]
  rfl

theorem unitVec_flip : unitVec flip = -one := by
  apply ofQuad_inj
  rw [unitVec_eval, map_neg, ofQuad_one]
  change ((growU ^ (0:ℤ) * turnU ^ (0:ℤ) * parityU 1 : Oˣ) : O) = _
  simp [parityU]


def mixed (t : ℝ) (x : Quad) : Space :=
  (![ev t x, ev (-t) x], complexPlace t x)

def diag (t : ℝ) (g : Expo) : Space := mixed t (unitVec g)

def place (t : ℝ) (g : Expo) : Plane := axisValue (diag t g)

/-- Local logarithms weighted by local degree. -/
def logPlace (t : ℝ) (g : Expo) (i : Axis) : ℝ :=
  if i = 2 then Real.log (|place t g i|^2) else Real.log |place t g i|

structure Root (t : ℝ) : Prop where
  lo : 1 < t
  hi : t < 2
  quart : t^4 = 7

theorem root_exists : ∃ t, Root t := by
  obtain ⟨t,hl,hu,h⟩ := exists_root
  exact ⟨t,hl,hu,h⟩

variable {t : ℝ}

theorem places_one (t : ℝ) (i : Axis) : realPlaces t i one = 1 := by
  fin_cases i <;> simp [realPlaces, ev, one, evalQ_def]

theorem arch_one_unit (t : ℝ) (i : Axis) : arch t i one = 1 := by
  fin_cases i <;> simp [ev, one, evalQ_def,complexPlace]

theorem abs_mixed (t : ℝ) (x : Quad) (i : Axis) :
    |axisValue (mixed t x) i| = ‖arch t i x‖ := by
  fin_cases i <;> simp [axisValue,mixed]

theorem abs_place (t : ℝ) (g : Expo) (i : Axis) :
    |place t g i| = ‖arch t i (unitVec g)‖ := abs_mixed _ _ _

theorem Root.diag_mul (h : Root t) (x y : Expo) :
    diag t (x*y) = diag t x * diag t y := by
  have hn : (-t)^4=7 := by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),h.quart]
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [diag,mixed,unitVec_mul,ev_mul h.quart, ev_mul hn]
  exact (congrArg (complexPlace t) (unitVec_mul x y)).trans (complexPlace_mul h.quart _ _)

theorem diag_one (t : ℝ) : diag t 1 = 1 := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [diag,mixed,unitVec_one,ev,one,evalQ_def]
  simp [diag,mixed,unitVec_one,one,complexPlace,evalQ_def]

theorem place_one (t : ℝ) (i : Axis) : place t 1 i = 1 := by
  rw [place,diag_one,axisValue_one]

theorem Root.place_mul (h : Root t) (x y : Expo) (i : Axis) :
    place t (x*y) i = place t x i * place t y i := by
  rw [place,h.diag_mul,axisValue_mul]
  rfl

theorem Root.place_ne (h : Root t) (x : Expo) (i : Axis) : place t x i ≠ 0 := by
  have hm := h.place_mul x x⁻¹ i
  rw [mul_inv_cancel, place_one] at hm
  exact left_ne_zero_of_mul (hm.symm ▸ one_ne_zero)

theorem logPlace_eq (t : ℝ) (x : Expo) (i : Axis) :
    logPlace t x i = Real.log (|place t x i|^(mult i)) := by
  fin_cases i <;> norm_num [logPlace,mult]

theorem logPlace_mult (t : ℝ) (x : Expo) (i : Axis) :
    logPlace t x i = (mult i:ℝ) * Real.log |place t x i| := by
  rw [logPlace_eq,Real.log_pow]

theorem Root.place_sum (h : Root t) (x : Expo) :
    ∑ i, logPlace t x i = 0 := by
  have h₁ (i : Axis) := abs_pos.mpr (h.place_ne x i)
  have hm : ∏ i, |place t x i|^(mult i) = 1 := by
    simp only [abs_place]
    exact places_unit h.quart (unitVec_norm x)
  simp only [logPlace_eq]
  rw [←Real.log_prod (fun i _ => pow_ne_zero _ (h₁ i).ne'), hm, Real.log_one]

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
  simp only [logPlace_mult, h.place_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr (h.place_ne x i))
    (abs_ne_zero.mpr (h.place_ne y i)), mul_add]

theorem Root.log_zpow (h : Root t) (x : Expo) (n : ℤ) (i : Axis) :
    logPlace t (x^n) i = n * logPlace t x i := by
  rw [logPlace_mult,logPlace_mult,h.place_zpow, abs_zpow, Real.log_zpow,mul_left_comm]

theorem Root.log_div (h : Root t) (x : Expo) (i : Axis) :
    logPlace t x i / (mult i:ℝ) = Real.log |place t x i| := by
  have h₁ : (0:ℝ) < mult i := by exact_mod_cast mult_pos i
  rw [logPlace_mult, mul_div_cancel_left₀ _ h₁.ne']

end Quartic7.Fejer

end
end

section

/-! Signs of both unit generators and faithfulness of the exponent coordinates. -/

noncomputable section
open Finset Filter Quartic7.Rank
open scoped Classical BigOperators Topology
namespace Quartic7.Fejer


variable {t : ℝ}

theorem expo_split (x : Expo) : ∃ (a b : ℤ) (s : ZMod 2), x = expo a b s :=
  ⟨x.toAdd.1, x.toAdd.2.1, x.toAdd.2.2, rfl⟩

theorem expo_pow (a b : ℤ) (s : ZMod 2) :
    expo a b s = grow^a * turn^b * expo 0 0 s := by
  apply Multiplicative.toAdd.injective
  simp [grow, turn, expo]

theorem unitVec_neg (x : Expo) : unitVec (flip * x) = -unitVec x := by
  rw [unitVec_mul, unitVec_flip]
  have h (y : Quad) : prod (-one) y = -y := by
    rcases y with ⟨a,b,c,d⟩
    simp [prod, one]
  exact h _


theorem place_flip (t : ℝ) (i : Axis) : |place t flip i| = 1 := by
  rw [abs_place, unitVec_flip, map_neg, arch_one_unit]
  simp

theorem Root.log_expo (h : Root t) (a b : ℤ) (s : ZMod 2) (i : Axis) :
    logPlace t (expo a b s) i =
      (a : ℝ)*logPlace t grow i + (b : ℝ)*logPlace t turn i := by
  have hs : logPlace t (expo 0 0 s) i = 0 := by
    have hor : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    rcases hor s with rfl|rfl
    · rw [logPlace_mult, expo_zero, place_one, abs_one, Real.log_one,mul_zero]
    · change logPlace t flip i = 0
      rw [logPlace_mult, place_flip, Real.log_one,mul_zero]
  rw [expo_pow, h.log_mul, hs, add_zero, h.log_mul, h.log_zpow, h.log_zpow]



/- The two units are t²+t−1 and the inverse of its real conjugate.
The second contracts at the negative real embedding and the complex place. -/

theorem place_turn_zero (t : ℝ) : place t turn 0 = t^2+t-1 := by
  change ev t (unitVec turn) = _
  rw [unitVec_turn]
  norm_num [ev,evalQ_def]
  ring

theorem place_turn_one (t : ℝ) : place t turn 1 = t^2-t-1 := by
  change ev (-t) (unitVec turn) = _
  rw [unitVec_turn]
  norm_num [ev,evalQ_def]
  ring

theorem Root.turn0 (h : Root t) : 1 < place t turn 0 := by
  rw [place_turn_zero]
  nlinarith [h.lo]

theorem Root.grow0 (h : Root t) : 1 < place t grow 0 := by
  change 1 < ev t (unitVec grow)
  rw [unitVec_grow]
  norm_num [ev,evalQ_def]
  have hp : 0 < t := zero_lt_one.trans h.lo
  linarith [sq_nonneg t, pow_pos hp 3]

lemma Root.reflect_unit (h : Root t) (i : Axis) :
    arch t i (unitVec grow) * arch t i (reflect (unitVec turn)) = 1 := by
  rw [←arch_mul h.quart, unitVec_grow, unitVec_turn,
    show prod (13,8,5,3) (reflect (-1,1,1,0)) = one by decide, arch_one_unit]

lemma Root.grow_turn (h : Root t) (i : Axis) :
    |place t grow i| * |place t turn (if i=0 then 1 else if i=1 then 0 else 2)| = 1 := by
  have he := congrArg norm (h.reflect_unit i)
  rw [norm_mul] at he
  norm_num at he
  rw [abs_place,abs_place]
  refine Eq.trans ?_ he
  congr 1
  fin_cases i
  · simp [ev_reflect]
  · simp [ev_reflect]
  · change ‖complexPlace t (unitVec turn)‖ = ‖complexPlace t (reflect (unitVec turn))‖
    rw [unitVec_turn]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [reflect,complexPlace_re,complexPlace_im]
    push_cast
    ring

theorem Root.turn1_bounds (h : Root t) :
    -1 < place t turn 1 ∧ place t turn 1 < 1 := by
  apply abs_lt.mp
  have he : |place t grow 0| * |place t turn 1| = 1 := h.grow_turn 0
  have hp := h.grow0.trans_le (le_abs_self _)
  apply lt_of_mul_lt_mul_left _ (zero_lt_one.trans hp).le
  rwa [he,mul_one]

theorem Root.grow1 (h : Root t) : |place t grow 1| < 1 := by
  have he : |place t grow 1| * |place t turn 0| = 1 := h.grow_turn 1
  have hp := h.turn0.trans_le (le_abs_self _)
  apply lt_of_mul_lt_mul_right _ (zero_lt_one.trans hp).le
  rwa [he,one_mul]

theorem Root.turn_sq (h : Root t) : |place t turn 2|^2 = 8+3*t^2 := by
  rw [abs_place,arch_two,unitVec_turn,Complex.sq_norm,Complex.normSq_apply,
    complexPlace_re,complexPlace_im]
  norm_num
  linear_combination h.quart

theorem Root.turn2 (h : Root t) : 1 < |place t turn 2| := by
  nlinarith [h.turn_sq,abs_nonneg (place t turn 2),sq_nonneg t]

theorem Root.grow2 (h : Root t) : |place t grow 2| < 1 := by
  have he : |place t grow 2| * |place t turn 2| = 1 := h.grow_turn 2
  apply lt_of_mul_lt_mul_right _ (zero_lt_one.trans h.turn2).le
  rw [he,one_mul]
  exact h.turn2

theorem Root.expands (h : Root t) : Expands (diag t grow) 0 := by
  refine ⟨h.grow0.trans_le (le_abs_self _), ?_⟩
  rw [cut,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
  exact ⟨h.grow1,(le_abs_self _).trans_lt h.grow2⟩

theorem Root.log_grow0 (h : Root t) : 0 < logPlace t grow 0 := Real.log_pos h.expands.1

theorem Root.log_grow1 (h : Root t) : logPlace t grow 1 < 0 :=
  Real.log_neg (abs_pos.mpr (h.place_ne grow 1)) h.grow1

theorem Root.log_grow2 (h : Root t) : logPlace t grow 2 < 0 :=
  Real.log_neg (pow_pos (abs_pos.mpr (h.place_ne grow 2)) 2)
    (pow_lt_one₀ (abs_nonneg _) h.grow2 (by decide))

theorem Root.log_turn0 (h : Root t) : 0 < logPlace t turn 0 :=
  Real.log_pos (h.turn0.trans_le (le_abs_self _))

theorem Root.log_turn2 (h : Root t) : 0 < logPlace t turn 2 :=
  Real.log_pos (one_lt_pow₀ h.turn2 (by decide : (2:ℕ) ≠ 0))

theorem Root.det_pos (h : Root t) : 0 <
    logPlace t grow 0 * logPlace t turn 2 - logPlace t grow 2 * logPlace t turn 0 :=
  sub_pos.mpr ((mul_neg_of_neg_of_pos h.log_grow2 h.log_turn0).trans
    (mul_pos h.log_grow0 h.log_turn2))

theorem Root.unitVec_eq (h : Root t) (x : Expo) (he : unitVec x = one) : x = 1 := by
  obtain ⟨a,b,s,rfl⟩ := expo_split x
  have hz (i : Axis) :
      (a : ℝ)*logPlace t grow i + (b : ℝ)*logPlace t turn i = 0 := by
    rw [← h.log_expo a b s, logPlace_mult, abs_place, he, arch_one_unit]
    simp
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


theorem Root.arch_inj (h : Root t) (i : Axis) : Function.Injective (arch t i) := by
  intro x y he
  by_contra hne
  exact arch_ne h.quart (sub_ne_zero.mpr hne) i (by rw [map_sub,he,sub_self])

theorem Root.places_inj (h : Root t) (i : Axis) : Function.Injective (realPlaces t i) := by
  intro x y he
  fin_cases i
  · exact h.arch_inj 0 (congrArg (fun r : ℝ => (r:ℂ)) he)
  · exact h.arch_inj 1 (congrArg (fun r : ℝ => (r:ℂ)) he)
  · exact h.arch_inj 0 (congrArg (fun r : ℝ => (r:ℂ)) he)

theorem Root.place_inj (h : Root t) (i : RayAxis) :
    Function.Injective (fun x => (diag t x).1 i) := by
  fin_cases i
  · exact (h.places_inj 0).comp unitVec_inj
  · exact (h.places_inj 1).comp unitVec_inj

end Quartic7.Fejer

end
end
