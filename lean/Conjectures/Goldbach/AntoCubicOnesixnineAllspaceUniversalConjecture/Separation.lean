import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FieldSupply
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.EntropyBasics
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FourierTools

section

/-! Explicit units, their three real embeddings, and coordinates for the logarithmic lattice. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Cubic169.Field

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

def growU : Oˣ := fromPair (1,1,0) (2,2,-1) (by decide)
def turnU : Oˣ := fromPair (0,1,0) (-4,-1,1) (by decide)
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

theorem unitVec_grow : unitVec grow = (1,1,0) := by
  apply ofTriple_inj
  rw [unitVec_eval]
  change ((growU ^ (1:ℤ) * turnU ^ (0:ℤ) * parityU 0 : Oˣ) : O) = _
  simp only [parityU, ite_true, zpow_zero, mul_one, zpow_one]
  rfl

theorem unitVec_turn : unitVec turn = (0,1,0) := by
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

def place (t : ℝ) (g : Expo) (i : Axis) : ℝ := realPlaces t i (unitVec g)

def logPlace (t : ℝ) (g : Expo) (i : Axis) : ℝ := Real.log |place t g i|

structure Root (t : ℝ) : Prop where
  lo : 2 < t
  hi : t < 3
  cubic : t^3 = t^2+4*t+1

theorem root_exists : ∃ t, Root t := by
  obtain ⟨t,hl,hu,h⟩ := exists_root
  exact ⟨t,hl,hu,h⟩

variable {t : ℝ}

theorem places_one (t : ℝ) (i : Axis) : realPlaces t i one = 1 := by
  fin_cases i <;> norm_num [realPlaces, ev, one, rotation, rotate]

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

end Cubic169.Fejer

end
end

section

/-! Signs of both unit generators and faithfulness of the exponent coordinates. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer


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
    rcases y with ⟨a,b,c⟩
    simp [prod, one]
  exact h _

theorem place_flip (t : ℝ) (i : Axis) : place t flip i = -1 := by
  rw [place, unitVec_flip, map_neg, places_one]

theorem Root.log_expo (h : Root t) (a b : ℤ) (s : ZMod 2) (i : Axis) :
    logPlace t (expo a b s) i =
      (a : ℝ)*logPlace t grow i + (b : ℝ)*logPlace t turn i := by
  have hs : logPlace t (expo 0 0 s) i = 0 := by
    have hor : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    rcases hor s with rfl|rfl
    · rw [logPlace, expo_zero, place_one, abs_one, Real.log_one]
    · change logPlace t flip i = 0
      rw [logPlace, place_flip, abs_neg, abs_one, Real.log_one]
  rw [expo_pow, h.log_mul, hs, add_zero, h.log_mul, h.log_zpow, h.log_zpow]

theorem Root.place_prod (h : Root t) (x : Expo) :
    ∏ i, |place t x i| = 1 := places_unit h.cubic (unitVec_norm x)

theorem place_turn_zero (t : ℝ) : place t turn 0 = t := by
  rw [place, unitVec_turn]
  norm_num [realPlaces, ev]

theorem place_grow (t : ℝ) (i : Axis) : place t grow i = 1 + place t turn i := by
  have hw : unitVec grow = one + unitVec turn := by
    rw [unitVec_grow, unitVec_turn]
    decide
  rw [place, hw, map_add, places_one]
  rfl

theorem Root.turn0 (h : Root t) : 1 < place t turn 0 := by
  rw [place_turn_zero]
  linarith [h.lo]

theorem Root.grow0 (h : Root t) : 1 < place t grow 0 := by
  rw [place_grow, place_turn_zero]
  linarith [h.lo]

theorem Root.turn_one (h : Root t) : (t+1)*place t turn 1 = -1 := by
  rw [place, unitVec_turn]
  norm_num [realPlaces, ev, rotation, rotate]
  linear_combination h.cubic

theorem Root.turn_two (h : Root t) : t*place t turn 2 = -(t+1) := by
  rw [place, unitVec_turn]
  norm_num [realPlaces, ev, rotation, rotate]
  linear_combination -h.cubic

theorem Root.turn1_bounds (h : Root t) :
    -1 < place t turn 1 ∧ place t turn 1 < 0 := by
  have hp : 0 < t+1 := by linarith [h.lo]
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    rw [h.turn_one]
    linarith [h.lo]
  · apply lt_of_mul_lt_mul_left _ hp.le
    rw [h.turn_one, mul_zero]
    norm_num

theorem Root.turn2_bounds (h : Root t) :
    -2 < place t turn 2 ∧ place t turn 2 < -1 := by
  have hp : 0 < t := by linarith [h.lo]
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    rw [h.turn_two]
    linarith [h.lo]
  · apply lt_of_mul_lt_mul_left _ hp.le
    rw [h.turn_two]
    linarith

theorem Root.grow1 (h : Root t) : |place t grow 1| < 1 := by
  rw [place_grow, abs_lt]
  constructor <;> linarith [h.turn1_bounds.1, h.turn1_bounds.2]

theorem Root.grow2 (h : Root t) : |place t grow 2| < 1 := by
  rw [place_grow, abs_lt]
  constructor <;> linarith [h.turn2_bounds.1, h.turn2_bounds.2]

theorem Root.turn2 (h : Root t) : 1 < |place t turn 2| := by
  rw [abs_of_neg (by linarith [h.turn2_bounds.2] : place t turn 2 < 0)]
  linarith [h.turn2_bounds.2]

theorem Root.expands (h : Root t) : Expands (place t grow) 0 := by
  refine ⟨h.grow0.trans_le (le_abs_self _), fun j hj => ?_⟩
  fin_cases j
  · exact (hj rfl).elim
  · exact h.grow1
  · exact h.grow2

theorem Root.log_grow0 (h : Root t) : 0 < logPlace t grow 0 := Real.log_pos h.expands.1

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

theorem Root.places_inj (h : Root t) (i : Axis) :
    Function.Injective (realPlaces t i) := by
  intro x y he
  by_contra hne
  have hp := places_separate h.cubic hne
  have h0 : ∏ j, |realPlaces t j x - realPlaces t j y| = 0 := by
    exact prod_eq_zero (mem_univ i) (by rw [he, sub_self, abs_zero])
  linarith

theorem Root.place_inj (h : Root t) (i : Axis) :
    Function.Injective (fun x => place t x i) :=
  (h.places_inj i).comp unitVec_inj

theorem Root.place_one_inj (h : Root t) (x : Expo) (i : Axis) :
    place t x i = 1 → x = 1 :=
  fun hx => h.place_inj i (hx.trans (place_one t i).symm)

end Cubic169.Fejer

end
end

section

/-! Real logarithmic coordinates and integer rounding in the cubic unit lattice. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer


def step (t : ℝ) := logPlace t grow 0

def slope (t : ℝ) := logPlace t turn 0 / step t

def cross (t : ℝ) (i : Axis) := logPlace t turn i - slope t * logPlace t grow i

def depth (t : ℝ) := cross t 2

def grade (t : ℝ) := (-step t / 2 - logPlace t grow 2) / depth t

def line (t k j : ℝ) (i : Axis) := k * logPlace t grow i + j * cross t i

def slack (t : ℝ) := ∑ i : Axis, (|logPlace t grow i| + |cross t i|)

def factor (t : ℝ) := Real.exp (slack t)

def nearUnit (t k j : ℝ) : Expo := expo ⌊k-slope t * (⌊j⌋ : ℤ)⌋ ⌊j⌋ 0

def fitter (t : ℝ) (a : Space) : Expo :=
  let k := a 0 / step t
  let j := (a 2 - k * logPlace t grow 2) / depth t
  nearUnit t k j

variable {t : ℝ}

theorem slack_nonneg (t : ℝ) : 0 ≤ slack t := sum_nonneg fun i _ => by positivity

theorem factor_pos (t : ℝ) : 0 < factor t := Real.exp_pos _

theorem factor_ge (t : ℝ) : 1 ≤ factor t := Real.one_le_exp_iff.mpr (slack_nonneg _)

theorem Root.step_pos (h : Root t) : 0 < step t := h.log_grow0

theorem Root.slope_pos (h : Root t) : 0 < slope t := div_pos h.log_turn0 h.step_pos

theorem Root.depth_pos (h : Root t) : 0 < depth t :=
  sub_pos.mpr ((mul_neg_of_pos_of_neg h.slope_pos h.log_grow2).trans h.log_turn2)

theorem Root.cross_zero (h : Root t) : cross t 0 = 0 := by
  rw [cross, slope, show logPlace t grow 0 = step t from rfl, div_mul_cancel₀ _ h.step_pos.ne',
    sub_self]

theorem Root.line_zero (h : Root t) (k j : ℝ) : line t k j 0 = k * step t := by
  rw [line, h.cross_zero, mul_zero, add_zero]
  rfl

theorem line_two (t k j : ℝ) : line t k j 2 = k * logPlace t grow 2 + j * depth t := rfl

theorem Root.line_sum (h : Root t) (k j : ℝ) : ∑ i, line t k j i = 0 := by
  simp only [line, cross, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.place_sum, mul_zero,
    sub_self, add_zero]

theorem Root.round_est (h : Root t) {a b : ℤ} {k j : ℝ}
    (h₁ : |(a : ℝ) + (b : ℝ) * slope t - k| ≤ 1)
    (h₂ : |(b : ℝ)-j| ≤ 1) (s : ZMod 2) (i : Axis) :
    |logPlace t (expo a b s) i - line t k j i| ≤ slack t := by
  rw [h.log_expo]
  have he : (a : ℝ)*logPlace t grow i + (b : ℝ)*logPlace t turn i - line t k j i =
      ((a:ℝ)+(b:ℝ)*slope t-k) * logPlace t grow i + ((b:ℝ)-j)*cross t i := by
    unfold line cross
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₃ := add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg (logPlace t grow i)))
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg (cross t i)))
  rw [one_mul, one_mul] at h₃
  apply h₃.trans
  exact single_le_sum (f := fun i => |logPlace t grow i| + |cross t i|)
    (fun _ _ => by positivity) (mem_univ i)

theorem Root.nearUnit_est (h : Root t) (k j : ℝ) (i : Axis) :
    |logPlace t (nearUnit t k j) i - line t k j i| ≤ slack t := by
  apply h.round_est
  · apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (k-slope t*(⌊j⌋:ℤ)),
      Int.lt_floor_add_one (k-slope t*(⌊j⌋:ℤ))]
  · exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one j], by linarith [Int.floor_le j]⟩

theorem Root.fitter_est (h : Root t) (a : Space) (ha : ∑ i, a i = 0) (i : Axis) :
    |logPlace t (fitter t a) i - a i| ≤ slack t := by
  let k := a 0 / step t
  let j := (a 2-k*logPlace t grow 2) / depth t
  have h0 : line t k j 0 = a 0 := by
    rw [h.line_zero]
    exact div_mul_cancel₀ _ h.step_pos.ne'
  have h2 : line t k j 2 = a 2 := by
    rw [line_two]
    unfold j
    rw [div_mul_cancel₀ _ h.depth_pos.ne', add_sub_cancel]
  have hl : line t k j = a := by
    have hs := h.line_sum k j
    rw [Fin.sum_univ_three] at hs ha
    funext m
    fin_cases m
    · exact h0
    · change line t k j 1 = a 1
      linarith
    · exact h2
  have hx := h.nearUnit_est k j i
  rw [hl] at hx
  exact hx

theorem Root.fitter_bound (h : Root t) (a : Space) (ha : ∑ i, a i = 0) (i : Axis) :
    |place t (fitter t a) i| ≤ factor t * Real.exp (a i) := by
  rw [factor, ←Real.exp_add]
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (h.place_ne _ _))).mp
  exact sub_le_iff_le_add.mp (abs_le.mp (h.fitter_est a ha i)).2

def balanced (t : ℝ) (n : ℕ) : Expo := fitter t (axisBox 0 (span (step t) n))

theorem Root.balanced_bound (h : Root t) (n : ℕ) (j : Axis) :
    (mesh (step t) n : ℝ) * |place t (balanced t n) j| ≤
       factor t * (if j = 0 then |place t grow 0| ^ (n-1) else 1) := by
  have ht : Real.exp (step t) = |place t grow 0| :=
    Real.exp_log (abs_pos.mpr (h.place_ne _ _))
  have he := mesh_balance (i := 0) (n := n) (a := place t (balanced t n))
    h.step_pos.le (factor_pos t).le (h.fitter_bound _ (axisBox_sum _ _)) j
  rw [ht] at he
  exact he

theorem Root.balanced_upper (h : Root t) (n : ℕ) :
    (mesh (step t) n : ℝ) * |place t (balanced t n) 0| ≤
       factor t * Real.exp (n * step t) := by
  have he := h.balanced_bound n 0
  rw [ite_eq_left rfl] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (factor_pos _).le
  rw [←Real.exp_log (abs_pos.mpr (h.place_ne grow 0)), ←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le n 1) h.step_pos.le)


variable {X : Type} [AddCommGroup X] [TopologicalSpace X] {M : Model Expo X}

theorem Root.cover (h : Root t) (hc : M.α = place t) : Cover M (factor t) := by
  intro a ha
  rw [hc]
  exact ⟨_, h.fitter_bound a ha⟩
end Cubic169.Fejer

end
end

section

/-! Integer coordinates for the elongated region of logarithmic units. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer


abbrev Site := ℤ × ℤ × ZMod 2

def alongCut (t : ℝ) (k : ℤ) := ⌊(k : ℝ) * grade t⌋

def acrossCut (t : ℝ) (b : ℤ) := ⌊(b : ℝ) * slope t⌋

def atSite (t : ℝ) (k j : ℤ) (s : ZMod 2) : Expo :=
  let b := j + alongCut t k
  expo (k - acrossCut t b) b s

def shear (t : ℝ) : Site ≃ Expo where
  toFun x := atSite t x.1 x.2.1 x.2.2
  invFun u :=
    let b := u.toAdd.2.1
    let k := u.toAdd.1 + acrossCut t b
    (k, b - alongCut t k, u.toAdd.2.2)
  left_inv := by
    rintro ⟨k,j,s⟩
    simp [atSite, expo]
  right_inv := by
    intro x
    obtain ⟨a,b,s,rfl⟩ := expo_split x
    simp [atSite, expo]

theorem shear_apply (t : ℝ) (k j : ℤ) (s : ZMod 2) :
    shear t (k,j,s) = atSite t k j s := rfl

theorem atSite_neg (t : ℝ) (k j : ℤ) (s : ZMod 2) :
    atSite t k j (1+s) = flip * atSite t k j s := by
  simp [atSite, flip, expo_mul]

theorem atSite_inj (t : ℝ) : Function.Injective (fun x : Site => atSite t x.1 x.2.1 x.2.2) :=
  (shear t).injective

variable {t : ℝ}

theorem Root.site_est (h : Root t) (k j : ℤ) (s : ZMod 2) (i : Axis) :
    |logPlace t (atSite t k j s) i -
        line t k (j + (k : ℝ)*grade t) i| ≤ slack t := by
  unfold atSite
  apply h.round_est
  · set b := j + alongCut t k
    unfold acrossCut
    push_cast
    exact abs_le.mpr ⟨by linarith [Int.floor_le ((b:ℝ)*slope t)],
      by linarith [Int.lt_floor_add_one ((b:ℝ)*slope t)]⟩
  · unfold alongCut
    push_cast
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((k:ℝ)*grade t)],
      by linarith [Int.floor_le ((k:ℝ)*grade t)]⟩

theorem Root.line_cross (h : Root t) (k j : ℝ) :
    line t k (j + k*grade t) 2 = -k*step t/2 + j*depth t := by
  rw [line_two, add_mul, mul_assoc k, grade,
    div_mul_cancel₀ _ h.depth_pos.ne']
  ring

theorem Root.line_other (h : Root t) (k j : ℝ) :
    line t k (j + k*grade t) 1 = -k*step t/2 - j*depth t := by
  have hx := h.line_sum k (j+k*grade t)
  rw [Fin.sum_univ_three, h.line_zero, h.line_cross] at hx
  linarith

theorem Root.site_first (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |logPlace t (atSite t k j s) 0 - k*step t| ≤ slack t := by
  have ht := h.site_est k j s 0
  rw [h.line_zero] at ht
  exact ht

theorem Root.site_second (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |logPlace t (atSite t k j s) 1 - (-k*step t/2 - j*depth t)| ≤ slack t := by
  have ht := h.site_est k j s 1
  rw [h.line_other] at ht
  exact ht

theorem Root.site_third (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |logPlace t (atSite t k j s) 2 - (-k*step t/2 + j*depth t)| ≤ slack t := by
  have ht := h.site_est k j s 2
  rw [h.line_cross] at ht
  exact ht

theorem Root.site_upper (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |place t (atSite t k j s) 0| ≤ factor t * Real.exp (k*step t) := by
  rw [factor, ←Real.exp_add]
  exact (Real.log_le_iff_le_exp (abs_pos.mpr (h.place_ne _ _))).mp
    (sub_le_iff_le_add.mp (abs_le.mp (h.site_first k j s)).2)

theorem Root.site_lower (h : Root t) (k j : ℤ) (s : ZMod 2) :
    Real.exp (k*step t) ≤ factor t * |place t (atSite t k j s) 0| := by
  apply (Real.le_log_iff_exp_le
    (mul_pos (factor_pos _) (abs_pos.mpr (h.place_ne _ _)))).mp
  rw [Real.log_mul (factor_pos _).ne' (abs_ne_zero.mpr (h.place_ne _ _)), factor, Real.log_exp]
  have ht := (abs_le.mp (h.site_first k j s)).1
  unfold logPlace at ht
  linarith

theorem Root.site_ceiling (h : Root t) (k j : ℤ) (s : ZMod 2) {r w : ℝ}
    (h₁ : -2*r ≤ (k:ℝ)*step t) (h₂ : (k:ℝ)*step t ≤ r)
    (h₃ : |(j:ℝ)*depth t| ≤ w) (i : Axis) :
    logPlace t (atSite t k j s) i ≤ r + w + slack t := by
  have hw := (abs_nonneg _).trans h₃
  obtain ⟨ha,hb⟩ := abs_le.mp h₃
  fin_cases i
  · change logPlace t (atSite t k j s) 0 ≤ _
    linarith [(abs_le.mp (h.site_first k j s)).2]
  · change logPlace t (atSite t k j s) 1 ≤ _
    linarith [(abs_le.mp (h.site_second k j s)).2]
  · change logPlace t (atSite t k j s) 2 ≤ _
    linarith [(abs_le.mp (h.site_third k j s)).2]

theorem Root.site_shift_k (h : Root t) (x : Expo) {p q : Site}
    (he : shear t q = x * shear t p) :
    |(q.1 : ℝ) - (p.1 : ℝ)| * step t ≤ 2 * slack t + |logPlace t x 0| := by
  have h₁ := abs_le.mp (h.site_first p.1 p.2.1 p.2.2)
  have h₂ := abs_le.mp (h.site_first q.1 q.2.1 q.2.2)
  change -slack t ≤ logPlace t (shear t q) 0 - q.1 * step t ∧
    logPlace t (shear t q) 0 - q.1 * step t ≤ slack t at h₂
  change -slack t ≤ logPlace t (shear t p) 0 - p.1 * step t ∧
    logPlace t (shear t p) 0 - p.1 * step t ≤ slack t at h₁
  rw [he, h.log_mul] at h₂
  rw [←abs_of_pos h.step_pos, ←abs_mul, abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,le_abs_self (logPlace t x 0),
    neg_le_abs (logPlace t x 0)]

theorem Root.site_shift_j (h : Root t) (x : Expo) {p q : Site}
    (he : shear t q = x * shear t p) :
    |(q.2.1 : ℝ) - (p.2.1 : ℝ)| * depth t ≤
       3 * slack t + |logPlace t x 2| + |logPlace t x 0| / 2 := by
  have hk := h.site_shift_k x he
  rw [←abs_of_pos h.step_pos, ←abs_mul, abs_le] at hk
  have h₁ := abs_le.mp (h.site_third p.1 p.2.1 p.2.2)
  have h₂ := abs_le.mp (h.site_third q.1 q.2.1 q.2.2)
  change -slack t ≤ logPlace t (shear t q) 2 - (-q.1 * step t/2 + q.2.1 * depth t) ∧
    logPlace t (shear t q) 2 - (-q.1 * step t/2 + q.2.1 * depth t) ≤ slack t at h₂
  change -slack t ≤ logPlace t (shear t p) 2 - (-p.1 * step t/2 + p.2.1 * depth t) ∧
    logPlace t (shear t p) 2 - (-p.1 * step t/2 + p.2.1 * depth t) ≤ slack t at h₁
  rw [he, h.log_mul] at h₂
  rw [←abs_of_pos h.depth_pos, ←abs_mul, abs_le]
  constructor <;> linarith only [hk.1,hk.2,h₁.1,h₁.2,h₂.1,h₂.2,
    le_abs_self (logPlace t x 2),neg_le_abs (logPlace t x 2)]

theorem Root.site_shift (h : Root t) (x : Expo) :
    ∃ C : ℕ, ∀ p q, shear t q = x * shear t p →
      |q.1 - p.1| ≤ (C : ℤ) ∧ |q.2.1 - p.2.1| ≤ (C : ℤ) := by
  let K := (2*slack t+|logPlace t x 0|) / step t
  let J := (3*slack t+|logPlace t x 2|+|logPlace t x 0|/2) / depth t
  obtain ⟨C,hC⟩ := exists_nat_gt (max K J)
  refine ⟨C, fun p q he => ⟨?_,?_⟩⟩
  · have hk := (le_div_iff₀ h.step_pos).mpr (h.site_shift_k x he)
    have h' := hk.trans ((le_max_left K J).trans hC.le)
    exact_mod_cast h'
  · have hj := (le_div_iff₀ h.depth_pos).mpr (h.site_shift_j x he)
    have h' := hj.trans ((le_max_right K J).trans hC.le)
    exact_mod_cast h'

end Cubic169.Fejer

end
end

section

/-! A finite pool of units, with exact integer parameters and uniform archimedean bounds. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer


def slab (A B : ℝ) : Finset ℤ := Icc (-⌊A⌋) ⌊B⌋

theorem mem_slab {A B : ℝ} {j : ℤ} : j ∈ slab A B ↔ -A ≤ (j:ℝ) ∧ (j:ℝ) ≤ B := by
  rw [slab, mem_Icc, neg_le, Int.le_floor, Int.cast_neg, neg_le, Int.le_floor]

theorem slab_pos {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 < (slab A B).card :=
  card_pos.mpr ⟨0, mem_slab.mpr (by simpa using And.intro (neg_nonpos.mpr hA) hB)⟩

theorem slab_error {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |((slab A B).card : ℝ) - (A+B)| ≤ 1 := by
  have ha := Int.floor_nonneg.mpr hA
  have hb := Int.floor_nonneg.mpr hB
  have ht : ((slab A B).card : ℤ) = ⌊B⌋ + 1 - -⌊A⌋ := by
    rw [slab, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  have hv := congrArg (fun x : ℤ => (x:ℝ)) ht
  push_cast at hv
  rw [hv]
  apply abs_le.mpr
  constructor <;> linarith [Int.floor_le A, Int.floor_le B, Int.lt_floor_add_one A,
    Int.lt_floor_add_one B]

def regular (η : ℝ) := 0 < η ∧ 5*η < 1

def logSize (T : ℕ) := 3 * Real.log T

def arm (η : ℝ) (T : ℕ) := (1 - 5*η) * Real.log T

def breadth (η : ℝ) (T : ℕ) := η * Real.log T

def rows (t η : ℝ) (T : ℕ) : Finset ℤ :=
  slab (2 * arm η T / step t) (arm η T / step t)

def lanes (t η : ℝ) (T : ℕ) : Finset ℤ :=
  slab (breadth η T / depth t) (breadth η T / depth t)

def region (t : ℝ) (K J : Finset ℤ) : Finset Expo :=
  (K ×ˢ J ×ˢ (univ : Finset (ZMod 2))).map (shear t).toEmbedding

def pool (t η : ℝ) (T : ℕ) : Finset Expo := region t (rows t η T) (lanes t η T)

variable {t η : ℝ} {T : ℕ} {K J : Finset ℤ} {u : Expo}

theorem logSize_lim : Tendsto logSize atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<3)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem logSize_pos (hT : 2 ≤ T) : 0 < logSize T :=
  mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (show 1 < T by omega)))

theorem logSize_pow (T : ℕ) : logSize T = Real.log ((T:ℝ)^3) := by
  rw [logSize, Real.log_pow]
  norm_num

theorem regular.arm_nonneg (hη : regular η) (hT : 2 ≤ T) : 0 ≤ arm η T :=
  mul_nonneg (sub_nonneg.mpr hη.2.le) (Real.log_nonneg (by exact_mod_cast hT.trans' (by decide)))

theorem regular.breadth_nonneg (hη : regular η) (hT : 2 ≤ T) : 0 ≤ breadth η T :=
  mul_nonneg hη.1.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))

theorem mem_region : u ∈ region t K J ↔
    ((shear t).symm u).1 ∈ K ∧ ((shear t).symm u).2.1 ∈ J := by
  rw [region, Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro hx
    exact ⟨(shear t).symm u, by simpa using hx, (shear t).apply_symm_apply _⟩

theorem atSite_mem {k j : ℤ} {s : ZMod 2} :
    atSite t k j s ∈ region t K J ↔ k ∈ K ∧ j ∈ J := by
  rw [← shear_apply, mem_region, Equiv.symm_apply_apply]

theorem region_card (t : ℝ) (K J : Finset ℤ) :
    (region t K J).card = K.card * J.card * 2 := by
  simp [region, ZMod.card, mul_assoc]

theorem pool_card (t η : ℝ) (T : ℕ) :
    (pool t η T).card = (rows t η T).card * (lanes t η T).card * 2 :=
  region_card _ _ _

theorem region_flip : flip * u ∈ region t K J ↔ u ∈ region t K J := by
  obtain ⟨⟨k,j,s⟩,rfl⟩ := (shear t).surjective u
  rw [shear_apply, ←atSite_neg, atSite_mem, atSite_mem]

theorem pool_flip : flip * u ∈ pool t η T ↔ u ∈ pool t η T := region_flip

theorem Root.rows_pos (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < (rows t η T).card := by
  have ha := hη.arm_nonneg hT
  have hl := h.step_pos
  exact slab_pos (by positivity) (by positivity)

theorem Root.lanes_pos (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < (lanes t η T).card := by
  have ha := hη.breadth_nonneg hT
  have hl := h.depth_pos
  exact slab_pos (by positivity) (by positivity)

theorem Root.pool_pos (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < (pool t η T).card := by
  rw [pool_card]
  exact Nat.mul_pos (Nat.mul_pos (h.rows_pos hη hT) (h.lanes_pos hη hT)) (by decide)

theorem Root.mem_rows (h : Root t) {k : ℤ} :
    k ∈ rows t η T ↔ -2 * arm η T ≤ k * step t ∧ k * step t ≤ arm η T := by
  rw [rows, mem_slab, ←neg_div, neg_mul,
    div_le_iff₀ h.step_pos, le_div_iff₀ h.step_pos]

theorem Root.mem_lanes (h : Root t) {j : ℤ} :
    j ∈ lanes t η T ↔ |(j:ℝ)*depth t| ≤ breadth η T := by
  rw [lanes, mem_slab, ←neg_div, div_le_iff₀ h.depth_pos, le_div_iff₀ h.depth_pos, abs_le]

theorem Root.rows_error (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    |((rows t η T).card : ℝ) * step t - (1-5*η) * logSize T| ≤ step t := by
  have ha := hη.arm_nonneg hT
  have hl := h.step_pos
  have hx := slab_error (show 0 ≤ 2 * arm η T / step t by positivity)
    (show 0 ≤ arm η T / step t by positivity)
  have hh := mul_le_mul_of_nonneg_right hx hl.le
  rw [one_mul] at hh
  have he : ((rows t η T).card : ℝ) * step t - (1-5*η) * logSize T =
      (((rows t η T).card : ℝ) - (2*arm η T/step t + arm η T/step t))*step t := by
    rw [sub_mul _ _ (step t), add_mul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl.ne']
    unfold logSize arm
    ring
  rw [he, abs_mul, abs_of_pos hl]
  exact hh

theorem Root.lanes_error (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    |((lanes t η T).card : ℝ) * depth t - 2*breadth η T| ≤ depth t := by
  have ha := hη.breadth_nonneg hT
  have hl := h.depth_pos
  have hx := slab_error (show 0 ≤ breadth η T / depth t by positivity)
    (show 0 ≤ breadth η T / depth t by positivity)
  have hh := mul_le_mul_of_nonneg_right hx hl.le
  rw [one_mul] at hh
  have he : ((lanes t η T).card : ℝ) * depth t - 2*breadth η T =
      (((lanes t η T).card : ℝ) - (breadth η T/depth t + breadth η T/depth t))*depth t := by
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hl.ne']
    ring
  rw [he, abs_mul, abs_of_pos hl]
  exact hh

theorem Root.pool_bound (h : Root t) (hu : u ∈ pool t η T) (i : Axis) :
    logPlace t u i ≤ (1-4*η)*Real.log T + slack t := by
  obtain ⟨⟨k,j,s⟩,rfl⟩ := (shear t).surjective u
  rw [pool, shear_apply, atSite_mem, h.mem_rows, h.mem_lanes] at hu
  have hx := h.site_ceiling k j s hu.1.1 hu.1.2 hu.2 i
  rw [shear_apply]
  unfold arm breadth at hx
  linarith

theorem Root.pool_small (h : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ∀ i, |place t u i| ≤ (T:ℝ) ^ (1-3*η) := by
  have hp := Tendsto.const_mul_atTop hη.1
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 2, hp.eventually (eventually_ge_atTop (slack t))]
    with T hT ht u hu i
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < T by omega))]
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (h.place_ne _ _))).mp
  change logPlace t u i ≤ _
  change slack t ≤ η * Real.log T at ht
  linarith [h.pool_bound hu i]

end Cubic169.Fejer

end
end

section

/-! Quantitative control of translates of the sheared unit pool. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer


variable {t η : ℝ}

theorem length_ratio {f : ℕ → ℝ} {a c : ℝ}
    (he : ∀ᶠ T : ℕ in atTop, |f T - a * logSize T| ≤ c) :
    Tendsto (fun T : ℕ => f T / logSize T) atTop (𝓝 a) := by
  have ht := logSize_lim.const_div_atTop c
  have hl : Tendsto (fun T => a-c/logSize T) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub ht
  have hu : Tendsto (fun T => a+c/logSize T) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 2, he] with T hT h
    rw [le_div_iff₀ (logSize_pos hT), sub_mul, div_mul_cancel₀ _ (logSize_pos hT).ne']
    linarith [(abs_le.mp h).1]
  · filter_upwards [eventually_ge_atTop 2, he] with T hT h
    rw [div_le_iff₀ (logSize_pos hT), add_mul, div_mul_cancel₀ _ (logSize_pos hT).ne']
    linarith [(abs_le.mp h).2]

theorem Root.rows_ratio (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((rows t η T).card : ℝ) * step t / logSize T)
      atTop (𝓝 (1-5*η)) := by
  exact length_ratio (c := step t) (by
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact h.rows_error hη hT)

theorem Root.lanes_ratio (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((lanes t η T).card : ℝ) * depth t / logSize T)
      atTop (𝓝 (2*η/3)) := by
  apply length_ratio (c := depth t)
  filter_upwards [eventually_ge_atTop 2] with T hT
  rw [show 2*η/3*logSize T = 2*breadth η T by unfold logSize breadth; ring]
  exact h.lanes_error hη hT

theorem Root.pool_ratio (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((pool t η T).card : ℝ) / (logSize T)^2)
      atTop (𝓝 (4*(1-5*η)*η/(3*step t*depth t))) := by
  have hl := ((h.rows_ratio hη).mul (h.lanes_ratio hη)).mul_const (2/(step t * depth t))
  convert hl using 2
  · rw [pool_card]
    push_cast
    field_simp [h.step_pos.ne', h.depth_pos.ne']
  · ring

theorem card_atTop_of_ratio {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : Tendsto (fun T => f T * b / logSize T) atTop (𝓝 a)) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Tendsto.const_mul_atTop
    (div_pos (half_pos ha) hb) logSize_lim)
  filter_upwards [eventually_ge_atTop 2, hl.eventually (lt_mem_nhds (half_lt_self ha))]
    with T hT ht
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  exact (lt_div_iff₀ (logSize_pos hT)).mp ht |>.le

theorem Root.rows_lim (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((rows t η T).card : ℝ)) atTop atTop :=
  card_atTop_of_ratio (sub_pos.mpr hη.2) h.step_pos (h.rows_ratio hη)

theorem Root.lanes_lim (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((lanes t η T).card : ℝ)) atTop atTop :=
  card_atTop_of_ratio (div_pos (mul_pos (by norm_num) hη.1) (by norm_num)) h.depth_pos
    (h.lanes_ratio hη)

theorem region_subset {K K' J J' : Finset ℤ} (hk : K ⊆ K') (hj : J ⊆ J') :
    region t K J ⊆ region t K' J' := by
  intro x hx
  rw [mem_region] at hx ⊢
  exact ⟨hk hx.1,hj hx.2⟩

theorem interval_core (a b : ℤ) (C : ℕ) :
    Icc (a+C) (b-C) ⊆ Icc a b ∧ (Icc a b).card ≤ (Icc (a+C) (b-C)).card + 2*C := by
  constructor
  · intro x hx
    rw [mem_Icc] at hx ⊢
    omega
  · rw [Int.card_Icc, Int.card_Icc]
    omega

def escape (x : Expo) (S : Finset Expo) : Finset Expo := S.filter (fun y => x*y ∉ S)

/-- At most a fixed number of boundary rows or columns are lost on translation. -/
theorem Root.escape_bound (h : Root t) (x : Expo) :
    ∃ C : ℕ, ∀ a b c d : ℤ,
      (escape x (region t (Icc a b) (Icc c d))).card ≤
      4*C*((Icc a b).card+(Icc c d).card) := by
  obtain ⟨C,hC⟩ := h.site_shift x
  refine ⟨C, fun a b c d => ?_⟩
  let K := Icc a b
  let J := Icc c d
  let K' := Icc (a+C) (b-C)
  let J' := Icc (c+C) (d-C)
  obtain ⟨hk,hk'⟩ := interval_core a b C
  obtain ⟨hj,hj'⟩ := interval_core c d C
  have sub : region t K' J' ⊆ region t K J := region_subset hk hj
  have he : escape x (region t K J) ⊆ region t K J \ region t K' J' := by
    intro y hy
    obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hy₀, fun hb => hy₁ ?_⟩
    have hs := hC ((shear t).symm y) ((shear t).symm (x*y)) (by simp)
    rw [mem_region] at hb ⊢
    rw [abs_le, abs_le] at hs
    have hx := mem_Icc.mp hb.1
    have hw := mem_Icc.mp hb.2
    exact ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  apply (card_le_card he).trans
  rw [card_sdiff_of_subset sub, region_card, region_card]
  change K.card * J.card * 2 - K'.card * J'.card * 2 ≤ 4*C*(K.card + J.card)
  have hk₀ : K'.card ≤ K.card := card_le_card hk
  have hk₁ : K.card * J.card ≤ (K'.card + 2*C) * J.card := Nat.mul_le_mul_right _ hk'
  have hj₁ : K'.card * J.card ≤ K'.card * (J'.card + 2*C) := Nat.mul_le_mul_left _ hj'
  have hk₂ := Nat.mul_le_mul_left C hk₀
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith

theorem Root.pool_folner (h : Root t) (hη : regular η) (x : Expo) :
    Tendsto (fun T : ℕ => ((escape x (pool t η T)).card : ℝ) / (pool t η T).card)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.escape_bound x
  have hm := ((h.rows_lim hη).const_div_atTop (2*(C:ℝ))).add
    ((h.lanes_lim hη).const_div_atTop (2*(C:ℝ)))
  rw [add_zero] at hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hm
  · exact Eventually.of_forall fun T => by positivity
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hp : (0:ℝ) < (pool t η T).card := by exact_mod_cast h.pool_pos hη hT
  have hek : (escape x (pool t η T)).card ≤
      4*C*((rows t η T).card+(lanes t η T).card) := hC _ _ _ _
  rw [div_le_iff₀ hp]
  apply (Nat.cast_le.mpr hek).trans
  have hr : (0:ℝ) < (rows t η T).card := by exact_mod_cast h.rows_pos hη hT
  have hl : (0:ℝ) < (lanes t η T).card := by exact_mod_cast h.lanes_pos hη hT
  rw [pool_card]
  push_cast
  apply le_of_eq
  field_simp
  ring

end Cubic169.Fejer

end
end

section

/-! A cube of lattice displacements, with separation along its expanding axis. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer


def axisVec : Axis → Triple := ![(1,0,0), (0,1,0), (0,0,1)]

theorem cube_coords {m : ℕ} (x : Node m) : cube axisVec x =
    (((x 0).val : ℤ), ((x 1).val : ℤ), ((x 2).val : ℤ)) := by
  ext <;> simp [cube, Fin.sum_univ_three, axisVec]

theorem cube_inj {m : ℕ} [NeZero m] :
    Function.Injective (cube axisVec : Node m → Triple) := by
  intro x y he
  rw [cube_coords, cube_coords, Prod.mk.injEq, Prod.mk.injEq] at he
  funext i
  apply ZMod.val_injective
  fin_cases i
  · exact_mod_cast he.1
  · exact_mod_cast he.2.1
  · exact_mod_cast he.2.2

def act (u : Expo) : Triple →+ Triple where
  toFun := prod (unitVec u)
  map_zero' := by
    have h := prod_sub (unitVec u) 0 0
    simpa using h
  map_add' := by
    intro a b
    have h := prod_sub (unitVec u) (a+b) b
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

theorem act_apply (u : Expo) (x : Triple) : act u x = prod (unitVec u) x := rfl

theorem act_mul (u v : Expo) (x : Triple) : act (u*v) x = act u (act v x) := by
  simp only [act_apply, unitVec_mul, prod_assoc]

theorem act_one (x : Triple) : act 1 x = x := by
  rw [act_apply, unitVec_one, one_prod]

theorem act_inj (u : Expo) : Function.Injective (act u) := by
  intro x y h
  have he := congrArg (act u⁻¹) h
  rwa [←act_mul, ←act_mul, inv_mul_cancel, act_one, act_one] at he

theorem act_neg (u : Expo) (x : Triple) : act (flip*u) x = -act u x := by
  rw [act_mul, act_apply flip, unitVec_flip]
  generalize act u x = y
  rcases y with ⟨a,b,c⟩
  simp [prod, one]

theorem cube_map {Γ H : Type*} [AddCommGroup Γ] [AddCommGroup H]
    (L : Γ →+ H) (v : Axis → Γ) {m : ℕ} (x : Node m) :
    cube (fun i => L (v i)) x = L (cube v x) := by
  simp [cube, map_sum, map_nsmul]

def width (t : ℝ) := 1 + ∑ i : Axis, ∑ j : Axis, |realPlaces t i (axisVec j)|

def scale (t : ℝ) := width t * factor t

theorem width_pos (t : ℝ) : 0 < width t := by
  unfold width
  positivity

theorem scale_pos (t : ℝ) : 0 < scale t := mul_pos (width_pos t) (factor_pos t)

theorem cube_width (t : ℝ) {m : ℕ} [NeZero m] (x : Node m) (i : Axis) :
    |realPlaces t i (cube axisVec x)| ≤ (m:ℝ) * width t := by
  rw [cube, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₁ : ∑ j : Axis, |realPlaces t i (axisVec j)| ≤ width t := by
    unfold width
    apply le_trans (b := ∑ k : Axis, ∑ j : Axis, |realPlaces t k (axisVec j)|)
    · exact single_le_sum (f := fun k => ∑ j : Axis, |realPlaces t k (axisVec j)|)
        (fun _ _ => by positivity) (mem_univ i)
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (x j).val_lt.le) (abs_nonneg _)

abbrev Tile (t : ℝ) (n : ℕ) := Node (mesh (step t) n)

def base {t : ℝ} {n : ℕ} (x : Tile t n) : Triple := act (balanced t n) (cube axisVec x)

def shot (M : ℕ) (u : Expo) {t : ℝ} {n : ℕ} (x : Tile t n) : Triple := M • act u (base x)

variable {t : ℝ} {n : ℕ}

theorem Root.act_place (h : Root t) (u : Expo) (x : Triple) (i : Axis) :
    realPlaces t i (act u x) = place t u i * realPlaces t i x :=
  places_mul h.cubic i _ _

theorem base_inj : Function.Injective (base : Tile t n → Triple) :=
  (act_inj (balanced t n)).comp cube_inj

theorem shot_zero (M : ℕ) (u : Expo) : shot M u (0 : Tile t n) = 0 := by
  simp [shot, base]

theorem shot_eq (M : ℕ) (u : Expo) (x : Tile t n) :
    shot M u x = cube (fun i => M • act (u*balanced t n) (axisVec i)) x := by
  unfold shot base
  rw [←act_mul]
  have he := cube_map (M • act (u * balanced t n)) axisVec x
  simpa using he.symm

theorem Root.base_bound (h : Root t) (x : Tile t n) (i : Axis) :
    |realPlaces t i (base x)| ≤
      scale t * (if i = 0 then Real.exp (n * step t) else 1) := by
  have hs : (mesh (step t) n : ℝ) * |place t (balanced t n) i| ≤
      factor t * (if i = 0 then Real.exp (n * step t) else 1) := by
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      exact h.balanced_upper n
    · simpa only [ite_eq_right hi] using h.balanced_bound n i
  rw [base, h.act_place, abs_mul, scale]
  apply (mul_le_mul_of_nonneg_left (cube_width t x i) (abs_nonneg _)).trans
  apply le_trans (b := width t * ((mesh (step t) n : ℝ) * |place t (balanced t n) i|))
  · exact le_of_eq (by ring)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (width_pos t).le

theorem Root.base_gap (h : Root t) {x y : Tile t n} (hne : x ≠ y) :
    1 ≤ |realPlaces t 0 (base x) - realPlaces t 0 (base y)| * (2 * scale t)^2 := by
  have hp := places_separate h.cubic (base_inj.ne hne)
  rw [Fin.prod_univ_three, mul_assoc] at hp
  have hh (i : Axis) (hi : i ≠ 0) :
      |realPlaces t i (base x) - realPlaces t i (base y)| ≤ 2*scale t := by
    have hx := h.base_bound x i
    have hy := h.base_bound y i
    rw [ite_eq_right hi, mul_one] at hx hy
    exact (abs_sub _ _).trans (by linarith)
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sq]
  exact mul_le_mul (hh 1 (by decide)) (hh 2 (by decide))
    (abs_nonneg _) (mul_nonneg (by norm_num) (scale_pos _).le)

theorem Root.shot_sub (h : Root t) (M : ℕ) (u : Expo) (x y : Tile t n) (i : Axis) :
    |realPlaces t i (shot M u x) - realPlaces t i (shot M u y)| =
      (M : ℝ) * |place t u i| * |realPlaces t i (base x) - realPlaces t i (base y)| := by
  rw [←map_sub, shot, shot, ←smul_sub, ←map_sub, map_nsmul, nsmul_eq_mul, h.act_place,
    map_sub, abs_mul, Nat.abs_cast, abs_mul, mul_assoc]

theorem Root.shot_bound (h : Root t) (M : ℕ) (u : Expo) (x : Tile t n) (i : Axis) :
    |realPlaces t i (shot M u x)| ≤ (M:ℝ) * |place t u i| *
      (scale t * if i = 0 then Real.exp (n * step t) else 1) := by
  rw [shot, map_nsmul, nsmul_eq_mul, h.act_place, abs_mul, Nat.abs_cast, abs_mul, ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.base_bound x i) (by positivity)

end Cubic169.Fejer

end
end

section

/-! A gap criterion making the sum of physical slots injective. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

variable {ι : Type*} {p : ι → Site} {n : ι → ℕ} {G : ℕ} {t : ℝ}

/-- Starting rows are spaced by the length of the earlier tile plus a safety gap. -/
def Spaced (p : ι → Site) (n : ι → ℕ) (G : ℕ) : Prop :=
  ∀ i j, i ≠ j → (p i).1 ≤ (p j).1 → (p i).1 + (n i : ℤ) + (G : ℤ) ≤ (p j).1

theorem Spaced.rows (hs : Spaced p n G) (hG : 0 < G) :
    Function.Injective (fun i => (p i).1) := by
  intro i j he
  by_contra h
  have := hs i j h (le_of_eq he)
  change (p i).1 = (p j).1 at he
  omega

/-- A telescoping estimate independent of the number or ordering of tiles. -/
theorem Spaced.telescope (hs : Spaced p n G) {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hm : Monotone f) (s : Finset ι) (v : ℤ)
    (hv : ∀ i ∈ s, (p i).1 + (n i : ℤ) + (G : ℤ) ≤ v) :
    ∑ i ∈ s, (f ((p i).1 + (n i : ℤ) + (G : ℤ)) - f (p i).1) ≤ f v := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simpa using hf v
    obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun j => (p j).1) h
    have hr := ih (s.erase i) (erase_ssubset hi) (p i).1 fun j hj =>
      hs j i (mem_erase.mp hj).1 (hmax j (mem_erase.mp hj).2)
    rw [← sum_erase_add _ _ hi]
    linarith [hm (hv i hi)]

theorem Spaced.geometric (hs : Spaced p n G) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (s : Finset ι) (v : ℤ) (hv : ∀ i ∈ s, (p i).1 + (n i : ℤ) + (G : ℤ) ≤ v) :
    (Real.exp (G * ℓ) - 1) * (∑ i ∈ s, Real.exp (((p i).1 + (n i : ℝ)) * ℓ))
       ≤ Real.exp (v * ℓ) := by
  let f (i : ℤ) := Real.exp (i * ℓ)
  have hm : Monotone f := fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hℓ.le)
  refine le_trans ?_ (hs.telescope (f := f) (fun _ => (Real.exp_pos _).le) hm s v hv)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sub_mul, one_mul, ←Real.exp_add]
  refine sub_le_sub ?_ ?_
  · exact le_of_eq (by unfold f; push_cast; congr 1; ring)
  · unfold f
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hℓ.le)

def gapLower (t : ℝ) := factor t * (2 * scale t)^2
def gapUpper (t : ℝ) := 2 * scale t * factor t

theorem gapLower_pos (t : ℝ) : 0 < gapLower t := by
  have := factor_pos t
  have := scale_pos t
  unfold gapLower
  positivity

theorem gapUpper_pos (t : ℝ) : 0 < gapUpper t :=
  mul_pos (mul_pos (by norm_num) (scale_pos _)) (factor_pos _)

def Safe (t : ℝ) (G : ℕ) : Prop :=
  0 < G ∧ gapLower t * gapUpper t < Real.exp (G * step t) - 1

theorem Root.safe_gap (h : Root t) : ∃ G : ℕ, Safe t G := by
  obtain ⟨G, hG⟩ := exists_nat_gt (gapLower t * gapUpper t / step t)
  have h₁ := (div_lt_iff₀ h.step_pos).mp hG
  have h₂ : 0 < (G:ℝ) := lt_trans (div_pos (mul_pos (gapLower_pos t) (gapUpper_pos t))
    h.step_pos) hG
  exact ⟨G, by exact_mod_cast h₂, by linarith [Real.add_one_le_exp (G * step t)]⟩

theorem Root.shot_lower (h : Root t) (M : ℕ) (q : Site) {m : ℕ} {x y : Tile t m}
    (hxy : x ≠ y) :
    M * Real.exp (q.1 * step t) ≤ gapLower t *
    |realPlaces t 0 (shot M (shear t q) x) - realPlaces t 0 (shot M (shear t q) y)| := by
  rw [h.shot_sub, gapLower]
  have ha : Real.exp (q.1 * step t) ≤ factor t * |place t (shear t q) 0| :=
    h.site_lower _ _ _
  apply (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M)).trans
  have hf := factor_pos t
  refine le_trans (le_mul_of_one_le_right (by positivity) (h.base_gap hxy)) ?_
  exact le_of_eq (by ring)

theorem Root.shot_upper (h : Root t) (M : ℕ) (q : Site) {m : ℕ} (x y : Tile t m) :
    |realPlaces t 0 (shot M (shear t q) x) - realPlaces t 0 (shot M (shear t q) y)|
      ≤ M * gapUpper t * Real.exp (((q.1 : ℝ) + m) * step t) := by
  rw [h.shot_sub, gapUpper, add_mul, Real.exp_add]
  have ha : |place t (shear t q) 0| ≤ factor t * Real.exp (q.1 * step t) :=
    h.site_upper _ _ _
  have hb : |realPlaces t 0 (base x) - realPlaces t 0 (base y)| ≤
      2 * scale t * Real.exp (m * step t) := by
    apply (abs_sub _ _).trans
    have hx := h.base_bound x 0
    have hy := h.base_bound y 0
    rw [ite_eq_left rfl] at hx hy
    linarith
  have hf := factor_pos t
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M)) hb
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)


variable [Fintype ι]

theorem Spaced.no_cancellation (hs : Spaced p n G) (h : Root t) (hG : Safe t G)
    {c : ℝ} (hc : 0 < c) (d : ι → ℝ)
    (hl : ∀ i, d i ≠ 0 → c * Real.exp ((p i).1 * step t) ≤ gapLower t * |d i|)
    (hu : ∀ i, |d i| ≤ c * gapUpper t * Real.exp (((p i).1 + (n i : ℝ)) * step t))
    (hd : ∑ i, d i = 0) : ∀ i, d i = 0 := by
  let s := univ.filter fun i => d i ≠ 0
  have hsum : ∑ j ∈ s, d j = 0 := by
    rw [←hd]
    exact sum_subset (subset_univ _) fun i hi hne => by simpa [s] using hne
  intro a
  by_contra ha
  obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun j => (p j).1) ⟨a, by simpa [s]⟩
  have hp := hs.geometric h.step_pos (s.erase i) (p i).1 fun j hj =>
    hs j i (mem_erase.mp hj).1 (hmax j (mem_erase.mp hj).2)
  have hi' : d i ≠ 0 := (mem_filter.mp hi).2
  have hs₁ : |d i| ≤ c * gapUpper t *
      (∑ j ∈ s.erase i, Real.exp (((p j).1 + (n j : ℝ)) * step t)) := by
    have hh := sum_erase_add s d hi
    rw [hsum, add_eq_zero_iff_eq_neg] at hh
    rw [← abs_neg (d i), ←hh, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hu j)
  have hL := gapLower_pos t
  have hU := gapUpper_pos t
  have hE := lt_trans (mul_pos hL hU) hG.2
  have hx : (Real.exp (G * step t) - 1) * (c * Real.exp ((p i).1 * step t)) ≤
       gapLower t * gapUpper t * (c * Real.exp ((p i).1 * step t)) := by
    refine (mul_le_mul_of_nonneg_left ((hl i hi').trans
      (mul_le_mul_of_nonneg_left hs₁ hL.le)) hE.le).trans ?_
    refine le_trans ?_ (le_of_eq (show (gapLower t * gapUpper t * c) *
      Real.exp ((p i).1 * step t) = _ by ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
    exact le_of_eq (by ring)
  exact (not_lt.mpr hx) (mul_lt_mul_of_pos_right hG.2 (by positivity))

/-- The resulting product has exactly the expected number of distinct displacements. -/
theorem Root.offset_injective (h : Root t) (hG : Safe t G) (hs : Spaced p n G)
    {M : ℕ} (hM : 0 < M) :
    Function.Injective (offset (A := fun i => Tile t (n i))
      (fun i => shot M (shear t (p i)))) := by
  intro x y hxy
  let d (i : ι) := realPlaces t 0 (shot M (shear t (p i)) (x i)) -
    realPlaces t 0 (shot M (shear t (p i)) (y i))
  have hd : ∑ i, d i = 0 := by
    unfold d
    simpa only [offset, map_sum, sum_sub_distrib, sub_eq_zero] using congrArg (realPlaces t 0) hxy
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hzero := hs.no_cancellation h hG hM' d
    (fun i hi => h.shot_lower M (p i) (x := x i) (y := y i) (fun he => hi (by simp [d,he])))
    (fun i => h.shot_upper M (p i) (x i) (y i)) hd
  funext i
  by_contra hi
  have hh : (M:ℝ) * Real.exp ((p i).1 * step t) ≤ gapLower t * |d i| :=
    h.shot_lower M (p i) hi
  rw [hzero, abs_zero, mul_zero] at hh
  exact (not_lt.mpr hh) (by positivity)

end Cubic169.Fejer

end
end

section

/-! Transfer between the three embeddings and the physical lattice. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

/-- The trace-dual to 1,t,t² multiplied by 13. -/
def dualVec : Axis → Triple := ![(17,7,-5), (7,6,-3), (-5,-3,2)]

def coords (x : Triple) : Axis → ℤ := ![x.1,x.2.1,x.2.2]

theorem trace_eq (t : ℝ) (x : Triple) :
    ∑ i : Axis, realPlaces t i x = 3*(x.1:ℝ)+x.2.1+9*x.2.2 := by
  simp [Fin.sum_univ_three, realPlaces, ev, rotation, rotate]
  ring

theorem dual_eq (t : ℝ) (x : Triple) (j : Axis) :
    ∑ i : Axis, realPlaces t i (prod (dualVec j) x) = 13*(coords x j : ℝ) := by
  rw [trace_eq]
  fin_cases j <;> simp [dualVec, prod, coords] <;> ring

def distortion (t : ℝ) := 1 + ∑ j : Axis, ∑ i : Axis, |realPlaces t i (dualVec j)|

theorem distortion_pos (t : ℝ) : 0 < distortion t := by
  unfold distortion
  positivity

variable {t η : ℝ}

theorem Root.physical_size (h : Root t) {x : Triple} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i : Axis, |realPlaces t i x| ≤ R) : ‖x‖ ≤ distortion t * R := by
  have aux (j : Axis) : |(coords x j : ℝ)| ≤ distortion t * R := by
    have h₁ : ∑ i : Axis, |realPlaces t i (dualVec j)| ≤ distortion t := by
      unfold distortion
      refine le_trans (single_le_sum (f := fun k => ∑ i : Axis, |realPlaces t i (dualVec k)|)
        (fun _ _ => by positivity) (mem_univ j)) ?_
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hR)
    rw [sum_mul]
    refine le_trans (b := |∑ i : Axis, realPlaces t i (prod (dualVec j) x)|) ?_ ?_
    · rw [dual_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 13)]
      linarith [abs_nonneg (coords x j : ℝ)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [places_mul h.cubic, abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
  simp only [Prod.norm_def,max_le_iff,Int.norm_eq_abs]
  exact ⟨aux 0,aux 1,aux 2⟩

theorem logSize_small (hη : regular η) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C * logSize T ≤ (T:ℝ) ^ η := by
  have ht := (((isLittleO_log_rpow_atTop hη.1).const_mul_left (3*C)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [ht] with T hT
  change ‖3*C*Real.log T‖ ≤ 1*‖(T:ℝ)^η‖ at hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)^η),
    one_mul] at hT
  unfold logSize
  linarith [le_abs_self (3*C*Real.log T)]

theorem Root.rows_small (h : Root t) (hη : regular η) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, ((rows t η T).card:ℝ) * C ≤ (T:ℝ)^η := by
  have he := (h.rows_ratio hη).eventually (gt_mem_nhds
    (show 1-5*η < 2 by linarith [hη.1]))
  filter_upwards [he, eventually_ge_atTop 2, logSize_small hη (2*|C| / step t)] with T hx hT hu
  refine le_trans ?_ hu
  have hf := (div_lt_iff₀ (logSize_pos hT)).mp hx
  apply (mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg _)).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ h.step_pos]
  linarith [mul_le_mul_of_nonneg_right hf.le (abs_nonneg C)]

theorem Root.pool_short (h : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ‖act u z‖ ≤ (T:ℝ)^(1-2*η) := by
  let C := ∑ i : Axis, |realPlaces t i z|
  have hC : 0 ≤ C := by unfold C; positivity
  have he := ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (distortion t * C))
  filter_upwards [h.pool_small hη, he, eventually_ge_atTop 2] with T hp hb hT u hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hi (i : Axis) : |realPlaces t i (act u z)| ≤ C * (T:ℝ)^(1-3*η) := by
    rw [h.act_place, abs_mul, mul_comm]
    exact mul_le_mul (single_le_sum (f := fun j => |realPlaces t j z|)
      (fun _ _ => by positivity) (mem_univ i)) (hp u hu i) (abs_nonneg _) hC
  apply (h.physical_size (by positivity) hi).trans
  rw [←mul_assoc, show (1:ℝ)-2*η = η+(1-3*η) by ring, Real.rpow_add hT']
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem Root.pool_physical (h : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ‖unitVec u‖ ≤ (T:ℝ)^(1-2*η) := by
  filter_upwards [h.pool_short hη one] with T ht u hu
  simpa only [act_apply,prod_comm _ one,one_prod] using ht u hu


open Edge Residue

def shifts {ι : Type*} (t : ℝ) (M : ℕ) (p : ι → Site) (n : ι → ℕ)
    (i : ι) (x : Tile t (n i)) := shot M (shear t (p i)) x

def gShifts {ι : Type*} (t : ℝ) (M N : ℕ) (p : ι → Site) (n : ι → ℕ)
    (i : ι) (x : Tile t (n i)) := reduce N (shifts t M p n i x)

variable {ι : Type*} [Fintype ι] {p : ι → Site} {n : ι → ℕ} {G M N : ℕ}

omit [Fintype ι] in
theorem gShifts_zero (t : ℝ) (M N : ℕ) (p : ι → Site) (n : ι → ℕ) (i : ι) :
    gShifts t M N p n i 0 = 0 := by
  rw [gShifts, shifts, shot_zero, map_zero]

theorem reduce_offset (t : ℝ) (M N : ℕ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    reduce N (offset (shifts t M p n) x) = offset (gShifts t M N p n) x := by
  simp only [gShifts,offset,map_sum]

theorem offset_multiple (t : ℝ) (M : ℕ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    ∃ y : Triple, offset (shifts t M p n) x = M • y := by
  refine ⟨∑ i, act (shear t (p i)) (base (x i)), ?_⟩
  simp only [offset, shifts, shot, Finset.smul_sum]

theorem offset_residue (t : ℝ) (M : ℕ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    res M (offset (shifts t M p n) x) = 0 := by
  obtain ⟨y,hy⟩ := offset_multiple t M p n x
  rw [hy, ← map_zero (res M), res_eq, ← reduce_eq, map_zero, map_nsmul]
  ext <;> simp [nsmul_eq_mul]

theorem offset_project [NeZero N] (hM : M ∣ N) (t : ℝ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    project hM (offset (gShifts t M N p n) x) = 0 := by
  rw [←reduce_offset, project_reduce, offset_residue]

/-- All complete offsets fit into a box of sublinear size.
The cutoff in T can be chosen before selecting any collection of tiles. -/
theorem Root.offset_short (h : Root t) (hη : regular η) (M K : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] (p : ι → Site) (n : ι → ℕ),
    (∀ i, shear t (p i) ∈ pool t η T) → (∀ i, n i ≤ K) →
    Function.Injective (fun i => (p i).1) → ∀ x : ∀ i, Tile t (n i),
       ‖offset (shifts t M p n) x‖ ≤ (T:ℝ) ^ (1-2*η) := by
  let C := distortion t * (M * (scale t * Real.exp (K * step t)))
  have hs := scale_pos t
  have hd := distortion_pos t
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [h.pool_small hη, h.rows_small hη C, eventually_ge_atTop 2]
    with T hu hr hT ι hi p n hp hn hinj x
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hc : (univ : Finset ι).card ≤ (rows t η T).card := by
    refine card_le_card_of_injOn (fun i => (p i).1) (fun i _ => ?_) hinj.injOn
    simpa using (mem_region.mp (hp i)).1
  have hh (i : ι) : ‖shifts t M p n i (x i)‖ ≤ C * (T:ℝ)^(1-3*η) := by
    unfold C
    rw [mul_assoc (distortion t)]
    refine h.physical_size (by positivity) fun j => ?_
    refine (h.shot_bound M (shear t (p i)) (x i) j).trans ?_
    rw [mul_right_comm (M:ℝ) _ ((T:ℝ)^(1-3*η))]
    have he : (if j = 0 then Real.exp (n i * step t) else 1) ≤ Real.exp (K * step t) := by
      split
      · exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hn i) h.step_pos.le)
      · exact Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg K) h.step_pos.le)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hu _ (hp i) j) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left he hs.le) ?_ (by positivity)
    split <;> positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hh i)).trans ?_)
  rw [sum_const, nsmul_eq_mul, ←mul_assoc, show (1:ℝ)-2*η = η+(1-3*η) by ring,
    Real.rpow_add hT']
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc) hC).trans hr) (by positivity)

theorem Root.gShifts_injective (h : Root t) (hG : Safe t G) (hs : Spaced p n G)
    (hM : 0 < M) {B : ℝ} (hB : 2 * B < N)
    (hshort : ∀ x : ∀ i, Tile t (n i), ‖offset (shifts t M p n) x‖ ≤ B) :
    Function.Injective (offset (gShifts t M N p n)) := by
  intro x y he
  apply h.offset_injective hG hs hM
  change offset (shifts t M p n) x = offset (shifts t M p n) y
  apply sub_eq_zero.mp
  apply small_eq_zero (N := N)
  · exact (norm_sub_le _ _).trans_lt (by linarith [hshort x,hshort y])
  · rw [map_sub,reduce_offset,reduce_offset,he,sub_self]

end Cubic169.Fejer

end
end

section

/-! Separation of two real places by squares of units. The first coordinate
of a log-lattice vector can approach zero while the second goes to infinity.
A difference of two distant terms of a convergent subsequence of fractional
parts works uniformly, including a rational slope. -/

noncomputable section
open Filter
open scoped Topology

namespace Cubic169.Fejer
open Rank

lemma lattice_near (τ : ℝ) : ∃ a b : ℕ → ℤ,
    Tendsto (fun n => (a n : ℝ)) atTop atTop ∧
    Tendsto (fun n => (a n : ℝ) * τ + (b n : ℝ)) atTop (𝓝 0) := by
  let u (n : ℕ) := Int.fract ((n : ℝ) * τ)
  have hu (n : ℕ) : u n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hu
  let r (n : ℕ) := φ n + n
  let ψ (n : ℕ) := φ (r n)
  let a (n : ℕ) : ℤ := ψ n - (φ n : ℤ)
  let b (n : ℕ) : ℤ := ⌊(φ n : ℝ) * τ⌋ - ⌊(ψ n : ℝ) * τ⌋
  refine ⟨a,b,?_,?_⟩
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_)
      tendsto_natCast_atTop_atTop
    have hp : φ n + n ≤ ψ n := hφ.id_le (r n)
    have hp' : (φ n : ℝ) + n ≤ (ψ n : ℝ) := by exact_mod_cast hp
    simp only [a,Int.cast_sub,Int.cast_natCast]
    linarith
  · have hr : Tendsto r atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left _ _) tendsto_id
    have hy : Tendsto (fun n => u (ψ n) - u (φ n)) atTop (𝓝 (x-x)) :=
      (hx.comp hr).sub hx
    rw [sub_self] at hy
    refine hy.congr' (Eventually.of_forall fun n => ?_)
    simp only [u,Int.fract,a,b,Int.cast_sub,Int.cast_natCast]
    ring

lemma lattice_up (τ C D : ℝ) (hp : 0 < C - τ * D) :
    ∃ a b : ℕ → ℤ, Tendsto (fun n => (a n : ℝ) * τ + b n) atTop (𝓝 0) ∧
      Tendsto (fun n => (a n : ℝ) * C + (b n : ℝ) * D) atTop atTop := by
  obtain ⟨a,b,ha,hb⟩ := lattice_near τ
  refine ⟨a,b,hb,?_⟩
  have hy := hb.mul_const D
  rw [zero_mul] at hy
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1)
    (ha.atTop_mul_const hp))
  filter_upwards [hy.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with n hn
  linarith

lemma lattice_axis (A B C D : ℝ) (hB : B ≠ 0) (h : A*D-C*B ≠ 0) :
    ∃ a b : ℕ → ℤ, Tendsto (fun n => (a n : ℝ) * A + (b n : ℝ) * B) atTop (𝓝 0) ∧
      Tendsto (fun n => (a n : ℝ) * C + (b n : ℝ) * D) atTop atTop := by
  have hne : C - A / B * D ≠ 0 := by
    intro h0
    apply h
    field_simp at h0
    linarith
  have first {a b : ℕ → ℤ}
      (ht : Tendsto (fun n => (a n : ℝ) * (A / B) + (b n : ℝ)) atTop (𝓝 0)) :
      Tendsto (fun n => (a n : ℝ) * A + (b n : ℝ) * B) atTop (𝓝 0) := by
    have ht' := ht.mul_const B
    rw [zero_mul] at ht'
    refine ht'.congr' (Eventually.of_forall fun n => ?_)
    field_simp
  rcases hne.lt_or_gt with hl|hl
  · obtain ⟨a,b,ha,hb⟩ := lattice_up (A / B) (-C) (-D) (by linarith)
    refine ⟨fun n => -a n,fun n => -b n,?_,?_⟩
    · have hn := (first ha).neg
      rw [neg_zero] at hn
      refine hn.congr' (Eventually.of_forall fun n => ?_)
      simp only [Int.cast_neg]
      ring
    · refine hb.congr' (Eventually.of_forall fun n => ?_)
      simp only [Int.cast_neg]
      ring
  · obtain ⟨a,b,ha,hb⟩ := lattice_up (A / B) C D hl
    exact ⟨a,b,first ha,hb⟩

variable {t : ℝ}

lemma Root.log_turn1 (h : Root t) : logPlace t turn 1 < 0 := by
  have hs := h.place_sum turn
  rw [Fin.sum_univ_three] at hs
  linarith [h.log_turn0,h.log_turn2]

lemma Root.log_turn_ne (h : Root t) (i : Axis) : logPlace t turn i ≠ 0 := by
  fin_cases i
  · exact h.log_turn0.ne'
  · exact h.log_turn1.ne
  · exact h.log_turn2.ne'

lemma Root.det_ne (h : Root t) (i j : Axis) (hij : i ≠ j) :
    logPlace t grow i * logPlace t turn j - logPlace t grow j * logPlace t turn i ≠ 0 := by
  have hg := h.place_sum grow
  have hu := h.place_sum turn
  rw [Fin.sum_univ_three] at hg hu
  have hg1 : logPlace t grow 1 = -(logPlace t grow 0 + logPlace t grow 2) := by linarith
  have hu1 : logPlace t turn 1 = -(logPlace t turn 0 + logPlace t turn 2) := by linarith
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num
    first | linarith only [h.det_pos] | simp only [hg1,hu1]; linarith only [h.det_pos]

lemma Root.separate (h : Root t) (i j : Axis) (hij : i ≠ j) :
    ∃ g : ℕ → Expo, Tendsto (fun n => place t (g n) i) atTop (𝓝 1) ∧
      Tendsto (fun n => |place t (g n) j|) atTop atTop := by
  obtain ⟨a,b,ha,hb⟩ := lattice_axis _ _ _ _ (h.log_turn_ne i) (h.det_ne i j hij)
  let x (n : ℕ) := expo (a n) (b n) 0
  have hi : Tendsto (fun n => logPlace t (x n) i) atTop (𝓝 0) := by
    simp only [x,h.log_expo]
    exact ha
  have hj : Tendsto (fun n => logPlace t (x n) j) atTop atTop := by
    simp only [x,h.log_expo]
    exact hb
  refine ⟨fun n => x n * x n,?_,?_⟩
  · have hi' := Real.continuous_exp.continuousAt.tendsto.comp (hi.add hi)
    rw [add_zero,Real.exp_zero] at hi'
    refine hi'.congr' (Eventually.of_forall fun n => ?_)
    change Real.exp (logPlace t (x n) i + logPlace t (x n) i) = place t (x n * x n) i
    rw [← h.log_mul,logPlace,Real.exp_log (abs_pos.mpr (h.place_ne _ _)),h.place_mul,
      abs_of_nonneg (mul_self_nonneg _)]
  · have hj' := Real.tendsto_exp_atTop.comp (hj.atTop_mul_const (by norm_num : (0 : ℝ) < 2))
    refine hj'.congr' (Eventually.of_forall fun n => ?_)
    change Real.exp (logPlace t (x n) j * 2) = _
    rw [mul_two,← h.log_mul,logPlace,Real.exp_log (abs_pos.mpr (h.place_ne _ _))]

lemma Root.place_inv (h : Root t) (x : Expo) (i : Axis) :
    place t x⁻¹ i = (place t x i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.place_mul,inv_mul_cancel,place_one]

lemma Root.expands_one (h : Root t) : Expands (place t turn⁻¹) 1 := by
  refine ⟨?_,fun j hj => ?_⟩
  · rw [h.place_inv,abs_inv]
    exact one_lt_inv₀ (abs_pos.mpr (h.place_ne _ _)) |>.mpr
      (abs_lt.mpr ⟨h.turn1_bounds.1,h.turn1_bounds.2.trans zero_lt_one⟩)
  · rw [h.place_inv,abs_inv]
    apply inv_lt_one_of_one_lt₀
    fin_cases j
    · exact h.turn0.trans_le (le_abs_self _)
    · exact (hj rfl).elim
    · exact h.turn2

lemma Root.expands_two (h : Root t) : Expands (place t (turn * grow⁻¹)) 2 := by
  have he (i : Axis) : |place t (turn * grow⁻¹) i| = |place t turn i| / |place t grow i| := by
    rw [h.place_mul,h.place_inv,abs_mul,abs_inv,div_eq_mul_inv]
  refine ⟨?_,fun j hj => ?_⟩
  · rw [he,lt_div_iff₀ (abs_pos.mpr (h.place_ne _ _)),one_mul]
    exact h.grow2.trans h.turn2
  · rw [he,div_lt_one (abs_pos.mpr (h.place_ne _ _))]
    fin_cases j
    · exact show |place t turn 0| < |place t grow 0| by
        rw [abs_of_pos (zero_lt_one.trans h.turn0),abs_of_pos (zero_lt_one.trans h.grow0),
          place_grow]
        linarith
    · exact show |place t turn 1| < |place t grow 1| by
        have hb : -(1/2) < place t turn 1 := by
          apply lt_of_mul_lt_mul_left _ (show 0 ≤ t+1 by linarith [h.lo])
          rw [h.turn_one]
          linarith [h.lo]
        rw [abs_of_neg h.turn1_bounds.2,place_grow,abs_of_pos (by linarith)]
        linarith
    · exact (hj rfl).elim

lemma Root.expand (h : Root t) (i : Axis) : ∃ g, Expands (place t g) i := by
  fin_cases i
  · exact ⟨_,h.expands⟩
  · exact ⟨_,h.expands_one⟩
  · exact ⟨_,h.expands_two⟩

end Cubic169.Fejer

end
end

section

/-! A three-dimensional real quotient with the dual integer coordinates.
The row indexed by i consists of the coefficients of the image of the i-th
basis vector. The matrix of real places has the basis vectors as rows. -/

noncomputable section
open Filter
open scoped Topology

namespace Cubic169.Rank

abbrev Torus := Axis → AddCircle (1 : ℝ)

def frameEquiv (B : Matrix Axis Axis ℝ) (hB : B.det ≠ 0) : Space ≃L[ℝ] Space :=
  let invB : Invertible B := Classical.choice
    (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hB)).nonempty_invertible
  (B.toLinearEquiv' invB).toContinuousLinearEquiv

lemma frameEquiv_apply (B : Matrix Axis Axis ℝ) (hB : B.det ≠ 0) (a : Space) (i : Axis) :
    frameEquiv B hB a i = ∑ j, B i j * a j := by
  change Matrix.toLin' B a i = _
  rw [Matrix.toLin'_apply]
  rfl

def torusOp (r : Axis → Axis → ℤ) (x : Torus) (i : Axis) : AddCircle (1 : ℝ) :=
  ∑ j, r i j • x j

lemma torusOp_cont (r : Axis → Axis → ℤ) : Continuous (torusOp r) :=
  continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
    (continuous_apply j).zsmul (r i j)

lemma torusOp_add (r : Axis → Axis → ℤ) (x y : Torus) :
    torusOp r (x+y) = torusOp r x + torusOp r y := by
  funext i
  simp only [torusOp,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma torusOp_nsmul (r : Axis → Axis → ℤ) (n : ℕ) (x : Torus) :
    torusOp r (n • x) = n • torusOp r x := by
  funext i
  simp only [torusOp,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

def torusProj (C : Space ≃L[ℝ] Space) : Space →+ Torus where
  toFun a i := ((C a i : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by funext i; rw [map_zero]; rfl
  map_add' a b := by funext i; rw [map_add]; rfl

lemma torusProj_quotient (C : Space ≃L[ℝ] Space) : IsOpenQuotientMap (torusProj C) := by
  let f := fun (_ : Axis) (x : ℝ) => (x : AddCircle (1 : ℝ))
  have hf : ∀ i, IsOpenQuotientMap (f i) := fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap hf).comp C.toHomeomorph.isOpenQuotientMap

lemma torusProj_gap (C : Space ≃L[ℝ] Space) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Space, torusProj C a = 0 → ‖a‖ < δ → a = 0 := by
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp (C.continuous.continuousAt (x := 0)))
    1 zero_lt_one
  refine ⟨δ,hδ,fun a ha h => C.injective ?_⟩
  have hca := hd (x := a) (by rwa [dist_zero_right])
  rw [map_zero,dist_zero_right] at hca
  rw [map_zero]
  funext i
  have hi : ((C a i : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun ha i
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
  rw [zsmul_eq_mul,mul_one] at hn
  have hni := (norm_le_pi_norm (C a) i).trans_lt hca
  rw [← hn,Real.norm_eq_abs] at hni
  have hni' : |n| < 1 := by exact_mod_cast hni
  rw [abs_lt] at hni'
  have hn0 : n = 0 := by omega
  rw [← hn,hn0,Int.cast_zero]
  rfl

structure Frame (G : Type) [CommGroup G] where
  C : Space ≃L[ℝ] Space
  row : G → Axis → Axis → ℤ
  α : G → Space
  α_one : ∀ i, α 1 i = 1
  α_mul : ∀ g h i, α (g*h) i = α g i * α h i
  commute : ∀ g a i, C (α g * a) i = ∑ j, (row g i j : ℝ) * C a j
  expand : ∀ i, ∃ g, Expands (α g) i
  separate : ∀ i j, i ≠ j → ∃ g : ℕ → G,
    Tendsto (fun n => α (g n) i) atTop (𝓝 1) ∧
    Tendsto (fun n => |α (g n) j|) atTop atTop

namespace Frame
variable {G : Type} [CommGroup G] (F : Frame G)

lemma equiv (g : G) (a : Space) :
    torusProj F.C (F.α g * a) = torusOp (F.row g) (torusProj F.C a) := by
  funext i
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change q (F.C (F.α g * a) i) = ∑ j, F.row g i j • q (F.C a j)
  simp only [F.commute,map_sum,← zsmul_eq_mul,map_zsmul]

lemma op_one (x : Torus) : torusOp (F.row 1) x = x := by
  obtain ⟨a,rfl⟩ := (torusProj_quotient F.C).surjective x
  rw [← F.equiv,show F.α 1 = 1 from funext F.α_one,one_mul]

lemma op_mul (g h : G) (x : Torus) :
    torusOp (F.row (g*h)) x = torusOp (F.row g) (torusOp (F.row h) x) := by
  obtain ⟨a,rfl⟩ := (torusProj_quotient F.C).surjective x
  rw [← F.equiv,← F.equiv,← F.equiv,show F.α (g*h) = F.α g * F.α h from funext (F.α_mul g h),
    mul_assoc]

def homeo (g : G) : Torus ≃ₜ Torus where
  toFun := torusOp (F.row g)
  invFun := torusOp (F.row g⁻¹)
  left_inv x := by rw [← F.op_mul,inv_mul_cancel,F.op_one]
  right_inv x := by rw [← F.op_mul,mul_inv_cancel,F.op_one]
  continuous_toFun := torusOp_cont _
  continuous_invFun := torusOp_cont _

def model : Model G Torus where
  op := F.homeo
  op_one := F.op_one
  op_mul := F.op_mul
  α := F.α
  α_one := F.α_one
  α_mul := F.α_mul
  π := torusProj F.C
  cont := (torusProj_quotient F.C).continuous
  isOpen := (torusProj_quotient F.C).isOpenMap
  onto := (torusProj_quotient F.C).surjective
  gap := (torusProj_gap F.C).choose
  gap_pos := (torusProj_gap F.C).choose_spec.1
  isolated := (torusProj_gap F.C).choose_spec.2
  equiv := F.equiv
  expand := F.expand
  separate := F.separate

lemma model_op (g : G) (x : Torus) (i : Axis) :
    F.model.op g x i = ∑ j, F.row g i j • x j := rfl

lemma model_proj (a : Space) (i : Axis) :
    F.model.π a i = ((F.C a i : ℝ) : AddCircle (1 : ℝ)) := rfl

end Frame
end Cubic169.Rank

end
end

section

/-! Positive Fourier convention on the dual of the order. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace Cubic169.Fejer
open Rank

def entries (v : Triple) : Axis → ℤ := ![v.1,v.2.1,v.2.2]

lemma entries_add (v w : Triple) (i : Axis) : entries (v+w) i = entries v i + entries w i := by
  fin_cases i <;> rfl

lemma entries_zero (i : Axis) : entries 0 i = 0 := by
  fin_cases i <;> rfl

def pairing (x : Torus) : Triple →+ AddCircle (1 : ℝ) where
  toFun v := ∑ i, entries v i • x i
  map_zero' := by simp [entries_zero]
  map_add' v w := by simp only [entries_add,add_smul,Finset.sum_add_distrib]

lemma pairing_apply (x : Torus) (v : Triple) :
    pairing x v = ∑ i, entries v i • x i := rfl

lemma pairing_coord (x : Torus) (v : Triple) :
    pairing x v = v.1 • x 0 + v.2.1 • x 1 + v.2.2 • x 2 := by
  rw [pairing_apply,Fin.sum_univ_three]
  rfl

lemma pairing_add (x y : Torus) (v : Triple) : pairing (x+y) v = pairing x v + pairing y v := by
  simp only [pairing_apply,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma pairing_nsmul (n : ℕ) (x : Torus) (v : Triple) : pairing (n • x) v = pairing x (n • v) := by
  rw [map_nsmul]
  simp only [pairing_apply,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma continuous_pairing (v : Triple) : Continuous (fun x => pairing x v) :=
  continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).zsmul (entries v i)

def chi (x : Torus) : AddChar Triple ℂ where
  toFun v := (AddCircle.toCircle (pairing x v) : ℂ)
  map_zero_eq_one' := by rw [map_zero,AddCircle.toCircle_zero,Circle.coe_one]
  map_add_eq_mul' v w := by rw [map_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma chi_apply (x : Torus) (v : Triple) :
    chi x v = (AddCircle.toCircle (pairing x v) : ℂ) := rfl

lemma chi_norm (x : Torus) (v : Triple) : ‖chi x v‖ = 1 := Circle.norm_coe _

lemma chi_add (x y : Torus) (v : Triple) : chi (x+y) v = chi x v * chi y v := by
  simp only [chi_apply,pairing_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma chi_nsmul (n : ℕ) (x : Torus) (v : Triple) : chi (n • x) v = chi x (n • v) := by
  rw [chi_apply,pairing_nsmul,chi_apply]

lemma chi_sub (x : Torus) (v w : Triple) : chi x (v-w) = chi x v * conj (chi x w) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul]
  simp only [chi_apply,map_neg,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]

lemma continuous_chi (v : Triple) : Continuous (fun x => chi x v) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_pairing v))

lemma chi_lift_sub (a b : ℝ) :
    ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) -
      (AddCircle.toCircle (b : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 2*Real.pi*‖a-b‖ := by
  rw [AddCircle.toCircle_apply_mk,AddCircle.toCircle_apply_mk,div_one]
  have he : Circle.exp (2*Real.pi*a) =
      Circle.exp (2*Real.pi*(a-b)) * Circle.exp (2*Real.pi*b) := by
    rw [← Circle.exp_add]
    congr 1
    ring
  rw [he,Circle.coe_mul,← sub_one_mul,norm_mul,Circle.norm_coe,mul_one,Circle.coe_exp,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]

end Cubic169.Fejer

end
end

section

/-! Dual torus for the cubic order, using its three real embeddings. -/

noncomputable section
open MeasureTheory

namespace Cubic169.Fejer
open Rank

lemma entries_expand (v : Triple) : ∑ j, entries v j • axisVec j = v := by
  rcases v with ⟨a,b,c⟩
  rw [Fin.sum_univ_three]
  change a • ((1,0,0) : Triple) + b • ((0,1,0) : Triple) + c • ((0,0,1) : Triple) = _
  ext <;> simp

lemma eval_expand (t : ℝ) (v : Triple) (i : Axis) :
    ∑ j, (entries v j : ℝ) * realPlaces t i (axisVec j) = realPlaces t i v := by
  have he := congrArg (realPlaces t i) (entries_expand v)
  simp only [map_sum,map_zsmul] at he
  simpa only [zsmul_eq_mul] using he

def placeMatrix (t : ℝ) : Matrix Axis Axis ℝ := Matrix.of fun i j =>
  realPlaces t j (axisVec i)

lemma placeMatrix_apply (t : ℝ) (i j : Axis) :
    placeMatrix t i j = realPlaces t j (axisVec i) := rfl

variable {t : ℝ}

lemma Root.place_det (h : Root t) : (placeMatrix t).det ≠ 0 := by
  have h0 (j : Axis) : placeMatrix t 0 j = 1 := places_one t j
  have h1 (j : Axis) : placeMatrix t 1 j = place t turn j := by
    rw [place,unitVec_turn]
    rfl
  have h2 (j : Axis) : placeMatrix t 2 j = place t turn j ^ 2 := by
    have he : axisVec 2 = prod (axisVec 1) (axisVec 1) := by decide
    rw [placeMatrix_apply,he,places_mul h.cubic]
    change placeMatrix t 1 j * placeMatrix t 1 j = _
    rw [h1,sq]
  have hd : (placeMatrix t).det =
      (place t turn 1 - place t turn 0) * (place t turn 2 - place t turn 0) *
        (place t turn 2 - place t turn 1) := by
    rw [Matrix.det_fin_three]
    simp only [h0,h1,h2]
    ring
  rw [hd]
  have h10 : place t turn 1 - place t turn 0 < 0 := by linarith [h.turn1_bounds.2,h.turn0]
  have h20 : place t turn 2 - place t turn 0 < 0 := by linarith [h.turn2_bounds.2,h.turn0]
  have h21 : place t turn 2 - place t turn 1 < 0 := by linarith [h.turn2_bounds.2,h.turn1_bounds.1]
  exact mul_ne_zero (mul_ne_zero h10.ne h20.ne) h21.ne

def dualRow (g : Expo) (i : Axis) : Axis → ℤ := entries (act g (axisVec i))

lemma Root.frame_commute (h : Root t) (g : Expo) (a : Space) (i : Axis) :
    frameEquiv (placeMatrix t) h.place_det (place t g * a) i =
      ∑ j, (dualRow g i j : ℝ) * frameEquiv (placeMatrix t) h.place_det a j := by
  simp only [frameEquiv_apply,placeMatrix_apply,Pi.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k => (dualRow g i j : ℝ) * (realPlaces t k (axisVec j) * a k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dualRow,← mul_assoc,← Finset.sum_mul,eval_expand,h.act_place]
  ring

def Root.frame (h : Root t) : Frame Expo where
  C := frameEquiv (placeMatrix t) h.place_det
  row := dualRow
  α := place t
  α_one := place_one t
  α_mul := h.place_mul
  commute := h.frame_commute
  expand := h.expand
  separate := h.separate

lemma Root.frame_α (h : Root t) : h.frame.model.α = place t := rfl

lemma pairing_axis (x : Torus) (i : Axis) : pairing x (axisVec i) = x i := by
  fin_cases i <;> simp [pairing_coord,axisVec]

lemma Root.op_axis (h : Root t) (g : Expo) (x : Torus) (i : Axis) :
    h.frame.model.op g x i = pairing x (act g (axisVec i)) := rfl

lemma Root.pairing_act (h : Root t) (g : Expo) (x : Torus) (v : Triple) :
    pairing (h.frame.model.op g x) v = pairing x (act g v) := by
  have he := congrArg (pairing x) (congrArg (act g) (entries_expand v))
  rw [pairing_apply (h.frame.model.op g x)]
  simp only [h.op_axis]
  simpa only [map_sum,map_zsmul] using he

lemma Root.chi_act (h : Root t) (g : Expo) (x : Torus) (v : Triple) :
    chi (h.frame.model.op g x) v = chi x (act g v) := by
  rw [chi_apply,h.pairing_act,chi_apply]

lemma Root.op_nsmul (h : Root t) (g : Expo) (n : ℕ) (x : Torus) :
    h.frame.model.op g (n • x) = n • h.frame.model.op g x :=
  torusOp_nsmul _ n x

lemma Root.frame_along (h : Root t) (i : Axis) (r : ℝ) (j : Axis) :
    h.frame.C (along i r) j = realPlaces t i (axisVec j) * r := by
  change frameEquiv _ h.place_det _ j = _
  rw [frameEquiv_apply,Finset.sum_eq_single i]
  · rw [placeMatrix_apply,along_at]
  · intro k _ hki
    rw [along_off i r hki,mul_zero]
  · simp

lemma Root.pairing_along (h : Root t) (i : Axis) (r : ℝ) (v : Triple) :
    pairing (h.frame.model.π (along i r)) v =
      ((realPlaces t i v * r : ℝ) : AddCircle (1 : ℝ)) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change ∑ j, entries v j • q (h.frame.C (along i r) j) = q (realPlaces t i v * r)
  rw [← eval_expand t v i,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h.frame_along,mul_assoc,← zsmul_eq_mul,map_zsmul]

lemma Root.chi_half (h : Root t) (i : Axis) {v : Triple} (hv : v ≠ 0) :
    ∃ r : ℝ, chi (h.frame.model.π (along i r)) v = -1 := by
  have hn : realPlaces t i v ≠ 0 := by
    rw [← map_zero (realPlaces t i)]
    exact (h.places_inj i).ne hv
  refine ⟨(1/2) / realPlaces t i v,?_⟩
  rw [chi_apply,h.pairing_along,mul_div_cancel₀ _ hn,AddCircle.toCircle_apply_mk,div_one]
  rw [show 2*Real.pi*(1/2) = Real.pi by ring,Circle.coe_exp,Complex.exp_pi_mul_I]

lemma Root.chi_lipschitz (h : Root t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : Axis, ∀ a b : Space,
      ‖chi (h.frame.model.π a) (axisVec j) - chi (h.frame.model.π b) (axisVec j)‖ ≤
        K * ‖a-b‖ := by
  let C := h.frame.C.toContinuousLinearMap
  refine ⟨2*Real.pi*‖C‖,by positivity,fun j a b => ?_⟩
  rw [chi_apply,chi_apply,pairing_axis,pairing_axis,Frame.model_proj,Frame.model_proj,mul_assoc]
  apply (chi_lift_sub (C a j) (C b j)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_le_pi_norm (C a - C b) j).trans (by rw [← map_sub]; exact C.le_opNorm _)

end Cubic169.Fejer

end
end
