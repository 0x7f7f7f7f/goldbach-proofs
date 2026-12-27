import Conjectures.SampleCompression.QuadraticBound.FinalCost

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.StepTails

open Finset Real

def sign (a : Bool) (x : ℝ) := if a then x else -x

lemma abs_sign (a : Bool) (x : ℝ) : |sign a x| = |x| := by
  cases a <;> simp [sign]

def increment (M : ℝ) (side branch : Bool) (m : ℝ) :=
  sign branch (sign side (-m)) + 4*M*|m|

structure Params (M t : ℝ) : Prop where
  Mpos : 0 < M
  small : M ≤ 1/8
  tpos : 0 < t
  tilt : t*M ≤ 1/2

variable {M t x y z m : ℝ}

lemma ratio_upper (hM : 0 < M) (hx : |x| ≤ 2*M) (hy : |y| ≤ 2*M) (hs : M ≤ 1/8) :
    log (1+x) - log (1+y) ≤ x-y + 4*M*|x-y| := by
  have px : 0 < 1+x := by linarith [(abs_le.mp hx).1]
  have py : 0 < 1+y := by linarith [(abs_le.mp hy).1]
  have he := log_le_sub_one_of_pos (div_pos px py)
  rw [log_div px.ne' py.ne'] at he
  refine he.trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ py]
  have hab : -(2*M*|x-y|) ≤ y*(x-y) := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hb : 1/2 ≤ 1+y := by linarith [(abs_le.mp hy).1]
  nlinarith only [hab,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 4*M*|x-y| by positivity)]

lemma step_upper (p : Params M t) (hz : |z| ≤ M) (hm : |m| ≤ M)
    (side branch : Bool) :
    sign side (log (1 + sign branch (z-m)) - log (1 + sign branch z)) ≤
      increment M side branch m := by
  have hM := p.Mpos
  have h1 : |sign branch (z-m)| ≤ 2*M := by
    rw [abs_sign]
    exact (abs_sub z m).trans (by linarith only [hz,hm])
  have h2 : |sign branch z| ≤ 2*M := by rw [abs_sign]; linarith
  cases side
  · have hh := ratio_upper hM h2 h1 p.small
    have he : sign branch z - sign branch (z-m) = sign branch m := by
      cases branch <;> simp [sign]
      ring
    rw [he,abs_sign] at hh
    simpa [sign,increment,neg_sub] using hh
  · have hh := ratio_upper hM h1 h2 p.small
    have he : sign branch (z-m) - sign branch z = sign branch (-m) := by
      cases branch <;> simp [sign]
    rw [he,abs_sign,abs_neg] at hh
    simpa [sign,increment] using hh

lemma increment_bound (p : Params M t) (side branch : Bool) :
    |t * increment M side branch m| ≤ 2*t*|m| := by
  rw [abs_mul,abs_of_pos p.tpos]
  have hM := p.Mpos
  have he : |increment M side branch m| ≤ 2 * |m| := by
    unfold increment
    refine (abs_add_le _ _).trans ?_
    rw [abs_sign,abs_sign,abs_neg,abs_of_nonneg (show 0 ≤ 4*M*|m| by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right p.small (abs_nonneg m),abs_nonneg m]
  linarith only [mul_le_mul_of_nonneg_left he p.tpos.le]

lemma tilted_exp_upper (p : Params M t) (hm : |m| ≤ M) (hx : |x| ≤ 2*M)
    (side branch : Bool) :
    (1 + sign branch x) * exp (t * increment M side branch m) ≤
      1 + sign branch x + t * sign branch (sign side (-m)) + 4*M^2 + 10*t^2*m^2 := by
  let y := t * increment M side branch m
  have hM := p.Mpos
  have ht := p.tpos
  have hx' : |sign branch x| ≤ 2*M := by rwa [abs_sign]
  have hy : |y| ≤ 2*t*|m| := increment_bound p side branch
  have hzy : |y| ≤ 1 := by
    refine hy.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hm ht.le,p.tilt]
  have h1 : 0 ≤ 1 + sign branch x := by linarith only [(abs_le.mp hx').1,p.small]
  have h2 : 1 + sign branch x ≤ 3/2 := by linarith only [(abs_le.mp hx').2,p.small]
  have he : exp y ≤ 1 + y + y^2 := by
    linarith only [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hzy)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs,mul_pow (2*t) |m|,sq_abs] at hs
  have hxy : sign branch x * y ≤ 2*M * (2*t*|m|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hx' hy (abs_nonneg _) (by positivity)
  have hm2 : 8*M*t*|m| ≤ 4*M^2 + 4*t^2*m^2 := by
    have h := sq_nonneg (2*M - 2*t*|m|)
    rw [sub_sq,mul_pow (2*t),sq_abs] at h
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left he h1).trans ?_
  have hy' : y = t * sign branch (sign side (-m)) + 4*M*t*|m| := by
    unfold y increment
    ring
  linarith only [hy',hxy,hm2,hs,mul_le_mul_of_nonneg_right h2 (sq_nonneg y)]

lemma fair_exp (p : Params M t) (hm : |m| ≤ M) (hx : |x| ≤ 2*M)
    (side : Bool) :
    ((1+x) * exp (t * increment M side true m) +
     (1+ -x) * exp (t * increment M side false m))/2 ≤
    1 + 4*M^2 + 10*t^2*m^2 := by
  have h1 := tilted_exp_upper p hm hx side true
  have h2 := tilted_exp_upper p hm hx side false
  simp only [sign,if_true,Bool.false_eq_true,if_false] at h1 h2
  linarith only [h1,h2]

def reserve (t : ℝ) (L : Bool → ℝ) :=
  exp (t * (L true - log 2)) + exp (t * (L false - log 2))

lemma reserve_nn (t : ℝ) (L : Bool → ℝ) : 0 ≤ reserve t L := add_nonneg (exp_pos _).le (exp_pos _).le

lemma reserve_exit (ht : 0 < t) {L : Bool → ℝ} (h : ∃ side, log 2 ≤ L side) :
    1 ≤ reserve t L := by
  obtain ⟨side,hside⟩ := h
  have he := one_le_exp_iff.mpr (mul_nonneg ht.le (sub_nonneg.mpr hside))
  cases side
  · exact le_add_of_nonneg_of_le (exp_pos _).le he
  · exact le_add_of_le_of_nonneg he (exp_pos _).le

def advance (M : ℝ) (L : Bool → ℝ) (m : ℝ) (branch side : Bool) :=
  L side + increment M side branch m

lemma reserve_step (p : Params M t) (hm : |m| ≤ M) (hx : |x| ≤ 2*M)
    (L : Bool → ℝ) :
    ((1+x) * reserve t (advance M L m true) +
     (1+ -x) * reserve t (advance M L m false))/2 ≤
    reserve t L * (1 + 4*M^2 + 10*t^2*m^2) := by
  have hf (a b : Bool) :
      exp (t * (advance M L m a b - log 2)) =
        exp (t * (L b - log 2)) * exp (t * increment M b a m) := by
    rw [← exp_add]
    congr 1
    unfold advance
    ring
  unfold reserve
  simp only [hf]
  linarith only [mul_le_mul_of_nonneg_left (fair_exp p hm hx true)
    (exp_pos (t*(L true-log 2))).le,
    mul_le_mul_of_nonneg_left (fair_exp p hm hx false) (exp_pos (t*(L false-log 2))).le]

end SampleCompression.StepTails
