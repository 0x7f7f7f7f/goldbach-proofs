import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL
open Osc MeasureTheory Set Real

variable {m c x y r : ℝ} {b : Base}

def model (r : ℝ) := shape 1 (r^2) - 4/45
def tube (r : ℝ) := √(r^4 + 1)
def residual (r : ℝ) := r^2/(15*(tube r)^3)
def primitive (r : ℝ) := 4/45*(r^3/tube r - r)
def unitLoss (u : ℝ) := ∫ r in (0:ℝ)..u, residual r

lemma tube_pos (r : ℝ) : 0 < tube r := by
  unfold tube
  positivity

lemma tube_sq (r : ℝ) : tube r ^ 2 = r^4 + 1 := sq_sqrt (by positivity)
lemma tube_lb (r : ℝ) : r^2 ≤ tube r := by
  apply le_sqrt_of_sq_le
  rw [← pow_mul]
  exact le_add_of_nonneg_right zero_le_one

lemma tube_ct : Continuous tube := by unfold tube; fun_prop

lemma residual_ct : Continuous residual :=
  (continuous_id'.pow 2).div (continuous_const.mul (tube_ct.pow 3))
    (fun r => by change 15*tube r^3 ≠ 0; have := tube_pos r; positivity)
lemma residual_nn (r : ℝ) : 0 ≤ residual r := by
  have := tube_pos r
  exact div_nonneg (sq_nonneg r) (by positivity)

lemma model_eq (r : ℝ) :
    model r = (9*(r^2/tube r)-5*(r^2/tube r)^3)/45 - 4/45 := by
  unfold model shape tube
  rw [← pow_mul]

lemma model_ct : Continuous model := by
  have ht := (continuous_id'.pow 2).div tube_ct (fun r => (tube_pos r).ne')
  simp_rw [funext model_eq]
  exact ((continuous_const.mul ht).sub (continuous_const.mul (ht.pow 3))).div_const _
    |>.sub continuous_const

lemma primitive_deriv (r : ℝ) :
    HasDerivAt primitive (model r + residual r) r := by
  have ht : HasDerivAt tube ((4*r^3)/(2*tube r)) r := by
    simpa only [tube,Nat.cast_ofNat,show (4:ℕ)-1=3 by decide,mul_one] using!
      (((hasDerivAt_id' r).pow 4).add_const (1:ℝ)).sqrt (by change r^4 + 1 ≠ 0; positivity)
  have hd := ((((hasDerivAt_id' r).pow 3).div ht (tube_pos r).ne').sub
    (hasDerivAt_id' r)).const_mul (4/45:ℝ)
  convert hd using 1
  · rfl
  rw [model_eq,residual]
  norm_num
  have hp := tube_pos r
  field_simp
  ring_nf
  linear_combination -90*r^2 * tube_sq r

lemma model_integral (x : ℝ) :
    (∫ r in (0:ℝ)..x, model r) = primitive x - unitLoss x := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun r _ => primitive_deriv r) ((model_ct.add residual_ct).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (model_ct.intervalIntegrable _ _)
    (residual_ct.intervalIntegrable _ _),show primitive 0 = 0 by simp [primitive],sub_zero] at ht
  exact eq_sub_of_add_eq ht

lemma primitive_bound (hx : 0 < x) : |primitive x| ≤ 1/x^3 := by
  have ht := tube_pos x
  have hh := tube_lb x
  have he : primitive x = -(4/45*x/(tube x*(tube x+x^2))) := by
    unfold primitive
    field_simp
    linear_combination -tube_sq x
  rw [he,abs_neg,abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs := mul_le_mul hh (hh.trans (le_add_of_nonneg_right (sq_nonneg x)))
    (sq_nonneg _) ht.le
  linarith [pow_nonneg hx.le 4]

lemma residual_le (hx : 0 < x) : residual x ≤ 3/x^4 := by
  have ht := tube_pos x
  have hh := pow_le_pow_left₀ (sq_nonneg _) (tube_lb x) 3
  rw [residual,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_nonneg hx.le 6]

lemma loss_ge (hx : 1 ≤ x) : 1/1000 ≤ unitLoss x := by
  have h (r : ℝ) (hr : r ∈ Set.Icc (1/2:ℝ) 1) : 1/500 ≤ residual r := by
    have ht := tube_pos r
    have hl : tube r ≤ 2 := by
      have : 0 ≤ r := by linarith [hr.1]
      nlinarith [tube_sq r,pow_le_one₀ this hr.2 (n := 4)]
    rw [residual,le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ ht.le hl 3,hr.1]
  unfold unitLoss
  apply le_trans _ (intervalIntegral.integral_mono_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) hx (Filter.Eventually.of_forall residual_nn)
    (residual_ct.intervalIntegrable _ _))
  apply le_trans _ (intervalIntegral.integral_mono_on (by norm_num)
    intervalIntegrable_const (residual_ct.intervalIntegrable _ _) h)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  norm_num

lemma loss_delta (hx : 0 < x) (hy : x ≤ y) :
    |unitLoss y - unitLoss x| ≤ 1/x^3 := by
  have hp (r : ℝ) (hr : r ∈ Icc x y) := hx.trans_le hr.1
  have hi : IntervalIntegrable (fun r : ℝ => 3/r^4) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    exact continuousOn_const.div (continuousOn_id.pow 4) (fun r hr => pow_ne_zero 4 (hp r hr).ne')
  have hg (r : ℝ) (hr : r ∈ Icc x y) :
      HasDerivAt (fun t : ℝ => -(1/t^3)) (3/r^4) r := by
    have h := hp r hr
    convert ((hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).pow 3)
      (pow_ne_zero _ h.ne')).neg using 1
    norm_num
    field_simp
  have he := intervalIntegral.integral_add_adjacent_intervals
    (residual_ct.intervalIntegrable (μ := volume) 0 x) (residual_ct.intervalIntegrable x y)
  rw [unitLoss,unitLoss,← he,add_sub_cancel_left,abs_of_nonneg
    (intervalIntegral.integral_nonneg_of_forall hy residual_nn)]
  apply (intervalIntegral.integral_mono_on hy (residual_ct.intervalIntegrable _ _) hi
    (fun r hr => residual_le (hp r hr))).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hg r (by rwa [uIcc_of_le hy] at hr)) hi]
  linarith [show 0 ≤ 1/y^3 by have := hx.trans_le hy; positivity]

lemma shape_dilate {d : ℝ} (hd : 0 < d) (m u : ℝ) :
    shape (d^2*m) (d*u) = shape m u := by
  unfold shape
  rw [mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le,
    mul_div_mul_left _ _ hd.ne']

lemma shape_variance (m : ℝ) (hx : 0 < x) : shape (m/x^2) 1 = shape m x := by
  rw [← shape_dilate hx,mul_one,mul_div_cancel₀ _ (pow_ne_zero 2 hx.ne')]

lemma scaled_shape (hm : 0 < m) (hc : 0 < c) (r : ℝ) :
    shape m (c*r^2) - 4/45 = model (r / (quartic m / √c)) := by
  unfold model
  rw [← shape_dilate (Real.sqrt_pos.mpr hm) 1,Real.sq_sqrt hm.le,mul_one]
  have hs := Real.sqrt_pos.mpr hm
  congr 2
  rw [div_pow,div_pow,quartic,Real.sq_sqrt hs.le,Real.sq_sqrt hc.le]
  field_simp

lemma scaled_integral (hm : 0 < m) (hc : 0 < c) (x : ℝ) :
    (∫ r in (0:ℝ)..x, shape m (c*r^2) - 4/45) =
      (quartic m / √c) * (primitive (x / (quartic m / √c)) - unitLoss (x / (quartic m / √c))) := by
  have ha : 0 < quartic m / √c := by unfold quartic; positivity
  simp_rw [scaled_shape hm hc]
  rw [intervalIntegral.integral_comp_div model ha.ne',zero_div,smul_eq_mul,model_integral]

lemma scaled_error (hm : 0 < m) (hc : 0 < c) (hx : 0 < x)
    (hy : x ≤ y / (quartic m / √c)) :
    |(∫ r in (0:ℝ)..y, shape m (c*r^2) - 4/45) + (quartic m / √c) * unitLoss x| ≤
      (quartic m / √c) * (1/x^3 + 1/x^3) := by
  have ha : 0 < quartic m / √c := by unfold quartic; positivity
  rw [scaled_integral hm hc,← mul_add,abs_mul,abs_of_pos ha,show ∀ a b c : ℝ, a-b+c=a-(b-c) from fun _ _ _ => by ring]
  refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add ?_ (loss_delta hx hy))) ha.le
  exact (primitive_bound (hx.trans_le hy)).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le hy 3))

/-- Uniform cost on the rescaled half-neighbourhood, with a common coefficient
for each of the two systems of rows. -/
lemma critical_estimate (hm : 0 < m) (hu : m ≤ b.w 2) (hc : b.w (-1) ≤ c) :
    |(∫ r in (0:ℝ)..b.w 10, shape m (c*r^2) - 4/45) +
      (quartic m / √c) * unitLoss (b.w 8)| ≤ b.w (-21) := by
  have hp := (b.p _).trans_le hc
  have hi : 0 < quartic m / √c := by unfold quartic; positivity
  have hs : quartic m ≤ b.w 1 :=
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hu.trans
      (b.le (show (2:ℤ) ≤ 1*2*2 by decide))))).trans_eq
        (by rw [b.sqrt,b.sqrt])
  have hh : b.w (-1) ≤ √c :=
    (b.sqrt (-1)).ge.trans (Real.sqrt_le_sqrt ((b.le (by decide)).trans hc))
  have ha : quartic m / √c ≤ b.w 2 :=
    (div_le_div₀ (b.nn _) hs (b.p _) hh).trans_eq (b.div 1 (-1))
  have hy : b.w 8 ≤ b.w 10 / (quartic m / √c) := by
    rw [le_div_iff₀ hi]
    exact b.mul_le le_rfl ha hi.le (by decide)
  refine (scaled_error hm hp (b.p _) hy).trans ?_
  rw [b.pow,one_div,b.inv]
  exact b.mul_le ha (b.add (k := -23) (by decide) (by decide))
    (add_nonneg (b.nn _) (b.nn _)) (by decide)

end Twist.RL
end
