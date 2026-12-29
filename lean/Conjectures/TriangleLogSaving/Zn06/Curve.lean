import Conjectures.TriangleLogSaving.Zn06.Recover

/- Contour argument adapted from allezgavin's ZK04 Inverse, here with both
   signs of the real part and an extra moment for differentiation. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval Real
namespace OneSide

structure Trace (F : ℂ → ℂ) (C : ℝ) : Prop where
  reg : ∀ z : ℂ, |z.re| < 3 → AnalyticAt ℂ F z
  small : ∀ z : ℂ, |z.re| ≤ 2 → ‖F z‖ * (1+‖z‖)^4 ≤ C

def invRow (F : ℂ → ℂ) (a x t : ℝ) := F (point a t) * ix (point a t) x
def invLine (F : ℂ → ℂ) (a x : ℝ) := ∫ t, invRow F a x t
def dot (F : ℂ → ℂ) (z : ℂ) := F z * (-z)

variable {F : ℂ → ℂ} {C a : ℝ}

lemma trace_quad (h : Trace F C) (ha : |a| ≤ 2) (t : ℝ) :
    ‖F (point a t)‖ * (1+t^2) ≤ C ∧ ‖dot F (point a t)‖ * (1+t^2) ≤ C := by
  have he := h.small (point a t) (by simpa [point])
  have ht : |t| ≤ ‖point a t‖ := by simpa [point] using Complex.abs_im_le_norm (point a t)
  have hq : 1+t^2 ≤ (1+‖point a t‖)^2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg t) ht, sq_abs t, norm_nonneg (point a t)]
  constructor
  · apply le_trans _ he
    exact mul_le_mul_of_nonneg_left (hq.trans
      (pow_le_pow_right₀ (by simp) (by decide))) (norm_nonneg _)
  rw [dot,norm_mul,norm_neg,mul_assoc]
  apply le_trans _ he
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show 4 = 2+2 from rfl,pow_add]
  exact mul_le_mul (by nlinarith [norm_nonneg (point a t)]) hq (by positivity) (by positivity)

lemma Trace.cont (h : Trace F C) (ha : |a| ≤ 2) : Continuous (fun t => F (point a t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (h.reg _ (show |(point a t).re| < 3 by simp [point]; linarith)).continuousAt.comp
    (f := point a) (by unfold point; fun_prop)

lemma Trace.int (h : Trace F C) (ha : |a| ≤ 2) : Integrable (fun t => F (point a t)) :=
  integrable_quad (h.cont ha) C fun t => (trace_quad h ha t).1

lemma Trace.dot_int (h : Trace F C) (ha : |a| ≤ 2) : Integrable (fun t => dot F (point a t)) :=
  integrable_quad ((h.cont ha).mul (by unfold point; fun_prop)) C fun t => (trace_quad h ha t).2

lemma invRow_int (hi : Integrable (fun t => F (point a t))) (x : ℝ) : Integrable (invRow F a x) := by
  have hi' := hi.aestronglyMeasurable
  have hc : Continuous (fun t => ix (point a t) x) := by unfold point ix; fun_prop
  refine (hi.norm.mul_const (Real.exp (-a*x))).mono' (hi'.mul hc.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [invRow,norm_mul,ix_norm]

lemma invRow_norm (x t : ℝ) : ‖invRow F a x t‖ = ‖F (point a t)‖ * Real.exp (-a*x) := by
  rw [invRow,norm_mul,ix_norm]

lemma invLine_bound (he : ∀ t, ‖F (point a t)‖ * (1+t^2) ≤ C) (x : ℝ) :
    ‖invLine F a x‖ ≤ C*π * Real.exp (-a*x) := by
  have hh : ∀ t : ℝ, ‖invRow F a x t‖ * (1+t^2) ≤ C * Real.exp (-a*x) := by
    intro t
    rw [invRow_norm,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (he t) (Real.exp_pos _).le
  exact (quad_bound hh).trans_eq (mul_right_comm _ _ _)

private lemma rect_abs {b : ℝ} (ha : |a| ≤ 2) (hb : b ∈ [[(0:ℝ),a]]) : |b| ≤ 2 :=
  abs_le.mpr ⟨(le_min (by norm_num) (abs_le.mp ha).1).trans hb.1,
    hb.2.trans (max_le (by norm_num) (abs_le.mp ha).2)⟩

private lemma horizontal (h : Trace F C) (x : ℝ) (ha : |a| ≤ 2)
    {f : ℝ → ℝ} (hf : ∀ t, (f t)^2 = t^2) :
    Tendsto (fun t => ∫ u : ℝ in (0:ℝ)..a, invRow F u x (f t))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => C / (1+t^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun t => le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 1)) (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun t => C / (1+t^2) * Real.exp (2 * |x|) * |a - 0|) ?_ ?_
  · intro t
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have hb := rect_abs ha (uIoc_subset_uIcc hu)
    rw [invRow_norm]
    have ht : ‖F (point u (f t))‖ ≤ C / (1+t^2) := by
      rw [le_div_iff₀ (by positivity), ← hf t]
      exact (trace_quad h hb _).1
    refine mul_le_mul ht (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ((norm_nonneg _).trans ht)
    exact (le_abs_self _).trans (by rw [abs_mul,abs_neg]; gcongr)
  · simpa using (hlim.mul_const (Real.exp (2*|x|))).mul_const |a - 0|

lemma Trace.contour (h : Trace F C) (ha : |a| ≤ 2) (x : ℝ) :
    invLine F a x = invLine F 0 x := by
  have hneg := horizontal h x ha (f := fun t => -t) (fun _ => neg_sq _)
  have hpos := horizontal h x ha (f := id) (fun _ => rfl)
  have hv (b : ℝ) (hb : |b| ≤ 2) :=
    intervalIntegral_tendsto_integral (invRow_int (h.int hb) x) tendsto_neg_atTop_atBot tendsto_id
  have ht := (((hneg.sub hpos).add ((hv a ha).const_mul Complex.I)).sub
    ((hv 0 (by norm_num)).const_mul Complex.I))
  have hzero := tendsto_nhds_unique ht (b := (0 : ℂ)) (by
    refine tendsto_const_nhds.congr (fun t => ?_)
    symm
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z => F z * ix z x) (-(t : ℂ) * Complex.I) (a + t * Complex.I) (by
        intro z hz
        have hza : z.re ∈ [[(0 : ℝ),a]] := by simpa using hz.1
        have hz' := rect_abs ha hza
        apply DifferentiableAt.differentiableWithinAt
        exact (h.reg z (by linarith)).differentiableAt.mul
          (by unfold ix; fun_prop : DifferentiableAt ℂ (fun z => ix z x) z))
    simpa [smul_eq_mul,invRow,point] using hrect)
  simp only [sub_self, zero_add, sub_eq_zero] at hzero
  exact mul_left_cancel₀ Complex.I_ne_zero hzero

end OneSide
