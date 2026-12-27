import Conjectures.TriangleLogSaving.Zd04.Regular.Wave
import Conjectures.TriangleLogSaving.Zd04.Arc

noncomputable section
open Real Set Filter MeasureTheory ZetaWindow
namespace HalfLog.Regular

def density (g : ℂ → ℂ) (l : ℕ) (x t : ℝ) : ℂ :=
  weight g t * (scale (arc t) x ^ l * iteratedDeriv l kernel (scale (arc t) x))

variable {g : ℂ → ℂ}

lemma density_cont (hg : flat g) (l : ℕ) (x : ℝ) :
    ContinuousOn (density g l x) (Ioo (-1) 1) := by
  intro t ht
  have hp := arc_pos ht
  have hw : ContinuousAt (weight g) t :=
    speed_cont.continuousAt.mul ((hg.1 _ hp).continuousAt.comp arc_cont.continuousAt)
  have hs : ContinuousAt (fun u => scale (arc u) x) t :=
    arc_cont.continuousAt.mul continuousAt_const
  have hf := (kernel_analytic l (scale_pos hp x)).continuousAt.comp
    (f := fun u => scale (arc u) x) hs
  exact (hw.mul ((hs.pow l).mul hf)).continuousWithinAt

lemma scale_deriv (z : ℂ) (x : ℝ) : HasDerivAt (scale z) (2 * scale z x) x := by
  unfold scale
  convert ((hasDerivAt_id' x).const_mul 2).exp.ofReal_comp.const_mul z using 1
  push_cast
  ring

lemma scale_pow_deriv (z : ℂ) (x : ℝ) (l : ℕ) :
    HasDerivAt (fun y => scale z y ^ l) (2 * (l : ℂ) * scale z x ^ l) x := by
  convert (scale_deriv z x).fun_pow l using 1
  cases l with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

def slope (g : ℂ → ℂ) (l : ℕ) (x t : ℝ) : ℂ :=
  2 * (l : ℂ) * density g l x t + 2 * density g (l+1) x t

lemma density_deriv (g : ℂ → ℂ) (l : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun y => density g l y t) (slope g l x t) x := by
  have hh := (kernel_analytic l (scale_pos (arc_pos ht) x)).differentiableAt.hasDerivAt
  have hf := hh.comp x (scale_deriv (arc t) x)
  convert! ((scale_pow_deriv (arc t) x l).fun_mul hf).const_mul (weight g t) using 1
  unfold slope density
  rw [iteratedDeriv_succ, pow_succ]
  simp only [Function.comp_apply]
  ring

/- Flatness absorbs the inverse power of the height along the arc. -/
lemma density_bound (hg : flat g) (n l : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ∀ t ∈ Ioo (-1:ℝ) 1,
      ‖density g l x t‖ ≤ C * exp (-(n:ℝ) * (2*x)) := by
  obtain ⟨A, hA, hflat⟩ := hg.2 (n+l)
  obtain ⟨B, hB, hkernel⟩ := kernel_deriv_bound n l hn
  refine ⟨2*A*B, by positivity, fun x t ht => ?_⟩
  have hp := arc_pos ht
  have hw : ‖weight g t‖ ≤ 2 * (A * (arc t).im^(n+l)) := by
    rw [weight, norm_mul]
    exact mul_le_mul (speed_bound t) (hflat t ht) (norm_nonneg _) (by norm_num)
  have hs : ‖scale (arc t) x‖ = exp (2*x) := by
    rw [scale, norm_mul, arc_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [neg_mul, exp_neg, exp_nat_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [density, norm_mul, norm_mul, norm_pow, hs]
  calc
    _ ≤ 2 * (A * (arc t).im^(n+l)) *
        (exp (2*x)^l * ‖iteratedDeriv l kernel (scale (arc t) x)‖) * exp (2*x)^n := by
      gcongr
    _ = 2*A * (‖iteratedDeriv l kernel (scale (arc t) x)‖ * (scale (arc t) x).im^(n+l)) := by
      rw [scale_im, mul_pow, pow_add (exp (2*x))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hkernel _ (scale_pos hp x)) (by positivity)

lemma density_integrable (hg : flat g) (l : ℕ) (x : ℝ) :
    IntegrableOn (density g l x) (Ioo (-1) 1) := by
  obtain ⟨C, _, hb⟩ := density_bound hg 1 l le_rfl
  have hi : IntegrableOn (fun _ : ℝ => C * exp (-1 * (2*x))) (Ioo (-1) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine Integrable.mono' hi ((density_cont hg l x).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [Nat.cast_one] using hb x t ht

lemma slope_bound (hg : flat g) (l : ℕ) (b : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Ioo (-1:ℝ) 1, ∀ x ∈ Ioi b, ‖slope g l x t‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := density_bound hg 1 l le_rfl
  obtain ⟨B, hB, hb⟩ := density_bound hg 1 (l+1) le_rfl
  refine ⟨‖2*(l:ℂ)‖ * (A * exp (-1 * (2*b))) + ‖(2:ℂ)‖ * (B * exp (-1 * (2*b))),
    fun t ht x hx => ?_⟩
  have he : exp (-(↑(1:ℕ) : ℝ) * (2*x)) ≤ exp (-1 * (2*b)) := by
    apply exp_monotone
    norm_num
    linarith [show b < x from hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (2 * (l:ℂ)) _, norm_mul (2:ℂ) (density g (l+1) x t)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((ha x t ht).trans (mul_le_mul_of_nonneg_left he hA.le))
      (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((hb x t ht).trans (mul_le_mul_of_nonneg_left he hB.le))
      (norm_nonneg _))

end HalfLog.Regular
