import Conjectures.TriangleLogSaving.Za01

/- We use xiao-qiu-qiu's centered transform from Za01 and Mathlib's
   Gaussian integral with a complex linear term. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone

private def kernelG (y : ℝ) := Real.exp (-(1:ℝ)*y^2) / √π
private def majorG (y : ℝ) := Real.exp 2 * Real.exp (-(1/2:ℝ)*y^2) / √π

private lemma kernel_pos (y : ℝ) : 0 < kernelG y := by unfold kernelG; positivity

private lemma kernel_int : Integrable kernelG :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).div_const _

private lemma major_int : Integrable majorG :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul _).div_const _

private lemma kernel_mass : ∫ y, kernelG y = 1 := by
  unfold kernelG
  rw [integral_div, integral_gaussian, div_one, div_self (by positivity)]

private lemma major_bound (y : ℝ) :
    kernelG y * Real.exp |y| * |y| ≤ majorG y := by
  refine (mul_le_mul_of_nonneg_left (show |y| ≤ Real.exp |y| by
    linarith [Real.add_one_le_exp |y|]) (mul_nonneg (kernel_pos _).le (Real.exp_pos _).le)).trans ?_
  unfold kernelG majorG
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_monotone
  nlinarith [sq_nonneg (|y|-2), sq_abs y]

private lemma abs_exp_int : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp [abs_of_nonpos (Set.mem_Iic.mp hx)]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp hx)]

private lemma gstep (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (C : ℝ) (hC : 0 < C) (hb : ∀ z, |deriv f z| ≤ C * Real.exp (-|z|))
    (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (x y : ℝ) :
    ‖kernelG y * f (x-c*y) - kernelG y * f x‖ ≤
      c * C * Real.exp (-|x|) * majorG y := by
  have hm := (convex_closedBall x |y|).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := C * Real.exp (-|x|) * Real.exp |y|) (fun z _ => hd z)
    (fun z hz => by
      rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
      refine (hb z).trans (mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) hC.le)
      rw [Metric.mem_closedBall, dist_comm, Real.dist_eq] at hz
      linarith [abs_sub_abs_le_abs_sub x z])
    (x := x) (y := x-c*y) (by simp)
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_right_comm, sub_self, zero_sub,
          abs_neg, abs_mul, abs_of_pos hc]
        exact mul_le_of_le_one_left (abs_nonneg y) hc')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_right_comm, sub_self, zero_sub,
    abs_neg, abs_mul, abs_of_pos hc] at hm
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos y)]
  refine (mul_le_mul_of_nonneg_left hm (kernel_pos y).le).trans ?_
  convert mul_le_mul_of_nonneg_left (major_bound y)
    (show 0 ≤ c * C * Real.exp (-|x|) by positivity) using 1
  ring

private lemma kernel_eval (c t : ℝ) :
    (∫ y : ℝ, (kernelG y : ℂ) * Complex.exp (Complex.I*t*(c*y : ℝ))) =
      Complex.exp (-(↑(c^2/4 : ℝ) : ℂ) * (t:ℂ)^2) := by
  have hs : (↑(√π) : ℂ) = (↑π : ℂ)^(1/2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have hz : (↑(√π) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √π ≠ 0)
  have he (y : ℝ) : (kernelG y : ℂ) * Complex.exp (Complex.I*t*(c*y : ℝ)) =
      Complex.exp ((-1:ℂ) * y^2 + (Complex.I*t*c)*y + 0) / ↑(√π) := by
    unfold kernelG
    push_cast
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_div, integral_cexp_quadratic (b := -1) (by norm_num), neg_neg, div_one, ← hs]
  rw [mul_div_cancel_left₀ _ hz]
  congr 1
  push_cast
  rw [mul_pow, mul_pow, Complex.I_sq]
  ring

private lemma gaussian_trans (f : ℝ → ℝ) (hd : Continuous f) (c : ℝ)
    (M : ℝ → ℝ) (hM : Integrable M)
    (hb : ∀ x y : ℝ, ‖kernelG y * f (x-c*y)‖ ≤ Real.exp (-|x|) * M y) (t : ℝ) :
    trans (fun x => ∫ y : ℝ, kernelG y * f (x-c*y)) (Complex.I*t + 1/2) =
      trans f (Complex.I*t + 1/2) * Complex.exp (-(↑(c^2/4 : ℝ) : ℂ) * (t:ℂ)^2) := by
  let e := fun x : ℝ => Complex.exp (Complex.I*t*x)
  let F := fun x y : ℝ => e x * (↑(kernelG y * f (x-c*y)) : ℂ)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (abs_exp_int.mul_prod hM).mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold F e Function.uncurry kernelG
      fun_prop
    · have he (x : ℝ) : ‖e x‖ = 1 := by
        unfold e
        rw [show Complex.I*t*x = (↑(t*x) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      simp only [Function.uncurry, F, norm_mul, he, one_mul, Complex.norm_real]
      simpa only [norm_mul] using hb z.1 z.2
  have hs (y : ℝ) : (∫ x, F x y) =
      trans f (Complex.I*t + 1/2) * ((kernelG y : ℂ) * e (c*y)) := by
    unfold ZetaWindow.trans
    simp only [add_sub_cancel_right]
    rw [← integral_add_right_eq_self (fun x => F x y) (c*y), ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold F e
    simp only [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul]
    ring
  calc
    _ = ∫ x, ∫ y, F x y := by
      unfold ZetaWindow.trans F e
      simp only [add_sub_cancel_right, integral_const_mul, integral_complex_ofReal]
    _ = ∫ y, ∫ x, F x y := integral_integral_swap hi
    _ = _ := by
      simp_rw [hs]
      rw [integral_const_mul]
      exact congrArg (trans f (Complex.I*t + 1/2) * ·) (kernel_eval c t)

theorem gaussian (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|) ∧
      |deriv f x| ≤ C * Real.exp (-|x|))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (g : ℝ → ℝ), 0 < δ ∧ Continuous g ∧
      (∀ x : ℝ, |g x - f x| ≤ ε * Real.exp (-|x|)) ∧
      ∀ t : ℝ, trans g (Complex.I*t + 1/2) =
        trans f (Complex.I*t + 1/2) * Complex.exp (-δ * (t:ℂ)^2) := by
  obtain ⟨C, hC, hf⟩ := hb
  let B := |∫ y, majorG y| + 1
  have hB : 0 < B := by unfold B; positivity
  let c := min 1 (ε/(C*B))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := min_le_left _ _
  have hcε : c * (C*B) ≤ ε := (le_div_iff₀ (by positivity : 0 < C*B)).mp (min_le_right _ _)
  let P := fun x y : ℝ => kernelG y * f (x-c*y)
  have hcont := hd.continuous
  have hp (x : ℝ) : Continuous (P x) := by unfold P kernelG; fun_prop
  have hbound (x y : ℝ) : ‖P x y‖ ≤ kernelG y * C := by
    unfold P
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos y)]
    apply mul_le_mul_of_nonneg_left _ (kernel_pos y).le
    exact (hf _).1.trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
  have hdiff := gstep f hd C hC (fun z => (hf z).2) c hc hc'
  refine ⟨c^2/4, fun x => ∫ y, P x y, by positivity, ?_, ?_, ?_⟩
  · refine continuous_of_dominated (F := P) (fun x => (hp x).aestronglyMeasurable)
      (fun x => ae_of_all _ (hbound x)) (kernel_int.mul_const C) (ae_of_all _ fun y => ?_)
    unfold P
    fun_prop
  · intro x
    have hi : Integrable (P x) :=
      (kernel_int.mul_const C).mono' (hp x).aestronglyMeasurable (ae_of_all _ (hbound x))
    have he : (∫ y, P x y) - f x = ∫ y, P x y - kernelG y * f x := by
      rw [integral_sub hi (kernel_int.mul_const _), integral_mul_const, kernel_mass, one_mul]
    rw [he, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (major_int.const_mul (c*C*Real.exp (-|x|))) (ae_of_all _ (hdiff x))).trans ?_
    rw [integral_const_mul]
    have hle : (∫ y, majorG y) ≤ B := by unfold B; linarith [le_abs_self (∫ y, majorG y)]
    calc
      _ ≤ c * C * Real.exp (-|x|) * B := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = c * (C * B) * Real.exp (-|x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcε (Real.exp_pos _).le
  · refine gaussian_trans f hcont c (fun y => c*C*majorG y + kernelG y*C)
      ((major_int.const_mul _).add (kernel_int.mul_const _)) ?_
    intro x y
    have hl : ‖kernelG y * f x‖ ≤ kernelG y * (C * Real.exp (-|x|)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos y)]
      exact mul_le_mul_of_nonneg_left (hf x).1 (kernel_pos y).le
    refine (norm_le_norm_sub_add (P x y) (kernelG y * f x)).trans ?_
    exact (add_le_add (hdiff x y) hl).trans_eq (by ring)

end PhiCone
