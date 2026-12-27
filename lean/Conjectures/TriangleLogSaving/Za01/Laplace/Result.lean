import Conjectures.TriangleLogSaving.Za01.Basic

/- Uniform domination on complex discs for the centered bilateral transform. -/
noncomputable section
open MeasureTheory Filter
namespace ZetaWindow

/- Pay for a linear exponent by shifting the exponential by log R. -/
private lemma laplace_capture {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    R * t ≤ R * Real.log R + Real.pi * Real.exp (2 * t) := by
  have h : t - Real.log R ≤ Real.exp t / R := by
    have he := Real.add_one_le_exp (t - Real.log R)
    rw [Real.exp_sub, Real.exp_log hR] at he
    linarith
  have hex : Real.exp t ≤ Real.pi * Real.exp (2 * t) := by
    refine (Real.exp_le_exp.mpr (show t ≤ 2 * t by linarith)).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Real.pi_gt_three])
  linarith [(le_div_iff₀ hR).mp h]

theorem decay_super {a : ℝ} {f : ℝ → ℝ} (hb : decay a f) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-k * |x|) := by
  obtain ⟨C, hC, hf⟩ := hb
  let R := 1 + |a| + |k|
  have hR : 0 < R := by unfold R; positivity
  refine ⟨C * Real.exp (R * Real.log R), by positivity, fun x => (hf x).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hs : a + k ≤ R := by unfold R; linarith [le_abs_self a, le_abs_self k]
  linarith [laplace_capture hR (abs_nonneg x), mul_le_mul_of_nonneg_right hs (abs_nonneg x)]

private lemma laplace_mass : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero, mul_one]

private lemma laplace_tail : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [laplace_mass]
  norm_num

private def laplaceCost (a r : ℝ) (j : ℕ) : ℝ :=
  let R := 2 + |a| + r + (j : ℝ)
  R * Real.log R

private lemma laplace_bound {a C r : ℝ} {f : ℝ → ℝ} (hC : 0 < C)
    (hf : ∀ x : ℝ, |f x| ≤ C * Real.exp (a * |x| - Real.pi * Real.exp (2 * |x|)))
    {s : ℂ} (hs : ‖s‖ ≤ r) (j : ℕ) (x : ℝ) :
    ‖(x : ℂ)^j * Complex.exp ((s-1/2)*x) * f x‖ ≤
      C * Real.exp (laplaceCost a r j) * Real.exp (-|x|) := by
  have hr := (norm_nonneg s).trans hs
  have hp : |x| ^ j ≤ Real.exp ((j : ℝ) * |x|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [Real.add_one_le_exp |x|]) j
  have hs' : ‖s - 1/2‖ ≤ r + 1 := by
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith
  have hz : ((s-1/2) * (x : ℂ)).re ≤ (r+1) * |x| := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs' (abs_nonneg x)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ Real.exp ((j : ℝ) * |x|) * Real.exp ((r+1) * |x|) *
        (C * Real.exp (a * |x| - Real.pi * Real.exp (2 * |x|))) :=
      mul_le_mul (mul_le_mul hp (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le (Real.exp_pos _).le)
        (hf x) (abs_nonneg _) (by positivity)
    _ = C * Real.exp ((j : ℝ) * |x| + (r+1) * |x| +
        (a * |x| - Real.pi * Real.exp (2 * |x|))) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      unfold laplaceCost
      dsimp only
      have hR : 0 < 2 + |a| + r + (j : ℝ) := by positivity
      linarith [laplace_capture hR (abs_nonneg x),
        mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg x)]

theorem decay_integrable {a : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hb : decay a f)
    (s : ℂ) (j : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ)^j * Complex.exp ((s-1/2)*x) * f x) := by
  obtain ⟨C, hC, hf⟩ := hb
  apply (laplace_tail.const_mul (C * Real.exp (laplaceCost a ‖s‖ j))).mono'
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ (laplace_bound hC hf le_rfl j)

private lemma laplace_hasDeriv {a : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hb : decay a f)
    (s : ℂ) (j : ℕ) :
    HasDerivAt (fun z => J f z j) (J f s (j+1)) s := by
  let F (n : ℕ) (z : ℂ) (x : ℝ) := (x : ℂ)^n * Complex.exp ((z-1/2)*x) * f x
  have hF (n : ℕ) (z : ℂ) : Integrable (F n z) := decay_integrable hc hb z n
  obtain ⟨C, hC, hf⟩ := hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F j) (F' := F (j+1))
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun z => (hF j z).aestronglyMeasurable) (hF j s)
    (hF (j+1) s).aestronglyMeasurable ?_
    (laplace_tail.const_mul (C * Real.exp (laplaceCost a (‖s‖+1) (j+1)))) ?_).2
  · exact ae_of_all _ fun x z hz => laplace_bound hC hf (norm_lt_of_mem_ball hz).le (j+1) x
  · refine ae_of_all _ fun x z _ => ?_
    have h := (((hasDerivAt_id' z).sub_const (1/2 : ℂ)).mul_const (x : ℂ)).cexp
    unfold F
    convert (h.const_mul ((x : ℂ)^j)).mul_const (f x : ℂ) using 1
    ring

theorem trans_deriv {a : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hb : decay a f)
    (s : ℂ) (j : ℕ) : iteratedDeriv j (trans f) s = J f s j := by
  induction j generalizing s with
  | zero => simp [trans, J]
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (trans f) = fun z => J f z j from funext ih]
    exact (laplace_hasDeriv hc hb s j).deriv

theorem trans_diff {a : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hb : decay a f) :
    Differentiable ℂ (trans f) := by
  intro s
  have he : trans f = fun z => J f z 0 := by funext z; simp [trans, J]
  rw [he]
  exact (laplace_hasDeriv hc hb s 0).differentiableAt

private lemma laplace_cost_bound {a C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    laplaceCost a r 0 + 2*C ≤
      ((2+|a|) * (2*(2+|a|)+1) + 4*C) * ((1+r) * Real.log (2+r)) := by
  let B := 2 + |a|
  have hB : 0 < B := by unfold B; positivity
  have hlog : 1/2 ≤ Real.log (2+r) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2 + r by linarith)
    linarith [Real.log_two_gt_d9]
  have hlin : B + r ≤ B * (1+r) := by
    have : 1 ≤ B := by unfold B; linarith [abs_nonneg a]
    nlinarith
  have hsize : Real.log (B+r) ≤ (2*B+1) * Real.log (2+r) := by
    have hmul : B+r ≤ B * (2+r) := by linarith
    refine (Real.log_le_log (by positivity) hmul).trans ?_
    rw [Real.log_mul hB.ne' (by positivity)]
    nlinarith [Real.log_le_self hB.le]
  have hprod := mul_le_mul hlin hsize (Real.log_nonneg (by unfold B; linarith [abs_nonneg a]))
    (by positivity)
  have hconst : 2*C ≤ 4*C * ((1+r) * Real.log (2+r)) := by
    have : 1/2 ≤ (1+r) * Real.log (2+r) := by nlinarith
    nlinarith
  simp only [laplaceCost, Nat.cast_zero, add_zero]
  change (B+r) * Real.log (B+r) + 2*C ≤ (B*(2*B+1)+4*C) * ((1+r)*Real.log (2+r))
  linarith

theorem trans_growth {a : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hb : decay a f) :
    growth (trans f) := by
  have hi (s : ℂ) := (decay_integrable hc hb s 0).norm
  obtain ⟨C, hC, hf⟩ := hb
  refine ⟨(2+|a|) * (2*(2+|a|)+1) + 4*C, by positivity, fun s => ?_⟩
  let M := C * Real.exp (laplaceCost a ‖s‖ 0)
  have hu : ‖trans f s‖ ≤ ∫ x : ℝ, M * Real.exp (-|x|) := by
    unfold trans
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ (laplace_tail.const_mul M) ?_)
    · simpa only [pow_zero, one_mul] using hi s
    · intro x
      simpa only [pow_zero, one_mul] using laplace_bound hC hf (le_refl ‖s‖) 0 x
  rw [integral_const_mul, laplace_mass] at hu
  refine hu.trans (le_trans ?_ (Real.exp_le_exp.mpr (laplace_cost_bound (a := a) hC (norm_nonneg s))))
  rw [Real.exp_add]
  unfold M
  calc
    _ = Real.exp (laplaceCost a ‖s‖ 0) * (2*C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2*C)]) (Real.exp_pos _).le

end ZetaWindow
