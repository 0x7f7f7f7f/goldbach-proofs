import Conjectures.TriangleLogSaving.Zd04.Basic

open MeasureTheory Set ZetaWindow

namespace HalfLog.Collision

variable {f g : ℝ → ℝ}

theorem value_bound (hf : ker f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C * Real.exp (-|x|) := by
  simpa only [iteratedDeriv_zero] using hf.2.1.2 0

/- The exponential remaining after the largest possible tilt in the strip
still absorbs every polynomial moment. -/
private theorem tail_integrable (j : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ j * Real.exp (-(1 / 2) * |x|)) := by
  have hi : IntegrableOn (fun x : ℝ ↦ |x| ^ j * Real.exp (-(1 / 2) * |x|)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ)) (p := 1) (b := 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) zero_lt_one (by norm_num)
    refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp [abs_of_pos (mem_Ioi.mp hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero]
  exact hi

private theorem reading_integrable (hf : ker f) {s : ℂ}
    (hl : 0 < s.re) (hr : s.re < 1) (j : ℕ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * x) * f x) := by
  obtain ⟨C, hC, hb⟩ := value_bound hf
  have hc := (hf.2.1.1 0).continuous
  apply ((tail_integrable j).const_mul C).mono'
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  refine ae_of_all _ fun x ↦ ?_
  have ht : ((s - 1 / 2) * (x : ℂ)).re - |x| ≤ -(1 / 2) * |x| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hb' : |(s - 1 / 2).re| ≤ 1 / 2 := by
      norm_num [abs_le]
      constructor <;> linarith
    have h := mul_le_mul_of_nonneg_right hb' (abs_nonneg x)
    rw [← abs_mul] at h
    linarith [le_abs_self ((s - 1 / 2).re * x)]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |x| ^ j * Real.exp ((s - 1 / 2) * (x : ℂ)).re * (C * Real.exp (-|x|)) :=
      mul_le_mul_of_nonneg_left (hb x) (by positivity)
    _ = C * (|x| ^ j * Real.exp (((s - 1 / 2) * (x : ℂ)).re - |x|)) := by
      rw [sub_eq_add_neg _ |x|, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

theorem moment_integrable (hf : ker f) (j : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ j * f x) := by
  have hi := reading_integrable hf (s := 1 / 2) (by norm_num) (by norm_num) j
  simpa only [sub_self, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re] using hi.re

theorem integrable (hf : ker f) : Integrable f := by
  simpa using moment_integrable hf 0

theorem add (hf : ker f) (hg : ker g) : ker (fun x ↦ f x + g x) := by
  refine ⟨fun x ↦ congrArg₂ (· + ·) (hf.1 x) (hg.1 x),
    ⟨fun l ↦ (hf.2.1.1 l).add (hg.2.1.1 l), ?_⟩, ?_⟩
  · intro j
    obtain ⟨A, ha, hb⟩ := hf.2.1.2 j
    obtain ⟨B, hc, hd⟩ := hg.2.1.2 j
    refine ⟨A + B, by positivity, fun x ↦ ?_⟩
    rw [iteratedDeriv_fun_add (hf.2.1.1 j).contDiffAt (hg.2.1.1 j).contDiffAt, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hb x) (hd x))
  · intro s hs
    refine ⟨(hf.2.2 s hs).1, fun j hj ↦ ?_⟩
    have h1 := (hf.2.2 s hs).2 j hj
    have h2 := (hg.2.2 s hs).2 j hj
    unfold J at h1 h2 ⊢
    simp only [Complex.ofReal_add, mul_add]
    rw [integral_add (reading_integrable hf hs.1 hs.2.1 j)
      (reading_integrable hg hs.1 hs.2.1 j), h1, h2, add_zero]

theorem scale (hf : ker f) (a : ℝ) : ker (fun x ↦ a * f x) := by
  refine ⟨fun x ↦ congrArg (a * ·) (hf.1 x),
    ⟨fun l ↦ contDiff_const.mul (hf.2.1.1 l), ?_⟩, ?_⟩
  · intro j
    obtain ⟨C, hC, hb⟩ := hf.2.1.2 j
    refine ⟨|a| * C + 1, by positivity, fun x ↦ ?_⟩
    rw [iteratedDeriv_const_mul_field, abs_mul, add_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg a)).trans
      (le_add_of_nonneg_right (by positivity))
  · intro s hs
    refine ⟨(hf.2.2 s hs).1, fun j hj ↦ ?_⟩
    calc
      J (fun x ↦ a * f x) s j = (a : ℂ) * J f s j := by
        unfold J
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ fun x ↦ ?_
        simp only [Complex.ofReal_mul]
        exact mul_left_comm _ _ _
      _ = 0 := by rw [(hf.2.2 s hs).2 j hj, mul_zero]

end HalfLog.Collision
