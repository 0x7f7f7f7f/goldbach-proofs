import Conjectures.TriangleLogSaving.Zj01.Base

open MeasureTheory
noncomputable section
namespace ZJ

private theorem lower_point {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc r (2*r)) :
    -Real.log (8/9) ≤ |Real.log (x+r+r) - 2*Real.log (x+r) + Real.log x| := by
  have h : 0 < x := lt_of_lt_of_le hr hx.1
  have hq : (x+r+r)*x / (x+r)^2 ≤ 8/9 := by
    apply (div_le_iff₀ (by positivity : 0 < (x+r)^2)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ x+4*r by positivity)]
  have hl := Real.log_le_log (by positivity) hq
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) h.ne',
    Real.log_pow, Nat.cast_ofNat] at hl
  refine le_trans ?_ (neg_le_abs _)
  linarith

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1/4 →
    c*r ≤ ∫ x in I₀, |L ((x:ℂ)+r+r)-2*L ((x:ℂ)+r)+L (x:ℂ)| := by
  refine ⟨-Real.log (8/9), neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)), ?_⟩
  intro r hr hr'
  simp only [L, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  have h₀ : IntegrableOn Real.log I₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have h₁ : IntegrableOn (fun x : ℝ => Real.log (x+r)) I₀ := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.log (by fun_prop) ?_
    intro x hx
    exact (add_pos_of_nonneg_of_pos hx.1 hr).ne'
  have h₂ : IntegrableOn (fun x : ℝ => Real.log (x+r+r)) I₀ := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.log (by fun_prop) ?_
    intro x hx
    exact (add_pos (add_pos_of_nonneg_of_pos hx.1 hr) hr).ne'
  let f := fun x : ℝ => |Real.log (x+r+r) - 2*Real.log (x+r) + Real.log x|
  have hf : IntegrableOn f I₀ :=
    Integrable.abs (Integrable.add (Integrable.sub h₂ (Integrable.const_mul h₁ 2)) h₀)
  have hs : Set.Icc r (2*r) ⊆ I₀ := Set.Icc_subset_Icc hr.le (by linarith)
  calc
    -Real.log (8/9) * r = ∫ _x in Set.Icc r (2*r), -Real.log (8/9) := by
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
      ring
    _ ≤ ∫ x in Set.Icc r (2*r), f x :=
      setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) (hf.mono_set hs) measurableSet_Icc
        (fun _ hx => lower_point hr hx)
    _ ≤ ∫ x in I₀, f x :=
      setIntegral_mono_set hf (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ hx => hs hx)

end ZJ
