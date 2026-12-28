import Conjectures.TriangleLogSaving.Zh08.Defs

open MeasureTheory Finset

namespace MoveEight

private theorem weighted {ι : Type} (J : Finset ι) (a : ι → ℝ) (F : ι → ℂ) :
    ‖∑ j ∈ J, (a j : ℂ) * F j‖^2 ≤ (∑ j ∈ J, a j ^ 2) * ∑ j ∈ J, ‖F j‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    J.sum_mul_sq_le_sq_mul_sq (fun j => |a j|) (fun j => ‖F j‖)

theorem power {ι : Type} (J : Finset ι) (F : ι → ℂ) :
    ‖∑ j ∈ J, F j‖^2 ≤ (J.card:ℝ) * ∑ j ∈ J, ‖F j‖^2 := by
  simpa using weighted J (fun _ => 1) F

theorem direct {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (h : ∀ p, good (fun x => f x p)) (k : Fin d → ℤ) :
    ‖(∫ x in B d, (((∑ p, (k p:ℝ)*f x p) / Real.sqrt (∑ p, (k p:ℝ)^2) : ℝ) : ℂ) * phase k x)‖^2 ≤
      ∑ p, ‖four (fun x => f x p) k‖^2 := by
  let : IsFiniteMeasure (volume.restrict (B d)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top.ne)
  have hc : Continuous (phase k) := by unfold phase; fun_prop
  have hi (p : Fin d) : Integrable (fun x => (f x p : ℂ) * phase k x)
      (volume.restrict (B d)) := by
    refine ((h p).1.integrable (by norm_num)).ofReal.mul_bdd (c := 1)
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    exact le_of_eq (by rw [phase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  let S := ∑ p, (k p : ℝ)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (x : Fin d → ℝ) :
      (((∑ p, (k p:ℝ)*f x p) / Real.sqrt S : ℝ) : ℂ) * phase k x =
        (∑ p, ((k p : ℝ) : ℂ) * ((f x p : ℂ) * phase k x)) / (Real.sqrt S : ℂ) := by
    rw [Complex.ofReal_div, div_mul_eq_mul_div, Complex.ofReal_sum, Finset.sum_mul]
    simp only [Complex.ofReal_mul, mul_assoc]
  change ‖(∫ x in B d, (((∑ p, (k p:ℝ)*f x p) / Real.sqrt S : ℝ) : ℂ) * phase k x)‖^2 ≤ _
  simp_rw [he]
  rw [integral_div, integral_finsetSum _ (fun p _ => (hi p).const_mul ((k p : ℝ) : ℂ))]
  simp_rw [integral_const_mul]
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hS]
  rcases hS.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [div_le_iff₀ hp, mul_comm _ S]
    exact weighted univ (fun p => (k p : ℝ)) (fun p => four (fun x => f x p) k)

end MoveEight
