import Conjectures.TriangleLogSaving.SM12.Update

noncomputable section
open MeasureTheory Finset
namespace AntiThree

-- Cube measure on a finite index set, using SM12.Update.
private theorem prod_integral {ι : Type} [Fintype ι] [DecidableEq ι] (P : Finset ι)
    (f : ι → ℝ → ℂ) :
    (∫ x in Set.Icc (0 : ι → ℝ) 1, ∏ p ∈ P, f p (x p)) =
      ∏ p ∈ P, ∫ u in Set.Icc (0:ℝ) 1, f p u := by
  let g (p : ι) (u : ℝ) := if p ∈ P then f p u else 1
  have h (x : ι → ℝ) : ∏ p ∈ P, f p (x p) = ∏ p, g p (x p) := by
    simp only [g, ← prod_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [h]
  change (∫ x, ∏ p, g p (x p) ∂Mesh12.cubeMeasure ι) = _
  rw [Mesh12.cube_measure_eq, integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) g]
  have he (p : ι) : (∫ u, g p u ∂Mesh12.unitMeasure) =
      if p ∈ P then (∫ u in Set.Icc (0:ℝ) 1, f p u) else 1 := by
    by_cases hp : p ∈ P
    · simp [g, hp, Mesh12.unitMeasure, Mesh12.unitSeg]
    · simp [g, hp, Mesh12.unitMeasure, Mesh12.unitSeg, Measure.real, Real.volume_Icc]
  simp_rw [he]
  simp only [← prod_filter, filter_mem_eq_inter, univ_inter]

theorem factor {ι : Type} [Fintype ι] [DecidableEq ι] (P : Finset ι)
    (A φ : ι → ℝ) (b t : ℝ) :
    ‖∫ x in Set.Icc (0 : ι → ℝ) 1,
      Complex.exp (Complex.I * ((t * (b + ∑ p ∈ P, A p *
        Real.cos (2*Real.pi*x p + φ p)) : ℝ) : ℂ))‖ =
      ∏ p ∈ P, ‖∫ u in Set.Icc (0:ℝ) 1,
        Complex.exp (Complex.I * ((t*A p*Real.cos (2*Real.pi*u+φ p) : ℝ) : ℂ))‖ := by
  let f (p : ι) (u : ℝ) :=
    Complex.exp (Complex.I * ((t*A p*Real.cos (2*Real.pi*u+φ p) : ℝ) : ℂ))
  have h (x : ι → ℝ) :
      Complex.exp (Complex.I * ((t * (b + ∑ p ∈ P, A p *
        Real.cos (2*Real.pi*x p + φ p)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t*b:ℝ) : ℂ)) * ∏ p ∈ P, f p (x p) := by
    rw [mul_add t, Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum,
      mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_sum]
    simp only [f, mul_assoc]
  simp_rw [h]
  rw [integral_const_mul, prod_integral, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    norm_prod]
end AntiThree
