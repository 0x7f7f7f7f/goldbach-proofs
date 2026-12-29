import Conjectures.TriangleLogSaving.Wp01.Defs

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

private lemma twoSided (L : ℝ) (z : ℂ) (hz : z.re = 1/2) :
    let K := fun t : ℝ => Complex.exp (z*t - 2 * ↑|t-L|)
    Integrable K ∧ (∫ t, K t) = 4 * Complex.exp (z*L) / (4-z^2) := by
  intro K
  have hl : 0 < (z+2).re := by simp [hz]; norm_num
  have hr : (z-2).re < 0 := by simp [hz]; norm_num
  have e1 : K =ᵐ[volume.restrict (Set.Iic L)] fun t : ℝ =>
      Complex.exp (-2*(L:ℂ)) * Complex.exp ((z+2)*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    dsimp [K]
    rw [← Complex.exp_add, abs_of_nonpos (sub_nonpos.mpr (Set.mem_Iic.mp ht))]
    push_cast
    congr 1
    ring
  have e2 : K =ᵐ[volume.restrict (Set.Ioi L)] fun t : ℝ =>
      Complex.exp (2*(L:ℂ)) * Complex.exp ((z-2)*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [K]
    rw [← Complex.exp_add, abs_of_pos (sub_pos.mpr (Set.mem_Ioi.mp ht))]
    push_cast
    congr 1
    ring
  have hi : Integrable K := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := L)]
    exact IntegrableOn.union (((integrableOn_exp_mul_complex_Iic hl L).const_mul _).congr e1.symm)
      (((integrableOn_exp_mul_complex_Ioi hr L).const_mul _).congr e2.symm)
  refine ⟨hi, ?_⟩
  have zn : z+2 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have zm : z-2 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hr; exact lt_irrefl _ hr
  rw [← integral_add_compl measurableSet_Iic hi (s := Set.Iic L), Set.compl_Iic,
    integral_congr_ae e1, integral_congr_ae e2, integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Iic hl, integral_exp_mul_complex_Ioi hr,
    ← mul_div_assoc, ← mul_div_assoc, mul_neg, ← Complex.exp_add, ← Complex.exp_add,
    show -2*(L:ℂ)+(z+2)*L = z*L by ring, show 2*(L:ℂ)+(z-2)*L = z*L by ring,
    show 4-z^2 = -((z+2)*(z-2)) by ring]
  field_simp
  ring

private lemma prod_exp (a b c d : ℂ) :
    Complex.exp a * (Complex.exp b * (4 * Complex.exp c / d)) =
      4 * Complex.exp (a + b + c) / d := by
  rw [Complex.exp_add, Complex.exp_add]
  ring

theorem identityPole (L h w : ℝ) (_hL : 0 ≤ L) (hh : 0 < h) (_hh1 : h ≤ 1) :
    IntegrableOn (fun u : ℝ => (Real.exp (u/2) : ℂ) * (ph (w*(L+u)) * pole (L+u) w)) (Set.Ioc 0 h) ∧
    Integrable (fun t : ℝ => ph (-(w*t)) *
      (↑(Real.exp (-2 * |t-L| - t/2) * (Real.exp (t+h) - Real.exp t)) : ℂ)) ∧
    (∫ u in Set.Ioc (0:ℝ) h, (Real.exp (u/2) : ℂ) * (ph (w*(L+u)) * pole (L+u) w)) =
      ph (w*L) * (∫ t : ℝ, ph (-(w*t)) *
        (↑(Real.exp (-2 * |t-L| - t/2) * (Real.exp (t+h) - Real.exp t)) : ℂ)) := by
  set z : ℂ := 1/2 - w*Complex.I
  have hz : z.re = 1/2 := by simp [z]
  have e1 : (fun u : ℝ => (Real.exp (u/2) : ℂ) * (ph (w*(L+u)) * pole (L+u) w)) =
      fun u : ℝ => (Real.exp u : ℂ) * (ph (w*L) * pole L w) := by
    funext u
    dsimp [ph,pole]
    push_cast
    rw [prod_exp, prod_exp]
    ring_nf
  have e2 : (fun t : ℝ => ph (-(w*t)) *
      (↑(Real.exp (-2 * |t-L| - t/2) * (Real.exp (t+h) - Real.exp t)) : ℂ)) =
      fun t : ℝ => Complex.exp (z*t - 2 * ↑|t-L|) * (↑(Real.exp h) - 1) := by
    funext t
    dsimp [ph]
    rw [Real.exp_add, show Real.exp t * Real.exp h - Real.exp t =
       Real.exp t * (Real.exp h - 1) by ring]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    unfold z
    ring_nf
  rw [e1, e2]
  obtain ⟨hK,intK⟩ := twoSided L z hz
  have hi : IntegrableOn (fun u : ℝ => (Real.exp u : ℂ)) (Set.Ioc 0 h) :=
    (show Continuous (fun u : ℝ => (Real.exp u : ℂ)) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  refine ⟨hi.mul_const _, hK.mul_const _, ?_⟩
  rw [integral_mul_const, integral_mul_const, intK, integral_complex_ofReal,
    ← intervalIntegral.integral_of_le hh.le, integral_exp, Real.exp_zero]
  push_cast
  change _ * (_ * pole L w) = _ * (pole L w * _)
  ring

end StepZ
