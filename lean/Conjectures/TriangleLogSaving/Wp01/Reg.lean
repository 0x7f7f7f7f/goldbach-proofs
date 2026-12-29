import Conjectures.TriangleLogSaving.Wp01.Defs

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ
open Set

private lemma R_bound (y : ℝ) (hy : 0 ≤ y) : |R y| ≤ (Real.log 4 + 5) * y := by
  have he : R y = Chebyshev.psi y - y := by
    rw [R, Chebyshev.psi_eq_sum_Icc]
    have h : Finset.Icc 0 ⌊y⌋₊ = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [he]
  have h := abs_sub (Chebyshev.psi y) y
  rw [abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg hy] at h
  linarith [Chebyshev.psi_le_const_mul_self hy]

private lemma delta_bound (h : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, |delta h t| ≤ D * Real.exp t := by
  refine ⟨(Real.log 4 + 5) * (Real.exp h + 1), by positivity, fun t => ?_⟩
  unfold delta
  refine (abs_sub _ _).trans ((add_le_add (R_bound _ (Real.exp_pos _).le)
    (R_bound _ (Real.exp_pos _).le)).trans_eq ?_)
  rw [Real.exp_add]
  ring

private lemma delta_meas (h : ℝ) : Measurable (delta h) := by
  have hs : Measurable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (Λ n : ℝ)) :=
    measurable_of_countable _
  have hr : Measurable R := (hs.comp Nat.measurable_floor).sub measurable_id
  unfold delta
  fun_prop

private lemma envelope (L : ℝ) : Integrable (fun t : ℝ => Real.exp (-|t-L|)) := by
  have h0 : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Iic (0 : ℝ)), Set.compl_Iic]
    refine integrableOn_union.mpr ⟨?_, ?_⟩
    · refine (integrableOn_exp_Iic 0).congr_fun (fun t ht => ?_) measurableSet_Iic
      simp [abs_of_nonpos (show t ≤ 0 from ht)]
    · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp [abs_of_pos (show 0 < t from ht)]
  exact h0.comp_sub_right L

private lemma intG (L h a : ℝ) (ha : 2 ≤ a) : Integrable (G a L h) := by
  obtain ⟨D,hD,hd⟩ := delta_bound h
  have hm : Measurable (G a L h) := by
    have := delta_meas h
    unfold G
    fun_prop
  refine ((envelope L).const_mul (D^2 * Real.exp L)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, G, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  calc
    _ ≤ Real.exp (-a * |t-L| - t) * (D * Real.exp t)^2 := by gcongr; exact hd t
    _ = D^2 * Real.exp (-a * |t-L| + t) := by
      rw [mul_pow, sq (Real.exp t), ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ D^2 * Real.exp (L + -|t-L|) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (t-L)), le_abs_self (t-L)]
    _ = _ := by rw [Real.exp_add, mul_assoc]

theorem reg (L h : ℝ) :
    Integrable (G 2 L h) ∧ Integrable (G 4 L h) ∧ Integrable (fun t : ℝ => (f L h t : ℂ)) := by
  refine ⟨intG L h 2 le_rfl, intG L h 4 (by norm_num), ?_⟩
  obtain ⟨D,hD,hd⟩ := delta_bound h
  have hm : Measurable (fun t : ℝ => (f L h t : ℂ)) := by
    have := delta_meas h
    unfold f
    fun_prop
  refine ((envelope L).const_mul (D * Real.exp (L/2))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, f, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-2 * |t-L| - t/2) * (D * Real.exp t) :=
      mul_le_mul_of_nonneg_left (hd t) (Real.exp_pos _).le
    _ ≤ D * Real.exp (L/2) * Real.exp (-|t-L|) := by
      rw [mul_left_comm, mul_assoc D, ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [le_abs_self (t-L), abs_nonneg (t-L)])) hD

end StepZ
