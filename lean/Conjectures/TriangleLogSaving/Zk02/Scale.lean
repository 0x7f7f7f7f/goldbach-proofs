import Conjectures.TriangleLogSaving.Zk02.Mode
import Conjectures.TriangleLogSaving.Zk02.Tools

/- Gaussian majorants and the change of scale follow allezgavin's ZE01.Pulse.
   Keeping the cosh remainder separate preserves the sharp factor 1/8. -/
noncomputable section
open MeasureTheory ZE
open scoped Real
namespace StableZ

private lemma excess (x : ℝ) :
    (Real.cosh (x/2) - 1) * Real.exp (-(x^2)) ≤ x^2/8 := by
  calc
    _ ≤ (Real.exp (x^2/8) - 1) * Real.exp (-(x^2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      refine sub_le_sub ?_ le_rfl
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      linarith
    _ ≤ (Real.exp (x^2/8) - 1) * Real.exp (-(x^2/8)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    _ = 1 - Real.exp (-(x^2/8)) := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := by linarith [Real.add_one_le_exp (-(x^2/8))]

theorem scale : ∀ a : ℝ, 0 < a → fast 4 (raw a) ∧ sym (raw a) ∧ (∀ x, 0 ≤ raw a x) ∧
    (1 - π^2/(4*a^2))*((∫ x, K x)/a) ≤ (∫ x, raw a x) ∧
    cost (raw a) - (∫ x, raw a x) ≤ (π^2/(32*a^2))*((∫ x, K x)/a) := by
  intro a ha
  obtain ⟨hc,hn,hs,hmax,hi,hj,_,he⟩ := mode
  have hn' (x : ℝ) : 0 ≤ raw a x := mul_nonneg (Real.exp_pos _).le (hn _)
  have hf : fast 4 (raw a) := by
    refine ⟨by unfold raw; fun_prop, 4 * Real.exp 4, by positivity, fun x => ?_⟩
    rw [abs_of_nonneg (hn' _), raw, mul_comm, mul_assoc 4, ← Real.exp_add]
    exact mul_le_mul (hmax _) (Real.exp_le_exp.mpr (by
      nlinarith [sq_abs x, sq_nonneg (|x|-2)])) (Real.exp_pos _).le (by norm_num)
  refine ⟨hf, ?_, hn', ?_⟩
  · intro x
    rw [raw, raw, neg_sq, mul_neg, hs]
  have h2 := nSlow (by norm_num : (2:ℝ) ≤ 4) hf
  have hi' : Integrable (fun x => K (a*x)) := hi.comp_mul_left' ha.ne'
  have hj' : Integrable (fun x => x^2 * K (a*x)) := by
    convert (hj.comp_mul_left' ha.ne').const_mul (a^2)⁻¹ using 1
    ext x
    field_simp
  have h0 : (∫ x, K (a*x)) = (∫ x, K x)/a := by
    rw [Measure.integral_comp_mul_left K, abs_of_pos (by positivity), smul_eq_mul, div_eq_inv_mul]
  have hm : (∫ x : ℝ, x^2*K (a*x)) = (π^2/(4*a^2))*((∫ x, K x)/a) := by
    calc
      _ = (a^2)⁻¹ * (∫ x : ℝ, (a*x)^2 * K (a*x)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        field_simp
      _ = _ := by
        rw [Measure.integral_comp_mul_left (fun x => x^2 * K x), abs_of_pos (by positivity),
          smul_eq_mul, he]
        ring
  constructor
  · have h := integral_mono (hi'.sub hj') (nInt h2) (fun x => by
      change K (a*x) - x^2*K (a*x) ≤ Real.exp (-(x^2))*K (a*x)
      rw [← one_sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(x^2))]) (hn _))
    simp only [Pi.sub_apply] at h
    rw [integral_sub hi' hj', h0, hm] at h
    linarith
  · have h := integral_mono ((nCostInt h2).sub (nInt h2)) (hj'.const_mul (1/8)) (fun x => by
      change Real.cosh (x/2)*raw a x - raw a x ≤ 1/8 * (x^2*K (a*x))
      rw [← sub_one_mul, raw, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [excess x]) (hn _))
    simp only [Pi.sub_apply] at h
    rw [integral_sub (nCostInt h2) (nInt h2), integral_const_mul, hm] at h
    unfold cost
    convert h using 1
    ring

end StableZ
