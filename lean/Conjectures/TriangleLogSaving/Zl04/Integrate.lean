import Conjectures.TriangleLogSaving.Zl04.Series
import Conjectures.TriangleLogSaving.Zl04.Weight

/- Integrate the even Taylor series from Series, with the jets of Weight
   based on xiao-qiu-qiu's Za01 function phi. -/

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone

private lemma int_sum_abs {μ : Measure ℝ} (F : ℕ → ℝ → ℝ)
    (hi : ∀ k, Integrable (F k) μ) (hs : Summable fun k => ∫ x, ‖F k x‖ ∂μ) :
    Integrable (fun x => ∑' k, ‖F k x‖) μ := by
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun k x => ‖F k x‖) (fun k => (hi k).norm) (by simpa using hs)
  by_cases hz : (∫ x, ∑' k, ‖F k x‖ ∂μ) = 0
  · have he (k : ℕ) : (fun x => ‖F k x‖) =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg _) (hi k).norm).mp
      exact le_antisymm ((le_hasSum h k (fun i _ => integral_nonneg (fun _ => norm_nonneg _))).trans
        hz.le) (integral_nonneg (fun _ => norm_nonneg _))
    refine (integrable_zero ℝ ℝ μ).congr ?_
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [Pi.zero_apply] at hx
    simp [hx]
  exact Integrable.of_integral_ne_zero hz

private lemma fact_major (B R h : ℝ) (hB : 0 < B) (hR : 0 < R) (n s : ℕ) :
    |2 * ((n.factorial : ℝ)⁻¹ * h^n)| * (B * R^(n+s) * (n+s).factorial) ≤
      (2 * B * (2*R)^s * s.factorial) * (2*R*|h|)^n := by
  rw [abs_mul, abs_mul, abs_inv, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (increase s n)
    (by positivity : 0 ≤ B * R^(n+s))) (by positivity)).trans_eq ?_
  rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]
  field_simp

theorem integrate (μ : Measure ℝ) (f : ℝ → ℝ) (t B R : ℝ) (hR : 48 ≤ R)
    (hi : ∀ k : ℕ, Integrable (fun x => f x * jet k (x+t)) μ)
    (hb : ∀ k : ℕ, (∫ x, |f x * jet k (x+t)| ∂μ) ≤ B * R^(2*k) * (2*k).factorial)
    (hB : 0 < B) (j : ℕ) (h : ℝ) (hh : 2 * R * |h| < 1) :
    Integrable (fun x => f x * jet j (x+(t+h)) + f x * jet j (x+(t-h))) μ ∧
    HasSum (fun k : ℕ => (2 * (((2*k).factorial:ℝ)⁻¹ * h^(2*k))) *
      ∫ x, f x * jet (k+j) (x+t) ∂μ)
     (∫ x, f x * jet j (x+(t+h)) + f x * jet j (x+(t-h)) ∂μ) := by
  have hR' : 0 < R := by linarith
  let a := fun k : ℕ => 2 * (((2*k).factorial:ℝ)⁻¹ * h^(2*k))
  let F := fun (k : ℕ) (x : ℝ) => a k * (f x * jet (k+j) (x+t))
  have hF (k : ℕ) : Integrable (F k) μ := (hi (k+j)).const_mul _
  have hsum : Summable (fun k => ∫ x, ‖F k x‖ ∂μ) := by
    have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ 2*R*|h|) hh
    have hi2 : Function.Injective (fun k : ℕ => 2*k) := by intro m n hmn; dsimp only at hmn; omega
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) ((hg.comp_injective hi2).mul_left (2*B*(2*R)^(2*j)*(2*j).factorial))
    simp only [F, Real.norm_eq_abs, abs_mul (a k), integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hb (k+j)) (abs_nonneg _)).trans ?_
    rw [Nat.mul_add]
    exact fact_major B R h hB hR' (2*k) (2*j)
  have hh' : 48 * |h| < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hh
  have hp (x : ℝ) : HasSum (fun k => F k x)
      (f x * jet j (x+(t+h)) + f x * jet j (x+(t-h))) := by
    rw [← mul_add, ← add_assoc, ← add_sub_assoc]
    refine ((twice j (x+t) h hh').mul_left (f x)).congr_fun fun k => ?_
    exact mul_left_comm _ _ _
  have he := funext fun x => (hp x).tsum_eq
  rw [← he]
  refine ⟨(int_sum_abs F hF hsum).mono' (AEStronglyMeasurable.tsum fun k => (hF k).1)
    (ae_of_all _ fun x => norm_tsum_le_tsum_norm (hp x).summable.norm), ?_⟩
  refine (hasSum_integral_of_summable_integral_norm hF hsum).congr_fun fun k => ?_
  exact (integral_const_mul (a k) (fun x => f x * jet (k+j) (x+t))).symm

end PhiCone
