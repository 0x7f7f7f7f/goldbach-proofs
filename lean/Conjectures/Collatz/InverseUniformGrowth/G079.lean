import Conjectures.Collatz.InverseUniformGrowth.G078
import Mathlib.Analysis.SpecialFunctions.Pow.Real
section
 



noncomputable section

namespace Ternary.Pressure

open Finset Real

 
theorem finite_exp {α : Type*} (S : Finset α) (p x : α → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (h1 : (∑ i ∈ S, p i) = 1) :
    exp (∑ i ∈ S, p i * x i) ≤ ∑ i ∈ S, p i * exp (x i) := by
  let X := ∑ i ∈ S, p i * x i
  have hc : (∑ i ∈ S, p i * (x i - X + 1)) = 1 := by
    simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul, h1]
    change X - 1 * X + 1 = 1
    ring
  calc
    exp X = (∑ i ∈ S, p i * (x i - X + 1)) * exp X := by rw [hc, one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum ?_
      intro i hi
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
      calc
        _ ≤ exp (x i - X) * exp X :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le
        _ = exp (x i) := by rw [← exp_add, sub_add_cancel]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


 
theorem subset_mean (p : Finset ι → ℝ) (g : ι → ℝ) {θ : ℝ}
    (hi : ∀ i, (∑ S with i ∈ S, p S) = θ) :
    (∑ S, p S * ∑ i ∈ S, g i) = ∑ i, θ * g i := by
  have he (S : Finset ι) :
      (∑ i ∈ S, g i) = ∑ i, if i ∈ S then g i else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← hi i, sum_filter, sum_mul]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero]


 
theorem product_bound (p : Finset ι → ℝ) (hp : ∀ S, 0 ≤ p S) (h1 : (∑ S, p S) = 1)
    {s : ℝ} (hs : 0 < s) (hi : ∀ i, (∑ S with i ∈ S, p S) = s / 2)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, (f i) ^ s) ≤ ∑ S, p S * ∏ i ∈ S, (f i) ^ 2 := by
  by_cases h0 : ∃ i, f i = 0
  · obtain ⟨i, he⟩ := h0
    have hz : (f i) ^ s = 0 := by rw [he, Real.zero_rpow hs.ne']
    rw [prod_eq_zero (mem_univ i) hz]
    exact sum_nonneg (fun S _ =>
      mul_nonneg (hp S) (prod_nonneg (fun _ _ => sq_nonneg _)))
  have hpos (i : ι) : 0 < f i :=
    lt_of_le_of_ne (hf i) (fun h => h0 ⟨i, h.symm⟩)
  let g (i : ι) := log ((f i) ^ 2)
  have hg (S : Finset ι) : exp (∑ i ∈ S, g i) = ∏ i ∈ S, (f i) ^ 2 := by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun i _ => Real.exp_log (pow_pos (hpos i) 2))
  calc
    _ = exp (∑ i, s / 2 * g i) := by
      rw [Real.exp_sum]
      refine prod_congr rfl ?_
      intro i _
      rw [Real.rpow_def_of_pos (hpos i)]
      congr 1
      unfold g
      rw [Real.log_pow]
      push_cast
      ring
    _ = exp (∑ S, p S * ∑ i ∈ S, g i) := by rw [subset_mean p g hi]
    _ ≤ ∑ S, p S * exp (∑ i ∈ S, g i) :=
      finite_exp univ p (fun S => ∑ i ∈ S, g i) (fun S _ => hp S) h1
    _ = _ := sum_congr rfl (fun S _ => by rw [hg S])

 
theorem balanced_product [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 2) :
    ∃ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      (∀ i, (∑ S with i ∈ S, p S) = s / 2) ∧
      (∀ S, 0 < p S →
        s / 2 * (∑ i, z i) - univ.sup' univ_nonempty z ≤ ∑ i ∈ S, z i) ∧
      ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) →
        (∏ i, (f i) ^ s) ≤ ∑ S, p S * ∏ i ∈ S, (f i) ^ 2 := by
  have hθ : s / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hs], by linarith only [hu]⟩
  obtain ⟨p, hp, h1, hi, hS⟩ := balanced_subset z hz hθ
  exact ⟨p, hp, h1, hi, hS, product_bound p hp h1 hs hi⟩

end Ternary.Pressure
end
end
