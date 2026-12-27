import Mathlib

/-! 用可分离的指数权重计数。只需要二次矩，无须假设余类计数彼此独立。 -/

open Finset Real
namespace DM02
noncomputable section

private def cap (R t : ℝ) := exp (min t 0 / R)

private theorem cap_mono {R : ℝ} (hR : 0 < R) (t : ℝ) : cap R (t-1) ≤ cap R t :=
  exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_min_right _ (by linarith)) hR.le)

private theorem cap_step {R t : ℝ} (hR : 0 < R) (ht : t ≤ 0) :
    exp (-(t^2) / R^2) ≤ 3*(R+1)*(cap R t - cap R (t-1)) := by
  have hsq : -(t^2) / R^2 ≤ 1 + t / R := by
    field_simp
    nlinarith [sq_nonneg (2*t+R)]
  have hshift : exp ((t-1)/R) ≤ R * (exp (t/R) - exp ((t-1)/R)) := by
    have hs := mul_le_mul_of_nonneg_right (add_one_le_exp (1/R)) (exp_pos ((t-1)/R)).le
    rw [← exp_add, ← add_div, show 1+(t-1) = t by ring] at hs
    field_simp at hs
    linarith
  rw [cap, cap, min_eq_left ht, min_eq_left (by linarith : t-1 ≤ 0)]
  calc
    _ ≤ exp (1+t/R) := exp_le_exp.mpr hsq
    _ ≤ 3 * exp (t/R) := by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (exp_pos _).le
    _ ≤ _ := by linarith

private theorem majorize {R : ℝ} (hR : 0 < R) (t : ℝ) :
    exp (-(t^2)/R^2) ≤ 3*(R+1)*
      ((cap R t - cap R (t-1)) + (cap R (-t) - cap R (-t-1))) := by
  rcases le_total t 0 with h | h
  · apply (cap_step hR h).trans
    gcongr
    exact le_add_of_nonneg_right (sub_nonneg.mpr (cap_mono hR _))
  · have h' := cap_step hR (neg_nonpos.mpr h)
    rw [neg_sq] at h'
    apply h'.trans
    gcongr
    exact le_add_of_nonneg_left (sub_nonneg.mpr (cap_mono hR _))

private def primitive (R t : ℝ) := cap R (t-1) - cap R (-t)

private theorem primitive_abs {R : ℝ} (hR : 0 < R) (t : ℝ) : |primitive R t| ≤ 1 := by
  have hb (s : ℝ) : 0 < cap R s ∧ cap R s ≤ 1 :=
    ⟨exp_pos _, exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) hR.le)⟩
  rw [primitive, abs_le]
  constructor <;> linarith [(hb (t-1)).1, (hb (t-1)).2, (hb (-t)).1, (hb (-t)).2]

theorem finite_gaussian {R : ℝ} (hR : 1 ≤ R) (c : ℝ) (n : ℕ) :
    (∑ i ∈ range n, exp (-((i-c)^2)/R^2)) ≤ 12*R := by
  let F : ℕ → ℝ := fun i => primitive R (i-c)
  have hr : 0 < R := by linarith
  calc
    _ ≤ ∑ i ∈ range n, 3*(R+1)*(F (i+1) - F i) := by
      apply sum_le_sum
      intro i _
      apply (majorize hr (i-c)).trans
      apply le_of_eq
      unfold F primitive
      push_cast
      rw [show (i:ℝ)+1-c-1 = i-c by ring, show -((i:ℝ)+1-c) = -(i-c)-1 by ring]
      ring
    _ = 3*(R+1)*(F n - F 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ 3*(R+1)*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb (i : ℕ) : -1 ≤ F i ∧ F i ≤ 1 := abs_le.mp (primitive_abs hr (i-c))
      linarith [(hb n).2,(hb 0).1]
    _ ≤ _ := by linarith

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def cost (c : I → ℝ) (v : I → ℕ) : ℝ := ∑ i, ((v i : ℝ) - c i)^2

/-- 映射的平均平方误差有界时，若像无重复，输入总数也有上界。 -/
theorem capacity_of_bound {D M : ℝ} (hD : 1 ≤ D) (f : Ω → I → ℕ)
    (c : I → ℝ) (K : ℝ) (n : ℕ) (hn : ∀ x i, f x i < n)
    (hvar : (∑ x, cost c (f x)) ≤ Fintype.card Ω * K * D)
    (hinj : Function.Injective f)
    (hM : ∀ s : ℝ, (∑ j ∈ range n, exp (-((j-s)^2)/(√D)^2)) ≤ M) :
    (Fintype.card Ω : ℝ) ≤ exp K * M^Fintype.card I := by
  classical
  let W (v : I → ℕ) := exp (-(cost c v)/D)
  let G := Fintype.piFinset (fun _ : I => range n)
  have hpos : 0 < D := by linarith
  calc
    _ ≤ ∑ x, exp (K + -(cost c (f x))/D) := by
      apply le_trans _ (sum_le_sum (fun x _ => add_one_le_exp (K + -(cost c (f x))/D)))
      rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, sum_neg_distrib]
      rw [neg_div]
      linarith [(div_le_iff₀ hpos).mpr hvar]
    _ = exp K * ∑ v ∈ univ.image f, W v := by
      rw [sum_image hinj.injOn, mul_sum]
      exact sum_congr rfl fun x _ => exp_add _ _
    _ ≤ exp K * ∑ v ∈ G, W v := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (exp_pos _).le)
      exact image_subset_iff.mpr fun x _ => Fintype.mem_piFinset.mpr fun i => mem_range.mpr (hn x i)
    _ = exp K * ∏ i, ∑ j ∈ range n, exp (-((j-c i)^2)/(√D)^2) := by
      rw [Finset.prod_univ_sum (fun _ : I => range n)
        (fun i (j : ℕ) => exp (-((j-c i)^2)/(√D)^2))]
      congr 1
      apply sum_congr rfl
      intro v _
      unfold W cost
      rw [← sum_neg_distrib, Finset.sum_div, exp_sum, sq_sqrt hpos.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun _ _ => hM _)

theorem gaussian_capacity {D : ℝ} (hD : 1 ≤ D) (f : Ω → I → ℕ)
    (c : I → ℝ) (K : ℝ) (n : ℕ) (hn : ∀ x i, f x i < n)
    (hvar : (∑ x, cost c (f x)) ≤ Fintype.card Ω * K * D)
    (hinj : Function.Injective f) :
    (Fintype.card Ω : ℝ) ≤ exp K * (12*√D)^Fintype.card I :=
  capacity_of_bound hD f c K n hn hvar hinj (fun s =>
    finite_gaussian (Real.one_le_sqrt.mpr hD) s n)

end
end DM02
