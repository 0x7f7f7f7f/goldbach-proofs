import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Defs

namespace Pic
open Filter Topology

theorem weight (L : ℕ → ℕ) (R : ℝ) (hR : 0 < R)
    (hL : Tendsto (fun n : ℕ => (n:ℝ)*(L n:ℝ)/R^n) atTop (𝓝 1)) :
    let w := fun n : ℕ => (n:ℝ)^2 * (L n:ℝ) / R^n
    tends (first w) mask 1 ∧ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, w n ≤ C * (n:ℝ)^1) ∧
      ∀ g m, sumW w g m = sumW (fun n : ℕ => (n:ℝ)^2 * (L n:ℝ)) g m / R^m := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · unfold tends
    have he := (hL.sub_const 1).norm
    rw [sub_self, norm_zero] at he
    refine squeeze_zero_norm' ?_ he
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    by_cases h : n % 3 ≠ 0
    · have hw : w n / (n : ℝ)^1 = (n : ℝ)*(L n : ℝ)/R^n := by
        unfold w
        field_simp
      simp only [first, mask, ite_eq_left h, hw, le_refl]
    · simp only [first, mask, ite_eq_right h, zero_div, sub_zero, norm_zero, norm_nonneg]
  · obtain ⟨C,hC⟩ := hL.bddAbove_range
    refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro n
    have hn : (n:ℝ)*(L n:ℝ)/R^n ≤ max 1 C :=
      (hC (Set.mem_range_self n)).trans (le_max_right _ _)
    calc
      w n = ((n:ℝ)*(L n:ℝ)/R^n) * (n:ℝ)^1 := by unfold w; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  · intro g m
    unfold sumW
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro S hS
    have he : (∑ n ∈ S, n) = m := (Finset.mem_filter.mp hS).2
    unfold w
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, he]

end Pic
