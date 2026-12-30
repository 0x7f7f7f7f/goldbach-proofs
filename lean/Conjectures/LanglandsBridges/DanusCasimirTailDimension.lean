import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 800000 in

theorem Conjectures.LanglandsBridges.DanusCasimirTailDimension : (by
  classical
  exact
    ∀ (I V : Type) [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (μ : I → V) (η ρ : V) (d : I → ℕ) (D t : ℝ),
      0 < t → ‖η‖^2 = 4/3 →
      (∀ i, inner ℝ (μ i) ρ ≥ 0) →
      (∑ i, (d i : ℝ) * inner ℝ (μ i) (μ i + (2:ℝ) • ρ)) ≤ D →
      t^2 * (∑ i ∈ Finset.univ.filter (fun i => t < inner ℝ (μ i) η), (d i : ℝ)) ≤ 4/3 * D) := by
  intro I V _ _ _ μ η ρ d D t ht hη hρ hD
  classical
  have bound (i : I) : ‖μ i‖ ^ 2 ≤ inner ℝ (μ i) (μ i + (2:ℝ) • ρ) := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    linarith [hρ i]
  have hn : (0:ℝ) ≤ 4/3 := by norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD hn)
  rw [Finset.mul_sum, Finset.mul_sum]
  let A := Finset.univ.filter (fun i => t < inner ℝ (μ i) η)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) ?_)
  · apply Finset.sum_le_sum
    intro i hi
    have hi' : t < inner ℝ (μ i) η := (Finset.mem_filter.mp hi).2
    have ht' := hi'.le.trans ((le_abs_self _).trans (abs_real_inner_le_norm (μ i) η))
    have hh := pow_le_pow_left₀ ht.le ht' 2
    rw [mul_pow, hη] at hh
    calc
      _ ≤ (‖μ i‖ ^ 2 * (4/3)) * (d i : ℝ) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 4/3 * ((d i : ℝ) * ‖μ i‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound i) (by positivity)) hn
  · intro i _ _
    exact mul_nonneg hn (mul_nonneg (by positivity) ((sq_nonneg _).trans (bound i)))
