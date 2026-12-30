import Mathlib

theorem Conjectures.Goldbach.MsxxTentLipschitz : (by
  classical
  exact ∀ u v : ℝ,
    let W (u : ℝ) := max 0 (1 - 6 * |u - 1 / 2|)
    |W u - W v| ≤ 6 * |u - v|) := by
  intro u v
  show |max 0 (1 - 6 * |u - 1 / 2|) - max 0 (1 - 6 * |v - 1 / 2|)| ≤ 6 * |u - v|
  have ht : (0 : ℝ) ≤ 6 * |u - v| := by positivity
  have h1 : |(1 - 6 * |u - 1 / 2|) - (1 - 6 * |v - 1 / 2|)| ≤ 6 * |u - v| := by
    have h2 : |(1 - 6 * |u - 1 / 2|) - (1 - 6 * |v - 1 / 2|)|
        = 6 * abs (|u - 1 / 2| - |v - 1 / 2|) := by
      rw [show (1 - 6 * |u - 1 / 2|) - (1 - 6 * |v - 1 / 2|)
          = -(6 * (|u - 1 / 2| - |v - 1 / 2|)) by ring, abs_neg, abs_mul]
      norm_num
    rw [h2]
    have h3 : abs (|u - 1 / 2| - |v - 1 / 2|) ≤ |u - v| := by
      have := abs_abs_sub_abs_le_abs_sub (u - 1 / 2) (v - 1 / 2)
      rwa [show u - 1 / 2 - (v - 1 / 2) = u - v by ring] at this
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  have key : ∀ a b t : ℝ, 0 ≤ t → |a - b| ≤ t → |max 0 a - max 0 b| ≤ t := by
    intro a b t ht hab
    rw [abs_le] at hab ⊢
    have hba : max 0 b ≤ max 0 a + t := by
      apply max_le_iff.mpr
      constructor
      · linarith [le_max_left (0 : ℝ) a]
      · linarith [le_max_right (0 : ℝ) a, hab.1]
    have hab2 : max 0 a ≤ max 0 b + t := by
      apply max_le_iff.mpr
      constructor
      · linarith [le_max_left (0 : ℝ) b]
      · linarith [le_max_right (0 : ℝ) b, hab.2]
    constructor <;> linarith
  exact key _ _ _ ht h1
