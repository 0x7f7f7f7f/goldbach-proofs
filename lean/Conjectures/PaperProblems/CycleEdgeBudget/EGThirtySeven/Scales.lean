import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Exponents

namespace CyclePartitionProof

/-!
Each tail exponent is rounded upward before the next step. All size
bounds and budget identities use these same integers.
-/

namespace EGThirtySeven
open EGScale (Scale PieceBounds)

noncomputable def standard (n : ℕ) (V : Type*) (i : ℕ) : Scale V where
  D := 2 ^ exponent (depth n - i)
  e := (1/2) ^ (depth n - (i+1))
  h := height (depth n - (i+1))
  rate := price (depth n - (i+1))
  reserve _ E := ∀ v, ((E.neighborSet v).ncard : ℝ) ≤ height (depth n - (i+1)) / 4

theorem profile_limit (n i j : ℕ) (hi : i + j + 1 = depth n) (V : Type*) :
    (standard n V i).limit = (2 : ℝ) ^ sizeExp j := by
  change 512 * (2 : ℝ) ^ exponent (depth n - i) /
    ((1 / 2 : ℝ) ^ (depth n - (i+1))) ^ 2 = _
  rw [show depth n - i = j + 1 by omega, show depth n - (i+1) = j by omega]
  unfold sizeExp
  rw [one_div, inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, Nat.mul_comm j 2,
    pow_add 2 (9 + exponent (j + 1)), pow_add 2 9]
  norm_num


private theorem cut_margin (j : ℕ) (hj : 7 ≤ j) :
    (2 : ℝ) ^ expandExp j * (2 + Real.logb 2 (2 ^ sizeExp j / 2 ^ expandExp j)) + 2 ≤
      2 ^ exponent j := by
  have hi : 71 ≤ expandExp j ∧ 97 ≤ sizeExp j ∧ expandExp j ≤ sizeExp j ∧
      expandExp j + slackExp j = exponent j ∧ sizeExp j - expandExp j + 3 ≤ 2 ^ slackExp j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm 7]
    exact tail_exponents k
  obtain ⟨hl, _, he, hsum, hw⟩ := hi
  have h₁ : (2:ℝ) ≤ 2 ^ expandExp j := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ expandExp j))
  have hx : ((sizeExp j - expandExp j : ℕ) : ℝ) + 3 ≤ 2 ^ slackExp j := by
    exact_mod_cast hw
  rw [show (2:ℝ)^sizeExp j / 2^expandExp j = 2^(sizeExp j - expandExp j) by
      rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel he], Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, ← hsum, pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^expandExp j))
  linarith only [h₁]


def Margin (i : ℕ) : Prop :=
  0 < height i ∧ height i ≤ 2 ^ sizeExp i ∧
  height i * (2 + Real.logb 2 (2 ^ sizeExp i / height i)) + 2 ≤ 2 ^ exponent i ∧
    ∀ r : ℝ, height i ≤ r → r ≤ 2 ^ sizeExp i → PieceBounds (sample i) (height i) r

theorem tail_margin (j : ℕ) : Margin (j+7) := by
  obtain ⟨hl, hr, hy, _, _⟩ := tail_exponents j
  have hw := width_gap j
  unfold Margin
  rw [height_tail, sample_tail]
  refine ⟨by positivity, pow_le_pow_right₀ (by norm_num) hy,
    cut_margin _ (by omega), ?_⟩
  intro r hmin hmax
  exact EGScale.dyadic_piece hr (by omega) (by decide : 8 ≤ 12) (by omega) hmin hmax

theorem bottom_index {i : ℕ} (hi : i ≤ 7) : exponent i = bottom i := by
  interval_cases i <;> decide

end EGThirtySeven

end CyclePartitionProof
