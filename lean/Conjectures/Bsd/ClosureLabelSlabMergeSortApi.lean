import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelSlabMergeSortApi : (∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 24 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((289 : ℝ) * 4 = 1156 ∧ (1156 : ℝ) / 289 = 4 ∧ (1156 : ℝ) - 4 = 1152 ∧ (4 : ℝ) ≤ 1156) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 283 * (a + b) = 283 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1831 * x) / w = 1831 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x)) := by
  classical
  intro R inst11 inst20 α β inst49 inst77
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro a g
    intro h_0
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
  ·
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
  ·
    intro a b n
    intro h_0
    intro h_1
    intro h_2
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
  ·
    intro x w
    intro h_0
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
    ·
      first
        | {assumption}
        | {linarith}
        | {ring}
        | {positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith}
        | {apply Finset.sum_le_sum <;> intro i _ <;> ring_nf at * <;> first | linarith | nlinarith | positivity}
        | {rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {apply Finset.sum_congr rfl <;> intro i _ <;> ring}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> first | ring | linarith}
        | {field_simp (discharger := first | assumption | positivity | linarith) <;> ring_nf <;> first | linarith | nlinarith}
        | {simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] <;> ring_nf <;> first | linarith | ring}
        | {gcongr <;> first | assumption | linarith | positivity}
        | {rw [abs_pow] <;> exact pow_le_one₀ (abs_nonneg _) (by linarith)}
        | {nlinarith}
        | {simp_all [Int.ModEq] <;> omega}
        | {omega}
        | {norm_num}
