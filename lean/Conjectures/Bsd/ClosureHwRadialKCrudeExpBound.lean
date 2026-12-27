import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests


open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwRadialKCrudeExpBound : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ) (d : ℝ), |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * Real.exp (d / 2) ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ (C / 5) * Real.exp (d / 2)) := by
  intro S h
  obtain ⟨C,hC,hm⟩ := h.patch_mass
  refine ⟨C,hC,?_⟩
  intro θ d
  have hk : |K S θ d| ≤ mass S d / 5 := by
    unfold K kernel mass
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro q _
    have hw := (weight_pos q).le
    have ht : 0 ≤ tent (d - shift q) := le_max_right _ _
    have hu : tent (d - shift q) ≤ 1 / 10 :=
      max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hw ht), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hu hw)
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  refine ⟨hk,hm d,hk.trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hm d) (by norm_num)
