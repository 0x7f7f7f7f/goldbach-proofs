import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests


import Conjectures.Bsd.ClosureHwTentKernelMassBound
open Conjectures.Bsd.SeedTests.Window MeasureTheory

theorem Conjectures.Bsd.ClosureHwClipcovMixedMassBound : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ), (∀ x : ℝ, |Conjectures.Bsd.SeedTests.Window.clip a x| ≤ |a| ∧ |Conjectures.Bsd.SeedTests.Window.clip a x| ≤ |x|) ∧ (∀ φ : ℝ, |Conjectures.Bsd.SeedTests.Window.clipCov φ a b| ≤ |a| * |b|) ∧ 0 ≤ Conjectures.Bsd.SeedTests.Window.mass S d ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.width * (|a| * |b|) * Conjectures.Bsd.SeedTests.Window.mass S d ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 + Conjectures.Bsd.SeedTests.Window.width * (|a| * |b|) * Conjectures.Bsd.SeedTests.Window.mass S d ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 + Conjectures.Bsd.SeedTests.Window.width * (|a| * |b|) * Conjectures.Bsd.SeedTests.Window.mass S d) := by
  intro S θ d a b
  have hc (t x : ℝ) : |clip t x| ≤ |t| ∧ |clip t x| ≤ |x| := by
    unfold clip
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    constructor
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      have h := abs_abs_sub_abs_le (t+x) (-(t-x))
      rw [abs_neg, show t+x - -(t-x) = t*2 by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
      exact h
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      have h := abs_abs_sub_abs_le (t+x) (t-x)
      rw [show t+x-(t-x) = x*2 by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
      exact h
  have hcov (φ : ℝ) : |clipCov φ a b| ≤ |a| * |b| := by
    have hm : Measurable (pairAt φ) := by unfold pairAt; fun_prop
    letI : IsProbabilityMeasure (pair φ) := ⟨by
      unfold pair
      rw [Measure.map_apply hm MeasurableSet.univ]
      simp⟩
    unfold clipCov
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := |a| * |b|) ?_).trans (by simp)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hc a _).1 (hc b _).1 (abs_nonneg _) (abs_nonneg _)
  obtain ⟨_, hm, _, hu⟩ := Conjectures.Bsd.ClosureHwTentKernelMassBound S
    (fun q => clipCov (ppAngle θ q) a b) d
  have hx : |mixed S θ d a b| ≤ width * (|a| * |b|) * mass S d :=
    hu _ (by positivity) (fun q _ => hcov _)
  have hk : |K S θ d| ≤ mass S d / 5 := by
    have h := (Conjectures.Bsd.ClosureHwTentKernelMassBound S
      (fun q => 2 * Real.cos (ppAngle θ q)) d).2.2.2 2 (by norm_num) (by
        intro q _
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith only [Real.abs_cos_le_one (ppAngle θ q)])
    exact h.trans_eq (by unfold width; ring)
  exact ⟨hc a,hcov,hm,hx,hk,hk.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hx)),
    hx.trans (le_add_of_nonneg_left ((abs_nonneg _).trans hk))⟩
