import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests


open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwKernelStepSplitMixed : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ) (T : Finset Conjectures.Bsd.SeedTests.Window.PPIdx), T ⊆ Conjectures.Bsd.SeedTests.Window.patch S d → (∀ f : Conjectures.Bsd.SeedTests.Window.PPIdx → ℝ, Conjectures.Bsd.SeedTests.Window.kernel S f d = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * f q) + (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * f q) ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * f q| ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * |f q|) ∧ |∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * f q| ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * |f q|) ∧ |Conjectures.Bsd.SeedTests.Window.kernel S f d| ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q * |f q|)) ∧ Conjectures.Bsd.SeedTests.Window.K S θ d = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))) + (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))) ∧ Conjectures.Bsd.SeedTests.Window.mixed S θ d a b = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b) + (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b)) := by
  intro S θ d a b T hT
  have bound (f : PPIdx → ℝ) (A : Finset PPIdx) :
      |∑ q ∈ A, weight q * tent (d - shift q) * f q| ≤ width * ∑ q ∈ A, weight q * |f q| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro q _
    have hw := (weight_pos q).le
    have ht : 0 ≤ tent (d - shift q) := le_max_right _ _
    have hu : tent (d - shift q) ≤ width :=
      max_le (sub_le_self _ (abs_nonneg _)) (by norm_num [width])
    rw [abs_mul, abs_of_nonneg (mul_nonneg hw ht), ← mul_assoc, mul_comm width]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hw) (abs_nonneg _)
  refine ⟨fun f => ⟨?_,bound f T,bound f _,bound f _⟩,?_,?_⟩
  · unfold kernel
    rw [add_comm, Finset.sum_sdiff hT]
  · unfold K kernel
    rw [add_comm, Finset.sum_sdiff hT]
  · unfold mixed kernel
    rw [add_comm, Finset.sum_sdiff hT]
