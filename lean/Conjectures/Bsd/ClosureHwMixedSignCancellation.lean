import Mathlib
import Conjectures.Bsd.ClosureHwMixedPolyAggregation

noncomputable section

open MeasureTheory

theorem Conjectures.Bsd.ClosureHwMixedSignCancellation : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ), Conjectures.Bsd.SeedTests.Window.mixed S θ d (-a) b = -Conjectures.Bsd.SeedTests.Window.mixed S θ d a b ∧ Conjectures.Bsd.SeedTests.Window.mixed S θ d a (-b) = -Conjectures.Bsd.SeedTests.Window.mixed S θ d a b ∧ Conjectures.Bsd.SeedTests.Window.mixed S θ d a 0 = 0 ∧ Conjectures.Bsd.SeedTests.Window.mixed S θ d 0 b = 0 ∧ (∀ φ : ℝ, Conjectures.Bsd.SeedTests.Window.clipCov φ (-a) b = -Conjectures.Bsd.SeedTests.Window.clipCov φ a b ∧ Conjectures.Bsd.SeedTests.Window.clipCov φ a (-b) = -Conjectures.Bsd.SeedTests.Window.clipCov φ a b ∧ Conjectures.Bsd.SeedTests.Window.clipCov φ a 0 = 0 ∧ Conjectures.Bsd.SeedTests.Window.clipCov φ 0 b = 0) ∧ Conjectures.Bsd.SeedTests.Window.mixed S θ d (-a) (-b) = Conjectures.Bsd.SeedTests.Window.mixed S θ d a b := by
  intro S θ d a b
  have hclip_neg : ∀ u x : ℝ, Conjectures.Bsd.SeedTests.Window.clip (-u) x = -Conjectures.Bsd.SeedTests.Window.clip u x := by
    intro u x
    unfold Conjectures.Bsd.SeedTests.Window.clip
    have e1 : |-u + x| = |u - x| := by
      rw [← abs_neg]
      congr 1
      ring
    have e2 : |-u - x| = |u + x| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [e1, e2]
    ring
  have hclip_zero : ∀ x : ℝ, Conjectures.Bsd.SeedTests.Window.clip 0 x = 0 := by
    intro x
    unfold Conjectures.Bsd.SeedTests.Window.clip
    simp
  have hcov_neg_left : ∀ (φ u v : ℝ), Conjectures.Bsd.SeedTests.Window.clipCov φ (-u) v = -Conjectures.Bsd.SeedTests.Window.clipCov φ u v := by
    intro φ u v
    unfold Conjectures.Bsd.SeedTests.Window.clipCov
    rw [← integral_neg]
    congr 1
    funext z
    rw [hclip_neg]
    ring
  have hcov_neg_right : ∀ (φ u v : ℝ), Conjectures.Bsd.SeedTests.Window.clipCov φ u (-v) = -Conjectures.Bsd.SeedTests.Window.clipCov φ u v := by
    intro φ u v
    unfold Conjectures.Bsd.SeedTests.Window.clipCov
    rw [← integral_neg]
    congr 1
    funext z
    rw [hclip_neg]
    ring
  have hcov_zero_right : ∀ (φ u : ℝ), Conjectures.Bsd.SeedTests.Window.clipCov φ u 0 = 0 := by
    intro φ u
    unfold Conjectures.Bsd.SeedTests.Window.clipCov
    simp [hclip_zero]
  have hcov_zero_left : ∀ (φ v : ℝ), Conjectures.Bsd.SeedTests.Window.clipCov φ 0 v = 0 := by
    intro φ v
    unfold Conjectures.Bsd.SeedTests.Window.clipCov
    simp [hclip_zero]
  have hmixed_eq : ∀ u v : ℝ, Conjectures.Bsd.SeedTests.Window.mixed S θ d u v =
      ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) u v := fun u v => rfl
  have hneg_left : Conjectures.Bsd.SeedTests.Window.mixed S θ d (-a) b = -Conjectures.Bsd.SeedTests.Window.mixed S θ d a b := by
    rw [hmixed_eq, hmixed_eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hcov_neg_left]
    ring
  have hneg_right : Conjectures.Bsd.SeedTests.Window.mixed S θ d a (-b) = -Conjectures.Bsd.SeedTests.Window.mixed S θ d a b := by
    rw [hmixed_eq, hmixed_eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hcov_neg_right]
    ring
  have hzero_right : Conjectures.Bsd.SeedTests.Window.mixed S θ d a 0 = 0 := by
    rw [hmixed_eq]
    simp [hcov_zero_right]
  have hzero_left : Conjectures.Bsd.SeedTests.Window.mixed S θ d 0 b = 0 := by
    rw [hmixed_eq]
    simp [hcov_zero_left]
  refine ⟨hneg_left, hneg_right, hzero_right, hzero_left,
    fun φ => ⟨hcov_neg_left φ a b, hcov_neg_right φ a b, hcov_zero_right φ a,
      hcov_zero_left φ b⟩, ?_⟩
  rw [show Conjectures.Bsd.SeedTests.Window.mixed S θ d (-a) (-b) = -Conjectures.Bsd.SeedTests.Window.mixed S θ d (-a) b from by
    rw [hmixed_eq, hmixed_eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hcov_neg_right]
    ring, hneg_left, neg_neg]
