import Mathlib
import Conjectures.Bsd.ClosureHwRadialKCrudeExpBound
import Conjectures.Bsd.ClosureHwActualStepMassFifth
import Conjectures.Bsd.ClosureHwStepMassAggregation

noncomputable section

theorem Conjectures.Bsd.ClosureHwBoundedWindowActualStep : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C0 : ℝ, 0 < C0 ∧ ∀ (θ : Nat.Primes → ℝ) (d D δ cost error cover : ℝ), d ≤ D → 0 < δ → δ ≤ cost + error * cover → ∀ (T : Finset Conjectures.Bsd.SeedTests.Window.PPIdx), T ⊆ Conjectures.Bsd.SeedTests.Window.patch S d → ∀ a1 b1 a2 b2 : ℝ, Conjectures.Bsd.SeedTests.Window.mass S d ≤ (C0 * Real.exp (D / 2) / δ) * (cost + error * cover) ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1| ≤ ((C0 * Real.exp (D / 2) / δ) / 5) * (cost + error * cover) ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2| ≤ ((C0 * Real.exp (D / 2) / δ) / 5) * (cost + error * cover) ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)| ≤ ((C0 * Real.exp (D / 2) / δ) / 5) * (cost + error * cover) ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)))| ≤ ((C0 * Real.exp (D / 2) / δ) / 5) * (cost + error * cover) := by
  intro S hKF
  obtain ⟨C0, hC0, hbound⟩ := Conjectures.Bsd.ClosureHwRadialKCrudeExpBound S hKF
  refine ⟨C0, hC0, ?_⟩
  intro θ d D δ cost error cover hd hδ hden T hT a1 b1 a2 b2
  have hmassd : Conjectures.Bsd.SeedTests.Window.mass S d ≤ C0 * Real.exp (d / 2) := (hbound θ d).2.1
  have hexp : Real.exp (d / 2) ≤ Real.exp (D / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hd])
  have hmassD : Conjectures.Bsd.SeedTests.Window.mass S d ≤ C0 * Real.exp (D / 2) :=
    hmassd.trans (mul_le_mul_of_nonneg_left hexp hC0.le)
  set C : ℝ := C0 * Real.exp (D / 2) / δ with hCdef
  have hC : 0 ≤ C := by
    rw [hCdef]
    exact div_nonneg (mul_nonneg hC0.le (Real.exp_pos _).le) hδ.le
  have hCδ : C * δ = C0 * Real.exp (D / 2) := by
    rw [hCdef]
    field_simp
  have hmass : Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * (cost + error * cover) := by
    calc Conjectures.Bsd.SeedTests.Window.mass S d ≤ C0 * Real.exp (D / 2) := hmassD
      _ = C * δ := hCδ.symm
      _ ≤ C * (cost + error * cover) := mul_le_mul_of_nonneg_left hden hC
  have hfifth : Conjectures.Bsd.SeedTests.Window.mass S d / 5 ≤ (C / 5) * (cost + error * cover) := by
    linarith only [hmass]
  have hstep := Conjectures.Bsd.ClosureHwActualStepMassFifth S θ d T hT a1 b1 a2 b2
  have hagg := Conjectures.Bsd.ClosureHwStepMassAggregation S θ d a1 b1 T hT
  have hcompl : (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ≤
      (C / 5) * (cost + error * cover) := by
    have hle := hagg.2.2.1
    linarith only [hle, hfifth]
  exact ⟨hmass, hstep.2.2.2.1.trans hfifth, hstep.2.2.2.2.1.trans hfifth,
    hstep.2.2.2.2.2.2.1.trans hcompl, hstep.2.2.2.2.2.2.2.2.trans hcompl⟩
