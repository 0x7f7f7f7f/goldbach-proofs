import Mathlib
import Conjectures.Bsd.ClosureHwMixedboundMassFifth
import Conjectures.Bsd.ClosureHwKernelStepSplitMixed
import Conjectures.Bsd.ClosureHwStepMassAggregation

noncomputable section

theorem Conjectures.Bsd.ClosureHwActualStepMassFifth : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d : ℝ) (T : Finset Conjectures.Bsd.SeedTests.Window.PPIdx), T ⊆ Conjectures.Bsd.SeedTests.Window.patch S d → ∀ a1 b1 a2 b2 : ℝ, |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1| + |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2| ≤ 2 * (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)| ≤ (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2)| ≤ (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)))| ≤ (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by
  intro S θ d T hT a1 b1 a2 b2
  have hf := Conjectures.Bsd.ClosureHwMixedboundMassFifth S θ d
  have hcov : ∀ φ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.clipCov φ a b| ≤ 2 := hf.2.2.2.1
  have hs := Conjectures.Bsd.ClosureHwStepMassAggregation S θ d a1 b1 T hT
  have hTmass : (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ Conjectures.Bsd.SeedTests.Window.mass S d := hs.2.1
  have hpart : ∀ (U : Finset Conjectures.Bsd.SeedTests.Window.PPIdx) (f : Conjectures.Bsd.SeedTests.Window.PPIdx → ℝ), (∀ q, |f q| ≤ 2) →
      |∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * f q| ≤ Conjectures.Bsd.SeedTests.Window.width *
        (∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q * |f q|) →
      |∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * f q| ≤ (∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by
    intro U f hf2 hbnd
    have hsum : (∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q * |f q|) ≤ (∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q) * 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (hf2 q) (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
    have hw : Conjectures.Bsd.SeedTests.Window.width = 1 / 10 := rfl
    calc |∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * f q|
        ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q * |f q|) := hbnd
      _ ≤ Conjectures.Bsd.SeedTests.Window.width * ((∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q) * 2) :=
          mul_le_mul_of_nonneg_left hsum Conjectures.Bsd.SeedTests.Window.width_pos.le
      _ = (∑ q ∈ U, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by rw [hw]; ring
  have hk1 := Conjectures.Bsd.ClosureHwKernelStepSplitMixed S θ d a1 b1 T hT
  have hk2 := Conjectures.Bsd.ClosureHwKernelStepSplitMixed S θ d a2 b2 T hT
  have h1 : |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1| ≤
      (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 :=
    hpart T (fun q => Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)
      (fun q => hcov _ a1 b1) (hk1.1 _).2.1
  have h2 : |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2| ≤
      (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 :=
    hpart T (fun q => Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2)
      (fun q => hcov _ a2 b2) (hk2.1 _).2.1
  have hcos : ∀ q : Conjectures.Bsd.SeedTests.Window.PPIdx, |2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)| ≤ 2 := by
    intro q
    rw [abs_mul]
    have h := Real.abs_cos_le_one (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)
    norm_num at h ⊢
    linarith only [h]
  have hKpart : |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))| ≤
      (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 :=
    hpart T (fun q => 2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)) hcos (hk1.1 _).2.1
  have hc1 : |∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1| ≤
      (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 :=
    hpart (Conjectures.Bsd.SeedTests.Window.patch S d \ T) (fun q => Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)
      (fun q => hcov _ a1 b1) (hk1.1 _).2.2.1
  have hc2 : |∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2| ≤
      (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 :=
    hpart (Conjectures.Bsd.SeedTests.Window.patch S d \ T) (fun q => Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2)
      (fun q => hcov _ a2 b2) (hk2.1 _).2.2.1
  have hcK : |∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))| ≤
      (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 :=
    hpart (Conjectures.Bsd.SeedTests.Window.patch S d \ T) (fun q => 2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)) hcos (hk1.1 _).2.2.1
  have hd1 : |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)| ≤
      (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by
    have heq := hk1.2.2
    have : Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1) =
        ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1 := by
      rw [heq]; ring
    rw [this]; exact hc1
  have hd2 : |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2)| ≤
      (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by
    have heq := hk2.2.2
    have : Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2) =
        ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2 := by
      rw [heq]; ring
    rw [this]; exact hc2
  have hdK : |Conjectures.Bsd.SeedTests.Window.K S θ d - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)))| ≤
      (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by
    have heq := hk1.2.1
    have : Conjectures.Bsd.SeedTests.Window.K S θ d - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))) =
        ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)) := by
      rw [heq]; ring
    rw [this]; exact hcK
  exact ⟨h1, h2, by linarith only [h1, h2],
    h1.trans (by linarith only [hTmass]), h2.trans (by linarith only [hTmass]),
    hKpart, hd1, hd2, hdK⟩
