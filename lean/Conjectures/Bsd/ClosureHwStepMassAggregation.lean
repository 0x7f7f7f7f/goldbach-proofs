import Mathlib
import Conjectures.Bsd.ClosureHwClipcovMixedMassBound
import Conjectures.Bsd.ClosureHwKernelStepSplitMixed

noncomputable section

theorem Conjectures.Bsd.ClosureHwStepMassAggregation : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ) (T : Finset Conjectures.Bsd.SeedTests.Window.PPIdx), T ⊆ Conjectures.Bsd.SeedTests.Window.patch S d → Conjectures.Bsd.SeedTests.Window.mass S d = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) + (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) ∧ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ Conjectures.Bsd.SeedTests.Window.mass S d ∧ (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ Conjectures.Bsd.SeedTests.Window.mass S d ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.width * (|a| * |b|) * ((∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) + (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q)) ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ ((∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) + (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q)) / 5 ∧ (∀ ε : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ ε → |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b)| ≤ Conjectures.Bsd.SeedTests.Window.width * (|a| * |b|) * ε) ∧ (∀ ε : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ ε → |Conjectures.Bsd.SeedTests.Window.K S θ d - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)))| ≤ ε / 5) := by
  intro S θ d a b T hT
  have h2 := Conjectures.Bsd.ClosureHwClipcovMixedMassBound S θ d a b
  have hs := Conjectures.Bsd.ClosureHwKernelStepSplitMixed S θ d a b T hT
  have hmass : Conjectures.Bsd.SeedTests.Window.mass S d = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) + (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) := by
    have h := Finset.sum_sdiff hT (f := Conjectures.Bsd.SeedTests.Window.weight)
    show (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) = _
    linarith only [h]
  have hTle : (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ Conjectures.Bsd.SeedTests.Window.mass S d :=
    Finset.sum_le_sum_of_subset_of_nonneg hT
      (fun q _ _ => (Conjectures.Bsd.SeedTests.Window.weight_pos q).le)
  have hCle : (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ Conjectures.Bsd.SeedTests.Window.mass S d :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun q _ _ => (Conjectures.Bsd.SeedTests.Window.weight_pos q).le)
  have hCnn : 0 ≤ ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q :=
    Finset.sum_nonneg fun q _ => (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
  refine ⟨hmass, hTle, hCle, ?_, ?_, ?_, ?_⟩
  · rw [← hmass]; exact h2.2.2.2.1
  · rw [← hmass]; exact h2.2.2.2.2.1
  · intro ε hε
    have hdiff : Conjectures.Bsd.SeedTests.Window.mixed S θ d a b -
        (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
          Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b) =
        ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
          Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b := by
      rw [hs.2.2]; ring
    rw [hdiff]
    have hb := (hs.1 (fun q => Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b)).2.2.1
    have hsum : (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q *
        |Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|) ≤
        (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) * (|a| * |b|) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (h2.2.1 (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))
          (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
    have hεnn : 0 ≤ ε := hCnn.trans hε
    calc |∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
            Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|
        ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q *
            |Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|) := hb
      _ ≤ Conjectures.Bsd.SeedTests.Window.width * ((∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) *
            (|a| * |b|)) :=
          mul_le_mul_of_nonneg_left hsum Conjectures.Bsd.SeedTests.Window.width_pos.le
      _ ≤ Conjectures.Bsd.SeedTests.Window.width * (|a| * |b|) * ε := by
          have hab : 0 ≤ |a| * |b| :=
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
          have h := mul_le_mul_of_nonneg_right hε hab
          nlinarith only [h, Conjectures.Bsd.SeedTests.Window.width_pos.le, hab, hεnn]
  · intro ε hε
    have hdiff : Conjectures.Bsd.SeedTests.Window.K S θ d -
        (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
          (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))) =
        ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
          (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)) := by
      rw [hs.2.1]; ring
    rw [hdiff]
    have hb := (hs.1 (fun q => 2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))).2.2.1
    have hsum : (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q *
        |2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)|) ≤
        (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) * 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
      rw [abs_mul]
      have h := Real.abs_cos_le_one (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)
      norm_num at h ⊢
      linarith only [h]
    have hw : Conjectures.Bsd.SeedTests.Window.width = 1 / 10 := rfl
    calc |∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
            (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))|
        ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q *
            |2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)|) := hb
      _ ≤ Conjectures.Bsd.SeedTests.Window.width * ((∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) * 2) :=
          mul_le_mul_of_nonneg_left hsum Conjectures.Bsd.SeedTests.Window.width_pos.le
      _ ≤ ε / 5 := by rw [hw]; linarith only [hε]
