import Mathlib
import Conjectures.Bsd.ClosureHwKernelStepSplitMixed
import Conjectures.Bsd.ClosureHwStepMassAggregation
import Conjectures.Bsd.ClosureHwUnitMixedMassBound

noncomputable section

theorem Conjectures.Bsd.ClosureHwTwoColorStepAggregation : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d : ℝ) (T : Finset Conjectures.Bsd.SeedTests.Window.PPIdx), T ⊆ Conjectures.Bsd.SeedTests.Window.patch S d → ∀ a1 b1 a2 b2 : ℝ, |a1| ≤ 1 → |b1| ≤ 1 → |a2| ≤ 1 → |b2| ≤ 1 → |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 10 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 10 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1| + |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1| + |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2| + |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ 2 * Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 10 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 10 ∧ |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 ∧ ∀ ε : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q) ≤ ε → |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)| ≤ ε / 10 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2)| ≤ ε / 10 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)| + |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2)| + |Conjectures.Bsd.SeedTests.Window.K S θ d - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)))| ≤ 2 * ε / 5 := by
  intro S θ d T hT a1 b1 a2 b2 ha1 hb1 ha2 hb2
  have hu := Conjectures.Bsd.ClosureHwUnitMixedMassBound S θ d
  have hm1 := (hu.2.1 a1 b1 ha1 hb1).1
  have hm2 := (hu.2.1 a2 b2 ha2 hb2).1
  have hK := (hu.2.1 a1 b1 ha1 hb1).2.2
  have hmass := hu.1
  have hs1 := Conjectures.Bsd.ClosureHwStepMassAggregation S θ d a1 b1 T hT
  have hs2 := Conjectures.Bsd.ClosureHwStepMassAggregation S θ d a2 b2 T hT
  have hk1 := Conjectures.Bsd.ClosureHwKernelStepSplitMixed S θ d a1 b1 T hT
  have hk2 := Conjectures.Bsd.ClosureHwKernelStepSplitMixed S θ d a2 b2 T hT
  have hTnn : 0 ≤ ∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q :=
    Finset.sum_nonneg fun q _ => (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
  have hCnn : 0 ≤ ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d \ T, Conjectures.Bsd.SeedTests.Window.weight q :=
    Finset.sum_nonneg fun q _ => (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
  have hab : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a| * |b| ≤ 1 := by
    intro a b ha hb
    calc |a| * |b| ≤ 1 * 1 :=
          mul_le_mul ha hb (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hTpart : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 10 := by
    intro a b ha hb
    have hk := Conjectures.Bsd.ClosureHwKernelStepSplitMixed S θ d a b T hT
    have hc := Conjectures.Bsd.ClosureHwClipcovMixedMassBound S θ d a b
    have hbnd := (hk.1 (fun q => Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b)).2.1
    have hsum : (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * |Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|) ≤
        ∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q := by
      apply Finset.sum_le_sum
      intro q _
      calc Conjectures.Bsd.SeedTests.Window.weight q * |Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|
          ≤ Conjectures.Bsd.SeedTests.Window.weight q * (|a| * |b|) :=
            mul_le_mul_of_nonneg_left (hc.2.1 _) (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
        _ ≤ Conjectures.Bsd.SeedTests.Window.weight q * 1 :=
            mul_le_mul_of_nonneg_left (hab a b ha hb) (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
        _ = Conjectures.Bsd.SeedTests.Window.weight q := by ring
    have hw : Conjectures.Bsd.SeedTests.Window.width = 1 / 10 := rfl
    calc |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
            Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|
        ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q *
            |Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b|) := hbnd
      _ ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) :=
          mul_le_mul_of_nonneg_left hsum Conjectures.Bsd.SeedTests.Window.width_pos.le
      _ = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 10 := by rw [hw]; ring
  have hTK : |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
      (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))| ≤ (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by
    have hbnd := (hk1.1 (fun q => 2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))).2.1
    have hsum : (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * |2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)|) ≤
        (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) * 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
      rw [abs_mul]
      have h := Real.abs_cos_le_one (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)
      norm_num at h ⊢
      linarith only [h]
    have hw : Conjectures.Bsd.SeedTests.Window.width = 1 / 10 := rfl
    calc |∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
            (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))|
        ≤ Conjectures.Bsd.SeedTests.Window.width * (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q *
            |2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)|) := hbnd
      _ ≤ Conjectures.Bsd.SeedTests.Window.width * ((∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) * 2) :=
          mul_le_mul_of_nonneg_left hsum Conjectures.Bsd.SeedTests.Window.width_pos.le
      _ = (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q) / 5 := by rw [hw]; ring
  refine ⟨hm1, hm2, by linarith only [hm1, hm2],
    by linarith only [hm1, hm2, hK],
    hTpart a1 b1 ha1 hb1, hTpart a2 b2 ha2 hb2, hTK, ?_⟩
  intro ε hε
  have hεnn : 0 ≤ ε := hCnn.trans hε
  have hw : Conjectures.Bsd.SeedTests.Window.width = 1 / 10 := rfl
  have hd1 : |Conjectures.Bsd.SeedTests.Window.mixed S θ d a1 b1 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q *
      Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a1 b1)| ≤ ε / 10 := by
    have h := hs1.2.2.2.2.2.1 ε hε
    rw [hw] at h
    nlinarith only [h, hab a1 b1 ha1 hb1, hεnn,
      mul_nonneg (abs_nonneg a1) (abs_nonneg b1)]
  have hd2 : |Conjectures.Bsd.SeedTests.Window.mixed S θ d a2 b2 - (∑ q ∈ T, Conjectures.Bsd.SeedTests.Window.weight q *
      Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a2 b2)| ≤ ε / 10 := by
    have h := hs2.2.2.2.2.2.1 ε hε
    rw [hw] at h
    nlinarith only [h, hab a2 b2 ha2 hb2, hεnn,
      mul_nonneg (abs_nonneg a2) (abs_nonneg b2)]
  have hdK := hs1.2.2.2.2.2.2 ε hε
  exact ⟨hd1, hd2, by linarith only [hd1, hd2, hdK]⟩
