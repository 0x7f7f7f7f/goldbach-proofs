import Mathlib
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

theorem Conjectures.Bsd.ClosureHwRewardWeightCostJointBound : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ χ : Conjectures.Bsd.SeedTests.Window.Color, 0 ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) ∧ L.reward R χ ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * L.cost ∧ L.reward R χ ≤ 4 * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * L.cost) := by
  rcases Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound with ⟨hGaussian, -, -, -⟩
  rcases Conjectures.Bsd.ClosureHwBlemishExactCostCover with ⟨-, hCost⟩
  intro S θ
  rcases hGaussian S θ with ⟨R, hRail, hReward⟩
  refine ⟨R, hRail, ?_⟩
  intro I E _ _ L hLegal χ
  have hweightNonneg :
      0 ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le
        (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset,
        Conjectures.Bsd.SeedTests.Window.weight q) :=
    Finset.sum_nonneg fun q _ =>
      (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
  have hReward := hReward L hLegal χ
  have hBlemish := (hCost L).2.1
  have hJoint :
      L.reward R χ ≤
        4 * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le
          (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset,
          Conjectures.Bsd.SeedTests.Window.weight q) * L.cost := by
    calc
      L.reward R χ ≤
          (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le
            (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset,
            Conjectures.Bsd.SeedTests.Window.weight q) *
            (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) :=
        hReward
      _ ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le
            (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset,
            Conjectures.Bsd.SeedTests.Window.weight q) * (4 * L.cost) :=
        mul_le_mul_of_nonneg_left (by linarith) hweightNonneg
      _ = 4 * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le
            (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset,
            Conjectures.Bsd.SeedTests.Window.weight q) * L.cost := by
        ring
  exact ⟨hweightNonneg, hReward, hBlemish, hJoint⟩
