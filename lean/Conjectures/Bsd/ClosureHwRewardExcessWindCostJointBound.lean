import Mathlib
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

/- Joint excess charging for any Gaussian tracks: once K dominates
the total effective weight W over 16, the wind-scaled reward
excess over cover and K * layoutError is at most K * layoutBlemish
and hence at most 64 * K * cost.  Uniformity would need joint
control of W against blemish / cost or cover / error absorption;
no uniform K and no unconditional Budgets is claimed. -/

noncomputable section

theorem Conjectures.Bsd.ClosureHwRewardExcessWindCostJointBound : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) / 16 ≤ K → 0 ≤ K ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * L.cost ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ 64 * K * L.cost := by
  intro S θ R hR I E _ _ L hL r G K χ hK
  obtain ⟨hwind, -⟩ :=
    Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound.2.2.2
      S θ R hR L hL G K χ hK
  have hW : 0 ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) :=
    Finset.sum_nonneg fun q _ =>
      (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
  have hK0 : 0 ≤ K := by linarith only [hW, hK]
  have hb : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * L.cost :=
    (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2 L).2.1
  have h64 : K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * K * L.cost := by
    have hmul := mul_le_mul_of_nonneg_left hb hK0
    have heq : K * (64 * L.cost) = 64 * K * L.cost := by ring
    linarith only [hmul, heq]
  exact ⟨hK0, hb, hwind, hwind.trans h64⟩
