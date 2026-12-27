import Mathlib
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwDiagCardCostReward
import Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta

/- Reward joint frontier under KernelFacts: one Gaussian tracks
witness charges reward to 4 * W * cost via layoutBlemish, another
charges reward to 4 * C * cover plus the card-cost term with
coefficient growing like exp ((logp + gap) / 2), and for unbounded
S the diag aggregate behind the second bound has no uniform
ratio against cost + layoutError.  The two witnesses are not
asserted equal; a same-tracks joint bound and joint control of
W / card remain the gap.  Unconditional Budgets is not claimed. -/

noncomputable section

theorem Conjectures.Bsd.ClosureHwRewardJointFrontier : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), (∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ χ : Conjectures.Bsd.SeedTests.Window.Color, L.reward R χ ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) ∧ L.reward R χ ≤ 4 * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * L.cost ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * L.cost) ∧ (∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ χ : Conjectures.Bsd.SeedTests.Window.Color, L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ ((∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val) → ¬ ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwDiagCardCostReward.2.2 S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R2, hR2, hr2⟩ := hθ θ
  obtain ⟨R1, hR1, hr1⟩ :=
    Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound.1 S θ
  refine ⟨⟨R1, hR1, ?_⟩, ⟨R2, hR2, ?_⟩, fun hunb =>
    Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta.2.1 S hunb θ C hC⟩
  · intro I E _ _ L hL χ
    have h1 := hr1 L hL χ
    have hW : 0 ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) :=
      Finset.sum_nonneg fun q _ =>
        (Conjectures.Bsd.SeedTests.Window.weight_pos q).le
    have hb : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ 64 * L.cost :=
      (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2 L).2.1
    have h2 : (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) ≤ 4 * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * L.cost := by
      have hmul := mul_le_mul_of_nonneg_left
        (show Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16 ≤ 4 * L.cost by linarith only [hb]) hW
      have heq : (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * (4 * L.cost) = 4 * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * L.cost := by ring
      linarith only [hmul, heq]
    exact ⟨h1, h1.trans h2, hb⟩
  · intro I E _ _ _ L hL χ
    exact hr2 L hL χ
