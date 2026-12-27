import Mathlib
import Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta
import Conjectures.Bsd.ClosureHwDiagCardCostReward

/- Diag and blemish charging frontier: for unbounded S neither
aggregate has a uniform ratio against cost + layoutError, for
any theta and any positive coefficient constant, while the diag
aggregate itself is charged exactly to card * cost.  Assembly
must therefore keep the card factor or change the charging
object; unconditional Budgets is not claimed. -/

noncomputable section

theorem Conjectures.Bsd.ClosureHwDiagBlemishNoUniformCardCharging : (∀ (S : Set Nat.Primes), (∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val) → ∀ (θ : Nat.Primes → ℝ) (C : ℝ), 0 < C → (¬ ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ (¬ ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ))) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (∑ j, (L.slot j).diag L.d) ≤ L.cost ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost ∧ (∀ θ : Nat.Primes → ℝ, (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ (∀ K : ℝ, 0 ≤ K → K * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ K * ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost) := by
  refine ⟨fun S hS θ C hC => ⟨
    Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta.1 S hS θ C hC,
    Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta.2.1 S hS θ C hC⟩,
    ?_⟩
  intro I E _ _ L
  obtain ⟨h1, h2, h3, -, h5⟩ :=
    Conjectures.Bsd.ClosureHwDiagCardCostReward.2.1 L
  exact ⟨h1, h2, h3, h5⟩
