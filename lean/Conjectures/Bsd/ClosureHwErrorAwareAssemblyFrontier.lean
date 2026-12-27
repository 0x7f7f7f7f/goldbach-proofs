import Mathlib
import Conjectures.Bsd.ClosureHwErrorAwareBudgetsAssembly
import Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta

/- Error-aware assembly frontier: KernelFacts gives Tracks and,
under an error lower bound plus a uniform diag ratio B, a single
K with Budget for both colours and the explicit bound
1 + 4C/e0 + B + 1/(4e0); but for unbounded S that diag ratio
hypothesis is impossible for every B, so the assembly cannot be
instantiated on that route and the charging object must change.
Unconditional Budgets is not claimed. -/

noncomputable section

theorem Conjectures.Bsd.ClosureHwErrorAwareAssemblyFrontier : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ (∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → G.g ≤ r → r ≤ 31250 → ∀ e0 B : ℝ, 0 < e0 → 0 ≤ B → (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → e0 ≤ L.ret.error L.d θ) → (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) → ∃ K : ℝ, 1 ≤ K ∧ K ≤ 1 + 4 * C / e0 + B + 1 / (4 * e0) ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R Conjectures.Bsd.SeedTests.Window.clear K ∧ OAI.NumberTheory.RankCircuits.Assembly.Budget G R χ K) ∧ ((∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val) → ¬ ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwErrorAwareBudgetsAssembly.1 S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hbudget⟩ := hθ θ
  exact ⟨R, hgauss, hbudget, fun hunb =>
    Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta.2.1 S hunb θ C hC⟩
