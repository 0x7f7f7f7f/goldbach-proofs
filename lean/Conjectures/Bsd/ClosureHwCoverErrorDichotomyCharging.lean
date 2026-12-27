import Mathlib
import Conjectures.Bsd.ClosureHwRetErrorSignCases
import Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta

theorem Conjectures.Bsd.ClosureHwCoverErrorDichotomyCharging : (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (θ : Nat.Primes → ℝ) (e0 : ℝ), 0 < e0 → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ = L.ret.error L.d θ * L.cover ∧ 0 ≤ L.ret.error L.d θ ∧ 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ∧ (e0 ≤ L.ret.error L.d θ → L.cover ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / e0 ∧ 4 * L.cover ≤ (4 / e0) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ∧ (L.ret.error L.d θ < e0 → (e0 ≤ L.d.η → L.ret.ζ ≠ -1) ∧ (L.ret.error L.d θ = 0 → L.ret.ζ = 1 ∧ Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) = -1)) ∧ (L.ret.ζ = -1 → L.d.η ≤ L.ret.error L.d θ ∧ 0 < L.ret.error L.d θ) ∧ (∀ (S : Set Nat.Primes), L.Legal S → L.d.rank = true → L.ret.ζ = 1 ∧ L.ret.error L.d θ = Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)))) := by
  intro I E _ _ L θ e0 he
  obtain ⟨hn, _, _, _, hm, hz, _, heq, hp, _, hr⟩ :=
    Conjectures.Bsd.ClosureHwRetErrorSignCases L θ
  refine ⟨heq, hn, hp, ?_, ?_, fun h => (hm h).2, hr⟩
  · intro h
    have hc := Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta.2.2 L θ e0 he h
    refine ⟨hc, ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  · intro h
    exact ⟨fun hη hζ => (not_le.mpr h) (hη.trans (hm hζ).2.1), hz⟩
