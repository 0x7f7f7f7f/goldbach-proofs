import Mathlib
import Conjectures.Bsd.ClosureHwRbDCoverJoint
import Conjectures.Bsd.ClosureHwCardFeeCostTradeoff

/- Source audit for the H cap in the Rb bound.
The recipe jitter eta is at most 1 / 10, so
eta squared is at most 1 / 100 and the Rb
coefficient is at most 451 / 150 with no
outside input.  Omega, the step count and
D or K remain; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwEtaHSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → 0 < L.d.η ∧ L.d.η ≤ 1 / 10 ∧ L.d.η ^ 2 ≤ 1 / 100 ∧ 0 < L.d.fee ∧ L.d.fee ≤ 1 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ L.cost ∧ (L.d.rank = false → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ L.cost) ∧ (L.d.rank = true → ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η ^ 2 ≤ L.cost) ∧ ∀ Ω : ℝ, 0 ≤ Ω → (∀ a : E, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q ≤ Ω) → 0 ≤ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ≤ ((Finset.univ : Finset E).card : ℝ) * Ω * (451 / 150) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (0 < L.cover → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * Ω * (451 / 150) * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover)) ∧ ∀ K : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < L.cover → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * Ω * (451 / 150) * (Real.sqrt 2 * K)) := by
  intro I E _ _ S L hL
  obtain ⟨hcardfee, hfee_pos, hfee_le, hrank_false, hrank_true,
    -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L
  have heta_sq : L.d.η ^ 2 ≤ 1 / 100 := by
    nlinarith only [L.d.jitter, L.d.small]
  refine ⟨L.d.jitter, L.d.small, heta_sq, hfee_pos, hfee_le,
    hcardfee, hrank_false, hrank_true, fun Ω hΩ hweight => ?_⟩
  obtain ⟨h0, hRb, hratio, -, hK⟩ :=
    Conjectures.Bsd.ClosureHwRbDCoverJoint L hL Ω (1 / 100) hΩ
      hweight heta_sq
  have hcoef : (3 : ℝ) + 2 * (1 / 100) / 3 = 451 / 150 := by
    norm_num
  rw [hcoef] at hRb hratio hK
  exact ⟨h0, hRb, hratio, hK⟩
