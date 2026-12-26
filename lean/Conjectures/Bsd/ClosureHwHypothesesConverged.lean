import Mathlib
import Conjectures.Bsd.ClosureHwLegalInjectiveRoute
import Conjectures.Bsd.ClosureHwKSourceCost
import Conjectures.Bsd.ClosureHwSlotElimUnified
import Conjectures.Bsd.ClosureHwCoverMomentRatio

/- Converged hypothesis assembly.  Only the
eps floor, cover positivity and an image
cardinality bound are assumed; K is taken from
cost and no endpoint pair injectivity is used.
The remaining outside quantities are eps,
logp, cost, N and the image bound.  Uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwHypothesesConverged :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε M : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ M → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (min ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) (L.cost / L.d.fee)) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ (min ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) (L.cost / L.d.fee)) * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost / ((L.d.N : ℝ) * ε * Real.log 200) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * M ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * M * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover)) := by
  intro I E _ _ S L hL ε M hε hge hcover hM
  obtain ⟨hQ_bound, hcap0, hK0_nonneg, -, -, hεW, hD_ratio, -,
    -⟩ :=
    Conjectures.Bsd.ClosureHwKSourceCost L hL ε hε hge hcover
  obtain ⟨-, -, -, -, -, -, hfn⟩ :=
    Conjectures.Bsd.ClosureHwLegalInjectiveRoute L hL
  obtain ⟨hcard, hcardE2, hRb⟩ :=
    hfn (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))
      ε hK0_nonneg hcap0 hε hge hcover
  obtain ⟨-, -, -, -, -, hcard_min, hW_min, -, -, -, -, -, -,
    hlogD⟩ :=
    Conjectures.Bsd.ClosureHwSlotElimUnified L hL
      (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))
      ε hK0_nonneg hcap0 hε hge hcover
  obtain ⟨-, -, -, hEsum, -, -, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverMomentRatio L hL ε hε hge
  have hBND_sq_nonneg : (0 : ℝ) ≤ ((2 * logp L.ret.p) / ε) ^ 2 :=
    sq_nonneg _
  have hcardE_M : ((Finset.univ : Finset E).card : ℝ) ≤
      ((2 * logp L.ret.p) / ε) ^ 2 * M :=
    le_trans hcardE2
      (mul_le_mul_of_nonneg_left hM hBND_sq_nonneg)
  have hcoef_nonneg : (0 : ℝ) ≤
      (2 * Real.exp (-1)) * (451 / 150) *
        (Real.sqrt 2 *
          Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (by norm_num))
      (mul_nonneg (Real.sqrt_nonneg 2) hK0_nonneg)
  have hRb_M : (∑ a, weight (L.step a).q *
        min (L.slot (L.step a).low).ℓ
          (L.slot (L.step a).high).ℓ *
        (((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m))) /
        Real.sqrt L.cover ≤
      ((2 * logp L.ret.p) / ε) ^ 2 * M * (2 * Real.exp (-1)) *
        (451 / 150) *
        (Real.sqrt 2 *
          Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) := by
    refine hRb.trans ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM hBND_sq_nonneg) hcoef_nonneg
    have heq1 : ((2 * logp L.ret.p) / ε) ^ 2 *
          (((Finset.univ.image
            (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) *
          (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) =
        (((2 * logp L.ret.p) / ε) ^ 2 *
          (((Finset.univ.image
            (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ)) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
    have heq2 : ((2 * logp L.ret.p) / ε) ^ 2 * M *
          (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) =
        (((2 * logp L.ret.p) / ε) ^ 2 * M) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
    linarith only [h, heq1, heq2]
  exact ⟨hcard_min, hW_min, hQ_bound, hcap0, hεW, hD_ratio,
    hcardE_M, hRb_M, hlogD, hEsum⟩
