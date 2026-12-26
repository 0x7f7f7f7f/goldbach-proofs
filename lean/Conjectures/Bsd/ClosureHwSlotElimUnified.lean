import Mathlib
import Conjectures.Bsd.ClosureHwEllMomentRatio
import Conjectures.Bsd.ClosureHwKConcentrationConditional
import Conjectures.Bsd.ClosureHwCardFeeCostTradeoff
import Conjectures.Bsd.ClosureHwRbDCoverJoint
import Conjectures.Bsd.ClosureHwStepCountInjective

/- Slot count elimination by both routes at
once: at most 2 logp / eps and at most
cost / fee, hence at most their minimum, with
W, Q and the Rb ratio following.  Uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSlotElimUnified :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → 0 < L.d.fee ∧ L.d.fee ≤ 1 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ L.cost ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ L.cost / L.d.fee ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (min ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) (L.cost / L.d.fee)) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ (min ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) (L.cost / L.d.fee)) * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (min ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) (L.cost / L.d.fee)) * K ^ 2 ∧ (Function.Injective (fun a : E => ((L.step a).low, (L.step a).high)) → ((Finset.univ : Finset E).card : ℝ) ≤ (min ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) (L.cost / L.d.fee)) ^ 2 ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ (min ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) (L.cost / L.d.fee)) ^ 2 * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K)) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ∧ (∑ j, (L.slot j).b * (L.slot j).m) * L.d.fee ≤ L.cost * K ∧ (L.d.rank = false → (∑ j, (L.slot j).b * (L.slot j).m) ≤ L.cost * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost * K ^ 2) ∧ (L.d.rank = true → ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η ^ 2 ≤ L.cost) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ))) := by
  intro I E _ _ S L hL K ε hK hcap hε hge hcover
  obtain ⟨-, hcardε, hsumℓ, -, -, -, -, -, -, -, -, -, -, -,
    -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
  obtain ⟨-, -, -, -, hW_card, hQ_card, -, -, hlogD, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL K hK
      hcap
  obtain ⟨hcardfee, hfee_pos, hfee_le, hrank_false,
    hrank_true, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L
  have hcardε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
      ε ≤ 2 * logp L.ret.p := le_trans hcardε hsumℓ
  have hcard1 : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    (le_div_iff₀ hε).mpr hcardε2
  have hcard2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      L.cost / L.d.fee :=
    (le_div_iff₀ hfee_pos).mpr hcardfee
  have hcard_min : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) :=
    le_min hcard1 hcard2
  have hW_min : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) * K :=
    le_trans hW_card
      (mul_le_mul_of_nonneg_right hcard_min hK)
  have hQ_min : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) * K ^ 2 :=
    le_trans hQ_card
      (mul_le_mul_of_nonneg_right hcard_min (sq_nonneg K))
  have heta_sq : L.d.η ^ 2 ≤ 1 / 100 := by
    nlinarith only [L.d.jitter, L.d.small]
  have hΩ : (0 : ℝ) ≤ 2 * Real.exp (-1) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  obtain ⟨-, -, -, -, hKrb⟩ :=
    Conjectures.Bsd.ClosureHwRbDCoverJoint L hL
      (2 * Real.exp (-1)) (1 / 100) hΩ
      (fun a => ClosureHwStepCountInjectiveAux.weight_le
        (L.step a).q) heta_sq
  have hcoef : (3 : ℝ) + 2 * (1 / 100) / 3 = 451 / 150 := by
    norm_num
  rw [hcoef] at hKrb
  have hRb_ratio := hKrb K hK hcap hcover
  have hpair : Function.Injective
        (fun a : E => ((L.step a).low, (L.step a).high)) →
      ((Finset.univ : Finset E).card : ℝ) ≤
        min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) ^ 2 ∧
      (∑ a, weight (L.step a).q *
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
        min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) ^ 2 *
          (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 * K) := by
    intro hpairinj
    have hcard_nonneg :
        (0 : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
      Nat.cast_nonneg _
    have hcardE : ((Finset.univ : Finset E).card : ℝ) ≤
        min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) ^ 2 :=
      le_trans
        (ClosureHwStepCountInjectiveAux.cardE_le_card_sq _
          hpairinj)
        (pow_le_pow_left₀ hcard_nonneg hcard_min 2)
    have hcoef_nonneg : (0 : ℝ) ≤
        (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) :=
      mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (by norm_num))
        (mul_nonneg (Real.sqrt_nonneg 2) hK)
    refine ⟨hcardE, hRb_ratio.trans ?_⟩
    have h := mul_le_mul_of_nonneg_right hcardE hcoef_nonneg
    have heq1 : ((Finset.univ : Finset E).card : ℝ) *
          (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K) =
        ((Finset.univ : Finset E).card : ℝ) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K)) := by ring
    have heq2 : min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) ^ 2 *
          (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K) =
        min ((2 * logp L.ret.p) / ε) (L.cost / L.d.fee) ^ 2 *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K)) := by ring
    linarith only [h, heq1, heq2]
  have hεW_K : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      2 * logp L.ret.p * K := by
    have h1 := mul_le_mul_of_nonneg_left hW_card hε.le
    have h2 := mul_le_mul_of_nonneg_right hcardε2 hK
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K) =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε) * K := by
      ring
    have heq2 : 2 * logp L.ret.p * K = (2 * logp L.ret.p) * K := by
      ring
    linarith only [h1, h2, heq1, heq2]
  have hW_fee : (∑ j, (L.slot j).b * (L.slot j).m) * L.d.fee ≤
      L.cost * K := by
    have h1 := mul_le_mul_of_nonneg_right hW_card hfee_pos.le
    have h2 := mul_le_mul_of_nonneg_right hcardfee hK
    have heq1 : (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K) * L.d.fee =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee) * K := by ring
    linarith only [h1, h2, heq1]
  have hrank_false' : L.d.rank = false →
      (∑ j, (L.slot j).b * (L.slot j).m) ≤ L.cost * K ∧
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
          L.cost * K ^ 2 := by
    intro hrank
    have hcard := hrank_false hrank
    exact ⟨le_trans hW_card
      (mul_le_mul_of_nonneg_right hcard hK),
      le_trans hQ_card
        (mul_le_mul_of_nonneg_right hcard (sq_nonneg K))⟩
  exact ⟨hfee_pos, hfee_le, hcard1, hcardfee, hcard2, hcard_min,
    hW_min, hQ_min, hpair, hεW_K, hW_fee, hrank_false',
    hrank_true, hlogD⟩
