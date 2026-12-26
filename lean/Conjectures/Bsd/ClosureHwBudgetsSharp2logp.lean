import Mathlib
import Conjectures.Bsd.ClosureHwEllMomentRatio
import Conjectures.Bsd.ClosureHwKConcentrationConditional
import Conjectures.Bsd.ClosureHwFalseCountLogpEps
import Conjectures.Bsd.ClosureHwRbDCoverJoint
import Conjectures.Bsd.ClosureHwStepCountInjective

/- Sharpened conditional assembly with
slot count eps <= sum ell <= 2 logp replacing
the older 4 logp slot bound.  Hypotheses are
only the cap K, the floor eps and cover > 0,
with endpoint pair injectivity optional for
the step count.  Uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwBudgetsSharp2logp :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * K ^ 2 ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ^ 2 ∧ (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) ∧ (Function.Injective (fun a : E => ((L.step a).low, (L.step a).high)) → ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K)) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) := by
  intro I E _ _ S L hL K ε hK hcap hε hge hcover
  obtain ⟨-, hcardε, hsumℓ, -, -, -, -, hεQ, -, -, -, -, -,
    -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
  obtain ⟨-, -, hD_ratio_fn, -, hW_card, hQ_card, hE_le, -,
    hlogD, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL K hK
      hcap
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hC⟩ :=
    Conjectures.Bsd.ClosureHwFalseCountLogpEps L hL ε hε hge
  have hD_ratio := hD_ratio_fn hcover
  have hcardε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
      ε ≤ 2 * logp L.ret.p := le_trans hcardε hsumℓ
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    (le_div_iff₀ hε).mpr hcardε2
  have hW : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((2 * logp L.ret.p) / ε) * K :=
    le_trans hW_card (mul_le_mul_of_nonneg_right hcard hK)
  have hQ : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ((2 * logp L.ret.p) / ε) * K ^ 2 :=
    le_trans hQ_card
      (mul_le_mul_of_nonneg_right hcard (sq_nonneg K))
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
  have hεQ_K : ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      2 * logp L.ret.p * K ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hQ_card hε.le
    have h2 := mul_le_mul_of_nonneg_right hcardε2 (sq_nonneg K)
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K ^ 2) =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε) *
          K ^ 2 := by ring
    have heq2 : 2 * logp L.ret.p * K ^ 2 =
        (2 * logp L.ret.p) * K ^ 2 := by ring
    linarith only [h1, h2, heq1, heq2]
  have hεW : ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((2 * logp L.ret.p) / ε) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
    hC _ hcard
  have hεW_sq : (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 ≤
      2 * logp L.ret.p *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hεW hε.le
    have heq1 : (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 =
        ε * (ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2) := by
      ring
    have heq2 : ε * (((2 * logp L.ret.p) / ε) *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2)) =
        2 * logp L.ret.p *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2) := by
      field_simp
    linarith only [h, heq1, heq2]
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
        ((2 * logp L.ret.p) / ε) ^ 2 ∧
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
        ((2 * logp L.ret.p) / ε) ^ 2 * (2 * Real.exp (-1)) *
          (451 / 150) * (Real.sqrt 2 * K) := by
    intro hpairinj
    have hcard_nonneg :
        (0 : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
      Nat.cast_nonneg _
    have hcardE : ((Finset.univ : Finset E).card : ℝ) ≤
        ((2 * logp L.ret.p) / ε) ^ 2 :=
      le_trans
        (ClosureHwStepCountInjectiveAux.cardE_le_card_sq _
          hpairinj)
        (pow_le_pow_left₀ hcard_nonneg hcard 2)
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
    have heq2 : ((2 * logp L.ret.p) / ε) ^ 2 *
          (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K) =
        ((2 * logp L.ret.p) / ε) ^ 2 *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K)) := by ring
    linarith only [h, heq1, heq2]
  exact ⟨hcardε2, hcard, hW, hQ, hεW_K, hεQ_K, hεW_sq, hεW,
    hD_ratio, hRb_ratio, hpair, hlogD, hE_le, hεQ⟩
