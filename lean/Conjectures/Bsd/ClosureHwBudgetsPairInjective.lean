import Mathlib
import Conjectures.Bsd.ClosureHwRbDCoverJoint
import Conjectures.Bsd.ClosureHwFalseCountLogpEps
import Conjectures.Bsd.ClosureHwKConcentrationConditional
import Conjectures.Bsd.ClosureHwKernelPatchCount

/- Budgets assembly with no step count and no
slot count input, under endpoint pair
injectivity.  Pair injectivity bounds the step
count by the square of the slot count and the
eps floor bounds the slot count by 4 logp/eps,
so Q, W, Rb and the Rb ratio are all expressed
through K, eps and logp alone.  K, eps and
pair injectivity remain hypotheses; uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBudgetsPairInjectiveAux

lemma cardE_le_card_sq {I E : Type} [Fintype I] [Fintype E]
    (f : E → (I × Bool) × (I × Bool))
    (hf : Function.Injective f) :
    ((Finset.univ : Finset E).card : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 := by
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod] at h
  rw [Finset.card_univ, Finset.card_univ]
  have h2 : (Fintype.card E : ℝ) ≤
      (Fintype.card (I × Bool) : ℝ) *
        (Fintype.card (I × Bool) : ℝ) := by
    exact_mod_cast h
  nlinarith only [h2]

lemma D_nonneg {I E : Type} [Fintype I] (L : Layout I E) :
    (0 : ℝ) ≤ ∑ j, (L.slot j).ℓ *
      ((L.slot j).b * (L.slot j).m) ^ 2 :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (L.slot j).pos.le (sq_nonneg _)

lemma weight_le (q : PPIdx) : weight q ≤ 2 * Real.exp (-1) := by
  have hshift : logp q.1 ≤ shift q :=
    ClosureHwKernelPatchCountAux.logp_le_shift q
  have hw : weight q = logp q.1 * Real.exp (-shift q / 2) := rfl
  have hexp_pos : (0 : ℝ) < Real.exp (-shift q / 2) :=
    Real.exp_pos _
  have h1 : logp q.1 * Real.exp (-shift q / 2) ≤
      shift q * Real.exp (-shift q / 2) :=
    mul_le_mul_of_nonneg_right hshift hexp_pos.le
  have h2 : shift q / 2 ≤ Real.exp (shift q / 2 - 1) := by
    have h := Real.add_one_le_exp (shift q / 2 - 1)
    linarith only [h]
  have h3 := mul_le_mul_of_nonneg_right h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hexp_pos.le)
  have heq1 : shift q / 2 * (2 * Real.exp (-shift q / 2)) =
      shift q * Real.exp (-shift q / 2) := by ring
  have heq2 : Real.exp (shift q / 2 - 1) *
        (2 * Real.exp (-shift q / 2)) = 2 * Real.exp (-1) := by
    rw [show Real.exp (shift q / 2 - 1) *
          (2 * Real.exp (-shift q / 2)) =
        2 * (Real.exp (shift q / 2 - 1) *
          Real.exp (-shift q / 2)) by ring, ← Real.exp_add]
    congr 1
    congr 1
    ring
  linarith only [hw, h1, h3, heq1, heq2]

end ClosureHwBudgetsPairInjectiveAux

open ClosureHwBudgetsPairInjectiveAux in
theorem Conjectures.Bsd.ClosureHwBudgetsPairInjective :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → Function.Injective (fun a : E => ((L.step a).low, (L.step a).high)) → (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * K ^ 2 ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * K ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (2 * Real.exp (-1)) * (451 / 150) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) := by
  intro I E _ _ S L hL K ε hK hcap hε hge hcover hpair
  obtain ⟨-, -, hD_ratio_fn, -, hW_card, hQ_card, hE_le, -,
    hlogD, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL K hK
      hcap
  have hD_ratio := hD_ratio_fn hcover
  obtain ⟨-, hcount, -, -, -, -, hεQ, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwFalseCountLogpEps L hL ε hε hge
  have heta_sq : L.d.η ^ 2 ≤ 1 / 100 := by
    nlinarith only [L.d.jitter, L.d.small]
  have hΩ : (0 : ℝ) ≤ 2 * Real.exp (-1) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  obtain ⟨-, hRb, -, -, hKrb⟩ :=
    Conjectures.Bsd.ClosureHwRbDCoverJoint L hL
      (2 * Real.exp (-1)) (1 / 100) hΩ
      (fun a => weight_le (L.step a).q) heta_sq
  have hcoef : (3 : ℝ) + 2 * (1 / 100) / 3 = 451 / 150 := by
    norm_num
  rw [hcoef] at hRb hKrb
  have hRb_ratio := hKrb K hK hcap hcover
  have hcard_eq : ((Finset.univ : Finset (I × Bool)).card : ℝ) =
      2 * ((Finset.univ : Finset I).card : ℝ) := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    push_cast
    ring
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (4 * logp L.ret.p) / ε := by
    have h := mul_le_mul_of_nonneg_left hcount
      (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * ((2 * logp L.ret.p) / ε) =
        (4 * logp L.ret.p) / ε := by
      field_simp
      ring
    linarith only [hcard_eq, h, heq]
  have hcard_nonneg :
      (0 : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
    Nat.cast_nonneg _
  have hbound_nonneg : (0 : ℝ) ≤ (4 * logp L.ret.p) / ε :=
    le_trans hcard_nonneg hcard
  have hcardE : ((Finset.univ : Finset E).card : ℝ) ≤
      ((4 * logp L.ret.p) / ε) ^ 2 :=
    le_trans (cardE_le_card_sq _ hpair)
      (pow_le_pow_left₀ hcard_nonneg hcard 2)
  have hQ : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ((4 * logp L.ret.p) / ε) * K ^ 2 :=
    le_trans hQ_card
      (mul_le_mul_of_nonneg_right hcard (sq_nonneg K))
  have hW : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((4 * logp L.ret.p) / ε) * K :=
    le_trans hW_card (mul_le_mul_of_nonneg_right hcard hK)
  have hcoefD_nonneg : (0 : ℝ) ≤
      (2 * Real.exp (-1)) * (451 / 150) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (by norm_num)) (D_nonneg L)
  have hRb' : (∑ a, weight (L.step a).q *
        min (L.slot (L.step a).low).ℓ
          (L.slot (L.step a).high).ℓ *
        (((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m))) ≤
      ((4 * logp L.ret.p) / ε) ^ 2 * (2 * Real.exp (-1)) *
        (451 / 150) *
        (∑ j, (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2) := by
    refine hRb.trans ?_
    have h := mul_le_mul_of_nonneg_right hcardE hcoefD_nonneg
    have heq1 : ((Finset.univ : Finset E).card : ℝ) *
          (2 * Real.exp (-1)) * (451 / 150) *
            (∑ j, (L.slot j).ℓ *
              ((L.slot j).b * (L.slot j).m) ^ 2) =
        ((Finset.univ : Finset E).card : ℝ) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (∑ j, (L.slot j).ℓ *
              ((L.slot j).b * (L.slot j).m) ^ 2)) := by ring
    have heq2 : ((4 * logp L.ret.p) / ε) ^ 2 *
          (2 * Real.exp (-1)) * (451 / 150) *
            (∑ j, (L.slot j).ℓ *
              ((L.slot j).b * (L.slot j).m) ^ 2) =
        ((4 * logp L.ret.p) / ε) ^ 2 *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (∑ j, (L.slot j).ℓ *
              ((L.slot j).b * (L.slot j).m) ^ 2)) := by ring
    linarith only [h, heq1, heq2]
  have hcoefK_nonneg : (0 : ℝ) ≤
      (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (by norm_num))
      (mul_nonneg (Real.sqrt_nonneg 2) hK)
  have hRb_ratio' : (∑ a, weight (L.step a).q *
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
      ((4 * logp L.ret.p) / ε) ^ 2 * (2 * Real.exp (-1)) *
        (451 / 150) * (Real.sqrt 2 * K) := by
    refine hRb_ratio.trans ?_
    have h := mul_le_mul_of_nonneg_right hcardE hcoefK_nonneg
    have heq1 : ((Finset.univ : Finset E).card : ℝ) *
          (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K) =
        ((Finset.univ : Finset E).card : ℝ) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K)) := by ring
    have heq2 : ((4 * logp L.ret.p) / ε) ^ 2 *
          (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K) =
        ((4 * logp L.ret.p) / ε) ^ 2 *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 * K)) := by ring
    linarith only [h, heq1, heq2]
  have hεW_K : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      4 * logp L.ret.p * K := by
    have hcardε : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          ε ≤ 4 * logp L.ret.p := by
      have h := (le_div_iff₀ hε).mp hcard
      linarith only [h]
    have h1 := mul_le_mul_of_nonneg_left hW_card hε.le
    have h2 := mul_le_mul_of_nonneg_right hcardε hK
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K) =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε) * K := by
      ring
    have heq2 : 4 * logp L.ret.p * K = (4 * logp L.ret.p) * K := by
      ring
    linarith only [h1, h2, heq1, heq2]
  exact ⟨hQ, hW, hRb', hRb_ratio', hcard, hcardE, hεW_K,
    hlogD, hE_le, hD_ratio, hεQ⟩
