import Mathlib
import Conjectures.Bsd.ClosureHwEpsDCross
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- Cover moment definition joined with the
ell moment ratios.  Cover is the product of
the two half moments, the ell weighted weight
is at most sqrt (2 cover), and the eps floor
gives eps times total weight at most
sqrt (2 cover); hence eps / sqrt cover is at
most sqrt 2 / total weight and cover is at
least eps^2 W^2 / 2.  A positive lower bound
for eps / sqrt cover is therefore equivalent
to an upper bound for W at this scale; no such
bound is proved and uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCoverMomentRatioAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

end ClosureHwCoverMomentRatioAux

open ClosureHwCoverMomentRatioAux in
theorem Conjectures.Bsd.ClosureHwCoverMomentRatio :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → L.cover = L.moment (-1 / 2) * L.moment (1 / 2) ∧ L.moment (1 / 2) = (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ∧ 0 ≤ L.cover ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * L.cover ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ ε ^ 2 * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * L.cover ∧ (0 < L.cover → 0 < (∑ j, (L.slot j).b * (L.slot j).m) → ε / Real.sqrt L.cover ≤ Real.sqrt 2 / (∑ j, (L.slot j).b * (L.slot j).m)) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / 10 ∧ (0 < (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) → ε ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 1 / 10)) := by
  intro I E _ _ S L hL ε hε hge
  obtain ⟨hεQ, hD_Q, -, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEpsDCross L hL ε hε hge
  have hell : ∀ j : I × Bool, ε ≤ (L.slot j).ℓ ∧
      (L.slot j).ℓ ≤ 1 / 10 := by
    intro j
    obtain ⟨i, bb⟩ := j
    constructor
    · cases bb
      · exact hge i
      · have hp := (hL.pairs i).ℓ
        linarith only [hp, hge i]
    · exact (L.slot (i, bb)).short
  have hDQ : 0 < (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) →
      ε ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
          (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 1 / 10 := by
    intro hQ
    constructor
    · rw [le_div_iff₀ hQ]
      linarith only [hεQ]
    · rw [div_le_iff₀ hQ]
      have heq : (1 / 10 : ℝ) *
          (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) =
          (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / 10 := by ring
      linarith only [hD_Q, heq]
  have hmom_half : L.moment (1 / 2) =
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp ((L.slot j).x / 2) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1
  have hE_sq : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ^ 2 ≤ 2 * L.cover :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.1
  have hE_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ≤ Real.sqrt (2 * L.cover) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.1
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    nlinarith only [hE_sq, sq_nonneg
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
  have hεW_E : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (hell j).1
      (bm_nonneg (L.slot j))
    have heq : (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) =
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by ring
    linarith only [h, heq]
  have hW_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ => bm_nonneg (L.slot j)
  have hεW_le : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) := le_trans hεW_E hE_le
  have hεW_nonneg : (0 : ℝ) ≤
      ε * (∑ j, (L.slot j).b * (L.slot j).m) :=
    mul_nonneg hε.le hW_nonneg
  have hεW_sq : ε ^ 2 *
        (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      2 * L.cover := by
    have h1 := pow_le_pow_left₀ hεW_nonneg hεW_le 2
    have h2 : (Real.sqrt (2 * L.cover)) ^ 2 = 2 * L.cover :=
      Real.sq_sqrt (mul_nonneg (by norm_num) hcover_nonneg)
    have heq : (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 =
        ε ^ 2 * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 := by
      ring
    linarith only [h1, h2, heq]
  have hratio : 0 < L.cover →
      0 < (∑ j, (L.slot j).b * (L.slot j).m) →
      ε / Real.sqrt L.cover ≤
        Real.sqrt 2 / (∑ j, (L.slot j).b * (L.slot j).m) := by
    intro hcover hW
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hcover),
      div_mul_eq_mul_div, le_div_iff₀ hW]
    have hsqrt : Real.sqrt 2 * Real.sqrt L.cover =
        Real.sqrt (2 * L.cover) :=
      (Real.sqrt_mul (by norm_num) L.cover).symm
    linarith only [hεW_le, hsqrt]
  have hD_Q' : (∑ j, (L.slot j).ℓ *
        ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / 10 := by
    linarith only [hD_Q]
  exact ⟨rfl, hmom_half, hcover_nonneg, hE_le, hE_sq, hεW_E,
    hεW_le, hεW_sq, hratio, hεQ, hD_Q', hDQ⟩
