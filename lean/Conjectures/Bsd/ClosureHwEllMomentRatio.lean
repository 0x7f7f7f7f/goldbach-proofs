import Mathlib
import Conjectures.Bsd.ClosureHwDCoverWeightJoint
import Conjectures.Bsd.ClosureHwEpsDCross

/- Ell distribution moments and eps.  Pair
ell equality puts every ell in [eps, 1 / 10],
so the plain and weighted ell moments are
sandwiched by eps and 1 / 10, and D / Q and
the ell weighted weight ratio are weighted
averages of ell.  Moments still scale with
ell; no eps ratio lower bound is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwEllMomentRatioAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

end ClosureHwEllMomentRatioAux

open ClosureHwEllMomentRatioAux in
theorem Conjectures.Bsd.ClosureHwEllMomentRatio :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ ∧ (L.slot j).ℓ ≤ 1 / 10) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤ (∑ j, (L.slot j).ℓ) ∧ (∑ j, (L.slot j).ℓ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ^ 2 ≤ (∑ j, (L.slot j).ℓ ^ 2) ∧ (∑ j, (L.slot j).ℓ ^ 2) ≤ (∑ j, (L.slot j).ℓ) / 10 ∧ (∑ j, (L.slot j).ℓ ^ 2) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 5 ∧ (∑ j, (L.slot j).ℓ) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, (L.slot j).ℓ ^ 2) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / 10 ∧ ε * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ (∑ j, (L.slot j).ℓ ^ 2 * (L.slot j).b * (L.slot j).m) ∧ (∑ j, (L.slot j).ℓ ^ 2 * (L.slot j).b * (L.slot j).m) ≤ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) / 10 ∧ ε * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ ^ 2 * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ ^ 2 * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / 10 ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ^ 2 ≤ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) * (∑ j, (L.slot j).ℓ ^ 2 * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (0 < (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) → ε ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 1 / 10) ∧ (0 < (∑ j, (L.slot j).b * (L.slot j).m) → ε ≤ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) / (∑ j, (L.slot j).b * (L.slot j).m) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) / (∑ j, (L.slot j).b * (L.slot j).m) ≤ 1 / 10)) := by
  intro I E _ _ S L hL ε hε hge
  have hell : ∀ j : I × Bool, ε ≤ (L.slot j).ℓ ∧
      (L.slot j).ℓ ≤ 1 / 10 := by
    intro j
    obtain ⟨i, b⟩ := j
    constructor
    · cases b
      · exact hge i
      · have hp := (hL.pairs i).ℓ
        linarith only [hp, hge i]
    · exact (L.slot (i, b)).short
  have hell_sum : (∑ j, (L.slot j).ℓ) ≤ 2 * logp L.ret.p :=
    (Conjectures.Bsd.ClosureHwDCoverWeightJoint L hL).2.2.2.2.1
  obtain ⟨hεQ, hD_Q, -, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEpsDCross L hL ε hε hge
  have hcard_ε : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        ε ≤ ∑ j, (L.slot j).ℓ := by
    calc ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε
        = ∑ _j : I × Bool, ε := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j, (L.slot j).ℓ :=
          Finset.sum_le_sum fun j _ => (hell j).1
  have hcard_ε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        ε ^ 2 ≤ ∑ j, (L.slot j).ℓ ^ 2 := by
    calc ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ^ 2
        = ∑ _j : I × Bool, ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j, (L.slot j).ℓ ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ hε.le (hell j).1 2
  have hell2_le : (∑ j, (L.slot j).ℓ ^ 2) ≤
      (∑ j, (L.slot j).ℓ) / 10 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith only [(hell j).2, (L.slot j).pos]
  have hell2_logp : (∑ j, (L.slot j).ℓ ^ 2) ≤
      logp L.ret.p / 5 := by
    linarith only [hell2_le, hell_sum]
  have hell_sq : (∑ j, (L.slot j).ℓ) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, (L.slot j).ℓ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : I × Bool => (1 : ℝ)) (fun j => (L.slot j).ℓ)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h
    exact h
  have hεE : ε * (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ≤
      ∑ j, (L.slot j).ℓ ^ 2 * (L.slot j).b * (L.slot j).m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ε * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
        = (ε * (L.slot j).ℓ) *
            ((L.slot j).b * (L.slot j).m) := by ring
      _ ≤ ((L.slot j).ℓ * (L.slot j).ℓ) *
            ((L.slot j).b * (L.slot j).m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hell j).1
              (L.slot j).pos.le) (bm_nonneg _)
      _ = (L.slot j).ℓ ^ 2 * (L.slot j).b * (L.slot j).m := by
          ring
  have hE2_le : (∑ j, (L.slot j).ℓ ^ 2 * (L.slot j).b *
        (L.slot j).m) ≤
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) / 10 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (hell j).2
      (bm_nonneg (L.slot j))
    have heq1 : (L.slot j).ℓ ^ 2 * (L.slot j).b * (L.slot j).m =
        (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) *
          (L.slot j).ℓ := by ring
    have heq2 : (L.slot j).ℓ * (L.slot j).b * (L.slot j).m / 10 =
        (1 / 10) * ((L.slot j).b * (L.slot j).m) *
          (L.slot j).ℓ := by ring
    nlinarith only [h, heq1, heq2, bm_nonneg (L.slot j),
      (L.slot j).pos]
  have hεD : ε * (∑ j, (L.slot j).ℓ *
        ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ∑ j, (L.slot j).ℓ ^ 2 * ((L.slot j).b * (L.slot j).m) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ε * ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)
        = (ε * (L.slot j).ℓ) *
            ((L.slot j).b * (L.slot j).m) ^ 2 := by ring
      _ ≤ ((L.slot j).ℓ * (L.slot j).ℓ) *
            ((L.slot j).b * (L.slot j).m) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hell j).1
              (L.slot j).pos.le) (sq_nonneg _)
      _ = (L.slot j).ℓ ^ 2 *
            ((L.slot j).b * (L.slot j).m) ^ 2 := by ring
  have hD2_le : (∑ j, (L.slot j).ℓ ^ 2 *
        ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
        10 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (hell j).2
      (sq_nonneg ((L.slot j).b * (L.slot j).m))
    have heq1 : (L.slot j).ℓ ^ 2 *
          ((L.slot j).b * (L.slot j).m) ^ 2 =
        (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
          (L.slot j).ℓ := by ring
    have heq2 : (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2 / 10 =
        (1 / 10) * ((L.slot j).b * (L.slot j).m) ^ 2 *
          (L.slot j).ℓ := by ring
    nlinarith only [h, heq1, heq2,
      sq_nonneg ((L.slot j).b * (L.slot j).m), (L.slot j).pos]
  have hD_sq : (∑ j, (L.slot j).ℓ *
        ((L.slot j).b * (L.slot j).m) ^ 2) ^ 2 ≤
      (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) *
        (∑ j, (L.slot j).ℓ ^ 2 *
          ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => (L.slot j).b * (L.slot j).m)
      (fun j => (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))
    have heq1 : (∑ j, ((L.slot j).b * (L.slot j).m) *
          ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))) =
        ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    have heq2 : (∑ j, ((L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m)) ^ 2) =
        ∑ j, (L.slot j).ℓ ^ 2 * ((L.slot j).b * (L.slot j).m) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [heq1, heq2] at h
    exact h
  have hεW_le : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ε * ((L.slot j).b * (L.slot j).m)
        ≤ (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) :=
          mul_le_mul_of_nonneg_right (hell j).1 (bm_nonneg _)
      _ = (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by ring
  have hE_W_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ≤
      (1 / 10) * (∑ j, (L.slot j).b * (L.slot j).m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (L.slot j).ℓ * (L.slot j).b * (L.slot j).m
        = (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) := by ring
      _ ≤ (1 / 10) * ((L.slot j).b * (L.slot j).m) :=
          mul_le_mul_of_nonneg_right (hell j).2 (bm_nonneg _)
  refine ⟨hell, hcard_ε, hell_sum, hcard_ε2, hell2_le,
    hell2_logp, hell_sq, hεQ, by linarith only [hD_Q], hεE,
    hE2_le, hεD, hD2_le, hD_sq, fun hQ => ?_, fun hW => ?_⟩
  · constructor
    · rw [le_div_iff₀ hQ]
      linarith only [hεQ]
    · rw [div_le_iff₀ hQ]
      linarith only [hD_Q]
  · constructor
    · rw [le_div_iff₀ hW]
      linarith only [hεW_le]
    · rw [div_le_iff₀ hW]
      linarith only [hE_W_le]
