import Mathlib
import Conjectures.Bsd.ClosureHwDCoverWeightJoint

/- Conditional bounds from a per slot cap K
on b m.  D is at most K times the ell weighted
weight, hence at most K sqrt (2 cover), and
Q and total weight are capped by K and the
slot count.  K itself is outside input;
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwKConcentrationConditionalAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

end ClosureHwKConcentrationConditionalAux

open ClosureHwKConcentrationConditionalAux in
theorem Conjectures.Bsd.ClosureHwKConcentrationConditional :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ K * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ K * Real.sqrt (2 * L.cover) ∧ (0 < L.cover → (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ K * (∑ j, (L.slot j).b * (L.slot j).m) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ^ 2 ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ ∀ M : ℝ, Real.sqrt 2 * K ≤ M → 0 < L.cover → (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ M) := by
  intro I E _ _ S L hL K hK hcap
  obtain ⟨hlogD, -, -, hE_le, -, -, hE_sq, -, -, hD_K, -⟩ :=
    Conjectures.Bsd.ClosureHwDCoverWeightJoint L hL
  have hD_E : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      K * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : (0 : ℝ) ≤ (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
      mul_nonneg (mul_nonneg (L.slot j).pos.le
        (le_trans zero_le_one (L.slot j).bank_one)) (L.slot j).weight.le
    have h2 := mul_le_mul_of_nonneg_left (hcap j) h1
    have heq : (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          ((L.slot j).b * (L.slot j).m) =
        (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 := by ring
    have heq2 : K * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) =
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * K := by ring
    linarith only [h2, heq, heq2]
  have hD_cover : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      K * Real.sqrt (2 * L.cover) := hD_K K hK hcap
  have hD_ratio : 0 < L.cover →
      (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
          Real.sqrt L.cover ≤ Real.sqrt 2 * K := by
    intro hcover
    have hsqrt_pos : (0 : ℝ) < Real.sqrt L.cover :=
      Real.sqrt_pos.mpr hcover
    rw [div_le_iff₀ hsqrt_pos]
    have hsqrt2 : Real.sqrt (2 * L.cover) =
        Real.sqrt 2 * Real.sqrt L.cover :=
      Real.sqrt_mul (by norm_num) L.cover
    have h := hD_cover
    rw [hsqrt2] at h
    have heq : Real.sqrt 2 * K * Real.sqrt L.cover =
        K * (Real.sqrt 2 * Real.sqrt L.cover) := by ring
    linarith only [h, heq]
  have hQ_KW : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      K * (∑ j, (L.slot j).b * (L.slot j).m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (hcap j) (bm_nonneg (L.slot j))
    have heq : (L.slot j).b * (L.slot j).m * ((L.slot j).b * (L.slot j).m) =
        ((L.slot j).b * (L.slot j).m) ^ 2 := by ring
    have heq2 : K * ((L.slot j).b * (L.slot j).m) =
        (L.slot j).b * (L.slot j).m * K := by ring
    linarith only [h2, heq, heq2]
  have hW_card : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * K := by
    calc (∑ j, (L.slot j).b * (L.slot j).m)
        ≤ ∑ _j : I × Bool, K :=
          Finset.sum_le_sum fun j _ => hcap j
      _ = ((Finset.univ : Finset (I × Bool)).card : ℝ) * K := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hQ_card : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hW_card hK
    have heq : K * (((Finset.univ : Finset (I × Bool)).card : ℝ) * K) =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ^ 2 := by ring
    linarith only [hQ_KW, h, heq]
  refine ⟨hD_E, hD_cover, hD_ratio, hQ_KW, hW_card, hQ_card,
    hE_le, hE_sq, hlogD.trans (by
      have h := (Conjectures.Bsd.ClosureHwDCoverWeightJoint L hL).2.1
      exact h), fun M hM hcover => (hD_ratio hcover).trans hM⟩
