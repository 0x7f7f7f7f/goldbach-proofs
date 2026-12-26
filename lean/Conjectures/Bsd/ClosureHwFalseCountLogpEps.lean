import Mathlib
import Conjectures.Bsd.ClosureHwDCoverWeightJoint
import Conjectures.Bsd.ClosureHwEpsDCross

/- False slot counting through logp and eps.
The false ell sum is at most 2 logp, so the
false count is at most 2 logp / eps, false
side quantities sit inside D and total weight,
and eps times total weight squared is capped
by slot count times D.  The total slot count
still needs outside input; uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwFalseCountLogpEpsAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

lemma sum_false_le {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (f : I × Bool → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    (∑ i, f (i, false)) ≤ ∑ j, f j := by
  classical
  calc (∑ i, f (i, false))
      = ∑ j ∈ Finset.univ.image (fun i : I => (i, false)), f j := by
        symm
        refine Finset.sum_image ?_
        intro a _ b _ hab
        exact congrArg Prod.fst hab
    _ ≤ ∑ j, f j :=
        Finset.sum_le_univ_sum_of_nonneg hf

end ClosureHwFalseCountLogpEpsAux

open ClosureHwFalseCountLogpEpsAux in
theorem Conjectures.Bsd.ClosureHwFalseCountLogpEps :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ((Finset.univ : Finset I).card : ℝ) * ε ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ((Finset.univ : Finset I).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε ∧ (∑ i, (L.slot (i, false)).ℓ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ε * (∑ i, ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2) ≤ (∑ i, (L.slot (i, false)).ℓ * ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2) ∧ (∑ i, (L.slot (i, false)).ℓ * ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ i, (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (∑ j, (L.slot j).b * (L.slot j).m) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / ε ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ ∀ C : ℝ, ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ C → ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ C * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) := by
  intro I E _ _ S L hL ε hε hge
  have hell_sum : (∑ j, (L.slot j).ℓ) ≤ 2 * logp L.ret.p :=
    (Conjectures.Bsd.ClosureHwDCoverWeightJoint L hL).2.2.2.2.1
  obtain ⟨hεQ, -, -, -, -, hW_sq, hεW_sq, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEpsDCross L hL ε hε hge
  have hfalse_ell : (∑ i, (L.slot (i, false)).ℓ) ≤
      2 * logp L.ret.p :=
    (sum_false_le L (fun j => (L.slot j).ℓ)
      fun j => (L.slot j).pos.le).trans hell_sum
  have hcount_eps : ((Finset.univ : Finset I).card : ℝ) * ε ≤
      2 * logp L.ret.p := by
    calc ((Finset.univ : Finset I).card : ℝ) * ε
        = ∑ _i : I, ε := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i, (L.slot (i, false)).ℓ :=
          Finset.sum_le_sum fun i _ => hge i
      _ ≤ 2 * logp L.ret.p := hfalse_ell
  have hcount : ((Finset.univ : Finset I).card : ℝ) ≤
      (2 * logp L.ret.p) / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hcount_eps]
  have hfalse_eps_Q : ε *
        (∑ i, ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2) ≤
      ∑ i, (L.slot (i, false)).ℓ *
        ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hge i) (sq_nonneg _)
  have hfalse_D : (∑ i, (L.slot (i, false)).ℓ *
        ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    sum_false_le L
      (fun j => (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)
      fun j => mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hfalse_W : (∑ i, (L.slot (i, false)).b *
        (L.slot (i, false)).m) ≤
      ∑ j, (L.slot j).b * (L.slot j).m :=
    sum_false_le L (fun j => (L.slot j).b * (L.slot j).m)
      fun j => bm_nonneg _
  have hQ_le : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / ε := by
    rw [le_div_iff₀ hε]
    have heq : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) * ε =
        ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by ring
    linarith only [hεQ, heq]
  have hD_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  refine ⟨hcount_eps, hcount, hfalse_ell, hfalse_eps_Q, hfalse_D,
    hfalse_W, hεQ, hQ_le, hW_sq, hεW_sq, fun C hC => ?_⟩
  exact hεW_sq.trans (mul_le_mul_of_nonneg_right hC hD_nonneg)
