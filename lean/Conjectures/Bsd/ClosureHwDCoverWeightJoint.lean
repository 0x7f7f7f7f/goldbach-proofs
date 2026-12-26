import Mathlib
import Conjectures.Bsd.ClosureHwEllBandwidthDiag
import Conjectures.Bsd.ClosureHwTaxlogTruncation
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- Joint control of D = sum ell (b m) ^ 2.
The diag sum caps D through log 200, Cauchy
caps the ell weighted weight through D and
the total band width 2 logp, ell at most
1 / 10 caps D by Q / 10, and a per slot cap
K on b m caps D by K sqrt (2 cover).  The
concentration cap and cost are not controlled
by cover; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDCoverWeightJointAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

lemma diag_ge_d (q : Strip) (d : Recipe) :
    Real.log 200 * (q.ℓ * (q.b * q.m) ^ 2) ≤ q.diag d := by
  have htax : Real.log 200 ≤ q.taxLog d :=
    (Conjectures.Bsd.ClosureHwTaxlogTruncation.1 q d).2.1
  have hdiag : q.diag d =
      q.ℓ * ((q.b * q.m) ^ 2 * q.taxLog d) := by
    unfold Strip.diag
    ring
  rw [hdiag]
  have hterm : (0 : ℝ) ≤ q.ℓ * (q.b * q.m) ^ 2 :=
    mul_nonneg q.pos.le (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left htax hterm
  have heq1 : q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d =
      q.ℓ * ((q.b * q.m) ^ 2 * q.taxLog d) := by ring
  linarith only [h, heq1]

lemma cauchy_e {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (s : Finset (I × Bool)) :
    (∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤
      (∑ j ∈ s, (L.slot j).ℓ) *
        (∑ j ∈ s, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun j => Real.sqrt (L.slot j).ℓ)
    (fun j => Real.sqrt (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))
  have heq1 : (∑ j ∈ s, Real.sqrt (L.slot j).ℓ *
        (Real.sqrt (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))) =
      ∑ j ∈ s, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (L.slot j).ℓ * Real.sqrt (L.slot j).ℓ =
        (L.slot j).ℓ :=
      Real.mul_self_sqrt (L.slot j).pos.le
    calc Real.sqrt (L.slot j).ℓ *
          (Real.sqrt (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m))
        = (Real.sqrt (L.slot j).ℓ * Real.sqrt (L.slot j).ℓ) *
            ((L.slot j).b * (L.slot j).m) := by ring
      _ = (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
          rw [hsq]
          ring
  have heq2 : (∑ j ∈ s, (Real.sqrt (L.slot j).ℓ) ^ 2) =
      ∑ j ∈ s, (L.slot j).ℓ :=
    Finset.sum_congr rfl fun j _ =>
      Real.sq_sqrt (L.slot j).pos.le
  have heq3 : (∑ j ∈ s, (Real.sqrt (L.slot j).ℓ *
        ((L.slot j).b * (L.slot j).m)) ^ 2) =
      ∑ j ∈ s, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (L.slot j).pos.le]
  rw [heq1, heq2, heq3] at h
  exact h

end ClosureHwDCoverWeightJointAux

open ClosureHwDCoverWeightJointAux in
theorem Conjectures.Bsd.ClosureHwDCoverWeightJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).diag L.d) ∧ (∑ j, (L.slot j).diag L.d) ≤ (L.cost / (L.d.N : ℝ)) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) / Real.log 200 ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).ℓ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (∑ j, (L.slot j).ℓ) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (1 / 10) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∀ K : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ K * Real.sqrt (2 * L.cover)) ∧ ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) = 0 → (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) = 0)) := by
  intro I E _ _ S L hL
  have hlog_pos : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  have hdiag_sum : (∑ j, (L.slot j).diag L.d) ≤
      L.cost / (L.d.N : ℝ) :=
    (Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL).1
  have hlogD : Real.log 200 *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ∑ j, (L.slot j).diag L.d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => diag_ge_d (L.slot j) L.d
  have hD_le : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (L.cost / (L.d.N : ℝ)) / Real.log 200 := by
    rw [le_div_iff₀ hlog_pos]
    have heq : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) *
          Real.log 200 =
        Real.log 200 *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
      ring
    linarith only [hlogD, hdiag_sum, heq]
  have hellbm : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ≤ Real.sqrt (2 * L.cover) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.1
  have hell_sum : (∑ j, (L.slot j).ℓ) ≤ 2 * logp L.ret.p :=
    (Conjectures.Bsd.ClosureHwEllBandwidthDiag L hL).2.1
  have hD_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hcauchy := cauchy_e L Finset.univ
  have hcauchy2 : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ^ 2 ≤
      (2 * logp L.ret.p) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
    hcauchy.trans (mul_le_mul_of_nonneg_right hell_sum hD_nonneg)
  have hD_Q : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      (1 / 10) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (L.slot j).short
      (sq_nonneg ((L.slot j).b * (L.slot j).m))
    linarith only [h]
  have hW_Q : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ => (1 : ℝ))
      (fun j => (L.slot j).b * (L.slot j).m)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h
    exact h
  refine ⟨hlogD, hdiag_sum, hD_le, hellbm, hell_sum, hcauchy,
    hcauchy2, hD_Q, hW_Q, fun K hK hcap => ?_, fun hD0 => ?_⟩
  · have hD_K : (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        K * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hterm : (0 : ℝ) ≤ (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) :=
        mul_nonneg (L.slot j).pos.le (bm_nonneg _)
      have h := mul_le_mul_of_nonneg_left (hcap j) hterm
      have heq1 : (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 =
          ((L.slot j).b * (L.slot j).m) *
            ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) := by ring
      have heq2 : K * ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) =
          K * ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) := by ring
      linarith only [h, heq1, heq2]
    exact hD_K.trans (mul_le_mul_of_nonneg_left hellbm hK)
  · have hE_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (L.slot j).pos.le
          (le_trans zero_le_one (L.slot j).bank_one))
          (L.slot j).weight.le
    have hsq : (∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ^ 2 ≤ 0 := by
      rw [hD0, mul_zero] at hcauchy2
      exact hcauchy2
    nlinarith only [hsq, hE_nonneg, sq_nonneg
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
