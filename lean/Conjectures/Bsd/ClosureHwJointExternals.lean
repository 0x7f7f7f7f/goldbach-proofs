import Mathlib
import Conjectures.Bsd.ClosureHwHypothesesConverged
import Conjectures.Bsd.ClosureHwCostNSource
import Conjectures.Bsd.ClosureHwCoverPosSource
import Conjectures.Bsd.ClosureHwLegalInjectiveRoute

/- Joint outside quantities assembly.  With an eps floor, a
nontrivial slot, finite S, cost at most C N and a
cap P on the return prime, every assembly quantity
is bounded using only eps, C, P and the cardinal
of S: cost, N, logp and the image cardinal are all
eliminated.  None of the five inputs is proved for
real layouts and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwJointExternals :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε C P : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → L.cost ≤ C * (L.d.N : ℝ) → (L.ret.p.val : ℝ) ≤ P → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * (S.ncard : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (C / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (ε * Real.log 200) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ C * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200))) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C) := by
  intro I E _ _ S L hL ε C P hε hge hslot hS hcost hP
  classical
  obtain ⟨-, hedges, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwLegalInjectiveRoute L hL
  have himg_le :
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤
        (S.ncard : ℝ) := by
    have hsub : (↑(Finset.univ.image
          (fun a : E => (L.step a).q.1)) :
        Set Nat.Primes) ⊆ S := by
      intro p hp
      obtain ⟨a, -, rfl⟩ :=
        Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact (hedges a).1
    have h := Set.ncard_le_ncard hsub hS
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have hcover : 0 < L.cover :=
    ((Conjectures.Bsd.ClosureHwCoverPosSource L hL).2.2.1
      hslot).2.2.2
  obtain ⟨hcard_min, -, -, -, -, hD_ratio, -, hRb,
    -, -⟩ :=
    Conjectures.Bsd.ClosureHwHypothesesConverged L hL
      ε (S.ncard : ℝ) hε hge hcover himg_le
  obtain ⟨-, -, -, -, -, hcard_fee, -, -, -, -,
    hC_fn, -⟩ :=
    Conjectures.Bsd.ClosureHwCostNSource L hL ε hε hge
      hcover
  obtain ⟨-, hlogD_C, -, hQ_C, -, hW_C, -⟩ := hC_fn C hcost
  have hlogp_le : logp L.ret.p ≤ Real.log P := by
    unfold logp
    apply Real.log_le_log _ hP
    exact_mod_cast L.ret.p.property.pos
  have hK0_le : Real.sqrt
        (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)) ≤
      Real.sqrt (C / (ε * Real.log 200)) := by
    apply Real.sqrt_le_sqrt
    have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
    have hlog200 : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    have hcostN_C : L.cost / (L.d.N : ℝ) ≤ C :=
      (div_le_iff₀ hN_pos).mpr hcost
    have heq : L.cost / ((L.d.N : ℝ) * ε * Real.log 200) =
        (L.cost / (L.d.N : ℝ)) / (ε * Real.log 200) := by
      rw [div_div]
      congr 1
      ring
    rw [heq, div_le_div_iff_of_pos_right
      (mul_pos hε hlog200)]
    exact hcostN_C
  have hbase_nonneg : (0 : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    div_nonneg (mul_nonneg (by norm_num)
      (logp_pos L.ret.p).le) hε.le
  have hbase : (2 * logp L.ret.p) / ε ≤
      (2 * Real.log P) / ε := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _
      (inv_nonneg.mpr hε.le)
    linarith only [hlogp_le]
  have hA : ((2 * logp L.ret.p) / ε) ^ 2 ≤
      ((2 * Real.log P) / ε) ^ 2 :=
    pow_le_pow_left₀ hbase_nonneg hbase 2
  have hA'_nonneg : (0 : ℝ) ≤
      ((2 * Real.log P) / ε) ^ 2 := sq_nonneg _
  have hncard_nonneg : (0 : ℝ) ≤ (S.ncard : ℝ) :=
    Nat.cast_nonneg _
  have hcoef_mono :
      (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) ≤
        (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (C / (ε * Real.log 200))) := by
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (mul_nonneg (by norm_num)
        (Real.exp_pos _).le) (by norm_num))
    exact mul_le_mul_of_nonneg_left hK0_le
      (Real.sqrt_nonneg 2)
  have hcoef_nonneg : (0 : ℝ) ≤
      (2 * Real.exp (-1)) * (451 / 150) *
        (Real.sqrt 2 *
          Real.sqrt (L.cost /
            ((L.d.N : ℝ) * ε * Real.log 200))) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (by norm_num))
      (mul_nonneg (Real.sqrt_nonneg 2)
        (Real.sqrt_nonneg _))
  have hRb' : (∑ a, weight (L.step a).q *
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
      ((2 * Real.log P) / ε) ^ 2 * (S.ncard : ℝ) *
        (2 * Real.exp (-1)) * (451 / 150) *
        (Real.sqrt 2 *
          Real.sqrt (C / (ε * Real.log 200))) := by
    refine hRb.trans ?_
    have h1 : ((2 * logp L.ret.p) / ε) ^ 2 *
          (S.ncard : ℝ) ≤
        ((2 * Real.log P) / ε) ^ 2 * (S.ncard : ℝ) :=
      mul_le_mul_of_nonneg_right hA hncard_nonneg
    have h := mul_le_mul h1 hcoef_mono hcoef_nonneg
      (mul_nonneg hA'_nonneg hncard_nonneg)
    have heq1 : ((2 * logp L.ret.p) / ε) ^ 2 *
          (S.ncard : ℝ) * (2 * Real.exp (-1)) *
          (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) =
        (((2 * logp L.ret.p) / ε) ^ 2 * (S.ncard : ℝ)) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
    have heq2 : ((2 * Real.log P) / ε) ^ 2 *
          (S.ncard : ℝ) * (2 * Real.exp (-1)) *
          (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (C / (ε * Real.log 200))) =
        (((2 * Real.log P) / ε) ^ 2 * (S.ncard : ℝ)) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (C / (ε * Real.log 200)))) := by ring
    linarith only [h, heq1, heq2]
  have hW' : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((2 * Real.log P) / ε) *
        Real.sqrt (C / (ε * Real.log 200)) :=
    le_trans hW_C
      (mul_le_mul_of_nonneg_right hbase
        (Real.sqrt_nonneg _))
  have hcard' :
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
        (2 * Real.log P) / ε :=
    le_trans (le_trans hcard_min (min_le_left _ _)) hbase
  have hcard_fee' :
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee ≤ C * (L.d.N : ℝ) :=
    le_trans hcard_fee hcost
  have hD' : (∑ j, (L.slot j).ℓ *
        ((L.slot j).b * (L.slot j).m) ^ 2) /
        Real.sqrt L.cover ≤
      Real.sqrt 2 * Real.sqrt (C / (ε * Real.log 200)) :=
    le_trans hD_ratio
      (mul_le_mul_of_nonneg_left hK0_le
        (Real.sqrt_nonneg 2))
  exact ⟨hRb', hW', hQ_C, hcard', hcard_fee', hD',
    hlogD_C⟩
