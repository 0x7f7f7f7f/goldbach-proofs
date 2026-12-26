import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwCostUpperSource

/- Bank and clip lower bound source audit.  The
strip bank field forces b above one thousand,
bounds the clip and the tail from below, and
makes b m exceed one thousand m.  The taxLog
floor log 200 turns diag and lin into explicit
lower bounds and sums to log 200 times the ell
moment below cost over N.  No uniform cap is
proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwBankClipSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 1000 < (L.slot j).b ∧ 1000 * (1 + (L.slot j).C) ≤ (L.slot j).b ∧ (L.slot j).C ≤ (L.slot j).b / 1000 - 1 ∧ (1000 / (L.slot j).b) ^ 2 ≤ (L.slot j).tail ∧ (L.slot j).tail ≤ 1 ∧ 1000 * (L.slot j).m < (L.slot j).b * (L.slot j).m ∧ Real.log 200 * ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.slot j).diag L.d ∧ (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) * ((L.slot j).b / (L.d.N : ℝ)) ≤ (L.slot j).lin L.d) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost / (L.d.N : ℝ) ∧ ∀ K : ℝ, (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → ∀ j : I × Bool, (L.slot j).m ≤ K / 1000) := by
  intro I E _ _ S L hL
  classical
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hN_one : (1 : ℝ) ≤ (L.d.N : ℝ) := by
    exact_mod_cast L.d.pos
  have htax200 : ∀ j : I × Bool,
      Real.log 200 ≤ (L.slot j).taxLog L.d := by
    intro j
    have hℓ := (L.slot j).pos
    have hη := L.d.jitter
    have hηle := L.d.small
    unfold Strip.taxLog
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (mul_pos hη hℓ)]
    have h1 : L.d.η * (L.slot j).ℓ ≤ 1 / 100 := by
      have h := mul_le_mul hηle (L.slot j).short hℓ.le
        (by norm_num)
      linarith only [h]
    nlinarith only [h1, hN_one]
  have hslot : ∀ j : I × Bool, 1000 < (L.slot j).b ∧
      1000 * (1 + (L.slot j).C) ≤ (L.slot j).b ∧
      (L.slot j).C ≤ (L.slot j).b / 1000 - 1 ∧
      (1000 / (L.slot j).b) ^ 2 ≤ (L.slot j).tail ∧
      (L.slot j).tail ≤ 1 ∧
      1000 * (L.slot j).m < (L.slot j).b * (L.slot j).m ∧
      Real.log 200 *
          ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        (L.slot j).diag L.d ∧
      (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) *
          ((L.slot j).b / (L.d.N : ℝ)) ≤
        (L.slot j).lin L.d := by
    intro j
    have hbank := (L.slot j).bank
    have hC := (L.slot j).clip
    have hm := (L.slot j).weight
    have hℓ := (L.slot j).pos
    have hb1000 : (1000 : ℝ) < (L.slot j).b := by
      linarith only [hbank, hC]
    have hb_pos : (0 : ℝ) < (L.slot j).b := by
      linarith only [hb1000]
    have htail_le : (L.slot j).tail ≤ 1 := by
      unfold Strip.tail
      rw [inv_le_one_iff₀]
      right
      nlinarith only [hC]
    have htail_ge : (1000 / (L.slot j).b) ^ 2 ≤
        (L.slot j).tail := by
      have h1C_pos : (0 : ℝ) < 1 + (L.slot j).C := by
        linarith only [hC]
      have hle : 1 + (L.slot j).C ≤ (L.slot j).b / 1000 := by
        linarith only [hbank]
      have hsq : (1 + (L.slot j).C) ^ 2 ≤
          ((L.slot j).b / 1000) ^ 2 :=
        pow_le_pow_left₀ h1C_pos.le hle 2
      have h := one_div_le_one_div_of_le
        (pow_pos h1C_pos 2) hsq
      have heq1 : (L.slot j).tail =
          1 / (1 + (L.slot j).C) ^ 2 := by
        unfold Strip.tail
        rw [one_div]
      have heq2 : (1000 / (L.slot j).b) ^ 2 =
          1 / ((L.slot j).b / 1000) ^ 2 := by
        field_simp
      rw [heq1, heq2]
      exact h
    have hdiag : Real.log 200 *
          ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        (L.slot j).diag L.d := by
      have heq : (L.slot j).diag L.d =
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d := by
        unfold Strip.diag
        ring
      rw [heq]
      have hnonneg : (0 : ℝ) ≤
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
        mul_nonneg hℓ.le (sq_nonneg _)
      have h := mul_le_mul_of_nonneg_left (htax200 j)
        hnonneg
      linarith only [h]
    have hlin : (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) *
          ((L.slot j).b / (L.d.N : ℝ)) ≤
        (L.slot j).lin L.d := by
      have heq : (L.slot j).lin L.d =
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) *
            ((L.slot j).b / (L.d.N : ℝ) + (L.slot j).tail +
              Real.sqrt L.d.η) := by
        unfold Strip.lin
        ring
      rw [heq]
      have hcoef : (0 : ℝ) ≤
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) :=
        mul_nonneg hℓ.le
          (mul_nonneg hb_pos.le hm.le)
      have htail_nonneg : (0 : ℝ) ≤ (L.slot j).tail := by
        unfold Strip.tail
        exact inv_nonneg.mpr
          (pow_nonneg (by linarith only [hC]) 2)
      have hfactor : (L.slot j).b / (L.d.N : ℝ) ≤
          (L.slot j).b / (L.d.N : ℝ) + (L.slot j).tail +
            Real.sqrt L.d.η := by
        have hsqrt := Real.sqrt_nonneg L.d.η
        linarith only [htail_nonneg, hsqrt]
      exact mul_le_mul_of_nonneg_left hfactor hcoef
    refine ⟨hb1000, hbank, by linarith only [hbank],
      htail_ge, htail_le, ?_, hdiag, hlin⟩
    have h := mul_lt_mul_of_pos_right hb1000 hm
    linarith only [h]
  refine ⟨hslot, ?_, fun K hcap j => ?_⟩
  · obtain ⟨-, hdecompN, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwCostUpperSource L hL
    have hdiag_sum : Real.log 200 *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        ∑ j, (L.slot j).diag L.d := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hslot j).2.2.2.2.2.2.1
    have hlin_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).lin L.d :=
      Finset.sum_nonneg fun j _ =>
        ((Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
          (L.slot j) L.d).2.2.2.2.1)
    have hfee_nonneg : (0 : ℝ) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee / (L.d.N : ℝ) := by
      apply div_nonneg _ hN_pos.le
      apply mul_nonneg (Nat.cast_nonneg _)
      unfold Recipe.fee
      split
      · exact sq_nonneg _
      · norm_num
    rw [hdecompN]
    have hlinN : (0 : ℝ) ≤
        (∑ j, (L.slot j).lin L.d) / (L.d.N : ℝ) :=
      div_nonneg hlin_nonneg hN_pos.le
    linarith only [hdiag_sum, hlinN, hfee_nonneg]
  · have h1 := (hslot j).2.2.2.2.2.1
    have h2 := hcap j
    linarith only [h1, h2]
