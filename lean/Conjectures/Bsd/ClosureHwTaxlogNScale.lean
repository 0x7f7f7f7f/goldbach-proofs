import Mathlib
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwCostUpperSource
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

/- TaxLog N scale.  The eta integer gives
taxLog as log (4 k N / ell), and ell at most one
tenth makes this at least log (40 k N) and at
least log (200 N), so diag and the ell moment
inherit the stronger N dependent floor below
cost over N.  No uniform cap on k is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwTaxlogNScale :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ (∀ j : I × Bool, Real.log (200 * (L.d.N : ℝ)) ≤ (L.slot j).taxLog L.d ∧ Real.log (40 * (k : ℝ) * (L.d.N : ℝ)) ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d = Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / (L.slot j).ℓ) ∧ Real.log (200 * (L.d.N : ℝ)) * ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.slot j).diag L.d) ∧ Real.log (200 * (L.d.N : ℝ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost / (L.d.N : ℝ) ∧ ∀ ε : ℝ, 0 < ε → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → ∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hN_one : (1 : ℝ) ≤ (L.d.N : ℝ) := by
    exact_mod_cast L.d.pos
  have hslot : ∀ j : I × Bool,
      Real.log (200 * (L.d.N : ℝ)) ≤ (L.slot j).taxLog L.d ∧
      Real.log (40 * (k : ℝ) * (L.d.N : ℝ)) ≤
        (L.slot j).taxLog L.d ∧
      (L.slot j).taxLog L.d =
        Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / (L.slot j).ℓ) ∧
      Real.log (200 * (L.d.N : ℝ)) *
          ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        (L.slot j).diag L.d := by
    intro j
    have hℓ := (L.slot j).pos
    have hℓle := (L.slot j).short
    have heq := (htax j).2
    have hlower1 : Real.log (200 * (L.d.N : ℝ)) ≤
        (L.slot j).taxLog L.d := by
      rw [heq]
      apply Real.log_le_log (by positivity)
      rw [le_div_iff₀ hℓ]
      nlinarith only [hℓle, hk5r, hN_pos, hN_one,
        mul_le_mul hk5r hN_one (by norm_num)
          (by linarith only [hk5r])]
    have hlower2 : Real.log (40 * (k : ℝ) * (L.d.N : ℝ)) ≤
        (L.slot j).taxLog L.d := by
      rw [heq]
      apply Real.log_le_log (by positivity)
      rw [le_div_iff₀ hℓ]
      nlinarith only [hℓle, hk_pos, hN_pos,
        mul_pos hk_pos hN_pos]
    have hdiag : Real.log (200 * (L.d.N : ℝ)) *
          ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        (L.slot j).diag L.d := by
      have hdiag_eq : (L.slot j).diag L.d =
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 *
            (L.slot j).taxLog L.d := by
        unfold Strip.diag
        ring
      rw [hdiag_eq]
      have hnonneg : (0 : ℝ) ≤
          (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
        mul_nonneg hℓ.le (sq_nonneg _)
      have h := mul_le_mul_of_nonneg_left hlower1 hnonneg
      linarith only [h]
    exact ⟨hlower1, hlower2, heq, hdiag⟩
  refine ⟨k, hk5, hketa, hslot, ?_,
    fun ε hε hge j => ?_⟩
  · obtain ⟨-, hdecompN, -⟩ :=
      Conjectures.Bsd.ClosureHwCostUpperSource L hL
    have hdiag_sum : Real.log (200 * (L.d.N : ℝ)) *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        ∑ j, (L.slot j).diag L.d := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hslot j).2.2.2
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
  · rw [(hslot j).2.2.1]
    apply Real.log_le_log
      (div_pos (by positivity) (lt_of_lt_of_le hε (hge j)))
    have hnum : (0 : ℝ) ≤ 4 * (k : ℝ) * (L.d.N : ℝ) := by
      positivity
    exact div_le_div_of_nonneg_left hnum hε (hge j)
