import Mathlib
import Conjectures.Bsd.ClosureHwBankClipSource
import Conjectures.Bsd.ClosureHwCostUpperSource
import Conjectures.Bsd.ClosureHwEtaTaxlogCost

/- Cost floor B source.  The lin term of a slot
is at least ell times b m times b over N and at
most the whole cost, so a cost cap with an eps
floor and a b m floor bounds every b with no
independent B input.  No floors or uniform
cost constant are proved and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCostFloorBSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ ε C μ : ℝ, 0 < ε → 0 < μ → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C ∧ 0 ≤ C * (L.d.N : ℝ) ^ 2 / (ε * μ) ∧ (∀ j : I × Bool, (L.slot j).b ≤ C * (L.d.N : ℝ) ^ 2 / (ε * μ)) ∧ (∀ j : I × Bool, ε * μ * (L.slot j).b / (L.d.N : ℝ) ≤ C * (L.d.N : ℝ))) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  refine ⟨k, hk5, hketa,
    fun ε C μ hε hμ hall hfloor hcost => ?_⟩
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  obtain ⟨hdecomp, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCostUpperSource L hL
  have hbank := (Conjectures.Bsd.ClosureHwBankClipSource
    L hL).1
  have hdiag_nonneg : ∀ j : I × Bool,
      (0 : ℝ) ≤ (L.slot j).diag L.d := by
    intro j
    refine le_trans ?_ (hbank j).2.2.2.2.2.2.1
    apply mul_nonneg _ (mul_nonneg (L.slot j).pos.le
      (sq_nonneg _))
    exact (Real.log_pos (by norm_num)).le
  have hlin_nonneg : ∀ j : I × Bool,
      (0 : ℝ) ≤ (L.slot j).lin L.d := by
    intro j
    refine le_trans ?_ (hbank j).2.2.2.2.2.2.2
    apply mul_nonneg (mul_nonneg (L.slot j).pos.le
      (le_trans hμ.le (hfloor j)))
    apply div_nonneg _ hN_pos.le
    have hb := (hbank j).1
    linarith only [hb]
  have hfee_nonneg : (0 : ℝ) ≤ L.d.fee := by
    unfold Recipe.fee
    split
    · exact sq_nonneg _
    · norm_num
  have hcost_nonneg : (0 : ℝ) ≤ L.cost := by
    rw [hdecomp]
    have h1 : (0 : ℝ) ≤
        (L.d.N : ℝ) * ∑ j, (L.slot j).diag L.d :=
      mul_nonneg hN_pos.le
        (Finset.sum_nonneg fun j _ => hdiag_nonneg j)
    have h2 : (0 : ℝ) ≤ ∑ j, (L.slot j).lin L.d :=
      Finset.sum_nonneg fun j _ => hlin_nonneg j
    have h3 : (0 : ℝ) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee :=
      mul_nonneg (Nat.cast_nonneg _) hfee_nonneg
    linarith only [h1, h2, h3]
  have hC : (0 : ℝ) ≤ C := by
    by_contra hneg
    push_neg at hneg
    have h : C * (L.d.N : ℝ) < 0 :=
      mul_neg_of_neg_of_pos hneg hN_pos
    linarith only [hcost_nonneg, hcost, h]
  have hkey : ∀ j : I × Bool,
      ε * μ * (L.slot j).b / (L.d.N : ℝ) ≤
        C * (L.d.N : ℝ) := by
    intro j
    have hb_pos : (0 : ℝ) < (L.slot j).b := by
      have hb := (hbank j).1
      linarith only [hb]
    have hprod : ε * μ ≤
        (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) :=
      mul_le_mul (hall j) (hfloor j) hμ.le
        (L.slot j).pos.le
    have hlin_le_cost : (L.slot j).lin L.d ≤ L.cost := by
      rw [hdecomp]
      have hsingle : (L.slot j).lin L.d ≤
          ∑ j, (L.slot j).lin L.d :=
        Finset.single_le_sum
          (fun j _ => hlin_nonneg j) (Finset.mem_univ j)
      have hdiag_sum : (0 : ℝ) ≤
          (L.d.N : ℝ) * ∑ j, (L.slot j).diag L.d :=
        mul_nonneg hN_pos.le
          (Finset.sum_nonneg fun j _ => hdiag_nonneg j)
      have hfee_term : (0 : ℝ) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            L.d.fee :=
        mul_nonneg (Nat.cast_nonneg _) hfee_nonneg
      linarith only [hsingle, hdiag_sum, hfee_term]
    have hlower : ε * μ * (L.slot j).b / (L.d.N : ℝ) ≤
        (L.slot j).lin L.d := by
      refine le_trans ?_ (hbank j).2.2.2.2.2.2.2
      have h1 : ε * μ * ((L.slot j).b / (L.d.N : ℝ)) ≤
          ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) *
            ((L.slot j).b / (L.d.N : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod
          (div_nonneg hb_pos.le hN_pos.le)
      have heq1 : ε * μ * (L.slot j).b / (L.d.N : ℝ) =
          ε * μ * ((L.slot j).b / (L.d.N : ℝ)) := by ring
      have heq2 : (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) *
            ((L.slot j).b / (L.d.N : ℝ)) =
          ((L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)) *
            ((L.slot j).b / (L.d.N : ℝ)) := by ring
      rw [heq1, heq2]
      exact h1
    exact le_trans (le_trans hlower hlin_le_cost) hcost
  have hb_cap : ∀ j : I × Bool,
      (L.slot j).b ≤ C * (L.d.N : ℝ) ^ 2 / (ε * μ) := by
    intro j
    rw [le_div_iff₀ (mul_pos hε hμ)]
    have h := (div_le_iff₀ hN_pos).mp (hkey j)
    have heq1 : (L.slot j).b * (ε * μ) =
        ε * μ * (L.slot j).b := by ring
    have heq2 : C * (L.d.N : ℝ) ^ 2 =
        C * (L.d.N : ℝ) * (L.d.N : ℝ) := by ring
    rw [heq1, heq2]
    exact h
  refine ⟨hC, ?_, hb_cap, hkey⟩
  apply div_nonneg _ (mul_pos hε hμ).le
  exact mul_nonneg hC (sq_nonneg _)
