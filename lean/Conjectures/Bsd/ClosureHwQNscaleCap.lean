import Mathlib
import Conjectures.Bsd.ClosureHwBudgetMomentsCap
import Conjectures.Bsd.ClosureHwCapsLayoutMax
import Conjectures.Bsd.ClosureHwTaxlogNScale

/- Q cap at N scale.  The eps floor traps the
ell moment between eps Q and Q over ten, the N
scale taxLog floor puts log (200 N) times the ell
moment below a cost cap, and Q and W inherit the
tighter bound.  No uniform cost constant or eps
is proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwQNscaleCap :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε C : ℝ, 0 < ε → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / 10 ∧ Real.log (200 * (L.d.N : ℝ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (ε * Real.log (200 * (L.d.N : ℝ))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (C / (ε * Real.log (200 * (L.d.N : ℝ)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) := by
  intro I E _ _ S L hL
  classical
  intro ε C hε hall hcost
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hN_one : (1 : ℝ) ≤ (L.d.N : ℝ) := by
    exact_mod_cast L.d.pos
  have hlog_pos : (0 : ℝ) <
      Real.log (200 * (L.d.N : ℝ)) := by
    apply Real.log_pos
    linarith only [hN_one]
  obtain ⟨K, -, -, hK, -, -, -, hcapall, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCapsLayoutMax L hL
  obtain ⟨hD_low, hD_high, hW_cap, -, hW_sq, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwBudgetMomentsCap L hL
      ε K hε hK hall hcapall
  obtain ⟨-, -, -, -, hDsum, -⟩ :=
    Conjectures.Bsd.ClosureHwTaxlogNScale L hL
  have hcostN : L.cost / (L.d.N : ℝ) ≤ C := by
    rw [div_le_iff₀ hN_pos]
    linarith only [hcost]
  have hlogD : Real.log (200 * (L.d.N : ℝ)) *
        (∑ j, (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C :=
    le_trans hDsum hcostN
  have hD_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hC : (0 : ℝ) ≤ C :=
    le_trans (mul_nonneg hlog_pos.le hD_nonneg) hlogD
  have hQ : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      C / (ε * Real.log (200 * (L.d.N : ℝ))) := by
    rw [le_div_iff₀ (mul_pos hε hlog_pos)]
    have h1 : Real.log (200 * (L.d.N : ℝ)) *
          (ε * ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C :=
      le_trans (mul_le_mul_of_nonneg_left hD_low
        hlog_pos.le) hlogD
    have heq : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) *
          (ε * Real.log (200 * (L.d.N : ℝ))) =
        Real.log (200 * (L.d.N : ℝ)) *
          (ε * ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
      ring
    rw [heq]
    exact h1
  have hcard_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
    Nat.cast_nonneg _
  have hWsq : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (C / (ε * Real.log (200 * (L.d.N : ℝ)))) :=
    le_trans hW_sq
      (mul_le_mul_of_nonneg_left hQ hcard_nonneg)
  have hW : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ)))) := by
    have hW_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).b * (L.slot j).m := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg _ (L.slot j).weight.le
      have hb := (L.slot j).bank_one
      linarith only [hb]
    have hCdiv_nonneg : (0 : ℝ) ≤
        C / (ε * Real.log (200 * (L.d.N : ℝ))) :=
      div_nonneg hC (mul_pos hε hlog_pos).le
    have hroot_sq : (Real.sqrt
          (C / (ε * Real.log (200 * (L.d.N : ℝ))))) ^ 2 =
        C / (ε * Real.log (200 * (L.d.N : ℝ))) :=
      Real.sq_sqrt hCdiv_nonneg
    by_cases hcard0 :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) = 0
    · have hnat : (Finset.univ : Finset (I × Bool)).card = 0 := by
        exact_mod_cast hcard0
      have hempty : (Finset.univ : Finset (I × Bool)) = ∅ :=
        Finset.card_eq_zero.mp hnat
      have hW0 : (∑ j, (L.slot j).b * (L.slot j).m) = 0 := by
        rw [hempty]
        simp
      rw [hW0, hcard0]
      simp
    · have hcard_ge : (1 : ℝ) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
        have h1 : 1 ≤ (Finset.univ : Finset (I × Bool)).card :=
          Nat.one_le_iff_ne_zero.mpr (fun h => hcard0 (by
            rw [h]
            simp))
        exact_mod_cast h1
      have hsq : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
          (((Finset.univ : Finset (I × Bool)).card : ℝ) *
            Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) ^ 2 := by
        have heq : (((Finset.univ : Finset (I × Bool)).card : ℝ) *
              Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) ^ 2 =
            ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 *
              (C / (ε * Real.log (200 * (L.d.N : ℝ)))) := by
          rw [mul_pow, hroot_sq]
        rw [heq]
        refine le_trans hWsq ?_
        apply mul_le_mul_of_nonneg_right _ hCdiv_nonneg
        nlinarith only [hcard_ge, hcard_nonneg]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hW_nonneg,
        Real.sqrt_sq (mul_nonneg hcard_nonneg
          (Real.sqrt_nonneg _))] at h
  exact ⟨hC, hD_low, hD_high, hlogD, hQ, hWsq, hW⟩
