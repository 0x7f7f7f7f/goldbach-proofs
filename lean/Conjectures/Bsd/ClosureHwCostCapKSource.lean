import Mathlib
import Conjectures.Bsd.ClosureHwTaxlogNScale
import Conjectures.Bsd.ClosureHwBankClipSource

/- Cost cap K source.  The N scale taxLog floor
puts log (200 N) times the ell moment below cost
over N, so a cost cap and an eps floor bound
every b m, and m through the bank bound, with no
independent K input.  No uniform cost constant
or eps is proved and uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCostCapKSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ ε C : ℝ, 0 < ε → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C ∧ Real.log (200 * (L.d.N : ℝ)) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C ∧ (∀ j : I × Bool, Real.log (200 * (L.d.N : ℝ)) * ε * ((L.slot j).b * (L.slot j).m) ^ 2 ≤ C ∧ ((L.slot j).b * (L.slot j).m) ^ 2 ≤ C / (ε * Real.log (200 * (L.d.N : ℝ))) ∧ (L.slot j).b * (L.slot j).m ≤ Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ)))) ∧ (L.slot j).m ≤ Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ)))) / 1000) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (C / (ε * Real.log (200 * (L.d.N : ℝ))))) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, -, hDsum, -⟩ :=
    Conjectures.Bsd.ClosureHwTaxlogNScale L hL
  refine ⟨k, hk5, hketa, fun ε C hε hall hcost => ?_⟩
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hN_one : (1 : ℝ) ≤ (L.d.N : ℝ) := by
    exact_mod_cast L.d.pos
  have hlog_pos : (0 : ℝ) <
      Real.log (200 * (L.d.N : ℝ)) := by
    apply Real.log_pos
    linarith only [hN_one]
  have hcostN : L.cost / (L.d.N : ℝ) ≤ C := by
    rw [div_le_iff₀ hN_pos]
    linarith only [hcost]
  have hD_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hlogD : Real.log (200 * (L.d.N : ℝ)) *
        (∑ j, (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C :=
    le_trans hDsum hcostN
  have hC : (0 : ℝ) ≤ C :=
    le_trans (mul_nonneg hlog_pos.le hD_nonneg) hlogD
  have hbm_nonneg : ∀ j : I × Bool,
      (0 : ℝ) ≤ (L.slot j).b * (L.slot j).m := by
    intro j
    apply mul_nonneg _ (L.slot j).weight.le
    have h := (L.slot j).bank_one
    linarith only [h]
  have hslot : ∀ j : I × Bool,
      Real.log (200 * (L.d.N : ℝ)) * ε *
          ((L.slot j).b * (L.slot j).m) ^ 2 ≤ C ∧
      ((L.slot j).b * (L.slot j).m) ^ 2 ≤
        C / (ε * Real.log (200 * (L.d.N : ℝ))) ∧
      (L.slot j).b * (L.slot j).m ≤
        Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ)))) ∧
      (L.slot j).m ≤
        Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ)))) / 1000 := by
    intro j
    have hterm : (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2 ≤
        ∑ j, (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (L.slot j).pos.le
          (sq_nonneg _)) (Finset.mem_univ j)
    have heps_term : ε * ((L.slot j).b * (L.slot j).m) ^ 2 ≤
        (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 :=
      mul_le_mul_of_nonneg_right (hall j) (sq_nonneg _)
    have hmain : Real.log (200 * (L.d.N : ℝ)) * ε *
          ((L.slot j).b * (L.slot j).m) ^ 2 ≤ C := by
      have h1 : Real.log (200 * (L.d.N : ℝ)) *
            (ε * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
          Real.log (200 * (L.d.N : ℝ)) *
            (∑ j, (L.slot j).ℓ *
              ((L.slot j).b * (L.slot j).m) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (le_trans heps_term hterm) hlog_pos.le
      have heq : Real.log (200 * (L.d.N : ℝ)) * ε *
            ((L.slot j).b * (L.slot j).m) ^ 2 =
          Real.log (200 * (L.d.N : ℝ)) *
            (ε * ((L.slot j).b * (L.slot j).m) ^ 2) := by
        ring
      rw [heq]
      exact le_trans h1 hlogD
    have hsq : ((L.slot j).b * (L.slot j).m) ^ 2 ≤
        C / (ε * Real.log (200 * (L.d.N : ℝ))) := by
      rw [le_div_iff₀ (mul_pos hε hlog_pos)]
      have heq : ((L.slot j).b * (L.slot j).m) ^ 2 *
            (ε * Real.log (200 * (L.d.N : ℝ))) =
          Real.log (200 * (L.d.N : ℝ)) * ε *
            ((L.slot j).b * (L.slot j).m) ^ 2 := by ring
      rw [heq]
      exact hmain
    have hroot : (L.slot j).b * (L.slot j).m ≤
        Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ)))) := by
      rw [← Real.sqrt_sq (hbm_nonneg j)]
      exact Real.sqrt_le_sqrt hsq
    have hm : (L.slot j).m ≤
        Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ)))) / 1000 := by
      have hbank := ((Conjectures.Bsd.ClosureHwBankClipSource
        L hL).1 j).2.2.2.2.2.1
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
      linarith only [hbank, hroot]
    exact ⟨hmain, hsq, hroot, hm⟩
  refine ⟨hC, hlogD, hslot, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (hslot j).2.1)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h
