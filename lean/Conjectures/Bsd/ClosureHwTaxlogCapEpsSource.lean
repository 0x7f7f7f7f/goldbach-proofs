import Mathlib
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwEllMomentRatio

/- TaxLog cap eps source.  TaxLog is the log of
4 k N over ell, so a cap T on every taxLog gives
the floor 4 k N over exp T on every ell and the
slot count bound at that floor.  No uniform cap T
in real layouts is proved and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwTaxlogCapEpsSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ T : ℝ, (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ T) → 0 < (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ (∀ j : I × Bool, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot j).ℓ) ∧ (∀ j : I × Bool, 20 / Real.exp T ≤ (L.slot j).ℓ) ∧ (∀ i : I, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot (i, false)).ℓ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ (Nonempty I → Real.log 200 ≤ T ∧ (200 : ℝ) ≤ Real.exp T)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  refine ⟨k, hk5, hketa, fun T hcap => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hN_one : (1 : ℝ) ≤ (L.d.N : ℝ) := by
    exact_mod_cast L.d.pos
  have hexp_pos : (0 : ℝ) < Real.exp T := Real.exp_pos T
  have heps_pos : (0 : ℝ) <
      4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T :=
    div_pos (by positivity) hexp_pos
  have hall : ∀ j : I × Bool,
      4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T ≤
        (L.slot j).ℓ := by
    intro j
    have hℓ := (L.slot j).pos
    have hlog_le : Real.log
          (4 * (k : ℝ) * (L.d.N : ℝ) / (L.slot j).ℓ) ≤ T := by
      rw [← (htax j).2]
      exact hcap j
    have hdiv_le : 4 * (k : ℝ) * (L.d.N : ℝ) / (L.slot j).ℓ ≤
        Real.exp T := by
      have h := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos (by positivity) hℓ)] at h
    rw [div_le_iff₀ hexp_pos]
    have h := (div_le_iff₀ hℓ).mp hdiv_le
    have heq : (L.slot j).ℓ * Real.exp T =
        Real.exp T * (L.slot j).ℓ := by ring
    rw [heq]
    exact h
  have h20 : ∀ j : I × Bool,
      20 / Real.exp T ≤ (L.slot j).ℓ := by
    intro j
    refine le_trans ?_ (hall j)
    have hnum : (20 : ℝ) ≤ 4 * (k : ℝ) * (L.d.N : ℝ) := by
      nlinarith only [hk5r, hN_one, hN_pos,
        mul_le_mul hk5r hN_one (by norm_num)
          (by linarith only [hk5r])]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum
      (inv_nonneg.mpr hexp_pos.le)
  have hfalse : ∀ i : I,
      4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T ≤
        (L.slot (i, false)).ℓ :=
    fun i => hall (i, false)
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) /
        (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) := by
    obtain ⟨-, hcardε, hsumℓ, -⟩ :=
      Conjectures.Bsd.ClosureHwEllMomentRatio L hL
        (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)
        heps_pos hfalse
    exact (le_div_iff₀ heps_pos).mpr
      (le_trans hcardε hsumℓ)
  refine ⟨heps_pos, hall, h20, hfalse, hcard, fun hI => ?_⟩
  obtain ⟨i0⟩ := hI
  have hlog200 : Real.log 200 ≤ T :=
    le_trans (htax (i0, false)).1 (hcap (i0, false))
  refine ⟨hlog200, ?_⟩
  have h := Real.exp_le_exp.mpr hlog200
  rwa [Real.exp_log (by norm_num : (0 : ℝ) < 200)] at h
