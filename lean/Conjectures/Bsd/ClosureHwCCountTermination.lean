import Mathlib
import Conjectures.Bsd.ClosureHwFalseCountLogpEps

/- Conditional C type counting and the
termination price.  The total slot count is
twice the false count, hence at most
4 logp / eps, and eps times total weight
squared is capped accordingly.  At sqrt
cover scale the termination price depends
only on eps.  An eps ratio lower bound is
still missing; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCCountTerminationAux

lemma gap_pos {I E : Type} (L : Layout I E) : 0 < L.ret.gap := by
  unfold Return.gap
  have hk : (0 : ℝ) < L.ret.k := by exact_mod_cast L.ret.hk
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  positivity

lemma card_eq {I : Type} [Fintype I] :
    ((Finset.univ : Finset (I × Bool)).card : ℝ) =
      2 * ((Finset.univ : Finset I).card : ℝ) := by
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool]
  push_cast
  ring

end ClosureHwCCountTerminationAux

open ClosureHwCCountTerminationAux in
theorem Conjectures.Bsd.ClosureHwCCountTermination :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ((Finset.univ : Finset (I × Bool)).card : ℝ) = 2 * ((Finset.univ : Finset I).card : ℝ) ∧ ((Finset.univ : Finset I).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε ^ 2) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∀ C : ℝ, ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ C → ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ C * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ C * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / ε) ∧ 0 ≤ ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) ∧ ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) ≤ 2 * ((12 / ε) * Real.sqrt (2 * L.cover)) ∧ (0 < L.cover → ((1 + Real.exp (-L.ret.gap / 2)) * ((12 / ε) * Real.sqrt (2 * L.cover))) / Real.sqrt L.cover ≤ (24 * Real.sqrt 2) / ε)) := by
  intro I E _ _ S L hL ε hε hge
  obtain ⟨-, hcount, -, -, -, -, -, -, -, -, hC⟩ :=
    Conjectures.Bsd.ClosureHwFalseCountLogpEps L hL ε hε hge
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (4 * logp L.ret.p) / ε := by
    have h := mul_le_mul_of_nonneg_left hcount
      (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * ((2 * logp L.ret.p) / ε) =
        (4 * logp L.ret.p) / ε := by
      field_simp
      ring
    linarith only [card_eq (I := I), h, heq]
  have hεW : ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((4 * logp L.ret.p) / ε) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
    hC _ hcard
  have hW_sq : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((4 * logp L.ret.p) / ε ^ 2) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε 2)]
    have h := mul_le_mul_of_nonneg_left hεW hε.le
    have heq1 : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 * ε ^ 2 =
        ε * (ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2) := by ring
    have heq2 : ε * (((4 * logp L.ret.p) / ε) *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) =
        4 * logp L.ret.p *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
      field_simp
    linarith only [h, heq1, heq2]
  have hC' : ∀ C : ℝ,
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ C →
      ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ C *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧
        (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ C *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) /
            ε := by
    intro C hCcard
    refine ⟨hC C hCcard, ?_⟩
    rw [le_div_iff₀ hε]
    have heq : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 * ε =
        ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 := by ring
    linarith only [hC C hCcard, heq]
  have hX_nonneg : (0 : ℝ) ≤
      (12 / ε) * Real.sqrt (2 * L.cover) :=
    mul_nonneg (div_nonneg (by norm_num) hε.le)
      (Real.sqrt_nonneg _)
  have hexp_le : Real.exp (-L.ret.gap / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h := gap_pos L
    linarith only [h]
  have hprice_nonneg : (0 : ℝ) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((12 / ε) * Real.sqrt (2 * L.cover)) :=
    mul_nonneg (by
      have h := Real.exp_pos (-L.ret.gap / 2)
      linarith only [h]) hX_nonneg
  have hprice : (1 + Real.exp (-L.ret.gap / 2)) *
        ((12 / ε) * Real.sqrt (2 * L.cover)) ≤
      2 * ((12 / ε) * Real.sqrt (2 * L.cover)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hexp_le])
      hX_nonneg
  have hprice_ratio : 0 < L.cover →
      (1 + Real.exp (-L.ret.gap / 2)) *
          ((12 / ε) * Real.sqrt (2 * L.cover)) /
            Real.sqrt L.cover ≤ (24 * Real.sqrt 2) / ε := by
    intro hcover
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hcover)]
    have hsqrt : Real.sqrt (2 * L.cover) =
        Real.sqrt 2 * Real.sqrt L.cover :=
      Real.sqrt_mul (by norm_num) L.cover
    have heq : (24 * Real.sqrt 2) / ε * Real.sqrt L.cover =
        2 * ((12 / ε) * Real.sqrt (2 * L.cover)) := by
      rw [hsqrt]
      field_simp
      ring
    linarith only [hprice, heq]
  exact ⟨card_eq, hcount, hcard, hεW, hW_sq, hC',
    hprice_nonneg, hprice, hprice_ratio⟩
