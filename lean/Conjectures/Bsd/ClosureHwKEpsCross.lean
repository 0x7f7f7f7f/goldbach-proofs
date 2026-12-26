import Mathlib
import Conjectures.Bsd.ClosureHwKConcentrationConditional
import Conjectures.Bsd.ClosureHwFalseCountLogpEps

/- Cross elimination between K and eps.  The
slot count times eps is at most 4 logp, so
eps times total weight is at most 4 logp K and
eps times Q is at most 4 logp K^2: the eps
denominator in the slot count cancels against
the K cap.  Also (eps W)^2 <= 4 logp D and
eps Q / sqrt cover <= sqrt 2 K.  K and eps
separately remain outside inputs; uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwKEpsCross :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ^ 2 ∧ (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ^ 2) := by
  intro I E _ _ S L hL K ε hK hcap hε hge hcover
  obtain ⟨-, -, hD_ratio_fn, -, hW_card, hQ_card, -, -, -,
    -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL K hK
      hcap
  have hD_ratio := hD_ratio_fn hcover
  obtain ⟨-, hcount, -, -, -, -, hεQ, -, -, -, hC⟩ :=
    Conjectures.Bsd.ClosureHwFalseCountLogpEps L hL ε hε hge
  have hcard_eq : ((Finset.univ : Finset (I × Bool)).card : ℝ) =
      2 * ((Finset.univ : Finset I).card : ℝ) := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    push_cast
    ring
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (4 * logp L.ret.p) / ε := by
    have h := mul_le_mul_of_nonneg_left hcount
      (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * ((2 * logp L.ret.p) / ε) =
        (4 * logp L.ret.p) / ε := by
      field_simp
      ring
    linarith only [hcard_eq, h, heq]
  have hcardε : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        ε ≤ 4 * logp L.ret.p := by
    have h := (le_div_iff₀ hε).mp hcard
    linarith only [h]
  have hεW_K : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      4 * logp L.ret.p * K := by
    have h1 := mul_le_mul_of_nonneg_left hW_card hε.le
    have h2 := mul_le_mul_of_nonneg_right hcardε hK
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K) =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε) * K := by
      ring
    have heq2 : 4 * logp L.ret.p * K = (4 * logp L.ret.p) * K := by
      ring
    linarith only [h1, h2, heq1, heq2]
  have hεQ_K : ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      4 * logp L.ret.p * K ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hQ_card hε.le
    have h2 := mul_le_mul_of_nonneg_right hcardε
      (sq_nonneg K)
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K ^ 2) =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε) *
          K ^ 2 := by ring
    have heq2 : 4 * logp L.ret.p * K ^ 2 =
        (4 * logp L.ret.p) * K ^ 2 := by ring
    linarith only [h1, h2, heq1, heq2]
  have hεW : ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((4 * logp L.ret.p) / ε) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
    hC _ hcard
  have hεW_sq : (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 ≤
      4 * logp L.ret.p *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hεW hε.le
    have heq1 : (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 =
        ε * (ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2) := by
      ring
    have heq2 : ε * (((4 * logp L.ret.p) / ε) *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2)) =
        4 * logp L.ret.p *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2) := by
      field_simp
    linarith only [h, heq1, heq2]
  have hεQ_ratio : ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) /
        Real.sqrt L.cover ≤ Real.sqrt 2 * K := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hcover)]
    have h := (div_le_iff₀ (Real.sqrt_pos.mpr hcover)).mp
      hD_ratio
    linarith only [hεQ, h]
  exact ⟨hcardε, hεW_K, hεQ_K, hεW_sq, hεQ, hD_ratio,
    hεQ_ratio, hW_card, hQ_card⟩
