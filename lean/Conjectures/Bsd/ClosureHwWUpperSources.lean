import Mathlib
import Conjectures.Bsd.ClosureHwKConcentrationConditional
import Conjectures.Bsd.ClosureHwEllMomentRatio
import Conjectures.Bsd.ClosureHwCoverMomentRatio
import Conjectures.Bsd.ClosureHwCardFeeCostTradeoff
import Conjectures.Bsd.ClosureHwFalseCountLogpEps

/- Unified sources for an upper bound on the
total weight W: the cap and slot count, the
cover through eps W, Cauchy against Q, and
cost over fee.  Uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwWUpperSources :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * K ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) / ε ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ∧ (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).b * (L.slot j).m) * L.d.fee ≤ L.cost * K ∧ (L.d.rank = false → (∑ j, (L.slot j).b * (L.slot j).m) ≤ L.cost * K) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ L.cost * K / L.d.fee ∧ (0 < (∑ j, (L.slot j).b * (L.slot j).m) → ε / Real.sqrt L.cover ≤ Real.sqrt 2 / (∑ j, (L.slot j).b * (L.slot j).m))) := by
  intro I E _ _ S L hL K ε hK hcap hε hge hcover
  obtain ⟨-, -, -, -, hW_card, hQ_card, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL K hK
      hcap
  obtain ⟨-, hcardε, hsumℓ, -, -, -, -, -, -, -, -, -, -, -,
    -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
  obtain ⟨-, -, -, -, -, -, hεW_sqrt, -, hratio, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverMomentRatio L hL ε hε hge
  obtain ⟨hcardfee, hfee_pos, -, hrank_false, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hC⟩ :=
    Conjectures.Bsd.ClosureHwFalseCountLogpEps L hL ε hε hge
  have hcardε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
      ε ≤ 2 * logp L.ret.p := le_trans hcardε hsumℓ
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    (le_div_iff₀ hε).mpr hcardε2
  have hW : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((2 * logp L.ret.p) / ε) * K :=
    le_trans hW_card (mul_le_mul_of_nonneg_right hcard hK)
  have hW_div : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hεW_sqrt]
  have hW_sq : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : I × Bool => (1 : ℝ))
      (fun j => (L.slot j).b * (L.slot j).m)
    simp only [one_mul, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [Finset.card_univ]
    exact h
  have hW_sqrt : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) :=
    Real.le_sqrt_of_sq_le hW_sq
  have hεW_K : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      2 * logp L.ret.p * K := by
    have h1 := mul_le_mul_of_nonneg_left hW_card hε.le
    have h2 := mul_le_mul_of_nonneg_right hcardε2 hK
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K) =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε) * K := by
      ring
    have heq2 : 2 * logp L.ret.p * K = (2 * logp L.ret.p) * K := by
      ring
    linarith only [h1, h2, heq1, heq2]
  have hεW : ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((2 * logp L.ret.p) / ε) *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
    hC _ hcard
  have hεW_sq : (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 ≤
      2 * logp L.ret.p *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hεW hε.le
    have heq1 : (ε * (∑ j, (L.slot j).b * (L.slot j).m)) ^ 2 =
        ε * (ε * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2) := by
      ring
    have heq2 : ε * (((2 * logp L.ret.p) / ε) *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2)) =
        2 * logp L.ret.p *
          (∑ j, (L.slot j).ℓ *
            ((L.slot j).b * (L.slot j).m) ^ 2) := by
      field_simp
    linarith only [h, heq1, heq2]
  have hW_fee : (∑ j, (L.slot j).b * (L.slot j).m) * L.d.fee ≤
      L.cost * K := by
    have h1 := mul_le_mul_of_nonneg_right hW_card hfee_pos.le
    have h2 := mul_le_mul_of_nonneg_right hcardfee hK
    have heq1 : (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K) * L.d.fee =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee) * K := by ring
    linarith only [h1, h2, heq1]
  have hrank_false' : L.d.rank = false →
      (∑ j, (L.slot j).b * (L.slot j).m) ≤ L.cost * K := by
    intro hrank
    exact le_trans hW_card
      (mul_le_mul_of_nonneg_right (hrank_false hrank) hK)
  have hW_costfee : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      L.cost * K / L.d.fee :=
    (le_div_iff₀ hfee_pos).mpr hW_fee
  exact ⟨hW_card, hW, hεW_sqrt, hW_div, hW_sq, hW_sqrt, hεW_K,
    hεW_sq, hW_fee, hrank_false', hW_costfee,
    fun hWpos => hratio hcover hWpos⟩
