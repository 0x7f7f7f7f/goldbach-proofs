import Mathlib
import Conjectures.Bsd.ClosureHwKSourceCost
import Conjectures.Bsd.ClosureHwEtaHSource

/- Cost over N source audit.  Cost is
nonnegative and N at least one, so N can be
eliminated from the K bound while cost itself
stays outside; a bound cost <= C N turns every
cost over N quantity into the corresponding C
quantity.  No uniform cost bound is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCostNSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → 0 ≤ L.cost ∧ 1 ≤ (L.d.N : ℝ) ∧ (L.cost / (L.d.N : ℝ)) ≤ L.cost ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost / Real.log 200 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ L.cost ∧ (L.d.rank = false → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ L.cost) ∧ (L.d.rank = true → ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η ^ 2 ≤ L.cost) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost / (ε * Real.log 200) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ Real.sqrt (L.cost / (ε * Real.log 200))) ∧ (∀ C : ℝ, L.cost ≤ C * (L.d.N : ℝ) → (L.cost / (L.d.N : ℝ)) ≤ C ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / Real.log 200 ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (ε * Real.log 200) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ Real.sqrt (C / (ε * Real.log 200))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * Real.sqrt (C / (ε * Real.log 200)) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * Real.sqrt (C / (ε * Real.log 200))) ∧ (∀ C φ : ℝ, 0 < φ → φ ≤ L.d.fee → L.cost ≤ C * (L.d.N : ℝ) → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ C * (L.d.N : ℝ) / φ)) := by
  intro I E _ _ S L hL ε hε hge hcover
  obtain ⟨hQ_bound, hcap0, -, -, hW_bound, hεW, -, hlogD, -⟩ :=
    Conjectures.Bsd.ClosureHwKSourceCost L hL ε hε hge hcover
  obtain ⟨-, -, -, hfee_pos, -, hcard_fee, hrank_false,
    hrank_true, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaHSource L hL
  have hcard_nonneg :
      (0 : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
    Nat.cast_nonneg _
  have hcost_nonneg : 0 ≤ L.cost :=
    le_trans (mul_nonneg hcard_nonneg hfee_pos.le) hcard_fee
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    have h := L.d.pos
    exact_mod_cast h
  have hN_one : (1 : ℝ) ≤ (L.d.N : ℝ) := by
    have h := L.d.pos
    have h1 : 1 ≤ L.d.N := h
    exact_mod_cast h1
  have hlog200 : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  have hcostN_le : L.cost / (L.d.N : ℝ) ≤ L.cost :=
    div_le_self hcost_nonneg hN_one
  have hlogD_cost : Real.log 200 *
      (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      L.cost := le_trans hlogD hcostN_le
  have hD_cost : (∑ j, (L.slot j).ℓ *
        ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      L.cost / Real.log 200 := by
    rw [le_div_iff₀ hlog200]
    have h := hlogD_cost
    rw [mul_comm] at h
    linarith only [h]
  have hfrac_cost : L.cost / ((L.d.N : ℝ) * ε * Real.log 200) ≤
      L.cost / (ε * Real.log 200) := by
    apply div_le_div_of_nonneg_left hcost_nonneg
      (mul_pos hε hlog200)
    have h1 : ε * Real.log 200 ≤
        (L.d.N : ℝ) * (ε * Real.log 200) :=
      le_mul_of_one_le_left (mul_pos hε hlog200).le hN_one
    have heq : (L.d.N : ℝ) * ε * Real.log 200 =
        (L.d.N : ℝ) * (ε * Real.log 200) := by ring
    linarith only [h1, heq]
  have hQ_cost : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      L.cost / (ε * Real.log 200) :=
    le_trans hQ_bound hfrac_cost
  have hcap_cost : ∀ j : I × Bool,
      (L.slot j).b * (L.slot j).m ≤
        Real.sqrt (L.cost / (ε * Real.log 200)) :=
    fun j => le_trans (hcap0 j) (Real.sqrt_le_sqrt hfrac_cost)
  refine ⟨hcost_nonneg, hN_one, hcostN_le, hlogD_cost, hD_cost,
    hcard_fee, hrank_false, hrank_true, hQ_cost, hcap_cost,
    fun C hC => ?_, fun C φ hφ hφfee hC => ?_⟩
  · have hcostN_C : L.cost / (L.d.N : ℝ) ≤ C :=
      (div_le_iff₀ hN_pos).mpr hC
    have hlogD_C : Real.log 200 *
        (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        C := le_trans hlogD hcostN_C
    have hD_C : (∑ j, (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        C / Real.log 200 := by
      rw [le_div_iff₀ hlog200]
      have h := hlogD_C
      rw [mul_comm] at h
      linarith only [h]
    have hfrac_C : L.cost / ((L.d.N : ℝ) * ε * Real.log 200) ≤
        C / (ε * Real.log 200) := by
      have heq : L.cost / ((L.d.N : ℝ) * ε * Real.log 200) =
          (L.cost / (L.d.N : ℝ)) / (ε * Real.log 200) := by
        rw [div_div]
        congr 1
        ring
      rw [heq, div_le_iff₀ (mul_pos hε hlog200),
        div_mul_cancel₀ _ (ne_of_gt (mul_pos hε hlog200))]
      exact hcostN_C
    have hsqrt_C : Real.sqrt
          (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)) ≤
        Real.sqrt (C / (ε * Real.log 200)) :=
      Real.sqrt_le_sqrt hfrac_C
    have hBND_nonneg : (0 : ℝ) ≤ (2 * logp L.ret.p) / ε :=
      div_nonneg (mul_nonneg (by norm_num)
        (logp_pos L.ret.p).le) hε.le
    exact ⟨hcostN_C, hlogD_C, hD_C, le_trans hQ_bound hfrac_C,
      fun j => le_trans (hcap0 j) hsqrt_C,
      le_trans hW_bound
        (mul_le_mul_of_nonneg_left hsqrt_C hBND_nonneg),
      le_trans hεW (mul_le_mul_of_nonneg_left hsqrt_C
        (mul_nonneg (by norm_num) (logp_pos L.ret.p).le))⟩
  · have h1 : ((Finset.univ : Finset (I × Bool)).card : ℝ) * φ ≤
        C * (L.d.N : ℝ) :=
      le_trans (le_trans
        (mul_le_mul_of_nonneg_left hφfee hcard_nonneg)
        hcard_fee) hC
    exact (le_div_iff₀ hφ).mpr h1
