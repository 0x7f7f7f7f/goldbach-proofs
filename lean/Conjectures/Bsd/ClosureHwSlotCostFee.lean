import Mathlib
import Conjectures.Bsd.ClosureHwKConcentrationConditional
import Conjectures.Bsd.ClosureHwFalseCountLogpEps
import Conjectures.Bsd.ClosureHwCardFeeCostTradeoff

/- Slot count elimination through cost and
fee.  The slot count times fee is at most
cost, so W fee <= cost K and Q fee <= cost
K^2 with no slot count input; rank false
removes fee entirely, rank true trades the
slot count against eta squared.  Together
with slot count eps <= 2 logp and
log 200 D <= cost / N, the slot count is
controlled by cost, fee, eps and logp.
Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSlotCostFee :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ K ε : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.d.fee ∧ L.d.fee ≤ 1 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ L.cost ∧ (∑ j, (L.slot j).b * (L.slot j).m) * L.d.fee ≤ L.cost * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) * L.d.fee ≤ L.cost * K ^ 2 ∧ (L.d.rank = false → (∑ j, (L.slot j).b * (L.slot j).m) ≤ L.cost * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost * K ^ 2) ∧ (L.d.rank = true → ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η ^ 2 ≤ L.cost) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * K ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover)) := by
  intro I E _ _ S L hL K ε hK hcap hε hge
  obtain ⟨-, -, -, -, hW_card, hQ_card, hE_le, -, hlogD, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL K hK
      hcap
  obtain ⟨hcardfee, hfee_pos, hfee_le, hrank_false,
    hrank_true, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L
  obtain ⟨-, hcount, -, -, -, -, -, -, -, -, -⟩ :=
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
  have hW_fee : (∑ j, (L.slot j).b * (L.slot j).m) * L.d.fee ≤
      L.cost * K := by
    have h1 := mul_le_mul_of_nonneg_right hW_card hfee_pos.le
    have h2 := mul_le_mul_of_nonneg_right hcardfee hK
    have heq1 : (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K) * L.d.fee =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee) * K := by ring
    linarith only [h1, h2, heq1]
  have hQ_fee : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) *
        L.d.fee ≤ L.cost * K ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hQ_card hfee_pos.le
    have h2 := mul_le_mul_of_nonneg_right hcardfee (sq_nonneg K)
    have heq1 : (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          K ^ 2) * L.d.fee =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.d.fee) * K ^ 2 := by ring
    linarith only [h1, h2, heq1]
  have hrank_false' : L.d.rank = false →
      (∑ j, (L.slot j).b * (L.slot j).m) ≤ L.cost * K ∧
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
          L.cost * K ^ 2 := by
    intro hrank
    have hcard := hrank_false hrank
    exact ⟨le_trans hW_card
      (mul_le_mul_of_nonneg_right hcard hK),
      le_trans hQ_card
        (mul_le_mul_of_nonneg_right hcard (sq_nonneg K))⟩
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
  exact ⟨hfee_pos, hfee_le, hcardfee, hW_fee, hQ_fee,
    hrank_false', hrank_true, hcardε, hεW_K, hlogD, hE_le⟩
