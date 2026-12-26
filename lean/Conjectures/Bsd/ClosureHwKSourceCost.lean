import Mathlib
import Conjectures.Bsd.ClosureHwEllMomentRatio
import Conjectures.Bsd.ClosureHwKConcentrationConditional

/- K source audit.  From eps Q <= D and
log 200 D <= cost / N, Q is at most
cost / (N eps log 200), so every slot b m is
at most its square root and K can be taken
to be that value.  Uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwKSourceCost :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < L.cover → (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ L.cost / ((L.d.N : ℝ) * ε * Real.log 200) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))) ∧ 0 ≤ (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (L.cost / (L.d.N : ℝ)) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) := by
  intro I E _ _ S L hL ε hε hge hcover
  obtain ⟨-, hcardε, hsumℓ, -, -, -, -, hεQ, -, -, -, -, -,
    -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
  have hbm_nonneg : ∀ j : I × Bool,
      0 ≤ (L.slot j).b * (L.slot j).m :=
    fun j => ClosureHwEllMomentRatioAux.bm_nonneg (L.slot j)
  have hW_nonneg : 0 ≤ ∑ j, (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ => hbm_nonneg j
  have hcapW : ∀ j : I × Bool,
      (L.slot j).b * (L.slot j).m ≤
        ∑ j, (L.slot j).b * (L.slot j).m :=
    fun j => Finset.single_le_sum
      (fun j _ => hbm_nonneg j) (Finset.mem_univ j)
  obtain ⟨-, -, -, -, -, -, -, -, hlogD, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL
      (∑ j, (L.slot j).b * (L.slot j).m) hW_nonneg hcapW
  have hlog200 : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < (L.d.N : ℝ) := by
    have h := L.d.pos
    exact_mod_cast h
  have hQ_bound : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      L.cost / ((L.d.N : ℝ) * ε * Real.log 200) := by
    rw [le_div_iff₀ (mul_pos (mul_pos hNpos hε) hlog200)]
    have hA : Real.log 200 *
          (ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) ≤
        Real.log 200 *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) :=
      mul_le_mul_of_nonneg_left hεQ hlog200.le
    have hB : Real.log 200 *
          (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) *
        (L.d.N : ℝ) ≤ L.cost :=
      (le_div_iff₀ hNpos).mp hlogD
    have hC := mul_le_mul_of_nonneg_right hA hNpos.le
    nlinarith only [hC, hB]
  have hcap0 : ∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤
      Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)) := by
    intro j
    apply Real.le_sqrt_of_sq_le
    have hsingle : ((L.slot j).b * (L.slot j).m) ^ 2 ≤
        ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => sq_nonneg ((L.slot j).b * (L.slot j).m))
        (Finset.mem_univ j)
    linarith only [hsingle, hQ_bound]
  have hK0_nonneg : 0 ≤
      Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)) :=
    Real.sqrt_nonneg _
  obtain ⟨-, -, hD_ratio_fn, -, hW_card, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwKConcentrationConditional L hL
      (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))
      hK0_nonneg hcap0
  have hD_ratio := hD_ratio_fn hcover
  have hcardε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
      ε ≤ 2 * logp L.ret.p := le_trans hcardε hsumℓ
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    (le_div_iff₀ hε).mpr hcardε2
  have hW : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((2 * logp L.ret.p) / ε) *
        Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)) :=
    le_trans hW_card
      (mul_le_mul_of_nonneg_right hcard hK0_nonneg)
  have hεW : ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
      2 * logp L.ret.p *
        Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)) := by
    have h1 := mul_le_mul_of_nonneg_left hW_card hε.le
    have h2 := mul_le_mul_of_nonneg_right hcardε2 hK0_nonneg
    have heq1 : ε * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
          Real.sqrt (L.cost /
            ((L.d.N : ℝ) * ε * Real.log 200))) =
        (((Finset.univ : Finset (I × Bool)).card : ℝ) * ε) *
          Real.sqrt (L.cost /
            ((L.d.N : ℝ) * ε * Real.log 200)) := by ring
    have heq2 : 2 * logp L.ret.p *
          Real.sqrt (L.cost /
            ((L.d.N : ℝ) * ε * Real.log 200)) =
        (2 * logp L.ret.p) *
          Real.sqrt (L.cost /
            ((L.d.N : ℝ) * ε * Real.log 200)) := by ring
    linarith only [h1, h2, heq1, heq2]
  exact ⟨hQ_bound, hcap0, hK0_nonneg, hW_card, hW, hεW,
    hD_ratio, hlogD, hεQ⟩
