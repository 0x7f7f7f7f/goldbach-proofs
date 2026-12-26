import Mathlib
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwCoverMomentRatio
import Conjectures.Bsd.ClosureHwLegalInjectiveRoute
import Conjectures.Bsd.ClosureHwKSourceCost

/- Cover positivity source audit.  Cover is
nonnegative unconditionally, and one slot with
positive b m makes the ell weighted sum, W, Q
and cover all positive, so the cover hypothesis
in the assembly follows from a nontrivial slot.
Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCoverPosSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → 0 ≤ L.cover ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * L.cover ∧ ((∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → 0 < (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧ 0 < (∑ j, (L.slot j).b * (L.slot j).m) ∧ 0 < (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ 0 < L.cover) ∧ (∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → 0 < (∑ j, (L.slot j).b * (L.slot j).m) → ε ^ 2 * (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * L.cover ∧ 0 < L.cover ∧ ε / Real.sqrt L.cover ≤ Real.sqrt 2 / (∑ j, (L.slot j).b * (L.slot j).m)) ∧ ∀ ε M : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ M → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * M * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε)) := by
  intro I E _ _ S L hL
  classical
  have hE_sq : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) ^ 2 ≤ 2 * L.cover :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.1
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    nlinarith only [hE_sq, sq_nonneg
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
  have hbm_nonneg : ∀ j : I × Bool,
      0 ≤ (L.slot j).b * (L.slot j).m :=
    fun j => ClosureHwCoverMomentRatioAux.bm_nonneg (L.slot j)
  have hpos_of_slot : (∃ j : I × Bool,
        0 < (L.slot j).b * (L.slot j).m) →
      0 < (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ∧
      0 < (∑ j, (L.slot j).b * (L.slot j).m) ∧
      0 < (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧
      0 < L.cover := by
    intro h
    obtain ⟨j0, hj0⟩ := h
    have hE_pos : 0 < (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m) := by
      apply Finset.sum_pos'
      · intro j _
        have h1 : (0 : ℝ) ≤ (L.slot j).ℓ * ((L.slot j).b *
            (L.slot j).m) :=
          mul_nonneg (L.slot j).pos.le (hbm_nonneg j)
        have heq : (L.slot j).ℓ * (L.slot j).b * (L.slot j).m =
            (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) := by ring
        linarith only [h1, heq]
      · refine ⟨j0, Finset.mem_univ j0, ?_⟩
        have h1 : (0 : ℝ) < (L.slot j0).ℓ * ((L.slot j0).b *
            (L.slot j0).m) :=
          mul_pos (L.slot j0).pos hj0
        have heq : (L.slot j0).ℓ * (L.slot j0).b *
            (L.slot j0).m =
            (L.slot j0).ℓ * ((L.slot j0).b * (L.slot j0).m) := by
          ring
        linarith only [h1, heq]
    have hW_pos : 0 < (∑ j, (L.slot j).b * (L.slot j).m) :=
      Finset.sum_pos' (fun j _ => hbm_nonneg j)
        ⟨j0, Finset.mem_univ j0, hj0⟩
    have hQ_pos : 0 < (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) :=
      Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨j0, Finset.mem_univ j0, sq_pos_of_pos hj0⟩
    have hcover_pos : 0 < L.cover := by
      nlinarith only [hE_sq, hE_pos,
        sq_pos_of_pos hE_pos]
    exact ⟨hE_pos, hW_pos, hQ_pos, hcover_pos⟩
  refine ⟨hcover_nonneg, hE_sq, hpos_of_slot, fun ε hε hge hW => ?_,
    fun ε M hε hge hslot hM => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, hεW_sq, hratio, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwCoverMomentRatio L hL ε hε hge
    have hcover_pos : 0 < L.cover := by
      have h1 : (0 : ℝ) < ε ^ 2 *
          (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 :=
        mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hW)
      nlinarith only [hεW_sq, h1]
    exact ⟨hεW_sq, hcover_pos, hratio hcover_pos hW⟩
  · have hcover_pos : 0 < L.cover := (hpos_of_slot hslot).2.2.2
    obtain ⟨-, hcap0, hK0_nonneg, -, hW_bound, -, hD_ratio, -,
      -⟩ :=
      Conjectures.Bsd.ClosureHwKSourceCost L hL ε hε hge hcover_pos
    obtain ⟨-, -, -, -, -, -, hfn⟩ :=
      Conjectures.Bsd.ClosureHwLegalInjectiveRoute L hL
    obtain ⟨hcard, -, hRb⟩ :=
      hfn (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))
        ε hK0_nonneg hcap0 hε hge hcover_pos
    have hBND_sq_nonneg : (0 : ℝ) ≤ ((2 * logp L.ret.p) / ε) ^ 2 :=
      sq_nonneg _
    have hcoef_nonneg : (0 : ℝ) ≤
        (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) :=
      mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (by norm_num))
        (mul_nonneg (Real.sqrt_nonneg 2) hK0_nonneg)
    have hRb_M : (∑ a, weight (L.step a).q *
          min (L.slot (L.step a).low).ℓ
            (L.slot (L.step a).high).ℓ *
          (((L.slot (L.step a).low).m *
              (L.slot (L.step a).low).b *
              (L.slot (L.step a).high).m *
              (L.slot (L.step a).high).b) +
            (2 + 2 * (L.d.η ^ 2 / 3)) *
              ((L.slot (L.step a).low).m *
                (L.slot (L.step a).high).m))) /
          Real.sqrt L.cover ≤
        ((2 * logp L.ret.p) / ε) ^ 2 * M * (2 * Real.exp (-1)) *
          (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) := by
      refine hRb.trans ?_
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM hBND_sq_nonneg) hcoef_nonneg
      have heq1 : ((2 * logp L.ret.p) / ε) ^ 2 *
            (((Finset.univ.image
              (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) *
            (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200))) =
          (((2 * logp L.ret.p) / ε) ^ 2 *
            (((Finset.univ.image
              (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ)) *
            ((2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 *
                Real.sqrt (L.cost /
                  ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
      have heq2 : ((2 * logp L.ret.p) / ε) ^ 2 * M *
            (2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200))) =
          (((2 * logp L.ret.p) / ε) ^ 2 * M) *
            ((2 * Real.exp (-1)) * (451 / 150) *
              (Real.sqrt 2 *
                Real.sqrt (L.cost /
                  ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
      linarith only [h, heq1, heq2]
    exact ⟨hRb_M, hW_bound, hD_ratio, hcard⟩
