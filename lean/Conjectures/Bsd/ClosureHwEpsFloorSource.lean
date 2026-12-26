import Mathlib
import Conjectures.Bsd.ClosureHwEllMomentRatio
import Conjectures.Bsd.ClosureHwCoverMomentRatio

/- Eps floor source audit.  A positive floor
exists layout by layout as the minimum false
ell; uniformity is the real obstruction, and
every floor obeys ceilings from the slot count,
the cover and the ell moments.  No uniform eps
is proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwEpsFloorSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (Nonempty I → ∃ ε : ℝ, 0 < ε ∧ (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) ∧ ε ≤ 1 / 10 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) ∧ (Nonempty I → ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ε ≤ 1 / 10 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (0 < ((Finset.univ : Finset (I × Bool)).card : ℝ) → ε ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ((Finset.univ : Finset (I × Bool)).card : ℝ)) ∧ ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) ∧ (0 < (∑ j, (L.slot j).b * (L.slot j).m) → ε ≤ Real.sqrt (2 * L.cover) / (∑ j, (L.slot j).b * (L.slot j).m)) ∧ ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2)) ∧ (Nonempty (I × Bool) → ∃ j : I × Bool, (∑ j, (L.slot j).ℓ) / ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (L.slot j).ℓ ∧ (L.slot j).ℓ ≤ 1 / 10)) := by
  intro I E _ _ S L hL
  classical
  have hceil : Nonempty I → ∀ ε : ℝ, 0 < ε →
      (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) →
      ε ≤ 1 / 10 ∧
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * ε ≤
        2 * logp L.ret.p ∧
      (0 < ((Finset.univ : Finset (I × Bool)).card : ℝ) →
        ε ≤ (2 * logp L.ret.p) /
          ((Finset.univ : Finset (I × Bool)).card : ℝ)) ∧
      ε * (∑ j, (L.slot j).b * (L.slot j).m) ≤
        Real.sqrt (2 * L.cover) ∧
      (0 < (∑ j, (L.slot j).b * (L.slot j).m) →
        ε ≤ Real.sqrt (2 * L.cover) /
          (∑ j, (L.slot j).b * (L.slot j).m)) ∧
      ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 := by
    intro hI ε hε hge
    obtain ⟨i0⟩ := hI
    obtain ⟨-, hcardε, hsumℓ, -, -, -, -, hεQ, -, -, -, -, -,
      -, -⟩ :=
      Conjectures.Bsd.ClosureHwEllMomentRatio L hL ε hε hge
    obtain ⟨-, -, -, -, -, -, hεW, -, -, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwCoverMomentRatio L hL ε hε hge
    have hcardε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        ε ≤ 2 * logp L.ret.p := le_trans hcardε hsumℓ
    refine ⟨le_trans (hge i0) (L.slot (i0, false)).short,
      hcardε2, fun hcard => ?_, hεW, fun hW => ?_, hεQ⟩
    · rw [le_div_iff₀ hcard]
      have heq : (2 * logp L.ret.p) =
          2 * logp L.ret.p := rfl
      have h := hcardε2
      rw [mul_comm] at h
      linarith only [h]
    · rw [le_div_iff₀ hW]
      linarith only [hεW]
  refine ⟨fun hI => ?_, hceil, fun hJ => ?_⟩
  · obtain ⟨i0⟩ := hI
    obtain ⟨i1, -, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun i : I => (L.slot (i, false)).ℓ)
      ⟨i0, Finset.mem_univ i0⟩
    have hε : (0 : ℝ) < (L.slot (i1, false)).ℓ :=
      (L.slot (i1, false)).pos
    have hge : ∀ i : I, (L.slot (i1, false)).ℓ ≤
        (L.slot (i, false)).ℓ :=
      fun i => hmin i (Finset.mem_univ i)
    obtain ⟨-, hcardε, hsumℓ, -, -, -, -, -, -, -, -, -, -,
      -, -⟩ :=
      Conjectures.Bsd.ClosureHwEllMomentRatio L hL
        (L.slot (i1, false)).ℓ hε hge
    have hcardε2 : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (L.slot (i1, false)).ℓ ≤ 2 * logp L.ret.p :=
      le_trans hcardε hsumℓ
    exact ⟨(L.slot (i1, false)).ℓ, hε, hge,
      (L.slot (i1, false)).short,
      (le_div_iff₀ hε).mpr hcardε2, hcardε2⟩
  · obtain ⟨j0⟩ := hJ
    by_contra hcon
    push_neg at hcon
    have hcard_pos : (0 : ℝ) <
        ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
      have h : 0 < (Finset.univ : Finset (I × Bool)).card :=
        Finset.card_pos.mpr ⟨j0, Finset.mem_univ j0⟩
      exact_mod_cast h
    have hlt : ∀ j : I × Bool, (L.slot j).ℓ <
        (∑ j, (L.slot j).ℓ) /
          ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
      intro j
      have h := hcon j
      by_contra hj
      push_neg at hj
      have hgt := h hj
      linarith only [hgt, (L.slot j).short]
    have hsum_lt : (∑ j, (L.slot j).ℓ) <
        ∑ _j : I × Bool, (∑ j, (L.slot j).ℓ) /
          ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty
        ⟨j0, Finset.mem_univ j0⟩
        (fun j _ => hlt j)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have heq : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        ((∑ j, (L.slot j).ℓ) /
          ((Finset.univ : Finset (I × Bool)).card : ℝ)) =
        ∑ j, (L.slot j).ℓ :=
      mul_div_cancel₀ _ (ne_of_gt hcard_pos)
    linarith only [hsum_lt, heq]
