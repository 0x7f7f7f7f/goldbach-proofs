import Mathlib
import Conjectures.Bsd.ClosureHwEllMomentRatio

/- Per layout eps floor.  A fixed layout has
finitely many false ell values, so their minimum
is a positive floor for false and, through the
pair equality, for every slot, the slot count is
bounded through logp over that floor, and the
distinct ell values are no more than the index
count.  No uniform eps across layouts is proved
and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwEpsLayoutMin :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧ (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset I).card : ℝ) ∧ (Nonempty I → ∃ i : I, ε = (L.slot (i, false)).ℓ)) := by
  intro I E _ _ S L hL
  classical
  have hdistinct :
      ((Finset.univ.image
        (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤
        ((Finset.univ : Finset I).card : ℝ) := by
    have hsub : Finset.univ.image
          (fun j : I × Bool => (L.slot j).ℓ) ⊆
        Finset.univ.image
          (fun i : I => (L.slot (i, false)).ℓ) := by
      intro x hx
      obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ i, ?_⟩
      cases b with
      | false => rfl
      | true => exact (hL.pairs i).ℓ.symm
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le
      (s := (Finset.univ : Finset I))
      (f := fun i : I => (L.slot (i, false)).ℓ)
    exact_mod_cast le_trans h1 h2
  by_cases hI : Nonempty I
  · obtain ⟨i0⟩ := hI
    obtain ⟨i1, -, hmin⟩ := Finset.exists_min_image
      Finset.univ (fun i : I => (L.slot (i, false)).ℓ)
      ⟨i0, Finset.mem_univ i0⟩
    refine ⟨(L.slot (i1, false)).ℓ,
      (L.slot (i1, false)).pos,
      (L.slot (i1, false)).short, fun i => ?_,
      fun ⟨i, b⟩ => ?_, ?_, hdistinct,
      fun _ => ⟨i1, rfl⟩⟩
    · exact hmin i (Finset.mem_univ i)
    · cases b with
      | false => exact hmin i (Finset.mem_univ i)
      | true =>
        rw [(hL.pairs i).ℓ]
        exact hmin i (Finset.mem_univ i)
    · obtain ⟨-, hcardε, hsumℓ, -⟩ :=
        Conjectures.Bsd.ClosureHwEllMomentRatio L hL
          (L.slot (i1, false)).ℓ
          (L.slot (i1, false)).pos
          (fun i => hmin i (Finset.mem_univ i))
      exact (le_div_iff₀
        (L.slot (i1, false)).pos).mpr
        (le_trans hcardε hsumℓ)
  · have hempty : ∀ i : I, False :=
      fun i => hI ⟨i⟩
    refine ⟨1 / 10, by norm_num, le_refl _,
      fun i => (hempty i).elim,
      fun j => (hempty j.1).elim, ?_, hdistinct,
      fun h => absurd h hI⟩
    have hcard0 :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) = 0 := by
      have h1 : (Finset.univ : Finset (I × Bool)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j _
        exact hempty j.1
      rw [h1]
      simp
    rw [hcard0]
    apply div_nonneg _ (by norm_num)
    have hlogp := logp_pos L.ret.p
    linarith only [hlogp]
