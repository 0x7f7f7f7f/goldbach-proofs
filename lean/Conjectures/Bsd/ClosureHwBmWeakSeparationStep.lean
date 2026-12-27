import Mathlib
import Conjectures.Bsd.ClosureHwPStepCoverAssembly
import Conjectures.Bsd.ClosureHwEllSeparationSource
import Conjectures.Bsd.ClosureHwKElimAssembly

/- Weak bm separation step cover.  With zero
slots allowed the positive minimum gives mu
covering exactly the positive slots, step
cover gives finiteness and the explicit prime
cap, separation gives the taxLog cap and the
distinct length count, and the assembly runs
with the step count.  No b cap for zero
slots, no separation or step cover in real
layouts and no uniform bounds is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwBmWeakSeparationStep :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 ≤ (L.slot j).b * (L.slot j).m) → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m = 0 ∨ μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ C : ℝ, 0 < δ → (∀ j1 j2 : I × Bool, (L.slot j1).ℓ ≠ (L.slot j2).ℓ → δ ≤ |(L.slot j1).ℓ - (L.slot j2).ℓ|) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ)) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ 1 / (10 * δ) + 1 ∧ 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt (C / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ)) := by
  intro I E _ _ S L hL hnn hcover hslot
  classical
  obtain ⟨P, hP2, hPeq, hretP, hcapP, hS, hncard,
    hstepfun⟩ :=
    Conjectures.Bsd.ClosureHwPStepCoverAssembly L hL
      hcover
  obtain ⟨k, hk5, hketa, hsep_fun⟩ :=
    Conjectures.Bsd.ClosureHwEllSeparationSource L hL
  obtain ⟨-, -, -, -, hkfun⟩ :=
    Conjectures.Bsd.ClosureHwKElimAssembly L hL
  obtain ⟨j0, hj0⟩ := hslot
  set A : Finset ℝ :=
    (Finset.univ.filter
      (fun j : I × Bool =>
        0 < (L.slot j).b * (L.slot j).m)).image
      (fun j : I × Bool => (L.slot j).b * (L.slot j).m)
    with hAdef
  have hAne : A.Nonempty := by
    refine ⟨(L.slot j0).b * (L.slot j0).m, ?_⟩
    rw [hAdef]
    exact Finset.mem_image.mpr ⟨j0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩,
      rfl⟩
  set μ : ℝ := A.min' hAne with hμdef
  have hμmem : μ ∈ A := Finset.min'_mem A hAne
  have hμ : 0 < μ := by
    rw [hAdef] at hμmem
    obtain ⟨j1, hj1, hj1eq⟩ := Finset.mem_image.mp hμmem
    have hj1pos : 0 < (L.slot j1).b * (L.slot j1).m :=
      (Finset.mem_filter.mp hj1).2
    rw [← hj1eq]
    exact hj1pos
  have hweak : ∀ j : I × Bool,
      (L.slot j).b * (L.slot j).m = 0 ∨
        μ ≤ (L.slot j).b * (L.slot j).m := by
    intro j
    by_cases h : 0 < (L.slot j).b * (L.slot j).m
    · refine Or.inr ?_
      rw [hμdef]
      apply Finset.min'_le
      rw [hAdef]
      exact Finset.mem_image.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩,
        rfl⟩
    · exact Or.inl (le_antisymm (le_of_not_gt h) (hnn j))
  refine ⟨μ, hμ, hweak, P, hP2, hPeq, hretP, hcapP,
    hS, hncard, k, hk5, hketa,
    fun δ C hδ hsep hall hfalse hcost => ?_⟩
  obtain ⟨-, -, htaxcap, htypes, -, -, -⟩ :=
    hsep_fun δ C P hδ hsep hall hfalse ⟨j0, hj0⟩ hS
      hretP hcost
  obtain ⟨hC, hcaps, -, -, -, -, -⟩ :=
    hkfun δ C P hδ hall hfalse ⟨j0, hj0⟩ hS hretP hcost
  obtain ⟨hRb, hW, hQ, hcard, hcarde⟩ :=
    hstepfun δ C hδ hC hall hfalse ⟨j0, hj0⟩ hcost
  exact ⟨htaxcap, htypes, hC, hcaps, hRb, hW, hQ,
    hcard, hcarde⟩
