import Mathlib
import Conjectures.Bsd.ClosureHwCostFloorBSource

/- Mu floor source.  Positive slot products over
finitely many slots have a positive minimum, the
product of b and m floors is also a floor, and
the cost cap then bounds every b.  No uniform mu,
eps or C is proved and uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwMuFloorSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ (∀ β ν : ℝ, 0 ≤ β → 0 ≤ ν → (∀ j : I × Bool, β ≤ (L.slot j).b) → (∀ j : I × Bool, ν ≤ (L.slot j).m) → ∀ j : I × Bool, β * ν ≤ (L.slot j).b * (L.slot j).m) ∧ ∀ ε C : ℝ, 0 < ε → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C ∧ ∀ j : I × Bool, (L.slot j).b ≤ C * (L.d.N : ℝ) ^ 2 / (ε * μ)) := by
  intro I E _ _ S L hL hpos
  classical
  obtain ⟨-, -, -, hBfun⟩ :=
    Conjectures.Bsd.ClosureHwCostFloorBSource L hL
  have hprod : ∀ β ν : ℝ, 0 ≤ β → 0 ≤ ν →
      (∀ j : I × Bool, β ≤ (L.slot j).b) →
      (∀ j : I × Bool, ν ≤ (L.slot j).m) →
      ∀ j : I × Bool,
        β * ν ≤ (L.slot j).b * (L.slot j).m := by
    intro β ν hβ hν hb hm j
    exact mul_le_mul (hb j) (hm j) hν
      (le_trans hβ (hb j))
  by_cases hI : Nonempty I
  · obtain ⟨i0⟩ := hI
    obtain ⟨j0, -, hmin⟩ := Finset.exists_min_image
      Finset.univ
      (fun j : I × Bool => (L.slot j).b * (L.slot j).m)
      ⟨(i0, false), Finset.mem_univ (i0, false)⟩
    refine ⟨(L.slot j0).b * (L.slot j0).m, hpos j0,
      fun j => hmin j (Finset.mem_univ j), hprod,
      fun ε C hε hall hcost => ?_⟩
    obtain ⟨hC, -, hbcap, -⟩ := hBfun ε C _ hε
      (hpos j0) hall
      (fun j => hmin j (Finset.mem_univ j)) hcost
    exact ⟨hC, hbcap⟩
  · have hempty : ∀ i : I, False := fun i => hI ⟨i⟩
    refine ⟨1, by norm_num,
      fun j => (hempty j.1).elim, hprod,
      fun ε C hε hall hcost => ?_⟩
    obtain ⟨hC, -, hbcap, -⟩ := hBfun ε C 1 hε
      (by norm_num) hall
      (fun j => (hempty j.1).elim) hcost
    exact ⟨hC, hbcap⟩
