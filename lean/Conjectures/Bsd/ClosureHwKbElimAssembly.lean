import Mathlib
import Conjectures.Bsd.ClosureHwCostCapKSource
import Conjectures.Bsd.ClosureHwCostFloorBSource
import Conjectures.Bsd.ClosureHwRetInSAssembly
import Conjectures.Bsd.ClosureHwQNscaleCap

/- KB elimination assembly.  The caps derived
from the cost constant, the eps floor and the
b m floor are substituted back into the assembly,
so the conclusions carry no independent K or B.
No uniform bounds and no finiteness of S is
proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwKbElimAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ L.ret.p ∈ S ∧ ∀ ε C μ P : ℝ, 0 < ε → 0 < μ → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ C * (L.d.N : ℝ) ^ 2 / (ε * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (C / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (ε * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, hK⟩ :=
    Conjectures.Bsd.ClosureHwCostCapKSource L hL
  obtain ⟨-, -, -, hBfun⟩ :=
    Conjectures.Bsd.ClosureHwCostFloorBSource L hL
  obtain ⟨hret, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwRetInSAssembly L hL
  refine ⟨k, hk5, hketa, hret,
    fun ε C μ P hε hμ hall hfalse hfloor hslot hS hP
      hcost => ?_⟩
  obtain ⟨hC, -, hslotcap, -⟩ := hK ε C hε hall hcost
  obtain ⟨-, -, hbcap, -⟩ :=
    hBfun ε C μ hε hμ hall hfloor hcost
  obtain ⟨-, -, -, -, hQ, -, -⟩ :=
    Conjectures.Bsd.ClosureHwQNscaleCap L hL ε C hε
      hall hcost
  obtain ⟨hRb, hW, hcard, hcarde⟩ :=
    hfun ε C P hε hfalse hslot hS hcost hP
  exact ⟨hC, fun j => ⟨(hslotcap j).2.2.1,
    (hslotcap j).2.2.2, hbcap j⟩, hRb, hW, hQ, hcard,
    hcarde⟩
