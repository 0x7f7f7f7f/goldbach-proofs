import Mathlib
import Conjectures.Bsd.ClosureHwTaxlogCapEpsSource
import Conjectures.Bsd.ClosureHwCostCapKSource
import Conjectures.Bsd.ClosureHwRetInSAssembly
import Conjectures.Bsd.ClosureHwQNscaleCap

/- Eps elimination taxlog assembly.  The floor
derived from the taxLog cap is substituted back
into the assembly, so the conclusions carry no
independent eps.  No uniform T, C or P and no
finiteness of S is proved and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwEpsElimTaxlogAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ T C P : ℝ, (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ T) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → L.cost ≤ C * (L.d.N : ℝ) → 0 < (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ (∀ j : I × Bool, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot j).ℓ) ∧ (∀ i : I, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot (i, false)).ℓ) ∧ 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ)))))) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) * (Real.sqrt (C / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, hTfun⟩ :=
    Conjectures.Bsd.ClosureHwTaxlogCapEpsSource L hL
  obtain ⟨-, -, -, hK⟩ :=
    Conjectures.Bsd.ClosureHwCostCapKSource L hL
  obtain ⟨-, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwRetInSAssembly L hL
  refine ⟨k, hk5, hketa,
    fun T C P htax hslot hS hP hcost => ?_⟩
  obtain ⟨hε0, hall, -, hfalse, -, -⟩ := hTfun T htax
  obtain ⟨hC, -, hslotcap, -⟩ := hK _ C hε0 hall hcost
  obtain ⟨-, -, -, -, hQ, -, -⟩ :=
    Conjectures.Bsd.ClosureHwQNscaleCap L hL _ C hε0
      hall hcost
  obtain ⟨hRb, hW, hcard, hcarde⟩ :=
    hfun _ C P hε0 hfalse hslot hS hcost hP
  exact ⟨hε0, hall, hfalse, hC,
    fun j => (hslotcap j).2.2.1, hRb, hW, hQ, hcard,
    hcarde⟩
