import Mathlib
import Conjectures.Bsd.ClosureHwMuFloorSource
import Conjectures.Bsd.ClosureHwPStepCoverAssembly
import Conjectures.Bsd.ClosureHwCEpsElimAssembly

/- Mu step cover C eps.  Step cover gives
finiteness of S and the explicit prime cap,
the per layout mu floor feeds the joint C
eps elimination, and the assembly runs with
the step count in place of the prime count
minus one.  No step cover in real layouts
and no uniform T is proved and uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwMuStepCoverCeps :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ T : ℝ, 0 ≤ T → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ T) → ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 < (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ (∀ j : I × Bool, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot j).ℓ) ∧ (∀ i : I, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot (i, false)).ℓ) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ^ 2 / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((Finset.univ : Finset E).card : ℝ)) := by
  intro I E _ _ S L hL hpos hcover
  classical
  obtain ⟨μ, hμ, hfloor, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMuFloorSource L hL hpos
  obtain ⟨P, hP2, hPeq, hretP, hcapP, hS, hncard,
    hstepfun⟩ :=
    Conjectures.Bsd.ClosureHwPStepCoverAssembly L hL
      hcover
  obtain ⟨k, hk5, hketa, hfun⟩ :=
    Conjectures.Bsd.ClosureHwCEpsElimAssembly L hL
  refine ⟨μ, hμ, hfloor, P, hP2, hPeq, hretP, hcapP,
    hS, hncard, k, hk5, hketa,
    fun T hT hslot htax => ?_⟩
  obtain ⟨K, B, hK0, hB0, hcapK, hcapB, hε0, hall,
    hfalse, hC0, hcost, hCbound, hcaps, -, -, -, -,
    -⟩ :=
    hfun T P μ hT hμ hfloor hslot hS hretP htax
  obtain ⟨hRb, hW, hQ, hcard, hcarde⟩ :=
    hstepfun _ _ hε0 hC0 hall hfalse hslot hcost
  exact ⟨K, B, hK0, hB0, hcapK, hcapB, hε0, hall,
    hfalse, hC0, hcost, hCbound, hcaps, hRb, hW, hQ,
    hcard, hcarde⟩
