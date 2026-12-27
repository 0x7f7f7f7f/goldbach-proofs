import Mathlib
import Conjectures.Bsd.ClosureHwMuFloorSource
import Conjectures.Bsd.ClosureHwPStepCoverAssembly
import Conjectures.Bsd.ClosureHwTaxlogGridCprime

/- Grid step cover C prime.  Step cover gives
finiteness and the explicit prime cap, the
grid taxlog C prime assembly runs at delta,
and the assembly bounds use the step count
in place of the prime count minus one.  No
grid quantization or step cover in real
layouts and no uniform delta is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwGridStepCoverCprime :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ : ℝ, 0 < δ → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * δ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ)) ∧ 0 ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) ∧ ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ^ 2 / (δ * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ)) := by
  intro I E _ _ S L hL hpos hcover
  classical
  obtain ⟨μ, hμ, hfloor, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMuFloorSource L hL hpos
  obtain ⟨P, hP2, hPeq, hretP, hcapP, hS, hncard,
    hstepfun⟩ :=
    Conjectures.Bsd.ClosureHwPStepCoverAssembly L hL
      hcover
  obtain ⟨k, hk5, hketa, hfun⟩ :=
    Conjectures.Bsd.ClosureHwTaxlogGridCprime L hL
  refine ⟨μ, hμ, hfloor, P, hP2, hPeq, hretP, hcapP,
    hS, hncard, k, hk5, hketa,
    fun δ hδ hgrid hslot => ?_⟩
  obtain ⟨hall, hfalse, htaxb, hT0, K, B, hK0, hB0,
    hcapK, hcapB, hC0, hcost, hCbound, hcaps, -, -,
    -, -, -⟩ :=
    hfun δ P μ hδ hgrid hμ hfloor hslot hS hretP
  obtain ⟨hRb, hW, hQ, hcard, hcarde⟩ :=
    hstepfun δ _ hδ hC0 hall hfalse hslot hcost
  exact ⟨hall, hfalse, htaxb, hT0, K, B, hK0, hB0,
    hcapK, hcapB, hC0, hcost, hCbound, hcaps, hRb,
    hW, hQ, hcard, hcarde⟩
