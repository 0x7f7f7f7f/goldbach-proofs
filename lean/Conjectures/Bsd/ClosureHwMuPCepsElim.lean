import Mathlib
import Conjectures.Bsd.ClosureHwMuFloorSource
import Conjectures.Bsd.ClosureHwPFiniteSource
import Conjectures.Bsd.ClosureHwCEpsElimAssembly

/- Mu and P existence with C eps elimination.
The per layout mu floor and the prime cap from
finiteness of S feed the joint C eps elimination
assembly, so only T remains beside structural
conditions.  No uniform T, no finiteness of S
and no cross layout uniformity is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwMuPCepsElim :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ T : ℝ, 0 ≤ T → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ T) → ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 < (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ (∀ j : I × Bool, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot j).ℓ) ∧ (∀ i : I, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot (i, false)).ℓ) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ^ 2 / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL hpos hS
  classical
  obtain ⟨μ, hμ, hfloor, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMuFloorSource L hL hpos
  obtain ⟨P, hP2, hretP, hcapP, -⟩ :=
    Conjectures.Bsd.ClosureHwPFiniteSource L hL hS
  obtain ⟨k, hk5, hketa, hfun⟩ :=
    Conjectures.Bsd.ClosureHwCEpsElimAssembly L hL
  refine ⟨μ, hμ, hfloor, P, hP2, hretP, hcapP, k,
    hk5, hketa, fun T hT hslot htax => ?_⟩
  exact hfun T P μ hT hμ hfloor hslot hS hretP htax
