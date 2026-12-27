import Mathlib
import Conjectures.Bsd.ClosureHwMuFloorSource
import Conjectures.Bsd.ClosureHwPFiniteSource
import Conjectures.Bsd.ClosureHwEllSeparationSource
import Conjectures.Bsd.ClosureHwKbElimAssembly

/- Separation mu P KB.  The separation source
gives the taxLog cap and the distinct length
count, while the per layout mu floor and
prime cap feed the K B elimination assembly
for the three caps.  No separation in real
layouts and no uniform bounds is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSeparationMuPKb :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ C : ℝ, 0 < δ → (∀ j1 j2 : I × Bool, (L.slot j1).ℓ ≠ (L.slot j2).ℓ → δ ≤ |(L.slot j1).ℓ - (L.slot j2).ℓ|) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → L.cost ≤ C * (L.d.N : ℝ) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ)) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ 1 / (10 * δ) + 1 ∧ 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ C * (L.d.N : ℝ) ^ 2 / (δ * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt (C / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL hpos hS
  classical
  obtain ⟨μ, hμ, hfloor, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMuFloorSource L hL hpos
  obtain ⟨P, hP2, hretP, hcapP, -⟩ :=
    Conjectures.Bsd.ClosureHwPFiniteSource L hL hS
  obtain ⟨k, hk5, hketa, hsep_fun⟩ :=
    Conjectures.Bsd.ClosureHwEllSeparationSource L hL
  obtain ⟨-, -, -, -, hkbfun⟩ :=
    Conjectures.Bsd.ClosureHwKbElimAssembly L hL
  refine ⟨μ, hμ, hfloor, P, hP2, hretP, hcapP, k,
    hk5, hketa, fun δ C hδ hsep hall hfalse hslot
      hcost => ?_⟩
  obtain ⟨-, -, htaxcap, htypes, -, -, -⟩ :=
    hsep_fun δ C P hδ hsep hall hfalse hslot hS hretP
      hcost
  obtain ⟨hC, hcaps, hRb, hW, hQ, hcard, hcarde⟩ :=
    hkbfun δ C μ P hδ hμ hall hfalse hfloor hslot hS
      hretP hcost
  exact ⟨hall, hfalse, htaxcap, htypes, hC, hcaps,
    hRb, hW, hQ, hcard, hcarde⟩
