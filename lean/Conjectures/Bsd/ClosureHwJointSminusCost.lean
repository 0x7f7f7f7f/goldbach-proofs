import Mathlib
import Conjectures.Bsd.ClosureHwJointFiveReduced
import Conjectures.Bsd.ClosureHwRetInSAssembly

/- Joint assembly with the size of S minus one and
the explicit cost constant at the same time.  The
eta integer and return prime membership are
unconditional, false slot caps give the explicit
cost constant, and the assembly factor improves
from the size of S to that size minus one.  No
uniform bounds are proved and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwJointSminusCost :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ L.ret.p ∈ S ∧ ∀ ε K B P : ℝ, 0 < ε → 0 ≤ K → 0 ≤ B → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → (∀ i : I, (L.slot (i, false)).b * (L.slot (i, false)).m ≤ K) → (∀ i : I, (L.slot (i, false)).b ≤ B) → L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ L.cost ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) * (L.d.N : ℝ) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, hret, hjoint⟩ :=
    Conjectures.Bsd.ClosureHwJointFiveReduced L hL
  refine ⟨k, hk5, hketa, hret,
    fun ε K B P hε hK hB hge_false hge hslot hS hP
      hcap hbcap => ?_⟩
  obtain ⟨hcostN, hcost, -, hW, hQ, hcard⟩ :=
    hjoint ε K B P hε hK hB hge_false hge hslot hS hP
      hcap hbcap
  obtain ⟨-, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwRetInSAssembly L hL
  obtain ⟨hRb', -, -, hcarde'⟩ :=
    hfun ε _ P hε hge_false hslot hS hcost hP
  exact ⟨hcostN, hcost, hRb', hW, hQ, hcard, hcarde'⟩
