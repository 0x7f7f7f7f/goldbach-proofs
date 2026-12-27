import Mathlib
import Conjectures.Bsd.ClosureHwJointSminusCost
import Conjectures.Bsd.ClosureHwEpsLayoutMin
import Conjectures.Bsd.ClosureHwCapsLayoutMax
import Conjectures.Bsd.ClosureHwSPrimeCapFinite

/- Per layout assembly with a prime cap.  The
eps floor and caps exist for every fixed layout,
the joint assembly gives the explicit cost
constant, and a prime cap M for S replaces the
prime bound and the size of S minus one by M and
M minus one.  No prime cap or cross layout
uniformity is proved and uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwLayoutPrimeCapAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ ε K B : ℝ, ∃ k : ℕ, 0 < ε ∧ ε ≤ 1 / 10 ∧ 0 ≤ K ∧ 0 ≤ B ∧ 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ L.ret.p ∈ S ∧ (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) ∧ (∀ i : I, (L.slot (i, false)).b * (L.slot (i, false)).m ≤ K) ∧ (∀ i : I, (L.slot (i, false)).b ≤ B) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ ∀ M : ℕ, (∀ p ∈ S, p.val ≤ M) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite ∧ (S.ncard : ℝ) ≤ (M : ℝ) ∧ 2 ≤ M ∧ L.ret.p.val ≤ M ∧ L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ L.cost ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) * (L.d.N : ℝ) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log (M : ℝ)) / ε) ^ 2 * ((M : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log (M : ℝ)) / ε) * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log (M : ℝ)) / ε) ^ 2 * ((M : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨ε, hε, hε10, hfalse, hall, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEpsLayoutMin L hL
  obtain ⟨K, B, P, hK, hB, hcapf, hbcapf, hcapall,
    -, -, hretP, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCapsLayoutMax L hL
  obtain ⟨k, hk5, hketa, hret, hfun⟩ :=
    Conjectures.Bsd.ClosureHwJointSminusCost L hL
  refine ⟨ε, K, B, k, hε, hε10, hK, hB, hk5, hketa,
    hret, hfalse, hall, hcapf, hbcapf, hcapall, ?_⟩
  intro M hcap hslot
  obtain ⟨hfin, hncard, hM2, hretM, -, hfun2⟩ :=
    Conjectures.Bsd.ClosureHwSPrimeCapFinite L hL M hcap
  obtain ⟨hcostN, hcost, -, -, hQ, -, -⟩ :=
    hfun ε K B P hε hK hB hfalse hall hslot hfin
      hretP hcapf hbcapf
  obtain ⟨hRb, hcarde, hW⟩ :=
    hfun2 ε _ hε hfalse hslot hcost
  exact ⟨hfin, hncard, hM2, hretM, hcostN, hcost,
    hRb, hW, hQ, hcarde⟩
