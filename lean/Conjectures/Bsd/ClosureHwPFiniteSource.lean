import Mathlib
import Conjectures.Bsd.ClosureHwRetInSAssembly

/- P finite source.  Finiteness of S alone gives
a prime cap P, namely the sum of the prime values
plus two, and the assembly runs with that P.  No
finiteness of S and no uniform eps or C is proved
and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwPFiniteSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → S.Finite → ∃ P : ℝ, 2 ≤ P ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ ∀ ε C : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → L.cost ≤ C * (L.d.N : ℝ) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (C / (ε * Real.log 200))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL hS
  classical
  obtain ⟨hret, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwRetInSAssembly L hL
  set P : ℝ := (∑ p ∈ hS.toFinset, (p.val : ℝ)) + 2
    with hPdef
  have hsum_nonneg : (0 : ℝ) ≤
      ∑ p ∈ hS.toFinset, (p.val : ℝ) :=
    Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
  have hcap : ∀ p ∈ S, (p.val : ℝ) ≤ P := by
    intro p hp
    have hsingle : (p.val : ℝ) ≤
        ∑ q ∈ hS.toFinset, (q.val : ℝ) :=
      Finset.single_le_sum
        (fun q _ => Nat.cast_nonneg q.val)
        (Set.Finite.mem_toFinset hS |>.mpr hp)
    rw [hPdef]
    linarith only [hsingle]
  refine ⟨P, by rw [hPdef]; linarith only [hsum_nonneg],
    hcap L.ret.p hret, hcap,
    fun ε C hε hfalse hslot hcost => ?_⟩
  exact hfun ε C P hε hfalse hslot hS hcost
    (hcap L.ret.p hret)
