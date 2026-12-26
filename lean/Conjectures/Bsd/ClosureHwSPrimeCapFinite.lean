import Mathlib
import Conjectures.Bsd.ClosureHwRetInSAssembly

/- S prime cap source.  A natural cap on every
prime in S makes S finite with cardinal at most
the cap, bounds the return and step primes, and
lets the assembly use the cap and the cap minus
one in place of the prime bound and the size of
S minus one.  No such cap for real layouts is
proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSPrimeCapFinite :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ M : ℕ, (∀ p ∈ S, p.val ≤ M) → S.Finite ∧ (S.ncard : ℝ) ≤ (M : ℝ) ∧ 2 ≤ M ∧ L.ret.p.val ≤ M ∧ (∀ a : E, (L.step a).q.1.val ≤ M) ∧ ∀ ε C : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → L.cost ≤ C * (L.d.N : ℝ) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log (M : ℝ)) / ε) ^ 2 * ((M : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log (M : ℝ)) / ε) ^ 2 * ((M : ℝ) - 1) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log (M : ℝ)) / ε) * (Real.sqrt (C / (ε * Real.log 200)))) := by
  intro I E _ _ S L hL
  classical
  intro M hcap
  have hret_mem : L.ret.p ∈ S := hL.prime
  have hret_le : L.ret.p.val ≤ M := hcap _ hret_mem
  have hM2 : 2 ≤ M :=
    le_trans L.ret.p.property.two_le hret_le
  have hmaps : Set.MapsTo Subtype.val S
      ↑(Finset.Icc 2 M) := by
    intro p hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨p.property.two_le, hcap p hp⟩
  have hinj : Set.InjOn Subtype.val S :=
    Subtype.val_injective.injOn
  have hfinite : S.Finite := by
    apply Set.Finite.of_finite_image _ hinj
    exact Set.Finite.subset (Finset.finite_toSet _)
      hmaps.image_subset
  have hncard_nat : S.ncard ≤ M := by
    have h := Set.ncard_le_ncard_of_injOn
      (f := Subtype.val) (s := S)
      (t := ↑(Finset.Icc 2 M))
      (fun p hp => hmaps hp) hinj
    rw [Set.ncard_coe_finset, Nat.card_Icc] at h
    omega
  have hncard : (S.ncard : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hncard_nat
  refine ⟨hfinite, hncard, hM2, hret_le,
    fun a => hcap _ (hL.edges a).1,
    fun ε C hε hge hslot hcost => ?_⟩
  obtain ⟨-, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwRetInSAssembly L hL
  have hretP : (L.ret.p.val : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hret_le
  obtain ⟨hRb, hW, -, hcarde⟩ :=
    hfun ε C (M : ℝ) hε hge hslot hfinite hcost hretP
  have hfactor : (S.ncard : ℝ) - 1 ≤ (M : ℝ) - 1 := by
    linarith only [hncard]
  have hbase_sq : (0 : ℝ) ≤
      ((2 * Real.log (M : ℝ)) / ε) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, hW⟩
  · refine le_trans hRb ?_
    have h1 : ((2 * Real.log (M : ℝ)) / ε) ^ 2 *
          ((S.ncard : ℝ) - 1) ≤
        ((2 * Real.log (M : ℝ)) / ε) ^ 2 *
          ((M : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hfactor hbase_sq
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · exact le_trans hcarde
      (mul_le_mul_of_nonneg_left hfactor hbase_sq)
