import Mathlib
import Conjectures.Bsd.ClosureHwTaxlogCapEpsSource
import Conjectures.Bsd.ClosureHwCTaxlogSource
import Conjectures.Bsd.ClosureHwKbElimAssembly

/- C eps elimination assembly.  The taxLog cap
gives the eps floor, finite slot absolute sums
give caps, and the explicit cost constant feeds
the K B elimination assembly.  No uniform T, P
or mu and no finiteness of S is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCEpsElimAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ T P μ : ℝ, 0 ≤ T → 0 < μ → (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ T) → ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 < (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ (∀ j : I × Bool, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot j).ℓ) ∧ (∀ i : I, (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ≤ (L.slot (i, false)).ℓ) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ^ 2 / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / ((4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / (4 * (k : ℝ) * (L.d.N : ℝ) / Real.exp T)) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, hTfun⟩ :=
    Conjectures.Bsd.ClosureHwTaxlogCapEpsSource L hL
  obtain ⟨-, -, -, hcfun⟩ :=
    Conjectures.Bsd.ClosureHwCTaxlogSource L hL
  obtain ⟨-, -, -, -, hkbfun⟩ :=
    Conjectures.Bsd.ClosureHwKbElimAssembly L hL
  refine ⟨k, hk5, hketa,
    fun T P μ hT hμ hfloor hslot hS hP htax => ?_⟩
  obtain ⟨hε0, hall, -, hfalse, -, -⟩ :=
    hTfun T (fun j => (htax j).2)
  set K : ℝ := ∑ j, |(L.slot j).b * (L.slot j).m|
    with hKdef
  set B : ℝ := ∑ j, |(L.slot j).b| with hBdef
  have hK0 : (0 : ℝ) ≤ K :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hB0 : (0 : ℝ) ≤ B :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hcapK : ∀ j : I × Bool,
      (L.slot j).b * (L.slot j).m ≤ K := by
    intro j
    rw [hKdef]
    exact le_trans (le_abs_self _)
      (Finset.single_le_sum
        (f := fun j : I × Bool =>
          |(L.slot j).b * (L.slot j).m|)
        (fun j _ => abs_nonneg _)
        (Finset.mem_univ j))
  have hcapB : ∀ j : I × Bool, (L.slot j).b ≤ B := by
    intro j
    rw [hBdef]
    exact le_trans (le_abs_self _)
      (Finset.single_le_sum
        (f := fun j : I × Bool => |(L.slot j).b|)
        (fun j _ => abs_nonneg _)
        (Finset.mem_univ j))
  obtain ⟨hC0, -, hcost, hCbound, hRb, hW, hcard,
    hcarde⟩ := hcfun _ K B T P hε0 hK0 hB0 hT hfalse
    hslot hS hP hcapK hcapB htax
  obtain ⟨-, hcaps, -, -, hQ, -, -⟩ :=
    hkbfun _ _ μ P hε0 hμ hall hfalse hfloor hslot hS
      hP hcost
  exact ⟨K, B, hK0, hB0, hcapK, hcapB, hε0, hall,
    hfalse, hC0, hcost, hCbound, hcaps, hRb, hW, hQ,
    hcard, hcarde⟩
