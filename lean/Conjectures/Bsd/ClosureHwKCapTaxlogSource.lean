import Mathlib
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwKElimAssembly

/- K cap taxlog source.  A cap on k with an
ell floor bounds taxLog by log of 4 K0 N over
the floor, and the assembly runs with that
floor.  No uniform K0, floor, C or P and no
finiteness of S is proved and uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwKCapTaxlogSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ K0 C P : ℝ, 0 < δ → (k : ℝ) ≤ K0 → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → L.cost ≤ C * (L.d.N : ℝ) → (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * (L.d.N : ℝ) / δ)) ∧ 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt (C / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  obtain ⟨-, -, -, -, hkfun⟩ :=
    Conjectures.Bsd.ClosureHwKElimAssembly L hL
  refine ⟨k, hk5, hketa,
    fun δ K0 C P hδ hkK0 hall hfalse hslot hS hP
      hcost => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have hK0_pos : (0 : ℝ) < K0 := lt_of_lt_of_le hk_pos hkK0
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have htaxcap : ∀ j : I × Bool,
      (L.slot j).taxLog L.d ≤
        Real.log (4 * K0 * (L.d.N : ℝ) / δ) := by
    intro j
    rw [(htax j).2]
    apply Real.log_le_log _ _
    · exact div_pos (by positivity) (L.slot j).pos
    · rw [div_le_div_iff₀ (L.slot j).pos hδ]
      have h1 : (k : ℝ) * δ ≤ K0 * (L.slot j).ℓ :=
        mul_le_mul hkK0 (hall j) hδ.le hK0_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ 4 * (L.d.N : ℝ) by positivity)
      have h3 : 4 * (k : ℝ) * (L.d.N : ℝ) * δ =
          (4 * (L.d.N : ℝ)) * ((k : ℝ) * δ) := by ring
      have h4 : 4 * K0 * (L.d.N : ℝ) * (L.slot j).ℓ =
          (4 * (L.d.N : ℝ)) * (K0 * (L.slot j).ℓ) := by
        ring
      rw [h3, h4]
      exact h2
  obtain ⟨hC, hcaps, hRb, hW, hQ, hcard, hcarde⟩ :=
    hkfun δ C P hδ hall hfalse hslot hS hP hcost
  exact ⟨htaxcap, hC, hcaps, hRb, hW, hQ, hcard,
    hcarde⟩
