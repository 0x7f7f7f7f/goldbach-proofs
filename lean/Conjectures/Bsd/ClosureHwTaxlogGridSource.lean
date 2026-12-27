import Mathlib
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwKElimAssembly

/- Taxlog grid source.  Grid quantized slot
lengths are at least the spacing, so taxLog is
at most log of 4 k N over the spacing, and the
assembly runs with the spacing as eps floor.
No grid quantization in real layouts and no
uniform bounds is proved and uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwTaxlogGridSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ C P : ℝ, 0 < δ → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * δ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → L.cost ≤ C * (L.d.N : ℝ) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ)) ∧ 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt (C / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  obtain ⟨-, -, -, -, hkfun⟩ :=
    Conjectures.Bsd.ClosureHwKElimAssembly L hL
  refine ⟨k, hk5, hketa,
    fun δ C P hδ hgrid hslot hS hP hcost => ?_⟩
  have hfloor : ∀ j : I × Bool, δ ≤ (L.slot j).ℓ := by
    intro j
    obtain ⟨n, hn⟩ := hgrid j
    have hℓ := (L.slot j).pos
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hn
        simp at hn
        rw [hn] at hℓ
        exact absurd hℓ (lt_irrefl 0)
      · exact h
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn1
    rw [hn]
    have h := mul_le_mul_of_nonneg_right hn1r hδ.le
    simpa using h
  have hfalse : ∀ i : I, δ ≤ (L.slot (i, false)).ℓ :=
    fun i => hfloor (i, false)
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have htaxcap : ∀ j : I × Bool,
      (L.slot j).taxLog L.d ≤
        Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) := by
    intro j
    rw [(htax j).2]
    apply Real.log_le_log _ _
    · exact div_pos (by positivity) (L.slot j).pos
    · exact div_le_div_of_nonneg_left
        (by positivity) hδ (hfloor j)
  obtain ⟨hC, hcaps, hRb, hW, hQ, hcard, hcarde⟩ :=
    hkfun δ C P hδ hfloor hfalse hslot hS hP hcost
  exact ⟨hfloor, hfalse, htaxcap, hC, hcaps, hRb, hW,
    hQ, hcard, hcarde⟩
