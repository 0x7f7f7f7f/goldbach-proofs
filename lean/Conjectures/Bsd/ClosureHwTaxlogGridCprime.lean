import Mathlib
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwCkbElimAssembly

/- Taxlog grid with explicit C prime.  Grid
quantized slot lengths are at least the spacing
delta, so taxLog is between log 200 and log of
4 k N over delta, and that derived cap feeds the
C K B elimination assembly with eps equal delta.
No grid quantization in real layouts and no
uniform bounds is proved and uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwTaxlogGridCprime :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ P μ : ℝ, 0 < δ → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * δ) → 0 < μ → (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ)) ∧ 0 ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) ∧ ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ^ 2 / (δ * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  obtain ⟨-, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwCkbElimAssembly L hL
  refine ⟨k, hk5, hketa,
    fun δ P μ hδ hgrid hμ hfloor hslot hS hP => ?_⟩
  have hall : ∀ j : I × Bool, δ ≤ (L.slot j).ℓ := by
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
    fun i => hall (i, false)
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have htaxb : ∀ j : I × Bool,
      0 ≤ (L.slot j).taxLog L.d ∧
      (L.slot j).taxLog L.d ≤
        Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) := by
    intro j
    constructor
    · have h200 : (0 : ℝ) < Real.log 200 :=
        Real.log_pos (by norm_num)
      linarith only [(htax j).1, h200]
    · rw [(htax j).2]
      apply Real.log_le_log _ _
      · exact div_pos (by positivity) (L.slot j).pos
      · exact div_le_div_of_nonneg_left
          (by positivity) hδ (hall j)
  have hT0 : (0 : ℝ) ≤
      Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) := by
    obtain ⟨j0, -⟩ := hslot
    have h200 : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    linarith only [(htax j0).1, (htaxb j0).2, h200]
  obtain ⟨K, B, hK0, hB0, hcapK, hcapB, hC0, hcost,
    hCbound, hcaps, hRb, hW, hQ, hcard, hcarde⟩ :=
    hfun δ _ P μ hδ hT0 hμ hall hfalse hfloor hslot
      hS hP htaxb
  exact ⟨hall, hfalse, htaxb, hT0, K, B, hK0, hB0,
    hcapK, hcapB, hC0, hcost, hCbound, hcaps, hRb,
    hW, hQ, hcard, hcarde⟩
