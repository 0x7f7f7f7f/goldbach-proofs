import Mathlib
import Conjectures.Bsd.ClosureHwMuFloorSource
import Conjectures.Bsd.ClosureHwPStepCoverAssembly
import Conjectures.Bsd.ClosureHwEllSeparationSource
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwCkbElimAssembly

/- Separation grid step cover k cap C prime.
The grid gives the ell floor, separation
gives the distinct length count, a cap on
k bounds taxLog by log of 4 K0 N over delta
and that cap enters the explicit C prime,
and the assembly runs with the step count.
No grid quantization, separation or step
cover in real layouts and no uniform bounds
is proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSeparationGridStepKcapCprime :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ K0 : ℝ, 0 < δ → (k : ℝ) ≤ K0 → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * δ) → (∀ j1 j2 : I × Bool, (L.slot j1).ℓ ≠ (L.slot j2).ℓ → δ ≤ |(L.slot j1).ℓ - (L.slot j2).ℓ|) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (4 * K0 * (L.d.N : ℝ) / δ)) ∧ 0 ≤ Real.log (4 * K0 * (L.d.N : ℝ) / δ) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ 1 / (10 * δ) + 1 ∧ ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ^ 2 / (δ * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * K0 * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((Finset.univ : Finset E).card : ℝ)) := by
  intro I E _ _ S L hL hpos hcover
  classical
  obtain ⟨μ, hμ, hfloor, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMuFloorSource L hL hpos
  obtain ⟨P, hP2, hPeq, hretP, hcapP, hS, hncard,
    hstepfun⟩ :=
    Conjectures.Bsd.ClosureHwPStepCoverAssembly L hL
      hcover
  obtain ⟨ksep, -, -, hsep_fun⟩ :=
    Conjectures.Bsd.ClosureHwEllSeparationSource L hL
  obtain ⟨k, hk5, hketa, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  obtain ⟨-, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwCkbElimAssembly L hL
  refine ⟨μ, hμ, hfloor, P, hP2, hPeq, hretP, hcapP,
    hS, hncard, k, hk5, hketa,
    fun δ K0 hδ hkK0 hgrid hsep hslot => ?_⟩
  obtain ⟨j0, hj0⟩ := hslot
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
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hk5)
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have htaxb : ∀ j : I × Bool,
      0 ≤ (L.slot j).taxLog L.d ∧
      (L.slot j).taxLog L.d ≤
        Real.log (4 * K0 * (L.d.N : ℝ) / δ) := by
    intro j
    constructor
    · have h200 : (0 : ℝ) < Real.log 200 :=
        Real.log_pos (by norm_num)
      linarith only [(htax j).1, h200]
    · rw [(htax j).2]
      apply Real.log_le_log _ _
      · exact div_pos (by positivity) (L.slot j).pos
      · rw [div_le_div_iff₀ (L.slot j).pos hδ]
        have hK0_pos : (0 : ℝ) < K0 :=
          lt_of_lt_of_le hk_pos hkK0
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
  have hT0 : (0 : ℝ) ≤
      Real.log (4 * K0 * (L.d.N : ℝ) / δ) := by
    have h200 : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    linarith only [(htax j0).1, (htaxb j0).2, h200]
  obtain ⟨K, B, hK0, hB0, hcapK, hcapB, hC0, hcost,
    hCbound, hcaps, -, -, -, -, -⟩ :=
    hfun δ _ P μ hδ hT0 hμ hall hfalse hfloor ⟨j0, hj0⟩
      hS hretP htaxb
  obtain ⟨-, -, -, htypes, -, -, -⟩ :=
    hsep_fun δ _ P hδ hsep hall hfalse ⟨j0, hj0⟩ hS hretP
      hcost
  obtain ⟨hRb, hW, hQ, hcard, hcarde⟩ :=
    hstepfun δ _ hδ hC0 hall hfalse ⟨j0, hj0⟩ hcost
  exact ⟨hall, hfalse, htaxb, hT0, htypes, K, B, hK0,
    hB0, hcapK, hcapB, hC0, hcost, hCbound, hcaps, hRb,
    hW, hQ, hcard, hcarde⟩
