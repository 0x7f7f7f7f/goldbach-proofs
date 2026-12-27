import Mathlib
import Conjectures.Bsd.ClosureHwCostUpperSource
import Conjectures.Bsd.ClosureHwRetInSAssembly
import Conjectures.Bsd.ClosureHwEtaTaxlogCost

/- C taxlog source.  A taxLog cap with slot caps
gives an explicit cost constant, the slot count
bound turns it into one depending only on eps, P,
K, B, T and N, and the assembly uses it.  No
uniform bounds and no finiteness of S is proved
and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCTaxlogSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ ε K B T P : ℝ, 0 < ε → 0 ≤ K → 0 ≤ B → 0 ≤ T → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → (∀ j : I × Bool, (L.slot j).b ≤ B) → (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ T) → 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost / (L.d.N : ℝ) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / ε) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * T / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (ε * Real.log 200))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨k, hk5, hketa, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  obtain ⟨-, -, hupper, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCostUpperSource L hL
  obtain ⟨-, -, -, hfun⟩ :=
    Conjectures.Bsd.ClosureHwRetInSAssembly L hL
  refine ⟨k, hk5, hketa,
    fun ε K B T P hε hK hB hT hfalse hslot hS hP
      hcap hbcap htax => ?_⟩
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  obtain ⟨-, -, -, hcostN⟩ :=
    hupper K T B hK hT hB hcap htax hbcap
  have hbracket : (0 : ℝ) ≤ K ^ 2 * T / 10 +
      (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) +
      1 / (L.d.N : ℝ) := by
    have h1 : (0 : ℝ) ≤ K ^ 2 * T / 10 :=
      div_nonneg (mul_nonneg (sq_nonneg K) hT)
        (by norm_num)
    have h2 : (0 : ℝ) ≤
        (K * (B / (L.d.N : ℝ) + 2)) /
          (10 * (L.d.N : ℝ)) := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg hK
      have h3 : (0 : ℝ) ≤ B / (L.d.N : ℝ) :=
        div_nonneg hB hN_pos.le
      linarith only [h3]
    have h4 : (0 : ℝ) ≤ 1 / (L.d.N : ℝ) :=
      div_nonneg (by norm_num) hN_pos.le
    linarith only [h1, h2, h4]
  have hC'nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (K ^ 2 * T / 10 +
          (K * (B / (L.d.N : ℝ) + 2)) /
            (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) hbracket
  have hcost : L.cost ≤
      (((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (K ^ 2 * T / 10 +
          (K * (B / (L.d.N : ℝ) + 2)) /
            (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) *
        (L.d.N : ℝ) := by
    have h := (div_le_iff₀ hN_pos).mp hcostN
    linarith only [h]
  obtain ⟨hRb, hW, hcard, hcarde⟩ := hfun ε _ P hε
    hfalse hslot hS hcost hP
  have hC'bound :
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (K ^ 2 * T / 10 +
            (K * (B / (L.d.N : ℝ) + 2)) /
              (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ≤
        ((2 * Real.log P) / ε) *
          (K ^ 2 * T / 10 +
            (K * (B / (L.d.N : ℝ) + 2)) /
              (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) :=
    mul_le_mul_of_nonneg_right hcard hbracket
  exact ⟨hC'nonneg, hcostN, hcost, hC'bound, hRb, hW,
    hcard, hcarde⟩
