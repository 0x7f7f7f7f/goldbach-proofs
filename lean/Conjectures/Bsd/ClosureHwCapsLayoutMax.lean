import Mathlib
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwBankClipSource

/- Per layout caps.  A fixed layout has finitely
many slots, so sums of the slot quantities give
caps for b m and b on false and on every slot,
the bank bound turns the first cap into a bound
on m, and the return prime itself is a prime
bound.  No uniform caps across layouts are
proved and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwCapsLayoutMax :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ K B P : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ i : I, (L.slot (i, false)).b * (L.slot (i, false)).m ≤ K) ∧ (∀ i : I, (L.slot (i, false)).b ≤ B) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ (∀ j : I × Bool, (L.slot j).m ≤ K / 1000) ∧ (L.ret.p.val : ℝ) ≤ P ∧ 2 ≤ P ∧ ∀ ε : ℝ, 0 < ε → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) := by
  intro I E _ _ S L hL
  classical
  have hbm_nonneg : ∀ j : I × Bool,
      (0 : ℝ) ≤ (L.slot j).b * (L.slot j).m := by
    intro j
    apply mul_nonneg _ (L.slot j).weight.le
    have h := (L.slot j).bank_one
    linarith only [h]
  have hb_nonneg : ∀ j : I × Bool,
      (0 : ℝ) ≤ (L.slot j).b := by
    intro j
    have h := (L.slot j).bank_one
    linarith only [h]
  set K : ℝ := ∑ j, (L.slot j).b * (L.slot j).m with hKdef
  set B : ℝ := ∑ j, (L.slot j).b with hBdef
  have hK_nonneg : (0 : ℝ) ≤ K :=
    Finset.sum_nonneg fun j _ => hbm_nonneg j
  have hB_nonneg : (0 : ℝ) ≤ B :=
    Finset.sum_nonneg fun j _ => hb_nonneg j
  have hcap_all : ∀ j : I × Bool,
      (L.slot j).b * (L.slot j).m ≤ K := by
    intro j
    exact Finset.single_le_sum
      (fun j _ => hbm_nonneg j) (Finset.mem_univ j)
  have hbcap_all : ∀ j : I × Bool, (L.slot j).b ≤ B := by
    intro j
    exact Finset.single_le_sum
      (fun j _ => hb_nonneg j) (Finset.mem_univ j)
  have hm_cap : ∀ j : I × Bool,
      (L.slot j).m ≤ K / 1000 :=
    (Conjectures.Bsd.ClosureHwBankClipSource L hL).2.2
      K hcap_all
  refine ⟨K, B, (L.ret.p.val : ℝ), hK_nonneg, hB_nonneg,
    fun i => hcap_all (i, false),
    fun i => hbcap_all (i, false),
    hcap_all, hbcap_all, hm_cap, le_refl _, ?_,
    fun ε hε hge => ?_⟩
  · have h2 : (2 : ℝ) ≤ (L.ret.p.val : ℝ) := by
      exact_mod_cast L.ret.p.property.two_le
    exact h2
  · obtain ⟨k, hk5, hketa, -, -, -, hcost⟩ :=
      Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
    obtain ⟨hbound, hcard⟩ :=
      hcost ε K B hε hK_nonneg hB_nonneg hge
        hcap_all hbcap_all
    exact ⟨k, hk5, hketa, hbound, hcard⟩
