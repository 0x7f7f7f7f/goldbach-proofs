import Mathlib
import Conjectures.Bsd.ClosureHwBankClipSource

/- Budget moment cap structure.  With every slot
ell at least eps and b m at most K, the ell moment
is trapped between eps Q and Q over ten, W and Q
are bounded through the slot count and K, Q is at
most K W, and W squared is at most the slot count
times Q.  No uniform K cap is proved and uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwBudgetMomentsCap :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ ε K : ℝ, 0 < ε → 0 ≤ K → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / 10 ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ K * (∑ j, (L.slot j).b * (L.slot j).m) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ^ 2 ∧ 0 ≤ (∑ j, (L.slot j).b * (L.slot j).m) ∧ 0 ≤ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2)) := by
  intro I E _ _ S L hL
  classical
  intro ε K hε hK hge hcap
  have hbm_nonneg : ∀ j : I × Bool,
      (0 : ℝ) ≤ (L.slot j).b * (L.slot j).m := by
    intro j
    apply mul_nonneg _ (L.slot j).weight.le
    have h := (L.slot j).bank_one
    linarith only [h]
  have hW_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ => hbm_nonneg j
  have hQ_nonneg : (0 : ℝ) ≤
      ∑ j, ((L.slot j).b * (L.slot j).m) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hD_low : ε * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hge j) (sq_nonneg _)
  have hD_high :
      (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) / 10 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : (L.slot j).ℓ *
          ((L.slot j).b * (L.slot j).m) ^ 2 ≤
        (1 / 10) * ((L.slot j).b * (L.slot j).m) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (L.slot j).short (sq_nonneg _)
    linarith only [h]
  have hW_cap : (∑ j, (L.slot j).b * (L.slot j).m) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * K := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => hcap j)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hQ_KW : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      K * (∑ j, (L.slot j).b * (L.slot j).m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : ((L.slot j).b * (L.slot j).m) ^ 2 =
        ((L.slot j).b * (L.slot j).m) *
          ((L.slot j).b * (L.slot j).m) := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right (hcap j)
      (hbm_nonneg j)
  have hW_sq : (∑ j, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : I × Bool => (1 : ℝ))
      (fun j : I × Bool => (L.slot j).b * (L.slot j).m)
    simp only [one_mul, one_pow, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hQ_cap : (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * K ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => pow_le_pow_left₀ (hbm_nonneg j)
        (hcap j) 2)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  exact ⟨hD_low, hD_high, hW_cap, hQ_KW, hW_sq, hQ_cap,
    hW_nonneg, hQ_nonneg⟩
