import Mathlib
import Conjectures.Bsd.ClosureHwPairBoolBtSplit
import Conjectures.Bsd.ClosureHwSpanRecipeFactor

/- Return and rank source audit.  The gap is an
even multiple of logp, its half factor is the
reciprocal prime power, rank fixes the sign and
the fee, and the return error is bounded by
sqrt two plus eta for every angle assignment.
No prime cap is proved and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwRetRankSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.ret.gap = 2 * (L.ret.k : ℝ) * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ≤ L.ret.gap ∧ 1 ≤ L.ret.k ∧ Real.exp (-L.ret.gap / 2) = 1 / (L.ret.p.val : ℝ) ^ L.ret.k ∧ Real.exp (-L.ret.gap / 2) ≤ 1 / 2 ∧ Real.exp (-L.ret.gap) ≤ 1 / 4 ∧ (L.ret.ζ = 1 ∨ L.ret.ζ = -1) ∧ (L.d.rank = true → L.ret.ζ = 1 ∧ (∀ j : I × Bool, (L.slot j).σ = 1) ∧ L.d.fee = L.d.η ^ 2) ∧ (L.d.rank = false → L.d.N = 1 ∧ L.d.fee = 1) ∧ ∀ θ : Nat.Primes → ℝ, 0 ≤ L.ret.error L.d θ ∧ L.ret.error L.d θ ≤ Real.sqrt 2 + L.d.η ∧ L.ret.error L.d θ ≤ Real.sqrt 2 + 1 / 10) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨-, hgap_eq, hgap_ge, hexp_eq, he_half, -⟩ :=
    Conjectures.Bsd.ClosureHwPairBoolBtSplit L hL 1
      one_pos
  obtain ⟨k, -, -, -, -, -, -, hfee_false, hfee_true⟩ :=
    (Conjectures.Bsd.ClosureHwSpanRecipeFactor).2.1 L.d
  have he_pos : (0 : ℝ) < Real.exp (-L.ret.gap / 2) :=
    Real.exp_pos _
  have he2_le : Real.exp (-L.ret.gap) ≤ 1 / 4 := by
    have he2 : Real.exp (-L.ret.gap) =
        (Real.exp (-L.ret.gap / 2)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he2]
    have h := pow_le_pow_left₀ he_pos.le he_half 2
    linarith only [h]
  have hrank_true : L.d.rank = true → L.ret.ζ = 1 ∧
      (∀ j : I × Bool, (L.slot j).σ = 1) ∧
      L.d.fee = L.d.η ^ 2 := by
    intro hr
    obtain ⟨hζ, hσ⟩ := hL.rank hr
    exact ⟨hζ, hσ, (hfee_true hr).1⟩
  refine ⟨hgap_eq, hgap_ge, L.ret.hk, hexp_eq, he_half,
    he2_le, L.ret.sign, hrank_true, hfee_false,
    fun θ => ?_⟩
  have hζ_abs : |L.ret.ζ| = 1 := by
    rcases L.ret.sign with h | h <;> rw [h] <;> norm_num
  have hcos : |Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)| ≤
      1 := Real.abs_cos_le_one _
  have hprod : L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) ≤ 1 := by
    have h : |L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)| =
        |Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)| := by
      rw [abs_mul, hζ_abs, one_mul]
    have h2 : |L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)| ≤ 1 :=
      le_trans h.le (by linarith only [hcos])
    exact le_trans (le_abs_self _) h2
  have hprod_ge : (-1 : ℝ) ≤ L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p) := by
    have h : |L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)| =
        |Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)| := by
      rw [abs_mul, hζ_abs, one_mul]
    have h2 : |L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)| ≤ 1 :=
      le_trans h.le (by linarith only [hcos])
    exact neg_le_of_abs_le h2
  have hsqrt_le : Real.sqrt (1 + L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) ≤
      Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by linarith only [hprod])
  have hcoef_nonneg : (0 : ℝ) ≤ (1 - L.ret.ζ) / 2 := by
    rcases L.ret.sign with h | h <;> rw [h] <;> norm_num
  have hcoef_le : (1 - L.ret.ζ) / 2 ≤ 1 := by
    rcases L.ret.sign with h | h <;> rw [h] <;> norm_num
  have herr_eq : L.ret.error L.d θ =
      Real.sqrt (1 + L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) +
        (1 - L.ret.ζ) / 2 * L.d.η := rfl
  have hη := L.d.jitter
  have hηle := L.d.small
  refine ⟨?_, ?_, ?_⟩ <;> rw [herr_eq]
  · have h1 := Real.sqrt_nonneg (1 + L.ret.ζ *
        Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p))
    have h2 := mul_nonneg hcoef_nonneg hη.le
    linarith only [h1, h2]
  · have h := mul_le_mul_of_nonneg_right hcoef_le hη.le
    linarith only [hsqrt_le, h]
  · have h := mul_le_mul_of_nonneg_right hcoef_le hη.le
    linarith only [hsqrt_le, h, hηle]
