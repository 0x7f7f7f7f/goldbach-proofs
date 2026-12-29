import Conjectures.TriangleLogSaving.Wp01.Defs

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

open AM110Seed

/- Multiplicity conversion uses Pc04.ZeroBlocks and follows the double sum
calculation of CGandGameEngineLearner in Pc04.MontgomeryUpper. -/
def weighted (Γ : Finset ℝ) (L : ℝ) : ℝ :=
  ∑ y ∈ Γ, ∑ z ∈ Γ, (ord y : ℝ) * ord z * (4/(4+(y-z)^2)) * Real.cos (L*(y-z))

theorem weighted_eq (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis) (T L : ℝ) :
    weighted (positiveOrdinates hrh T) L = F1 Z T L := by
  unfold weighted F1
  have hΓ := positiveOrdinates_spec hrh T
  have h1 := posNum_sum_eq_full Z hrh hΓ
    (fun y => ∑ n ∈ posNum Z T, (4 / (4 + (y - (Z.zero n).im) ^ 2)) * Real.cos ((y - (Z.zero n).im) * L))
  rw [h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 := posNum_sum_eq_full Z hrh hΓ
    (fun z => (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L))
  rw [h2, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [nsmul_eq_mul, mul_comm L]
  ring

theorem weighted_small (hrh : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℝ, weighted (positiveOrdinates hrh 1) (Real.log X) ≤ D := by
  obtain ⟨C,hC,h⟩ := F_trivial_upper hrh
  refine ⟨1+C*(Real.log 2)^2, by positivity, fun X => ?_⟩
  have e := h X 1 _ le_rfl (positiveOrdinates_spec hrh 1)
  simp only [Nat.cast_mul, mul_one, mul_comm (_ - _) (Real.log X)] at e
  exact e.trans (le_add_of_nonneg_left zero_le_one)

theorem cost (j : ℕ) (T X : ℝ) (hT : T = 2^j) (hx : 0 < X) :
    (Real.log (T+3))^2 * (1 + T * Real.exp (-2*Real.log X)) ≤
      16 * ((1+(j:ℝ))^2 + T^2/X^2) := by
  have ht : 1 ≤ T := hT.symm ▸ one_le_pow₀ (by norm_num)
  have ht0 : 0 < T := by linarith
  have hu : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  have h₁ : (Real.log (T+3))^2 ≤ 16 * (1+(j:ℝ))^2 := by
    have ha : Real.log (T+3) ≤ 4 * (1+(j:ℝ)) := by
      calc
        _ ≤ Real.log (2^2*T) := Real.log_le_log (by positivity) (by linarith)
        _ = 2 * Real.log 2 + (j:ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) ht0.ne', hT, Real.log_pow, Real.log_pow]
          norm_num
        _ ≤ _ := by nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have h₂ : (Real.log (T+3))^2 ≤ 16 * T := by
    have ha := Real.add_one_le_exp (Real.log (T+3)/2)
    have hb : (Real.exp (Real.log (T+3)/2))^2 = T+3 := by
      rw [pow_two, ← Real.exp_add, add_halves, Real.exp_log (by positivity)]
    nlinarith [Real.exp_pos (Real.log (T+3)/2)]
  rw [show -2*Real.log X = -(2*Real.log X) by ring, Real.exp_neg,
    show 2*Real.log X = Real.log X + Real.log X by ring, Real.exp_add, Real.exp_log hx, mul_add, mul_one]
  calc
    _ ≤ 16 * (1+(j:ℝ))^2 + (16*T)*(T*(X*X)⁻¹) :=
      by exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = _ := by ring

end StepZ
