import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneForms
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneColumns
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowBase
-- SPDX-License-Identifier: Apache-2.0

/- Local realization of the elementary interface used by the positive
grid in Brice Pouly's KloostermanComplements. -/
noncomputable section
namespace FreeNumerator
open ArithmeticFunction OGPLongProof.Arc OGPLongProof.High
open scoped ComplexConjugate

abbrev phase := Complements.additive

lemma phase_eq (x : ℝ) : phase x = addPhase x := by
  unfold phase Complements.additive addPhase
  congr 1
  push_cast
  ring

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase_eq,OGPLongProof.Arc.phase_norm]

lemma phase_nat_mul (m : ℕ) (x : ℝ) : phase (m*x) = phase x ^ m := by
  rw [phase_eq,phase_eq,mul_comm,phase_nat_pow]

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  simp only [phase_eq,sub_eq_add_neg,phase_add,phase_conj,Complex.star_def]

lemma chord (x : ℝ) : 4*|x - round x| ≤ ‖phase x - 1‖ := by
  rw [phase_eq]
  exact round_phase x

lemma mu_bound (d : ℕ) : ‖(moebius d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n:=d))

lemma mu_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R:=ℂ)) n
  rw [coe_mul_zeta_apply] at h
  simpa only [intCoe_apply,ArithmeticFunction.one_apply] using h

end FreeNumerator
