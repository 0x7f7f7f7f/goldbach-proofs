import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveRational
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Main
-- SPDX-License-Identifier: Apache-2.0

/- The rational von Mangoldt estimate from the verified character
calculation, including the degenerate cutoffs zero and one. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.Arc
open scoped BigOperators Classical

def apError (C : ℝ) (D H : ℕ) :=
  1 + C * D * Real.sqrt H * (Real.log (2*(D:ℝ)*H+2))^2

structure LambdaAP (C : ℝ) : Prop where
  pos : 0 < C
  bound : ∀ {q D y H : ℕ} {a : ℤ}, 0 < q → q ≤ D → y ≤ H → a.natAbs.Coprime q →
    ‖(∑ n ∈ Icc 1 y, mang n * rphase q a n) - massQ q * (y:ℂ)‖ ≤ apError C D H

lemma apError_one {C : ℝ} (hc : 0 < C) (D H : ℕ) : 1 ≤ apError C D H :=
  le_add_of_nonneg_right (by positivity)

theorem lambda_ap : ∃ C : ℝ, LambdaAP C := by
  obtain ⟨C,hc,hh⟩ := KcOmegaVeryShortAsymptotic.MajorArcs.grh_exp_sum_vonMangoldt_approx
    LFunction_eq_zero_re
  refine ⟨C,hc,?_⟩
  intro q D y H a hq hd hy ha
  have he := apError_one hc D H
  by_cases h2 : 2 ≤ y
  · have ht := hh q y a hq ha h2
    have ee : KcOmegaVeryShortAsymptotic.Basic.ee = addPhase := by
      funext x
      unfold KcOmegaVeryShortAsymptotic.Basic.ee addPhase
      congr 1
      push_cast
      ring
    rw [ee] at ht
    unfold mang rphase massQ mob
    refine ht.trans (le_add_of_nonneg_of_le one_pos.le ?_)
    have hl : 0 ≤ Real.log (2*(q:ℝ)*y+2) := Real.log_nonneg
      (by exact le_add_of_nonneg_of_le (by positivity) (by norm_num))
    gcongr
  have : y = 0 ∨ y = 1 := by omega
  rcases this with rfl|rfl
  · simpa using zero_le_one.trans he
  · simpa [mang] using (massQ_le hq).trans he

end Conjectures.Goldbach.Maynard11over21.Single
