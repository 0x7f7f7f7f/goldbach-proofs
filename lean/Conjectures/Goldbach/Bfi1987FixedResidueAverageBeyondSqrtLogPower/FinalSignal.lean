import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpComplete
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FinalCentral
-- SPDX-License-Identifier: Apache-2.0

/- AmpSignal -/
/- Match Proposition 4.1 to the three intervals and the centered
field lift used for the balanced prime-product remainder. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology Complements.Amplification
open scoped BigOperators Classical

lemma Frame.amprange {a : ℤ} (A : Frame a) {M : ℝ} (h : A.middle M) :
    inRange A.Y nu M := by
  rw [inRange,A.y_power,A.y_power,
    show (rank:ℝ)*(1-nu) = ((rank-5000:ℕ):ℝ) by norm_num [rank,nu,eta],
    show (rank:ℝ)*(1+nu) = ((rank+5000:ℕ):ℝ) by norm_num [rank,nu,eta],
    Real.rpow_natCast,Real.rpow_natCast]
  exact ⟨(A.mono (by decide)).trans h.1,h.2.trans (A.mono (by decide))⟩

theorem power_input : AmpHyp := by
  intro a ha
  have h := proposition_4_1 ha
  unfold BalancedBound at h
  obtain ⟨D,hD⟩ := eventually_atTop.1 h
  refine ⟨D,?_⟩
  intro A hd M N Q hm hn hq p _ _ hp F ξ f _ hξ hf _ _ he hg
  have hmodel : Model M F f := by
    refine ⟨hp.big,hp.small,hf,?_⟩
    intro i hi
    apply he
    obtain ⟨hl,hu⟩ := mem_dyad.mp hi
    have hm0 := A.mid_pos hm
    have h1 : (2:ℝ)*|(i:ℝ)| < (p:ℝ) := by
      rw [abs_of_pos (hm0.trans hl)]
      linarith [hp.big]
    exact_mod_cast h1
  rw [show cubicRate = cRaw by norm_num [cubicRate,cRaw,eta]] at hg
  have ht := hD A.Y (hd.trans A.base) (A.amprange hm) (A.amprange hn)
    (A.amprange hq) hmodel (ξ:=ξ) (fun n _ => hξ n) hg
  rw [show sigma = productRate by norm_num [sigma,eta,productRate],A.product_power] at ht
  exact ht.trans (A.mono (by decide))

theorem achieved : Frozen := average_from_signal power_input

end Conjectures.Goldbach.Maynard11over21.Single
end
