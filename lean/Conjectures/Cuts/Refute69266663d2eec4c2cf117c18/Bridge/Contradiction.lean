import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Bridge.Detection
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Sampling.Transfer
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Counts.Weighted

/- First fix the detector probability, then the two radii, then the
bandwidth and lastly the height. Thus each large height requirement may
depend on every parameter which precedes it. -/

open Filter
noncomputable section
namespace Annulus
open Bridge

theorem not_small (rh : RiemannHypothesis) : ¬ SmallTails := by
  intro hsmall
  obtain ⟨P,hP⟩ := transfer
  obtain ⟨δ,hδ,hdet⟩ := detected rh P
  obtain ⟨η,hη,hprobe⟩ := hP δ hδ
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hsmall (η/2) (by positivity))
  obtain ⟨m,hm,hmb,hM⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop b).and spectral_annulus)).exists
  obtain ⟨M,hs⟩ := hM
  have hb' : b ≤ B m :=
    hmb.trans (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))
  obtain ⟨r,hr,hB⟩ := hb (B m) hb'
  obtain ⟨s,hs',hC⟩ := hb (C m) (hb'.trans (BC m))
  obtain ⟨k,hk,hrg⟩ := regular_slice m
  obtain ⟨D,hd,herr⟩ := weighted_counts rh m hm k hk hrg
  obtain ⟨K,hK,hmass⟩ := pulse_mass rh hm hk hrg
  obtain ⟨j,hdj,hpj,hej,hrj,hsj,hrare⟩ := (hdet.and ((hprobe K hK).and
    (herr.and ((small_width hr).and ((small_width hs').and
      (rare_pulse hη hd hm)))))).exists
  have hh : 0 < (width j)⁻¹ := by unfold width; positivity
  obtain ⟨T,ht,hmT,hdT,hpT,heT,hBT,hCT⟩ := ((eventually_gt_atTop 1).and
    (hmass.and ((hdj m M hs).and (hpj.and (hej.and
      ((hB _ hh hrj).and (hC _ hh hsj))))))).exists
  obtain ⟨G,hg,h₁⟩ := hBT
  obtain ⟨G',hg',h₂⟩ := hCT
  have hgg : G' = G := Finset.ext (fun y => (hg'.1 y).trans (hg.1 y).symm)
  subst G'
  obtain ⟨hi,hm'⟩ := hmT G hg _ hh
  exact hdT G hg (hpT _ (pulse_cont _ _ _ _) hi hm' (shifted_limited hs G ht hh)
    (hrare T ht G h₁ h₂ (heT G hg)))

end Annulus
