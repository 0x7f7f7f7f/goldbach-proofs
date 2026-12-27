import Conjectures.SampleCompression.QuadraticBound.TrialTarget
import Conjectures.SampleCompression.QuadraticBound.TrialFinish
import Conjectures.SampleCompression.QuadraticBound.TrialSignal

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression
namespace PublicTree

open Finish

theorem constructReports : ReportTarget := by
  intro C hc d n m N _ _ _ _ width X H _ S _ q Z _ _ z x _ left t R sc _ _ Y vc
  let j := min x.rem (spanTicks d N t)
  have hj : j ≤ spanTicks d N t := min_le_right _ _
  have spent : j ≤ x.rem := min_le_left _ _
  have shape : j = x.rem ∨ j = spanTicks d N t := min_choice _ _
  have pos : 0 < j := by
    apply lt_min left
    by_contra! no
    have he := sc.floor_lower (show 880 ≤ 1013 by decide)
    unfold spanTicks at no
    rw [Nat.eq_zero_of_le_zero no] at he
    norm_num at he
  obtain ⟨u⟩ := Experiment.prepare x sc vc j
  obtain ⟨r,row,time,rate,good,fail⟩ :=
    u.signal pos spent shape hj width (u.accounts hc hj).1
  exact ⟨_,_,_,r,u.estimates r hc width hj spent row time rate good fail⟩

theorem singleTrial : SingleTrial :=
  single_of_trial (trial_of_report constructReports)

end PublicTree

theorem quadratic : Pinned.quadratic6541 :=
  PublicTree.with_single_trial PublicTree.singleTrial

end SampleCompression
end
