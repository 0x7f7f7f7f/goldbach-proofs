import Conjectures.SampleCompression.QuadraticBound.PinnedTarget
import Conjectures.SampleCompression.QuadraticBound.Decoder

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.TargetAudit

open SampleCompression.Pinned SampleCompression.Menu

def MissingFiniteSeedTheorem : Prop := ∃ C : ℕ, 1 ≤ C ∧ FiniteSeedBound C

theorem from_finite_seed (h : MissingFiniteSeedTheorem) : quadratic6541 := by
  obtain ⟨C,hC,hseed⟩ := h
  refine ⟨35*C, by omega, ?_⟩
  intro X H d hh hd hv
  exact quadratic_of_seeds hseed X H d hh hd hv.1

example : True := by
  fail_if_success have : quadratic6541 := @from_finite_seed
  fail_if_success have : tcs6541 := @from_finite_seed
  fail_if_success have : MissingFiniteSeedTheorem → tcs6541 := @from_finite_seed
  trivial

end SampleCompression.TargetAudit
