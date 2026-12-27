import Conjectures.SampleCompression.QuadraticBound.PhysicalSchedule
import Conjectures.SampleCompression.QuadraticBound.GuidedReference
import Conjectures.SampleCompression.QuadraticBound.GuidedPhysical

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GuidedBuild.Recording

open Potential SegmentBudget SharedSegment GlobalStep QueryBatch QueryControl QueryWalk
  UniformDriving PhysicalMachine LeafMove LeafAncestry
open RateMachine (Rates)
open WindowClock (Clock)
open WindowReference (refMass)

variable {n m d : ℕ} [NeZero m] {Z Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {s : States n H} {θ B σ : ℝ}
  {K : Kernels n H} {P : Fronts n H}
  {u : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}
  {T : QueryWalk.Tree g (factor d) m s}

variable (clk : Clock m) (A : Permanent.Budget clk.I)
  (e : Recording d g w K rank read A.a A.b θ clk.width P u clk.width T)
  (r : Ready w g s K P read A.a A.b θ u) (hd : 2 ≤ d) (hn : 0 < n) (x : Rates d n σ)
  (base : ∀ c, (g c).a = x.val) (init : ∀ c, FinalCost.rates (s c).μ = x.val)
  (hr : ∀ c y, ref (g c) (K c) (g c).a y = atoms (s c) y)
  (bad : Word n m → Bool)
  (ok : ∀ p, bad p = false → ¬WalkHistory.flagged K w A.e P T p)

include base init hr ok

include r in
theorem stops_mix (p : Word n m) (k : clk.I) (hit : clk.mark (e.firstHit p) (bad p) = some k) :
    BinaryTrace.Early A (mix w s)
      (refMass clk g w K x (RateMachine.trace hd hn x clk.cuts p))
      Sigma.fst read θ k (e.fullRun clk p) := by
  have hf := ok p (clk.marked _ _ k hit).2.2
  exact early_of A e p r hit _ (e.reference clk r hd hn x base init hr p)
    (e.saturation p r) (e.exceptions p r hf)

theorem stops (hB : 0 < B)
    (sched : Guided g (factor d) w K rank read A.a A.b θ B P u clk.width T) :
    ∃ common : (↥clk.cuts → Rates d n σ) → clk.I → Space n H → ℝ,
      ∀ p k, clk.mark (e.firstHit p) (bad p) = some k →
        BinaryTrace.Early A (machine hB sched r).initial
          (common (RateMachine.trace hd hn x clk.cuts p))
          Sigma.fst read θ k (e.fullRun clk p) := by
  refine ⟨refMass clk g w K x,?_⟩
  rw [PhysicalMachine.initial]
  exact e.stops_mix clk A r hd hn x base init hr bad ok

end SampleCompression.GuidedBuild.Recording
end
