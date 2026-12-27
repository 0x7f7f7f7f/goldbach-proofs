import Conjectures.SampleCompression.QuadraticBound.GuidedExit
import Conjectures.SampleCompression.QuadraticBound.WindowClock

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GuidedBuild.Recording

open Potential SegmentBudget SharedSegment GlobalStep QueryBatch QueryControl QueryWalk
  UniformDriving PhysicalMachine
open PublicTree (elapsed elapsed_le)
open WalkHistory (land)
open WindowClock (Clock)

variable {n m lag left : ℕ} {Z Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {s : States n H} {a b θ d B : ℝ}
  {K : Kernels n H} {P : Fronts n H}
  {u : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}
  {T : QueryWalk.Tree g (factor d) m s}

section Words

variable (e : Recording d g w K rank read a b θ lag P u left T) (clk : Clock m)

def path (p : Word n m) : FirstWindow.Path clk.I (Space n H) where
  before i := mix w (level T p (clk.left i))
  after i := mix w (level T p (clk.right i))
  final := mix w (land T p)
  time x := clk.time (e.exitTick p x)
  why := e.why p

def fullRun (p : Word n m) :
    Permanent.Run clk.I (Space n H) (Finset (Space n H)) (List Y) where
  path := e.path clk p
  leaf := (e.final p).f
  table := (e.final p).E

theorem time_le (p : Word n m) (i : clk.I) (x : Space n H) :
    (e.path clk p).time x ≤ i ↔ e.exitTick p x ≤ clk.right i :=
  clk.time_le _ ((e.exit_le p x).trans (elapsed_le T p)) i

theorem view {hn : 0 < n} (i : clk.I) (p q : Word n m)
    (h : past hn (clk.right i) p = past hn (clk.right i) q) (x : Space n H) :
    exitView (e.path clk p) i x = exitView (e.path clk q) i x := by
  simp only [exitView,e.time_le]
  by_cases hp : e.exitTick p x ≤ clk.right i
  · obtain ⟨ht,hw⟩ := e.known p h x hp
    rw [ite_eq_left hp,ite_eq_left (ht.symm.trans_le hp)]
    simp only [path,ht,hw]
  · have hq : ¬ e.exitTick q x ≤ clk.right i := by
      intro hq
      exact hp ((e.known q h.symm x hq).1.symm.trans_le hq)
    rw [ite_eq_right hp,ite_eq_right hq]

variable [NeZero m]

def schedule (hB : 0 < B)
    (sched : Guided g (factor d) w K rank read a b θ B P u lag T)
    (r : Ready w g s K P read a b θ u) (hn : 0 < n) :
    UniformDriving.Schedule (machine hB sched r) hn (fun p => (e.fullRun clk p).path) clk.cuts where
  left := clk.left
  right := clk.right
  ordered := clk.left_le_right
  within := clk.within
  recorded := clk.recorded
  before p i := (PhysicalMachine.atTime hB sched r hn p (clk.left i)).symm
  after p i := (PhysicalMachine.atTime hB sched r hn p (clk.right i)).symm
  final p := (PhysicalMachine.final hB sched r hn p).symm
  known := e.view clk

end Words

section Stops

variable {clk : Clock m}
  (e : Recording d g w K rank read a b θ clk.width P u clk.width T)
  (p : Word n m) (r : Ready w g s K P read a b θ u)
  {bad : Bool} {k : clk.I}

include r in

theorem live_window [NeZero m] (x : Space n H) (h : e.why p x = .live) :
    clk.time (e.exitTick p x) = clk.time (elapsed T p) := by
  rcases e.live p r x h with ht | ht
  · exact congrArg clk.time (le_antisymm (e.exit_le p x)
      ((elapsed_le T p).trans_eq ht.symm))
  · have hm := ht.trans_le ((e.exit_le p x).trans (elapsed_le T p))
    rw [← ht,e.stopping p r,clk.window _ hm,clk.time_right]

theorem early_of [NeZero m] (A : Permanent.Budget clk.I)
    (e : Recording d g w K rank read A.a A.b θ clk.width P u clk.width T)
    (p : Word n m) (r : Ready w g s K P read A.a A.b θ u)
    (hit : clk.mark (e.firstHit p) bad = some k)
    (ref : clk.I → Space n H → ℝ)
    (start : ∀ i x, i ≤ clk.time (e.exitTick p x) →
      (mix w (level T p (clk.left i))).prob x ≤ 2 * ref i x ∧
        ref i x ≤ 2 * (mix w (level T p (clk.left i))).prob x)
    (sat : ∀ x, e.why p x = .saturated →
      A.b ≤ Teaching.TraceEntropy.info (mix w (land T p)) Sigma.fst (e.final p).f x)
    (exc : FirstWindow.onSet (mix w (land T p))
      (FirstWindow.exceptional (e.path clk p)) ≤ A.e) :
    BinaryTrace.Early A (mix w s) ref Sigma.fst read θ k (e.fullRun clk p) := by
  obtain ⟨he,hf⟩ := clk.signal _ _ k hit
  rw [← e.stopping p r] at he
  obtain ⟨_,rend⟩ := e.final_ready p r
  refine ⟨rend.supported,?_,?_,?_,?_,start,sat,exc,?_,rend.batch.cert⟩
  · exact (GlobalQueries.parent w (land T p)).trans (GlobalQueries.parent w s).symm
  · intro x
    have le := e.exit_le p x
    rw [← he]
    exact (e.time_le clk p _ x).mpr
      (le.trans (clk.le_right_time _ (elapsed_le T p)))
  · exact fun x hx => (e.live_window p r x hx).trans he
  · exact fun x => e.fixed p r x
      (clk.le_right_time _ ((e.exit_le p x).trans (elapsed_le T p)))
  · rcases e.final_cases p r le_rfl with hh|hh
    · exact hh.1
    · exact (hh.2.2.not_ge hf).elim

end Stops

end SampleCompression.GuidedBuild.Recording
end
