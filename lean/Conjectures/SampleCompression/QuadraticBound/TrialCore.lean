import Conjectures.SampleCompression.QuadraticBound.SegmentScale
import Conjectures.SampleCompression.QuadraticBound.EncodedReport
import Conjectures.SampleCompression.QuadraticBound.WindowClock

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree
open Finset Real Finish Potential Prefix Compactness Reduction
open Return (Rows source signed old column)
open SegmentBudget LeafAncestry SharedSegment GlobalStep GlobalWalk
  GuardedWalk QueryWalk QueryScale GuidedBuild WalkHistory UniformDriving
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {N d n m j : ℕ}
    {z : Rows q → Z} {Y : Rows q → Mask N} {C t R : ℝ}
    {x : LiveState S q z d n m N C}
    {sc : Scale C d (logD d) t R m N}

abbrev lag (d N : ℕ) (t : ℝ) := ticks (tick d N) (1/t^1013)
abbrev spanTicks (d N : ℕ) (t : ℝ) := ticks (tick d N) (1/t^880)

namespace LiveState

variable (x : LiveState S q z d n m N C)

abbrev parent := label z (old q x.E)
abbrev Pop := Cell z (old q x.E)
abbrev Group := GlobalPotential.Fiber x.parent
abbrev w := weights x.parent x.Q
abbrev startFront := QueryBatch.first (A := Space N x.Group) Sigma.fst ↥S
abbrev letters := RowProjection.read z x.E N
abbrev gridPoint : RateMachine.Rates d N (Return.survivors N m n) := ⟨x.rate,x.grid⟩

end LiveState

structure Experiment (x : LiveState S q z d n m N C) (Y : Rows q → Mask N)
    (sc : Scale C d (logD d) t R m N) (j : ℕ) where
  g : x.Pop → SegmentBudget.Base N
  s : Stage z (old q x.E) N
  K : Kernels N x.Group
  price : ∀ c, x.Group c → ℝ
  init : Initialized (onto z (old q x.E)) x.full (Return.source_pos (q := q))
    (x.grid.positive (by linarith only [sc.t6,sc.td])) Y (8800*d) g s K price
  T : Tree g (factor d) j s
  e : Recording d g x.w K (fun _ => 0) x.letters (t^290) (t^510)
    (theta d (logD d) m) (lag d N t) (beginAt g x.Group) x.startFront (lag d N t) T

namespace Experiment
variable (u : Experiment x Y sc j)

omit [Fintype Z] in
set_option maxRecDepth 16000 in
theorem prepare (x : LiveState S q z d n m N C)
    (sc : Scale C d (logD d) t R m N) (vc : RootEdges.VC Y (8800*d))
    (j : ℕ) : Nonempty (Experiment x Y sc j) := by
  have h₂ : (2:ℝ) ≤ d := by linarith only [sc.t6,sc.td]
  obtain ⟨g,s,K,p,h⟩ := GlobalWalk.setup z (old q x.E) x.full
    (Return.source_pos (q := q)) (x.grid.positive h₂) x.grid.hi vc
  have ht := sc.tp
  have ready := QueryWalk.initialized h (column (S := S) q) (pow_pos ht 290).le
    (pow_pos ht 510) (theta d (logD d) m)
  have mask (c : x.Pop) : (s c).μ.prob = Prefix.weight (productCoins x.rate) := by
    rw [h.mask]; rfl
  obtain ⟨T,_,_,⟨e⟩⟩ := GuidedBuild.build sc (fun _ => 0) (WindowClock.positive sc)
    (div_pos (mul_pos sc.dp sc.lp) sc.mp) ready h.rates mask j
  exact ⟨⟨g,s,K,p,h,T,e⟩⟩

omit [Fintype Z] in
set_option maxRecDepth 16000 in
theorem root : QueryControl.Ready x.w u.g u.s u.K (beginAt u.g x.Group)
    x.letters (t^290) (t^510) (theta d (logD d) m) x.startFront :=
  QueryWalk.initialized u.init (column (S := S) q) (pow_pos sc.tp 290).le
    (pow_pos sc.tp 510) _

omit [Fintype Z] in
set_option maxRecDepth 16000 in
theorem guided : Guided u.g (factor d) x.w u.K (fun _ => 0) x.letters
    (t^290) (t^510) (theta d (logD d) m) (scaleB d (logD d))
    (beginAt u.g x.Group) x.startFront (lag d N t) u.T :=
  u.e.guided sc u.root le_rfl (fun _ => le_rfl)

omit [Fintype Z] in
theorem start (c : x.Pop) : FinalCost.rates (u.s c).μ = x.rate := by
  rw [u.init.mask,FinalCost.rates_product]

omit [Fintype Z] in
theorem inhabited (x : LiveState S q z d n m N C) : Nonempty x.Pop := by
  by_contra h
  letI := not_nonempty_iff.mp h
  have := x.w.total
  simp at this

section TreeOps
variable {A : Type} [Fintype A] {D : A → Type} [∀ c, Fintype (D c)]
  [DecidableEq (Space N D)] {g : A → SegmentBudget.Base N} {s : States N D}
  (T : Tree g C j s)
abbrev atEnd := land T
abbrev atStop := elapsed T
abbrev atFlag (K : Kernels N D) (w : Law A) (δ : ℝ) :=
  flagged K w δ (beginAt g D) T
end TreeOps

abbrev st := atEnd u.T
abbrev Q (w : Word N j) := GlobalWalk.output x.Q (u.st w)
abbrev clock := atStop u.T
def flags := atFlag u.T u.K x.w (TransferScale.tol t)

def broken (w : Word N j) := RateMachine.failed x.gridPoint
  (RateMachine.read (by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td]))
    (Nat.cast_pos.mp sc.np) x.gridPoint w (u.clock w))

def bad (w : Word N j) : Bool := decide (u.broken w ∨ u.flags w)

omit [Fintype Z] in
set_option maxRecDepth 16000 in
theorem moment (hc : 2000000000 ≤ C) (hm : (m:ℝ) ≤ 2*(d:ℝ)^2) :
    History.Bound (UniformDriving.law (Nat.cast_pos.mp sc.np) j).prob
      (fun w i => signed (S := S) (u.Q w) i - signed x.Q i)
      (fun w => Finish.variance C d (logD d) m / 2 * tick d N * u.clock w)
      (gamma d (logD d)) := by
  have hist := QueryWalk.history sc (by linarith only [hc]) hm u.guided u.root
    (RateMachine.uniform (Nat.cast_pos.mp sc.np)) (fun _ => rfl)
  rw [RateMachine.uniform_law] at hist
  have eq : assemble x.w u.s = x.Q := assembled_start (onto z (old q x.E)) x.full u.init.rows
  rw [eq] at hist
  exact hist

end Experiment
end SampleCompression.PublicTree
end
