import Conjectures.SampleCompression.QuadraticBound.TrialCore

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

namespace Experiment
open SharedSegment.Walk
section Abstract
variable {A : Type} [Fintype A] {D : A → Type} [∀ c, Fintype (D c)]
  [DecidableEq (Space N D)] {g : A → SegmentBudget.Base N} {s : States N D}
  (T : Tree g C j s)

theorem rose {f : States N D → Prop} (h : T.always f) (w : Word N j) :
    f (atEnd T w) := land_always T h w

theorem average (hn : 0 < N) (f : States N D → ℝ) :
    ∑ p, (UniformDriving.law hn j).prob p * f (atEnd T p) =
      T.finish (RateMachine.uniform hn) f := by
  rw [← RateMachine.uniform_law]
  exact realization _ T f

theorem countFlags (hn : 0 < N) (K : Kernels N D) (w : Law A) (δ : ℝ) :
    ∑ p, (if atFlag T K w δ p then (UniformDriving.law hn j).prob p else 0) =
      SharedCost.hit K w (RateMachine.uniform hn) δ (beginAt g D) T := by
  rw [← RateMachine.uniform_law, ← flag_probability]
  exact sum_congr rfl fun p _ => by simp only [atFlag,mul_ite,mul_one,mul_zero]

theorem finalMask (hd : 2 ≤ d) (hn : 0 < N) {σ : ℝ} (v : RateMachine.Rates d N σ)
    (c : A) (hf : CoordinateWalk.follows d c T)
    (base : (g c).a = v.val) (init : FinalCost.rates (s c).μ = v.val)
    (p : FinalCost.ProductLaw (s c).μ) (w : Word N j) :
    RateMachine.product hd (RateMachine.read hd hn v w (atStop T w)) = (atEnd T w c).μ :=
  RateMachine.product_end hd hn v c T hf base init p w

end Abstract

variable (u : Experiment x Y sc j)
abbrev probability (sc : Scale C d (logD d) t R m N) (j : ℕ) :=
  UniformDriving.law (Nat.cast_pos.mp sc.np) j

abbrev rateAt (w : Word N j) := RateMachine.read
  (by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td]))
    (Nat.cast_pos.mp sc.np) x.gridPoint w (u.clock w)

abbrev vEnd (w : Word N j) :=
  ObservedReset.valOf (u.Q w) z Y x.E
    ((u.rateAt w).property.positive (by linarith only [sc.t6,sc.td]))

omit [Fintype Z] in
theorem mask (c : x.Pop) (w : Word N j) :
    RateMachine.product (by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td]))
      (u.rateAt w) = (u.st w c).μ :=
  finalMask u.T _ _ x.gridPoint c (u.e.rates c) (u.init.rates c)
    (u.start c) (u.init.initial_suitable.2.1 c) w

section Physical
variable [DecidableEq (Space N x.Group)] {g : x.Pop → SegmentBudget.Base N}
    {s : Stage z (old q x.E) N} {K : Kernels N x.Group} {p : ∀ c, x.Group c → ℝ}
    {T : Tree g (factor d) j s}

set_option maxRecDepth 16000 in
private def priceAt (sc : Scale C d (logD d) t R m N)
    (init : Initialized (onto z (old q x.E)) x.full (Return.source_pos (q := q))
      (x.grid.positive (by linarith only [sc.t6,sc.td])) Y (8800*d) g s K p)
    (sched : Guided g (factor d) x.w K (fun _ => 0) x.letters
      (t^290) (t^510) (theta d (logD d) m) (scaleB d (logD d))
      (beginAt g x.Group) x.startFront (lag d N t) T)
    (r : QueryControl.Ready x.w g s K (beginAt g x.Group)
      x.letters (t^290) (t^510) (theta d (logD d) m) x.startFront)
    (c : x.Pop) :=
  let pr := QueryWalk.costs sched r
  GlobalWalk.segment init (α := RateMachine.uniform (Nat.cast_pos.mp sc.np))
    (fun _ => rfl) pr.1 pr.2.1 (pow_pos sc.tp 510) (SegmentScale.params sc)
    (by unfold GuidedBuild.factor; positivity) pr.2.2 (pow_pos sc.tp 290).le c

end Physical

set_option maxRecDepth 16000 in
theorem accounts (hc : 2000000000 ≤ C) (hj : j ≤ spanTicks d N t) :
    (∀ w, suitable (u.st w)) ∧
    (∑ w, if u.flags w then (probability sc j).prob w else 0) ≤ 1/(d:ℝ)^8 ∧
    ObservedReset.valOf x.Q z Y x.E (x.grid.positive (by linarith only [sc.t6,sc.td])) -
      fee C d (logD d) t N ≤ ∑ w, (probability sc j).prob w * u.vEnd w := by
  let c := Classical.choice (inhabited x)
  have hn := Nat.cast_pos.mp sc.np
  obtain ⟨valid,_,hit,price⟩ := priceAt sc u.init u.guided u.root c
  refine ⟨fun w => (rose u.T valid w).2,?_,?_⟩
  · have ht := sc.tp
    exact (countFlags u.T hn u.K x.w (TransferScale.tol t)).trans_le
      ((hit _ (by unfold TransferScale.tol; positivity)).trans (SegmentScale.flag sc hj))
  · have hd := SegmentScale.drift sc hc hj (le_refl (lag d N t))
    apply (sub_le_sub_left hd _).trans
    apply price.trans
    rw [← average u.T hn]
    apply le_of_eq
    refine sum_congr rfl fun w _ => ?_
    rw [← u.mask c w]
    rfl

end Experiment
end SampleCompression.PublicTree
end
