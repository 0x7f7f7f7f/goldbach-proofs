import Conjectures.SampleCompression.QuadraticBound.LiveTransition

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree.LiveState
open Finset Finish Potential Prefix Compactness Reduction Teaching RecordCount
open Return (Rows source old)
open PublicReset (posterior)
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {N d n m : ℕ}
    {z : Rows q → Z} {C t R : ℝ}
    {W U : Type} [Fintype W]
    (sc : Scale C d (logD d) t R m N)
    (x : LiveState S q z d n m N C)
    (hm : m ≤ n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)
    (hv : Menu.VCAtMost H d)

structure Landing (p : Law W) (s : W → U) (Q : W → Law (Rows q))
    (x : LiveState S q z d n m N C) (u : U) (t : ℝ) (a : Symbol d N t) where
  F : Finset ↥S
  j : ℕ
  left : ℕ
  success : Prop
  finalFlag : Bool
  rate : Fin N → ℝ
  grid : SurvivorSet.Grid d (Return.survivors N m n) rate
  count : F.card ≤ j
  spent : left ≤ x.rem
  stop : finalFlag = true → success → left = 0
  pos : ∀ w i, 0 < (Q w).prob i
  same : ∀ w, push (Q w).prob z = push x.Q.prob z
  pair : ∀ w, push (Q w).prob (fun i => (z i,old q x.E i)) =
    push x.Q.prob (fun i => (z i,old q x.E i))
  checked : Slot C d (logD d) (t^290) (t^880) m a
    ((x.rem - (left:ℝ))*tick d N)
    (TraceEntropy.cond (posterior p s Q u) (fun i => (z i,old q x.E i)) (old q F))
    j ((if finalFlag then (1:ℝ) else 0) - (if x.last then 1 else 0))

variable {p : Law W} {s : W → U} {Q : W → Law (Rows q)} {u : U}
    {a : Symbol d N t} {x}
    (y : Landing p s Q x u t a)

theorem Landing.account :
    Slot C d (logD d) (t^290) (t^880) m a
      ((x.rem - (y.left:ℝ))*tick d N)
      (TraceEntropy.cond (posterior p s Q u) z (old q (x.E ∪ y.F)) -
        TraceEntropy.cond x.Q z (old q x.E))
      y.j ((if y.finalFlag then (1:ℝ) else 0) - (if x.last then 1 else 0)) := by
  rw [exact_gain x.E y.F (PublicReset.marginal p s z y.same u)
    (PublicReset.marginal p s _ y.pair u)]
  exact y.checked

def Landing.state : LiveState S q z d n m N C where
  Q := posterior p s Q u
  E := x.E ∪ y.F
  rate := y.rate
  rem := y.left
  ok := y.success
  last := y.finalFlag
  last_done := y.stop
  remaining := y.spent.trans x.remaining
  grid := y.grid
  full := PublicReset.positive p s y.pos u
  preserved := (PublicReset.marginal p s z y.same u).trans x.preserved
  trace := (maintain sc x hm hn hv _ y.F y.count y.account).1
  credit := (maintain sc x hm hn hv _ y.F y.count y.account).2

end SampleCompression.PublicTree.LiveState
end
