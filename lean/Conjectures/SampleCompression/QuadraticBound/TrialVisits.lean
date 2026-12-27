import Conjectures.SampleCompression.QuadraticBound.TrialCore

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree.Experiment

open Finset Finish Potential Prefix Compactness Reduction
open Return (Rows)
open SharedSegment GlobalStep QueryWalk UniformDriving
open scoped Classical

variable {N d n m j k : ℕ} {C t R : ℝ}
    {sc : Scale C d (logD d) t R m N}

section Tree

variable {A : Type} [Fintype A] {D : A → Type} [∀ c, Fintype (D c)]
    [DecidableEq (Space N D)] {g : A → SegmentBudget.Base N} {s : States N D}
    {B σ : ℝ} (T : QueryWalk.Tree g B j s)
    (hf : ∀ c, CoordinateWalk.follows d c T) (hd : 2 ≤ d)
    (x : RateMachine.Rates d N σ)
    (base : ∀ c, (g c).a = x.val) (init : ∀ c, FinalCost.rates (s c).μ = x.val)
    (hA : Nonempty A)

include hf base init hA

private theorem visits_tree (hn : 0 < N) (hj : j ≤ k)
    (ok : Word N j → Prop)
    (good : ∀ p, ok p → ¬RateMachine.failed x
      (RateMachine.read hd hn x p (atStop T p))) :
    Visits d ok (fun p => k - atStop T p)
      (fun p => (RateMachine.read hd hn x p (atStop T p)).val)
      k x.val (law hn j) := by
  obtain ⟨c⟩ := hA
  exact RateMachine.visits hd hn x c T (hf c) (base c) (init c) ok hj good

private theorem breaks_tree (sc : Scale C d (logD d) t R m N)
    (hj : j ≤ spanTicks d N t) :
    (∑ p, if RateMachine.failed x
      (RateMachine.read hd (Nat.cast_pos.mp sc.np) x p (atStop T p))
      then (law (Nat.cast_pos.mp sc.np) j).prob p else 0) ≤ 1/(d:ℝ)^8 := by
  obtain ⟨c⟩ := hA
  exact RateMachine.failed_bound hd (Nat.cast_pos.mp sc.np) x c T (hf c)
    (base c) (init c) sc hj

end Tree

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z]
    {z : Rows q → Z} {Y : Rows q → Mask N}
    {x : LiveState S q z d n m N C}
    (u : Experiment x Y sc j)

omit [Fintype Z] in
theorem visits (hj : j ≤ x.rem) (ok : Word N j → Prop)
    (good : ∀ p, ok p → u.bad p = false) :
    Visits d ok (fun p => x.rem - u.clock p)
      (fun p => (RateMachine.read
        (by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td]))
        (Nat.cast_pos.mp sc.np) x.gridPoint p (u.clock p)).val)
      x.rem x.rate (law (Nat.cast_pos.mp sc.np) j) := by
  refine visits_tree u.T u.e.rates
    (by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td]))
    x.gridPoint u.init.rates u.start (inhabited x) (Nat.cast_pos.mp sc.np) hj ok ?_
  intro p hp
  have h := good p hp
  rw [bad,decide_eq_false_iff_not] at h
  exact fun broken => h (Or.inl broken)

omit [Fintype Z] in
theorem breaks (hj : j ≤ spanTicks d N t) :
    (∑ p, if u.broken p then (law (Nat.cast_pos.mp sc.np) j).prob p else 0) ≤
      1/(d:ℝ)^8 :=
  breaks_tree u.T u.e.rates
    (by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td]))
    x.gridPoint u.init.rates u.start (inhabited x) sc hj

end SampleCompression.PublicTree.Experiment
end
