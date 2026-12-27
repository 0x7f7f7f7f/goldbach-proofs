import Conjectures.SampleCompression.QuadraticBound.TrialDrift
import Conjectures.SampleCompression.QuadraticBound.TrialVisits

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
variable (u : Experiment x Y sc j)
  (r : Report x t (probability sc j))

omit [Fintype Z] in
private theorem badBound (hj : j ≤ spanTicks d N t)
    (hf : (∑ w, if u.flags w then (probability sc j).prob w else 0) ≤ 1/(d:ℝ)^8)
    (fail : (∑ w, if r.success w then 0 else (probability sc j).prob w) ≤
       (∑ w, if u.bad w then (probability sc j).prob w else 0) + 1/(d:ℝ)^8) :
    (∑ w, if r.success w then 0 else (probability sc j).prob w) ≤ 1/(d:ℝ)^6 := by
  apply fail.trans
  have union : (∑ w, if u.bad w then (probability sc j).prob w else 0) ≤
      1/(d:ℝ)^8 + 1/(d:ℝ)^8 := by
    apply le_trans _ (add_le_add (u.breaks hj) hf)
    rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have hp := (probability sc j).nonneg w
    change (if u.bad w then _ else _) ≤
      (if u.broken w then (probability sc j).prob w else 0) + _
    by_cases a : u.broken w <;> by_cases b : u.flags w <;> simp [bad,a,b,hp]
  apply (add_le_add_left union _).trans
  have hd := sc.dp
  have h3 : 3 ≤ (d:ℝ)^2 := by
    linarith only [le_self_pow₀ sc.d1 (show 2 ≠ 0 by decide),sc.t6,sc.td]
  field_simp
  linarith only [h3]

private theorem val_eq {P Q : Law (Rows q)} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i ∧ a i < 1) (hb : ∀ i, 0 < b i ∧ b i < 1)
    (h : P = Q) (he : a = b) :
    ObservedReset.valOf P z Y x.E ha = ObservedReset.valOf Q z Y x.E hb := by
  subst P a
  rfl

theorem estimates (hc : 2000000000 ≤ C) (hm : (m:ℝ) ≤ 2*(d:ℝ)^2)
    (hj : j ≤ spanTicks d N t) (spent : j ≤ x.rem)
    (same : r.Q = u.Q) (time : r.elapsed = u.clock)
    (rates : r.rate = fun w => (u.rateAt w).val)
    (good : ∀ w, r.success w → u.bad w = false)
    (fail : (∑ w, if r.success w then 0 else (probability sc j).prob w) ≤
       (∑ w, if u.bad w then (probability sc j).prob w else 0) + 1/(d:ℝ)^8) :
    r.Estimates Y sc := by
  obtain ⟨_,hf,price⟩ := u.accounts hc hj
  refine ⟨?_,price.trans (le_of_eq ?_),u.badBound r hj hf fail,?_⟩
  · rw [same,time]
    exact u.moment hc hm
  · refine sum_congr rfl fun w _ => congrArg ((probability sc j).prob w * ·) ?_
    exact val_eq (x := x) (Y := Y) _ _ (congrFun same.symm w) (congrFun rates.symm w)
  · rw [time,rates]
    exact u.visits spent r.success good

end Experiment
end SampleCompression.PublicTree
end
