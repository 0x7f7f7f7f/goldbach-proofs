import Conjectures.SampleCompression.QuadraticBound.RowLanding
import Conjectures.SampleCompression.QuadraticBound.RateLetter

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree
open Finset Potential Finish Compactness Reduction RecordCount
open RateMachine RateLetter UniformDriving GlobalWalk
open Return (Rows old)
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [DecidableEq Z] {N d n m j : ℕ}
    {z : Rows q → Z} {C t R : ℝ} {cuts : Finset ℕ} {I T : Type}

abbrev LayoutAt (d N n m j : ℕ) (t : ℝ) (cuts : Finset ℕ) (I : Type) :=
  Layout d N j (windows t (tick d N)) (Return.survivors N m n) cuts I

namespace Wire
variable (e : LayoutAt d N n m j t cuts I)
  (reject : Record d N (Return.survivors N m n) cuts → I → Bool)

def accept (w : Word N j) : Prop :=
  (e.packet w).flag = 0 ∧ e.lift reject false (e.send w) = false

theorem visible (w v : Word N j) (eq : e.send w = e.send v) :
    e.time w = e.time v ∧ (e.packet w).result.val = (e.packet v).result.val ∧
      accept e reject w = accept e reject v := by
  have ep := (e.decode_send w).symm.trans ((congrArg e.decode eq).trans (e.decode_send v))
  refine ⟨congrArg (fun a => a.time.val) ep,congrArg (fun a => a.result.val) ep,?_⟩
  rw [accept,accept,ep,eq]

theorem failures (p : Law (Word N j)) :
    (∑ w, if accept e reject w then 0 else p.prob w) ≤
      (∑ w, if e.flag w = 0 then 0 else p.prob w) +
        BinaryTrace.rejected p e.states e.mark reject := by
  rw [← e.rejected p,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have h := p.nonneg w
  simp only [accept,Layout.packet]
  by_cases h₁ : e.lift reject false (e.send w) = true
  · simp [h₁]; split <;> simp [h]
  · have h₂ := Bool.eq_false_iff.mpr h₁
    by_cases h₃ : e.flag w = 0
    · simp [h₂,h₃]
    · simp [h₂,h₃]; split <;> simp [h]

theorem exact_mark (w : Word N j) (k : I) (h : e.mark w = some k) :
    RowProjection.ExactAt e.states e.mark e.send (e.states w) k (e.send w) := by
  intro v
  rw [(e.hit_iff w (e.states w) k).mpr ⟨rfl,h⟩]
  exact e.hit_iff v _ _

theorem extra (w : Word N j) (k : I) (h : e.mark w = some k) :
    ∃ b a, e.send w = some (b,some a) := by
  rw [(e.hit_iff w (e.states w) k).mpr ⟨rfl,h⟩]
  exact ⟨_,_,rfl⟩

variable (x : LiveState S q z d n m N C)
    (st : Word N j → Stage z (old q x.E) N)
    {run : Word N j → Permanent.Run I (RowProjection.Joint z x.E N) T (List ↥S)}
    {cap : ℝ}

theorem report (sc : Scale C d (logD d) t R m N)
    (spent : j ≤ x.rem)
    (suitable : ∀ w, SharedSegment.Walk.suitable (st w))
    (marked : ∀ w k, e.mark w = some k → e.flag w = 0)
    (ordinary : ∀ w, e.mark w = none → e.flag w = 0 →
      e.time w = x.rem ∨ 1 ≤ 2*t^880*((e.time w:ℝ)*tick d N))
    (offer : RowProjection.Selected (law e.hn j) e.states e.mark x.Q st run
      (RowProjection.limit d m t) (t^290 / 68) cap) :
    ∃ r : Report x t (law e.hn j),
      r.Q = (fun w => output x.Q (st w)) ∧ r.elapsed = e.time ∧
      r.rate = (fun w => (read e.hd e.hn e.x w (e.time w)).val) ∧
      (∀ w, r.success w → e.flag w = 0) ∧
      (∑ w, if r.success w then 0 else (law e.hn j).prob w) ≤
        (∑ w, if e.flag w = 0 then 0 else (law e.hn j).prob w) + cap := by
  obtain ⟨bad,small,charges⟩ := RowProjection.admitted x sc offer e.send
    (exact_mark e) (extra e)
  obtain ⟨pos,keep,pair⟩ := RowProjection.fixed x st suitable
  have clean (w : Word N j) (ok : accept e bad w) : e.flag w = 0 := by
    cases h : e.mark w with
    | some k => exact marked w k h
    | none => simpa only [Layout.packet,h,Option.isSome_none,Bool.false_eq_true,
        if_false] using ok.1
  refine ⟨⟨e.send,_,e.time,(fun w => (e.packet w).result.val),accept e bad,
    fun w => (e.packet w).result.property,fun w => (e.bound w).trans spent,
    visible e bad,pos,keep,pair,?_⟩,rfl,rfl,rfl,clean,
    (failures e bad _).trans (add_le_add_right small _)⟩
  intro w
  cases hm : e.mark w with
  | some k =>
    haveI : Nonempty (Word N j) := ⟨w⟩
    apply charges w k (by unfold law; dsimp; positivity) hm
    intro ok
    have h := ok.2
    rw [e.lift_send,hm] at h
    exact h
  | none =>
    have h : ∃ b, e.send w = some (b,none) := by
      simp only [Layout.send,RateLetter.encode,Function.Embedding.coeFn_mk,Layout.packet,hm,
        Option.map_none]
      exact ⟨_,rfl⟩
    obtain ⟨b,hb⟩ := h
    rw [hb]
    by_cases ok : accept e bad w
    · rcases ordinary w hm (clean w ok) with last | slow
      · exact Admitted.finish b none (fun _ => last)
      · exact Admitted.ordinary b slow
    · exact Admitted.finish b none (fun h => (ok h).elim)

end Wire
end SampleCompression.PublicTree
end
