import Conjectures.SampleCompression.QuadraticBound.RowProjection
import Conjectures.SampleCompression.QuadraticBound.RawDraw

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RowProjection

open Finset Real Potential Compactness GlobalStep GlobalPotential
open GuardedWalk GlobalWalk BinaryTrace PublicReset PublicTree
open Return (Rows old)
open Reduction Finish RecordCount
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [DecidableEq Z] {z : Rows q → Z}
    {W U V I T : Type} [Fintype W] {d m n N : ℕ} {C t R : ℝ}

abbrev limit (d m : ℕ) (t : ℝ) := ⌊(t^290 + log 2) / theta d (logD d) m⌋₊

theorem score_cost (sc : Scale C d (logD d) t R m N) {value : ℝ} {F : Finset ↥S}
    (size : F.card ≤ limit d m t) (gain : t^290 / 68 ≤ value) :
    t^290 ≤ C * value ∧ (F.card:ℝ) * (d * logD d) ≤ 2 * t^290 * m := by
  have h : 0 ≤ value := le_trans (div_nonneg (pow_nonneg sc.tp.le _) (by norm_num)) gain
  have hc : 68 ≤ C := by linarith only [sc.constant]
  exact ⟨(by linarith only [gain,mul_le_mul_of_nonneg_right hc h]),sc.list_width size⟩

variable (x : LiveState S q z d n m N C)
    {p : Law W} {s : W → U} {mark : W → Option I} {cap : ℝ}

omit [Fintype W] in

theorem fixed (st : W → Stage z (old q x.E) N)
    (suitable : ∀ w, SharedSegment.Walk.suitable (st w)) :
    (∀ w i, 0 < (output x.Q (st w)).prob i) ∧
    (∀ w, push (output x.Q (st w)).prob z = push x.Q.prob z) ∧
    ∀ w, push (output x.Q (st w)).prob (fun i => (z i,old q x.E i)) =
      push x.Q.prob (fun i => (z i,old q x.E i)) :=
  ⟨fun w => assembled_positive (onto z (old q x.E)) x.full (suitable w),
    fun w => keep_old x.Q (st w),fun w => keep_pair x.Q (st w)⟩

def landing (sc : Scale C d (logD d) t R m N) (start : x.last = false)
    (st : W → Stage z (old q x.E) N)
    (suitable : ∀ w, SharedSegment.Walk.suitable (st w))
    (send : W → V) (v : V) (b : Base d N) (e : Extra d N t)
    (left : ℕ) (spent : left ≤ x.rem) (r : Fin N → ℝ)
    (grid : SurvivorSet.Grid d (Return.survivors N m n) r)
    (L : List ↥S) (len : L.length ≤ limit d m t)
    (gain : t^290 / 68 ≤ Teaching.TraceEntropy.cond
      (posterior p send (fun w => output x.Q (st w)) v)
      (fun i => (z i,old q x.E i)) (old q L.toFinset)) :
    LiveState.Landing p send (fun w => output x.Q (st w)) x v t (some (b,some e)) where
  F := L.toFinset
  j := L.toFinset.card
  left := left
  success := True
  finalFlag := false
  rate := r
  grid := grid
  count := le_rfl
  spent := spent
  stop := by simp
  pos := (fixed x st suitable).1
  same := (fixed x st suitable).2.1
  pair := (fixed x st suitable).2.2
  checked := by
    have h := score_cost sc ((List.toFinset_card_le L).trans len) gain
    have dur : 0 ≤ (x.rem - (left:ℝ))*tick d N :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr spent)) (by unfold tick; positivity)
    rw [start,sub_self]
    exact Slot.transfer b e dur h.1 h.2

theorem admitted (sc : Scale C d (logD d) t R m N)
    {st : W → Stage z (old q x.E) N}
    {run : W → Permanent.Run I (Joint z x.E N) T (List ↥S)}
    (offer : Selected p s mark x.Q st run (limit d m t) (t^290 / 68) cap)
    (send : W → Symbol d N t)
    (skeleton : ∀ w k, mark w = some k → ExactAt s mark send (s w) k (send w))
    (hasExtra : ∀ w k, mark w = some k → ∃ b e, send w = some (b,some e)) :
    ∃ reject : U → I → Bool, rejected p s mark reject ≤ cap ∧
      ∀ w k, 0 < p.prob w → mark w = some k → ∀ (elapsed : ℕ) (ok : Prop),
        (ok → reject (s w) k = false) →
        Admitted x t (posterior p send (fun y => output x.Q (st y)) (send w))
          elapsed ok (send w) := by
  obtain ⟨reject,choose,bad,_,selected⟩ := offer
  refine ⟨reject,bad,?_⟩
  intro w k hw hm elapsed ok h
  obtain ⟨b,e,he⟩ := hasExtra w k hm
  have eq := skeleton w k hm
  by_cases good : ok
  · obtain ⟨_,count,gain⟩ := selected send (s w) k (send w) eq
      (push_pos p.nonneg send hw) (h good)
    have cost := score_cost sc count gain
    generalize send w = a at he cost ⊢
    subst a
    exact Admitted.transfer b e _ cost.1 cost.2
  · rw [he]
    exact Admitted.finish b (some e) (fun hp => (good hp).elim)

end SampleCompression.RowProjection
end
