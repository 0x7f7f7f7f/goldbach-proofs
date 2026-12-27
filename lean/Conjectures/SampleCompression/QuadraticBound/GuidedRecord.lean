import Conjectures.SampleCompression.QuadraticBound.GuidedBuild

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GuidedBuild

open Finset Real Potential SegmentBudget Prefix LeafAncestry SharedSegment
  QueryBatch QueryControl GlobalStep GlobalQueries QueryWalk QueryScale
  WalkHistory PublicTree Teaching.TraceEntropy
open scoped Classical

variable {n m lag left : ℕ} {Z Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {s : States n H} {a b θ d : ℝ}
  {K : Kernels n H} {P : Fronts n H}
  {u v : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}
  {T : Tree g (factor d) m s}

def boundary (lag left : ℕ) : ℕ → ℕ
  | 0 => left
  | k+1 => boundary lag (advance lag left) k + 1

theorem boundary_bounds (hl : left ≤ lag) (k : ℕ) :
    k ≤ boundary lag left k ∧ boundary lag left k ≤ k + lag := by
  induction k generalizing left with
  | zero => simpa [boundary] using hl
  | succ k ih =>
    have he := ih (left := advance lag left) (by unfold advance; split <;> omega)
    rw [boundary]
    omega

theorem window_end (hp : 0 < lag) (hl : left ≤ lag) (k : ℕ) :
    ∃ q, boundary lag left k = left + q * lag ∧
      (k = 0 ∨ boundary lag left k < k + lag) := by
  induction k generalizing left with
  | zero => exact ⟨0,by simp [boundary],.inl rfl⟩
  | succ k ih =>
    have h₁ : advance lag left < lag := by unfold advance; split <;> omega
    obtain ⟨q,hq,hk⟩ := ih h₁.le
    have hv : boundary lag (advance lag left) k < k + lag := by
      rcases hk with rfl|e
      · rw [boundary]; omega
      · exact e
    rw [boundary]
    by_cases ha : left = 0
    · refine ⟨q+1,?_,.inr (by omega)⟩
      rw [Nat.add_mul,one_mul,hq,advance,ite_eq_left ha]
      omega
    · refine ⟨q,?_,.inr (by omega)⟩
      rw [hq,advance,ite_eq_right ha]
      omega

namespace Recording

def final : {m : ℕ} → {s : States n H} → {P : Fronts n H} →
    {u : Frontier (Space n H) Y} → {left : ℕ} → {T : Tree g (factor d) m s} →
    Recording d g w K rank read a b θ lag P u left T → Paths n m →
      Frontier (Space n H) Y
  | _, _, _, _, _, _, .stop v _ _, _ => v
  | _, _, _, _, _, _, .node _ _ _ _ _ _ _ up down, p =>
    if (p 0).2 then final (up (p 0).1) (fun i => p i.succ)
    else final (down (p 0).1) (fun i => p i.succ)

def seen : {m : ℕ} → {s : States n H} → {P : Fronts n H} →
    {u : Frontier (Space n H) Y} → {left : ℕ} → {T : Tree g (factor d) m s} →
    Recording d g w K rank read a b θ lag P u left T → Paths n m → ℕ →
      States n H × Frontier (Space n H) Y
  | _, s, _, _, _, _, .stop v _ _, _, _ => (s,v)
  | _, s, _, _, _, _, .node v _ _ _ _ _ _ _ _, _, 0 => (s,v)
  | _, _, _, _, _, _, .node _ _ _ _ _ _ _ up down, p, k+1 =>
    if (p 0).2 then seen (up (p 0).1) (fun i => p i.succ) k
    else seen (down (p 0).1) (fun i => p i.succ) k

def firstHit : {m : ℕ} → {s : States n H} → {P : Fronts n H} →
    {u : Frontier (Space n H) Y} → {left : ℕ} → {T : Tree g (factor d) m s} →
    Recording d g w K rank read a b θ lag P u left T → Paths n m → ℕ
  | m, s, _, _, _, _, .stop v _ _, _ => if reached w s a v then 0 else m+1
  | _, s, _, _, _, _, .node v _ _ _ _ _ _ up down, p =>
    if reached w s a v then 0 else
      (if (p 0).2 then firstHit (up (p 0).1) (fun i => p i.succ)
       else firstHit (down (p 0).1) (fun i => p i.succ)) + 1

variable (e : Recording d g w K rank read a b θ lag P u left T)
  (r : Ready w g s K P read a b θ u) (p : Paths n m)

theorem endpoint : e.seen p (elapsed T p) = (land T p,e.final p) := by
  induction e with
  | stop => rfl
  | node _ _ _ _ _ _ _ _ _ up down =>
    simp only [elapsed,seen,land,final]
    split
    · exact up _ _
    · exact down _ _

theorem final_ready (r : Ready w g s K P read a b θ u) :
    ∃ Q, Ready w g (land T p) K Q read a b θ (e.final p) := by
  induction e with
  | stop v batch => exact ⟨_,r.settled batch⟩
  | node _ F batch _ _ _ _ _ _ up down =>
    simp only [land,final]
    split
    · exact up _ _ (Ready.move F _ true (r.settled batch))
    · exact down _ _ (Ready.move F _ false (r.settled batch))

theorem immediate (h : reached w s a u) : e.firstHit p = 0 := by
  cases e with
  | stop v batch =>
    rw [firstHit,ite_eq_left]
    cases batch with
    | early => exact h
    | quiet low => exact (h.not_gt low).elim
    | query low => exact (h.not_gt low).elim
  | node v _ batch =>
    rw [firstHit,ite_eq_left]
    cases batch with
    | early => exact h
    | quiet low => exact (h.not_gt low).elim
    | query low => exact (h.not_gt low).elim

private lemma child_hit (F : Frames g Unit (factor d) s) (v : Frontier (Space n H) Y)
    (rv : Ready w g s K P read a b θ v) (high : reached w s a v)
    (i : Fin n) (side : Bool) :
    reached w (moveAll (install F v) i side) a (freeze F K v i side) :=
  high.trans_eq (no_loss w F rv.batch i side)

theorem stopping (r : Ready w g s K P read a b θ u) :
    elapsed T p = min m (boundary lag left (e.firstHit p)) := by
  induction e with
  | @stop m left s P u v batch done =>
    simp only [elapsed,firstHit]
    split
    · rw [boundary]
      rcases done with h|h
      · simp [h]
      · simp [h.1]
    · next hv =>
      rcases done with h|h
      · simp [h]
      · exact (hv h.2).elim
  | @node m left s P u v F plus minus batch go rates common rule up down ihp ihm =>
    have rv := r.settled batch
    have ep := ihp (p 0).1 (fun j => p j.succ) (Ready.move F (p 0).1 true rv)
    have em := ihm (p 0).1 (fun j => p j.succ) (Ready.move F (p 0).1 false rv)
    simp only [elapsed,firstHit]
    by_cases hv : reached w s a v
    · rw [ite_eq_left hv,boundary]
      rw [immediate _ _ (child_hit F v rv hv _ true),boundary] at ep
      rw [immediate _ _ (child_hit F v rv hv _ false),boundary] at em
      have hp := go hv
      have he : advance lag left = left-1 := by rw [advance,ite_eq_right hp.ne']
      rw [he] at ep em
      split
      · exact (congrArg Nat.succ ep).trans (by omega)
      · exact (congrArg Nat.succ em).trans (by omega)
    · rw [ite_eq_right hv,boundary]
      split
      · exact (congrArg Nat.succ ep).trans (by omega)
      · exact (congrArg Nat.succ em).trans (by omega)

theorem first_iff (r : Ready w g s K P read a b θ u) (k : ℕ) (hk : k ≤ m) :
    reached w (e.seen p k).1 a (e.seen p k).2 ↔ e.firstHit p ≤ k := by
  induction e generalizing k with
  | stop =>
    rw [seen,firstHit]
    split <;> simp_all only [true_iff,false_iff]
    all_goals omega
  | @node m left s P u v F plus minus batch go rates common rule up down ihp ihm =>
    cases k with
    | zero =>
      rw [seen,firstHit]
      by_cases hv : reached w s a v <;> simp [hv]
    | succ k =>
      have rv := r.settled batch
      have ep := ihp (p 0).1 (fun j => p j.succ) (Ready.move F (p 0).1 true rv) k (by omega)
      have em := ihm (p 0).1 (fun j => p j.succ) (Ready.move F (p 0).1 false rv) k (by omega)
      rw [seen,firstHit]
      by_cases hv : reached w s a v
      · rw [ite_eq_left hv]
        rw [immediate _ _ (child_hit F v rv hv _ true)] at ep
        rw [immediate _ _ (child_hit F v rv hv _ false)] at em
        split
        · exact ep.trans (by simp)
        · exact em.trans (by simp)
      · rw [ite_eq_right hv]
        split
        · exact ep.trans (Nat.succ_le_succ_iff.symm)
        · exact em.trans (Nat.succ_le_succ_iff.symm)

theorem final_hit (r : Ready w g s K P read a b θ u) :
    reached w (land T p) a (e.final p) ↔ e.firstHit p ≤ elapsed T p := by
  have hh := e.first_iff p r (elapsed T p) (elapsed_le T p)
  rw [e.endpoint] at hh
  exact hh

theorem final_cases (r : Ready w g s K P read a b θ u) (hl : left ≤ lag) :
    (reached w (land T p) a (e.final p) ∧ e.firstHit p ≤ elapsed T p ∧
      elapsed T p ≤ e.firstHit p + lag) ∨
    (¬reached w (land T p) a (e.final p) ∧ elapsed T p = m ∧ m < e.firstHit p) := by
  have hh := e.stopping p r
  obtain ⟨lo,hi⟩ := boundary_bounds hl (e.firstHit p)
  rw [e.final_hit p r]
  omega

theorem duration (e : Recording d g w K rank read a b θ lag P u lag T)
    (r : Ready w g s K P read a b θ u) (hp : 0 < lag) :
    elapsed T p = m ∨
      (reached w (land T p) a (e.final p) ∧ 0 < elapsed T p ∧ lag ∣ elapsed T p) := by
  obtain ⟨q,he,_⟩ := window_end hp (le_refl lag) (e.firstHit p)
  have hs := e.stopping p r
  rw [he] at hs
  rcases e.final_cases p r le_rfl with ⟨ha,_⟩ | ⟨_,ha,_⟩
  · rcases le_total m (lag + q*lag) with hu|hu
    · exact .inl (hs.trans (min_eq_left hu))
    · rw [min_eq_right hu] at hs
      refine .inr ⟨ha,by omega,?_⟩
      rw [hs]
      exact dvd_add (dvd_refl _) (dvd_mul_left _ _)
  · exact .inl ha

end Recording
end SampleCompression.GuidedBuild
end
