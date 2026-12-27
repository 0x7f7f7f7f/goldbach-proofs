import Conjectures.SampleCompression.QuadraticBound.GuidedRecord
import Conjectures.SampleCompression.QuadraticBound.PhysicalMachine

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GuidedBuild.Recording

open Finset Real Potential SegmentBudget Prefix LeafAncestry SharedSegment
  QueryBatch QueryControl GlobalStep GlobalQueries QueryWalk QueryScale
  WalkHistory PublicTree Teaching.TraceEntropy UniformDriving PhysicalMachine
open scoped Classical

variable {n m lag left : ℕ} {Z Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {s : States n H} {a b θ d : ℝ}
  {K : Kernels n H} {P : Fronts n H}
  {u v : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}
  {T : Tree g (factor d) m s}

variable (e : Recording d g w K rank read a b θ lag P u left T) (p : Paths n m)

theorem physical (j : ℕ) : (e.seen p j).1 = level T p j := by
  induction e generalizing j with
  | stop => rfl
  | node _ _ _ _ _ _ _ _ _ up down =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [seen,level]
      split
      · exact up _ _ _
      · exact down _ _ _

theorem prefix_known {j : ℕ} {q : Paths n m}
    (h : ∀ i : Fin m, i.val < j → p i = q i) :
    e.seen p j = e.seen q j := by
  induction e generalizing j with
  | stop => rfl
  | @node m left s P u v F plus minus batch go rates common rule _ _ up down =>
    cases j with
    | zero => rfl
    | succ j =>
      have h₀ := h 0 (Nat.zero_lt_succ _)
      have ht (i : Fin m) (hi : i.val < j) : p i.succ = q i.succ :=
        h _ (Nat.succ_lt_succ hi)
      rw [seen,seen,h₀]
      split
      · exact up _ _ ht
      · exact down _ _ ht

def off (j : ℕ) (x : Space n H) :=
  (e.seen p j).2.act ((e.seen p j).2.f x) ≠ true

theorem cap_off (j : ℕ) (x : Space n H)
    (h : reached w (e.seen p j).1 a (e.seen p j).2) : e.off p j x := by
  unfold off
  induction e generalizing j with
  | stop v batch =>
    rcases batch.criterion with ⟨_,hf⟩|⟨hl,_⟩
    · exact fun hx => Bool.false_ne_true ((hf _).symm.trans hx)
    · exact (h.not_gt hl).elim
  | node v _ batch _ _ _ _ _ _ up down =>
    cases j with
    | zero =>
      rcases batch.criterion with ⟨_,hf⟩|⟨hl,_⟩
      · exact fun hx => Bool.false_ne_true ((hf _).symm.trans hx)
      · exact (h.not_gt hl).elim
    | succ j =>
      rw [seen] at h ⊢
      split
      · next he => rw [ite_eq_left he] at h; exact up _ _ j h
      · next he => rw [ite_eq_right he] at h; exact down _ _ j h

theorem ended : elapsed T p = m ∨ reached w (land T p) a (e.final p) := by
  induction e with
  | stop _ _ done =>
    rcases done with h|h
    · exact .inl h.symm
    · exact .inr h.2
  | node _ _ _ _ _ _ _ _ _ up down =>
    simp only [elapsed,land,final]
    split
    · exact (up _ _).imp (congrArg Nat.succ) id
    · exact (down _ _).imp (congrArg Nat.succ) id

theorem exit_exists (x : Space n H) : ∃ j : ℕ, j = m ∨ e.off p j x :=
  ⟨m,.inl rfl⟩

def exitTick (x : Space n H) := Nat.find (e.exit_exists p x)

theorem exit_spec (x : Space n H) :
    e.exitTick p x = m ∨ e.off p (e.exitTick p x) x :=
  Nat.find_spec (e.exit_exists p x)

theorem exit_min (x : Space n H) {j : ℕ} (h : j = m ∨ e.off p j x) :
    e.exitTick p x ≤ j :=
  Nat.find_min' (e.exit_exists p x) h

theorem exit_le (x : Space n H) : e.exitTick p x ≤ elapsed T p := by
  apply e.exit_min
  apply (e.ended p).imp id
  intro h
  apply e.cap_off
  rw [e.endpoint]
  exact h

theorem active (x : Space n H) {j : ℕ} (hj : j < e.exitTick p x) :
    (e.seen p j).2.act ((e.seen p j).2.f x) = true := by
  by_contra h
  exact hj.not_ge (e.exit_min p x (.inr h))

def reasonAt (j : ℕ) (x : Space n H) : FirstWindow.Reason :=
  if reached w (e.seen p j).1 a (e.seen p j).2 ∨ ¬e.off p j x then .live
  else if b ≤ info (mix w (e.seen p j).1) Sigma.fst (e.seen p j).2.f x then .saturated
  else .exceptional

def why (x : Space n H) := e.reasonAt p (e.exitTick p x) x

theorem live (r : Ready w g s K P read a b θ u) (x : Space n H)
    (hw : e.why p x = .live) :
    e.exitTick p x = m ∨ e.firstHit p = e.exitTick p x := by
  rcases e.exit_spec p x with h|h
  · exact .inl h
  right
  have hi : reached w (e.seen p (e.exitTick p x)).1 a (e.seen p (e.exitTick p x)).2 := by
    by_contra hn
    unfold why reasonAt at hw
    rw [ite_eq_right (not_or.mpr ⟨hn,not_not.mpr h⟩)] at hw
    split at hw <;> cases hw
  have hj := (e.exit_le p x).trans (elapsed_le T p)
  have hk := (e.first_iff p r _ hj).mp hi
  exact le_antisymm hk (e.exit_min p x (.inr (e.cap_off p _ x
    ((e.first_iff p r _ (hk.trans hj)).mpr le_rfl))))

theorem known {hn : 0 < n} {j : ℕ} {q : Paths n m} (h : past hn j p = past hn j q)
    (x : Space n H) (hx : e.exitTick p x ≤ j) :
    e.exitTick p x = e.exitTick q x ∧ e.why p x = e.why q x := by
  have he (l : ℕ) (hl : l ≤ j) : e.seen p l = e.seen q l := by
    apply e.prefix_known
    intro i hi
    simpa only [past,ite_eq_left (hi.trans_le hl)] using congrFun h i
  have ho (l : ℕ) (hl : l ≤ j) : e.off p l x ↔ e.off q l x := by
    unfold off
    rw [he l hl]
  have hq := e.exit_min q x ((e.exit_spec p x).imp id (ho _ hx).mp)
  have hp := e.exit_min p x ((e.exit_spec q x).imp id (ho _ (hq.trans hx)).mpr)
  have hh := le_antisymm hp hq
  refine ⟨hh,?_⟩
  unfold why reasonAt
  rw [← hh,ho _ hx,he _ hx]

theorem off_zero (r : Ready w g s K P read a b θ u) (x : Space n H)
    (h : u.act (u.f x) ≠ true) : e.off p 0 x := by
  cases e with
  | stop _ batch => exact fun hx => h (batch.no_return r.supported r.batch x hx)
  | node _ _ batch => exact fun hx => h (batch.no_return r.supported r.batch x hx)

theorem still (r : Ready w g s K P read a b θ u) (x : Space n H)
    {k j : ℕ} (ho : e.off p k x) (hj : k ≤ j) :
    (mix w (land T p)).prob x = (mix w (level T p j)).prob x := by
  induction e generalizing k j with
  | stop => rfl
  | @node m left s P u v F plus minus batch go rates common rule up down ihp ihm =>
    have rv := r.settled batch
    cases k with
    | zero =>
      have hv : v.act (v.f x) ≠ true := ho
      have hn (i : Fin n) (side : Bool) :
          (freeze F K v i side).act (v.f x) ≠ true := by
        intro hx
        exact hv (((freeze_iff F (K := K) i side rv.batch.cert.parents x.1 x.2).mp hx).1)
      let i := (p 0).1
      let q : Paths n m := fun t => p t.succ
      have rp := Ready.move F i true rv
      have rm := Ready.move F i false rv
      have hp (l : ℕ) := ihp i q rp ((up i).off_zero q rp x (hn i true)) (Nat.zero_le l)
      have hm (l : ℕ) := ihm i q rm ((down i).off_zero q rm x (hn i false)) (Nat.zero_le l)
      cases j with
      | zero =>
        simp only [land,level_zero]
        split
        · exact (hp 0).trans (by rw [level_zero]; exact fixed_one w F v i true x hv)
        · exact (hm 0).trans (by rw [level_zero]; exact fixed_one w F v i false x hv)
      | succ j =>
        simp only [land,level]
        split
        · exact hp j
        · exact hm j
    | succ k =>
      cases j with
      | zero => exact (Nat.not_succ_le_zero _ hj).elim
      | succ j =>
        unfold off at ho
        rw [seen] at ho
        simp only [land,level]
        split
        · next he =>
          rw [ite_eq_left he] at ho
          exact ihp _ _ (Ready.move F _ true rv) ho (Nat.le_of_succ_le_succ hj)
        · next he =>
          rw [ite_eq_right he] at ho
          exact ihm _ _ (Ready.move F _ false rv) ho (Nat.le_of_succ_le_succ hj)

theorem fixed (r : Ready w g s K P read a b θ u) (x : Space n H)
    {j : ℕ} (hj : e.exitTick p x ≤ j) :
    (mix w (land T p)).prob x = (mix w (level T p j)).prob x := by
  rcases e.exit_spec p x with h|h
  · rw [level_stopped T p ((elapsed_le T p).trans (h ▸ hj))]
  · exact e.still p r x h hj

theorem at_origin (r : Ready w g s K P read a b θ u) (hh : e.firstHit p = 0) :
    (∀ x, e.exitTick p x = 0 ∧ e.why p x = .live) ∧
      (∀ j, (mix w (level T p j)).prob = (mix w s).prob) := by
  have cap := (e.first_iff p r 0 (Nat.zero_le _)).mpr hh.le
  have h₀ (x : Space n H) : e.exitTick p x = 0 :=
    Nat.eq_zero_of_le_zero (e.exit_min p x (.inr (e.cap_off p 0 x cap)))
  refine ⟨fun x => ⟨h₀ x,?_⟩,fun j => funext fun x => ?_⟩
  · unfold why reasonAt
    rw [h₀,ite_eq_left (.inl cap)]
  · rw [← e.fixed p r x ((h₀ x).trans_le (Nat.zero_le j)),e.fixed p r x (h₀ x).le,level_zero]

end SampleCompression.GuidedBuild.Recording
end
