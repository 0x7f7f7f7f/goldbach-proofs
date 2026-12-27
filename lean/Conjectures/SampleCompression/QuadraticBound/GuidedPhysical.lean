import Conjectures.SampleCompression.QuadraticBound.GuidedExit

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

open LeafMove
open SurvivorSet (read_rate)
open Transcript (parent_info)

def ledger : {m : ℕ} → {s : States n H} → {P : Fronts n H} →
    {u : Frontier (Space n H) Y} → {left : ℕ} → {T : Tree g (factor d) m s} →
    Recording d g w K rank read a b θ lag P u left T → Paths n m → Fronts n H
  | _, _, P, _, _, _, .stop _ _ _, _ => P
  | _, _, _, _, _, _, .node _ _ _ _ _ _ _ up down, p =>
    if (p 0).2 then ledger (up (p 0).1) (fun i => p i.succ)
    else ledger (down (p 0).1) (fun i => p i.succ)

theorem low_ledger {δ : ℝ} (h : ¬ WalkHistory.flagged K w δ P T p) :
    SharedCost.marked w (e.ledger p) (land T p) < δ := by
  induction e with
  | stop =>
    simp only [WalkHistory.flagged] at h
    exact lt_of_not_ge h
  | node _ _ _ _ _ _ _ _ _ up down =>
    simp only [WalkHistory.flagged] at h
    have hf := (not_or.mp h).2
    simp only [land,ledger]
    split
    · next he => rw [ite_eq_left he] at hf; exact up _ _ hf
    · next he => rw [ite_eq_right he] at hf; exact down _ _ hf

omit [DecidableEq Z] in

lemma recover (F : Frames g Unit (factor d) s) (v : Frontier (Space n H) Y)
    (i : Fin n) (side : Bool) (c : Z) :
    (QueryControl.after F K P v i side c).rates =
      FinalCost.rates (moveAll (install F v) i side c).μ := by
  cases side
  · have h := read_rate ((install F v c).step i).new_mask.2
    rw [sub_eq_add_neg] at h
    exact h.symm
  · exact (read_rate ((install F v c).step i).new_mask.1).symm

theorem ratio (r : Ready w g s K P read a b θ u)
    (hρ : ∀ c, (P c).rates = FinalCost.rates (s c).μ)
    (x : Space n H) {j : ℕ} (hj : j < e.exitTick p x) :
    ¬ crosses (atoms (level T p j x.1) x.2)
      (ref (g x.1) (K x.1) (FinalCost.rates (level T p j x.1).μ) x.2) := by
  have ha := e.active p x hj
  clear hj
  induction e generalizing j with
  | stop _ batch =>
    simp only [level,← hρ]
    exact (r.settled batch).ratios x.1 x.2 ha
  | node v F batch _ _ _ _ _ _ up down =>
    have rv := r.settled batch
    cases j with
    | zero =>
      simp only [level,← hρ]
      exact rv.ratios x.1 x.2 ha
    | succ j =>
      rw [seen] at ha
      simp only [level]
      split
      · next he =>
        rw [ite_eq_left he] at ha
        exact up _ _ (Ready.move F _ true rv) (recover F v _ true) ha
      · next he =>
        rw [ite_eq_right he] at ha
        exact down _ _ (Ready.move F _ false rv) (recover F v _ false) ha

lemma refine_info (r : Ready w g s K P read a b θ u)
    (batch : Batch rank (mix w s) Sigma.fst read a b θ u v) (x : Space n H) :
    info (mix w s) Sigma.fst u.f x ≤ info (mix w s) Sigma.fst v.f x := by
  rw [parent_info _ r.supported r.batch.cert.parents,
      parent_info _ r.supported (r.settled batch).batch.cert.parents]
  exact sub_le_sub_left (log_le_log (push_pos (mix w s).nonneg _ (r.supported _))
    (fiber_mono _ _ _ batch.refine _)) _

lemma stable_info (r : Ready w g s K P read a b θ v)
    (F : Frames g Unit (factor d) s) (i : Fin n) (side : Bool) (x : Space n H) :
    info (mix w s) Sigma.fst v.f x =
    info (mix w (moveAll (install F v) i side)) Sigma.fst (freeze F K v i side).f x :=
  r.batch.cert.unchanged r.supported (Ready.move F i side r).supported (leaves w F v i side) x

theorem from_start (r : Ready w g s K P read a b θ u) (x : Space n H) :
    ((P x.1).paid x.2 → (e.ledger p x.1).paid x.2) ∧
    info (mix w s) Sigma.fst u.f x ≤ info (mix w (land T p)) Sigma.fst (e.final p).f x := by
  induction e with
  | stop _ batch => exact ⟨id,refine_info r batch x⟩
  | node v F batch _ _ _ _ _ _ up down =>
    have rv := r.settled batch
    simp only [ledger,land,final]
    split
    · obtain ⟨hp,hi⟩ := up (p 0).1 (fun i => p i.succ) (Ready.move F _ true rv)
      exact ⟨fun h => hp (.inl h),(refine_info r batch x).trans
        ((stable_info rv F _ true x).trans_le hi)⟩
    · obtain ⟨hp,hi⟩ := down (p 0).1 (fun i => p i.succ) (Ready.move F _ false rv)
      exact ⟨fun h => hp (.inl h),(refine_info r batch x).trans
        ((stable_info rv F _ false x).trans_le hi)⟩

theorem from_seen (r : Ready w g s K P read a b θ u) (x : Space n H) (j : ℕ) :
    ∃ Q : Fronts n H, Ready w g (e.seen p j).1 K Q read a b θ (e.seen p j).2 ∧
    ((Q x.1).paid x.2 → (e.ledger p x.1).paid x.2) ∧
    info (mix w (e.seen p j).1) Sigma.fst (e.seen p j).2.f x ≤
      info (mix w (land T p)) Sigma.fst (e.final p).f x := by
  induction e generalizing j with
  | stop _ batch => exact ⟨_,r.settled batch,id,le_rfl⟩
  | @node m left s P u v F plus minus batch go rates common rule up down ihp ihm =>
    have rv := r.settled batch
    let i := (p 0).1
    let q : Paths n m := fun t => p t.succ
    cases j with
    | zero =>
      refine ⟨P,rv,?_⟩
      simp only [seen,ledger,land,final]
      split
      · obtain ⟨hp,hi⟩ := (up i).from_start q (Ready.move F _ true rv) x
        exact ⟨fun h => hp (.inl h),(stable_info rv F _ true x).trans_le hi⟩
      · obtain ⟨hp,hi⟩ := (down i).from_start q (Ready.move F _ false rv) x
        exact ⟨fun h => hp (.inl h),(stable_info rv F _ false x).trans_le hi⟩
    | succ j =>
      simp only [seen,ledger,land,final]
      split
      · exact ihp i q (Ready.move F i true rv) j
      · exact ihm i q (Ready.move F i false rv) j

theorem saturation (r : Ready w g s K P read a b θ u)
    (x : Space n H) (hw : e.why p x = .saturated) :
    b ≤ info (mix w (land T p)) Sigma.fst (e.final p).f x := by
  obtain ⟨_,_,_,hi⟩ := e.from_seen p r x (e.exitTick p x)
  apply le_trans _ hi
  unfold why reasonAt at hw
  split_ifs at hw with _ h
  exact h

theorem charged (r : Ready w g s K P read a b θ u)
    (x : Space n H) (hw : e.why p x = .exceptional) :
    (e.ledger p x.1).paid x.2 := by
  obtain ⟨Q,rv,hp,_⟩ := e.from_seen p r x (e.exitTick p x)
  unfold why reasonAt at hw
  split_ifs at hw with h h'
  obtain ⟨hc,ho⟩ := not_or.mp h
  exact hp ((rv.inactive (lt_of_not_ge hc) x.1 x.2 (not_not.mp ho)).resolve_right h')

theorem exceptions (r : Ready w g s K P read a b θ u)
    {δ : ℝ} (h : ¬ WalkHistory.flagged K w δ P T p) :
    FirstWindow.onSet (mix w (land T p))
      (univ.filter fun x => e.why p x = .exceptional) ≤ δ := by
  apply le_trans _ (e.low_ledger p h).le
  unfold FirstWindow.onSet SharedCost.marked SharedCost.avg ExitCapital.paidMass
  rw [sum_filter,Fintype.sum_sigma]
  apply sum_le_sum
  intro c _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  split
  · next hy =>
    rw [ExitCapital.mark,ite_eq_left (e.charged p r ⟨c,y⟩ hy),mul_one]
    exact le_rfl
  · exact mul_nonneg (w.nonneg _) (mul_nonneg (atoms_nonneg _ _) (ExitCapital.mark_nn _ _))

end SampleCompression.GuidedBuild.Recording
end
