import Conjectures.SampleCompression.QuadraticBound.QueryBatch
import Conjectures.SampleCompression.QuadraticBound.GlobalStep

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GlobalQueries

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.SegmentBudget SampleCompression.CoinEntropy SampleCompression.LeafMove
  SampleCompression.LeafAncestry SampleCompression.Drift SampleCompression.Query
  SampleCompression.ColumnStep SampleCompression.GlobalStep SampleCompression.Teaching.TraceEntropy
  SampleCompression.QueryBatch SampleCompression.Transcript

variable {n : ℕ} {Z J Y : Type*} [Fintype Z] {H : Z → Type*} [∀ c, Fintype (H c)]
  {g : Z → Base n} {C : ℝ} {s : ∀ c, State (H c) (Mask n)} {a b B L θ : ℝ}
  (w : Law Z)

def inside (f : Space n H → J) (c : Z) (x : Atom n (H c)) := f ⟨c,x⟩

section Mixture
variable {f : Space n H → J} [DecidableEq J]

lemma push_mix (s : ∀ c, State (H c) (Mask n)) (f : Space n H → J) (j : J) :
    push (mix w s).prob f j = ∑ c, w.prob c * push (atoms (s c)) (inside f c) j := by
  rw [push,mass,Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [push,mass,mul_sum]
  exact sum_congr rfl fun x _ => by by_cases e : f ⟨c,x⟩ = j <;> simp [cut,mix,inside,mul_ite,e]

lemma push_leaf (s : ∀ c, State (H c) (Mask n)) (h : determines f Sigma.fst)
    (c : Z) (x : Atom n (H c)) :
    push (mix w s).prob f (f ⟨c,x⟩) =
      w.prob c * push (atoms (s c)) (inside f c) (inside f c x) := by
  rw [push_mix,sum_eq_single c]
  · rfl
  · intro d _ hd
    have he : push (atoms (s d)) (inside f d) (f ⟨c,x⟩) = 0 := by
      refine sum_eq_zero fun y _ => ?_
      exact ite_eq_right (fun hy => hd (h ⟨d,y⟩ ⟨c,x⟩ hy))
    rw [he,mul_zero]
  · simp

lemma observed (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (h : determines f Sigma.fst) :
    obs (mix w s) f = Potential.entropy w.prob +
      ∑ c, w.prob c * obs (law (s c)) (inside f c) := by
  rw [obs,Fintype.sum_sigma,Potential.entropy,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have he : w.prob c * -Real.log (w.prob c) =
      ∑ i, atoms (s c) i * (w.prob c * -Real.log (w.prob c)) := by
    rw [← sum_mul,show ∑ i, atoms (s c) i = 1 from (law _).total,one_mul]
  rw [he,obs,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [push_leaf w s h,log_mul (hw c).ne'
    (push_pos (atoms_nonneg _) (inside f c) (hs c i)).ne']
  simp only [mix,law]
  ring

lemma trigger (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (h : determines f Sigma.fst) (act : J → Bool) (X : Space n H → Bool) :
    Query.gain (mix w s) f act X =
      ∑ c, w.prob c * Query.gain (law (s c)) (inside f c) act (portion X c) := by
  have hx := split_parent h act X
  have hh := observed w hw hs hx
  rw [entropy_step,observed w hw hs h] at hh
  have he (c : Z) : inside (Query.split f act X) c =
      Query.split (inside f c) act (portion X c) := rfl
  simp only [he,entropy_step,mul_add,sum_add_distrib] at hh
  linarith only [hh]

variable [DecidableEq Z]

lemma parent (s : ∀ c, State (H c) (Mask n)) :
    push (mix w s).prob Sigma.fst = w.prob := by
  funext c
  rw [push_mix,sum_eq_single c]
  · have ht : push (atoms (s c)) (inside Sigma.fst c) c = 1 := by
      simpa only [push,mass,cut,inside,if_true] using
        (show ∑ i, atoms (s c) i = 1 from (law _).total)
    rw [ht,mul_one]
  · intro d _ hd
    simp [push,mass,cut,inside,hd]
  · simp

lemma conditional_entropy [Fintype J] (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (h : determines f Sigma.fst) :
    Teaching.TraceEntropy.cond (mix w s) Sigma.fst f =
      ∑ c, w.prob c * Potential.entropy (push (atoms (s c)) (inside f c)) := by
  rw [parent_cond _ h,observed w hw hs h,obs_entropy,parent,add_sub_cancel_left]
  simp only [obs_entropy,law]

lemma surprise (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (h : determines f Sigma.fst) (c : Z) (i : Atom n (H c)) :
    info (mix w s) Sigma.fst f ⟨c,i⟩ =
      -log (push (atoms (s c)) (inside f c) (inside f c i)) := by
  have hp : Cross.positive (mix w s) := fun x => mul_pos (hw _) (hs _ _)
  rw [parent_info _ hp h,parent,push_leaf w s h,
    log_mul (hw c).ne' (push_pos (atoms_nonneg _) (inside f c) (hs c i)).ne']
  simp

end Mixture

def install (F : ∀ c, Frame (g c) J C (s c)) (u : Frontier (Space n H) Y) (c : Z) :
    Frame (g c) (Finset (Space n H)) C (s c) :=
  { F c with f := inside u.f c, active := u.act }

variable [DecidableEq Z] [DecidableEq (Space n H)]
  (F : ∀ c, Frame (g c) J C (s c)) {u v : Frontier (Space n H) Y}
  {read : Y → Space n H → Bool} {rank : Y → ℕ}

omit [DecidableEq Z] in

theorem leaves (u : Frontier (Space n H) Y) (i : Fin n) (side : Bool) :
    push (mix w s).prob u.f =
      push (mix w (moveAll (install F u) i side)).prob u.f := by
  funext j
  rw [push_mix,push_mix]
  refine sum_congr rfl fun c _ => congrArg (w.prob c * ·) ?_
  have he := ((install F u c).step i).leaf_mass j
  cases side
  · exact he.2.symm
  · exact he.1.symm

theorem no_loss (hp : QueryBatch.Valid (mix w s) Sigma.fst read a b θ u)
    (i : Fin n) (side : Bool) :
    QueryBatch.entropy (mix w s) Sigma.fst u =
      QueryBatch.entropy (mix w (moveAll (install F u) i side)) Sigma.fst u :=
  hp.cert.motion (leaves w F u i side)

theorem lower (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (hu : QueryBatch.Valid (mix w s) Sigma.fst read a b θ u)
    (c : Z) (j : Finset (Space n H)) (ha : u.act j = true)
    (hp : 0 < push (atoms (s c)) (inside u.f c) j) :
    exp (-b) ≤ push (atoms (s c)) (inside u.f c) j := by
  have hx : ∃ i, inside u.f c i = j := by
    by_contra! h
    simp [push,mass,cut,h] at hp
  obtain ⟨i,rfl⟩ := hx
  have he := hu.ok ⟨c,i⟩ ha
  rw [surprise w hw hs hu.cert.parents] at he
  apply (exp_le_exp.mpr (by linarith only [he] :
    -b ≤ log (push (atoms (s c)) (inside u.f c) (inside u.f c i)))).trans_eq
  exact exp_log hp

theorem derives_good (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (hu : QueryBatch.Valid (mix w s) Sigma.fst read a b θ u)
    (K : ∀ c, Kernel (Mask n) (H c)) (hk : ∀ c d h, 0 < (K c d).prob h)
    (step : ∀ c i, |(F c).w i| ≤ B * (g c).a i)
    (checked : ∀ c x, u.act (inside u.f c x) = true →
      atoms (s c) x ≤ 2 * refAt (F c) (K c) x) (c : Z) :
    FrozenBudget.Good (install F u c) b B :=
  ⟨step c,K c,hk c,lower w hw hs hu c,checked c⟩

theorem no_trigger (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (hu : QueryBatch.Valid (mix w s) Sigma.fst read a b θ u)
    (run : Batch rank (mix w s) Sigma.fst read a b θ u v)
    (ht : 0 < θ) (y : Y) :
    totalGain w (install F v) (read y) < θ := by
  have he := run.quiet_end ht y
  have hp : Cross.positive (mix w s) := fun x => mul_pos (hw _) (hs _ _)
  rw [gains,trigger w hw hs (run.valid hp hu).cert.parents] at he
  exact he

theorem step_bounds (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (hu : QueryBatch.Valid (mix w s) Sigma.fst read a b θ u)
    (run : Batch rank (mix w s) Sigma.fst read a b θ u v)
    (ht : 0 < θ) (hB : 0 < B) (hl : 0 ≤ L) (hL : log (2/θ) ≤ L)
    (K : ∀ c, Kernel (Mask n) (H c)) (hk : ∀ c d h, 0 < (K c d).prob h)
    (step : ∀ c i, |(F c).w i| ≤ B * (g c).a i)
    (checked : ∀ c x, u.act (inside u.f c x) = true →
      atoms (s c) x ≤ 2 * refAt (F c) (K c) x) (y : Y) :
    (∀ i side, |GlobalStep.change w (install F v) (read y) i side| ≤ 12*B*θ) ∧
    GlobalStep.variance w (install F v) (read y) ≤ (n:ℝ)⁻¹ * (32*(12*B)^2*θ^2*(L+1)) := by
  have hp : Cross.positive (mix w s) := fun x => mul_pos (hw _) (hs _ _)
  refine GlobalStep.settled (b := b) _ _ _ hw ?_ hB hl hL (no_trigger w F hw hs hu run ht y).le
  exact derives_good w F hw hs (run.valid hp hu) K hk step
    (fun c x hx => checked c x (run.no_return hp hu ⟨c,x⟩ hx))

omit [DecidableEq Z] in
theorem fixed_set (hw : ∀ c, 0 < w.prob c)
    (good : ∀ c, FrozenBudget.Good (install F v c) b B)
    (hB : 0 < B) (X : Space n H → Bool) :
    (∀ i side, |GlobalStep.change w (install F v) X i side| ≤ 12*B) ∧
    GlobalStep.variance w (install F v) X ≤ (n:ℝ)⁻¹ * (64*(12*B)^2) := by
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hg : totalGain w (install F v) X ≤ 1 := by
    apply le_trans _ w.total.le
    exact sum_le_sum fun c _ => mul_le_of_le_one_right (w.nonneg c) ((gain_le _ _ _ _).trans hl)
  obtain ⟨h₁,h₂⟩ := GlobalStep.settled w _ _ hw good hB zero_le_one
    (by simpa using hl : log (2/1) ≤ 1) hg
  exact ⟨by simpa using h₁,by linarith only [h₂]⟩

end SampleCompression.GlobalQueries
end
