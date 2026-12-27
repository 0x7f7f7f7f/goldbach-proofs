import Conjectures.SampleCompression.QuadraticBound.GlobalQueries
import Conjectures.SampleCompression.QuadraticBound.StoppedCost

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.QueryControl

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.SegmentBudget SampleCompression.CoinEntropy SampleCompression.LeafMove
  SampleCompression.LeafAncestry SampleCompression.Drift SampleCompression.Query
  SampleCompression.ColumnStep SampleCompression.GlobalStep SampleCompression.Teaching.TraceEntropy
  SampleCompression.QueryBatch SampleCompression.Transcript SampleCompression.GlobalQueries
open scoped Classical

variable {n : ℕ} {Z J Y : Type*} [Fintype Z] {H : Z → Type*} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {C : ℝ} {s : ∀ c, State (H c) (Mask n)} {a b B θ : ℝ}
  {K : ∀ c, Kernel (Mask n) (H c)} {P : ∀ c, Front n (H c)}
  {u v : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}

structure Ready (w : Law Z) (g : Z → Base n) (s : ∀ c, State (H c) (Mask n))
    (K : ∀ c, Kernel (Mask n) (H c)) (P : ∀ c, Front n (H c)) (read : Y → Space n H → Bool)
    (a b θ : ℝ) (u : Frontier (Space n H) Y) : Prop where
  parent : ∀ c, 0 < w.prob c
  positive : ∀ c x, 0 < atoms (s c) x
  kernel : ∀ c d h, 0 < (K c d).prob h
  batch : QueryBatch.Valid (mix w s) Sigma.fst read a b θ u
  permit : ∀ c x, u.act (inside u.f c x) = true → (P c).permitted x
  same : ∀ c x y, u.act (inside u.f c x) = true → inside u.f c x = inside u.f c y →
    (P c).same x y
  ratios : ∀ c x, u.act (inside u.f c x) = true →
    ¬ crosses (atoms (s c) x) (ref (g c) (K c) (P c).rates x)
  inactive : QueryBatch.entropy (mix w s) Sigma.fst u < a →
    ∀ c x, u.act (inside u.f c x) ≠ true →
      (P c).paid x ∨ b ≤ info (mix w s) Sigma.fst u.f ⟨c,x⟩

theorem start (hw : ∀ c, 0 < w.prob c) (hs : ∀ c i, 0 < atoms (s c) i)
    (hk : ∀ c d h, 0 < (K c d).prob h)
    (hr : ∀ c x, ref (g c) (K c) (g c).a x = atoms (s c) x)
    (ha : 0 ≤ a) (hb : 0 < b) :
    Ready w g s K (fun c => LeafAncestry.first (g c) (H c)) read a b θ
      (QueryBatch.first Sigma.fst Y) := by
  refine ⟨hw,hs,hk,initial (fun i => mul_pos (hw _) (hs _ _)) ha hb,
    fun _ _ _ => trivial,fun _ _ _ _ _ => trivial,?_,?_⟩
  · intro c x _
    simp only [LeafAncestry.first,hr,crosses]
    have hx := hs c x
    push Not
    constructor <;> linarith
  · intro _ _ _ h
    exact False.elim (h rfl)

namespace Ready
variable (r : Ready w g s K P read a b θ u)
include r

lemma supported : Cross.positive (mix w s) := fun _ => mul_pos (r.parent _) (r.positive _ _)

theorem settled (run : Batch rank (mix w s) Sigma.fst read a b θ u v) :
    Ready w g s K P read a b θ v := by
  have hv := run.valid r.supported r.batch
  have hp := run.no_return r.supported r.batch
  refine ⟨r.parent,r.positive,r.kernel,hv,
    fun c x hx => r.permit c x (hp ⟨c,x⟩ hx),
    fun c x y hx he => r.same c x y (hp ⟨c,x⟩ hx) (run.refine ⟨c,x⟩ ⟨c,y⟩ he),
    fun c x hx => r.ratios c x (hp ⟨c,x⟩ hx),?_⟩
  intro low c x off
  have h₁ : QueryBatch.entropy (mix w s) Sigma.fst u < a := by
    unfold QueryBatch.entropy at *
    rw [parent_cond _ r.batch.cert.parents]
    rw [parent_cond _ hv.cert.parents] at low
    exact lt_of_le_of_lt (sub_le_sub (obs_mono _ run.refine) le_rfl) low
  have h₂ : info (mix w s) Sigma.fst u.f ⟨c,x⟩ ≤ info (mix w s) Sigma.fst v.f ⟨c,x⟩ := by
    rw [parent_info _ r.supported r.batch.cert.parents,parent_info _ r.supported hv.cert.parents]
    exact sub_le_sub_left (log_le_log (push_pos (mix w s).nonneg _ (r.supported _))
      (fiber_mono _ _ _ run.refine _)) _
  by_cases old : u.act (inside u.f c x) = true
  · exact .inr (le_of_not_gt (fun he => off (run.protection r.supported r.batch low
      ⟨c,x⟩ he old)))
  · exact (r.inactive h₁ c x old).imp id (fun he => he.trans h₂)

variable (F : ∀ c, Frame (g c) J C (s c))

lemma checked (rates : ∀ c, (F c).r = (P c).rates)
    (c : Z) (x : Atom n (H c)) (hx : u.act (inside u.f c x) = true) :
    atoms (s c) x ≤ 2 * refAt (F c) (K c) x := by
  have he := le_of_not_gt (fun h => r.ratios c x hx (.inl h))
  rw [← rates c] at he
  exact he

theorem control (rates : ∀ c, (F c).r = (P c).rates)
    (steps : ∀ c i, |(F c).w i| ≤ B * (g c).a i) (c : Z) :
    Control (K c) (P c) (install F u c) b B := by
  exact ⟨⟨r.kernel c,lower w r.parent r.positive r.batch c,r.checked F rates c⟩,
    steps c,rates c,r.permit c,r.same c⟩

theorem classified (low : QueryBatch.entropy (mix w s) Sigma.fst u < a) (c : Z) :
    StoppedCost.classified (install F u c) (P c) b := by
  intro x hx
  rcases r.inactive low c x hx with h|h
  · exact .inl h
  right
  rw [surprise w r.parent r.positive r.batch.cert.parents] at h
  have hp := push_pos (atoms_nonneg _) (inside u.f c) (r.positive c x)
  exact (exp_log hp).symm.trans_le (exp_le_exp.mpr (by linarith only [h]))

theorem frozen (low : QueryBatch.entropy (mix w s) Sigma.fst u < a) (hb : 0 < b) :
    (∑ c, w.prob c * FrozenBudget.frozen (install F u c)) ≤
      a / b + ∑ c, w.prob c * ExitCapital.paidMass (s c) (P c) := by
  have he := conditional_entropy w r.parent r.positive r.batch.cert.parents
  apply le_trans (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    (StoppedCost.classified_cost _ (r.classified F low c) hb) (w.nonneg c))
  simp only [mul_add,sum_add_distrib]
  apply add_le_add _ le_rfl
  simp only [StoppedCost.transcript,install,div_eq_mul_inv,← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (he.symm.trans_le low.le) (inv_nonneg.mpr hb.le)

end Ready

variable (F : ∀ c, Frame (g c) J C (s c))

def freeze (K : ∀ c, Kernel (Mask n) (H c)) (u : Frontier (Space n H) Y)
    (i : Fin n) (side : Bool) : Frontier (Space n H) Y :=
  { u with act := fun j => decide (u.act j = true ∧
      ∀ c y, inside u.f c y = j →
        ¬ crosses (atoms (moveAll (install F u) i side c) y)
          (ref (g c) (K c) (nextRates (install F u c) i side) y)) }

def after (K : ∀ c, Kernel (Mask n) (H c)) (P : ∀ c, Front n (H c))
    (u : Frontier (Space n H) Y) (i : Fin n) (side : Bool) (c : Z) :=
  child (install F u c) (K c) (P c) i side

variable (i : Fin n) (side : Bool)

omit [DecidableEq Z] in
lemma freeze_iff (h : determines u.f Sigma.fst) (c : Z) (x : Atom n (H c)) :
    (freeze F K u i side).act (inside u.f c x) = true ↔
      u.act (inside u.f c x) = true ∧ ¬ fired (install F u c) (K c) i side x := by
  simp only [freeze,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha,?_⟩
    rintro ⟨_,y,he,hbad⟩
    exact hb c y he.symm hbad
  · rintro ⟨ha,hb⟩
    refine ⟨ha,?_⟩
    intro d y he hy
    have hd : d = c := h ⟨d,y⟩ ⟨c,x⟩ he
    subst d
    exact hb ⟨ha,y,he.symm,hy⟩

theorem Ready.move (r : Ready w g s K P read a b θ u) :
    Ready w g (moveAll (install F u) i side) K (after F K P u i side) read a b θ
      (freeze F K u i side) := by
  let t := moveAll (install F u) i side
  have ht (c : Z) (x : Atom n (H c)) : 0 < atoms (t c) x :=
    updated_pos _ (r.positive c) i side x
  have hp : Cross.positive (mix w t) := fun _ => mul_pos (r.parent _) (ht _ _)
  have he := leaves w F u i side
  have hi := r.batch.cert.unchanged r.supported hp he
  have hf := freeze_iff F (K := K) i side r.batch.cert.parents
  refine ⟨r.parent,ht,r.kernel,⟨r.batch.cert.transport r.supported hp he,?_⟩,
    fun c x hx => (hf c x).mp hx,fun _ _ _ _ hx => hx,?_,?_⟩
  · rintro ⟨c,x⟩ hx
    change info (mix w t) Sigma.fst u.f ⟨c,x⟩ < b
    rw [← hi]
    exact r.batch.ok ⟨c,x⟩ ((hf c x).mp hx).1
  · intro c x hx hbad
    obtain ⟨ha,hf'⟩ := (hf c x).mp hx
    exact hf' ⟨ha,x,rfl,hbad⟩
  · intro low c x hx
    have hl : QueryBatch.entropy (mix w s) Sigma.fst u < a :=
      (no_loss w F r.batch i side).trans_lt low
    by_cases ha : u.act (inside u.f c x) = true
    · exact .inl (.inr (Classical.byContradiction fun h => hx ((hf c x).mpr ⟨ha,h⟩)))
    · rcases r.inactive hl c x ha with h|h
      · exact .inl (.inl h)
      · exact .inr (h.trans_eq (hi _))

end SampleCompression.QueryControl
end
