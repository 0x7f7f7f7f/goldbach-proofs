import Conjectures.SampleCompression.QuadraticBound.QueryWalk

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.QueryWalk

open Finset Real Potential Prefix SegmentBudget LeafMove LeafAncestry
  GlobalStep QueryBatch QueryControl SharedSegment WalkHistory Transcript
  Teaching.TraceEntropy

variable {n m lag : ℕ} {Z Y : Type*} [Fintype Z] {H : Z → Type*} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {C : ℝ} {s : States n H} {a b B θ : ℝ}
  {K : Kernels n H} {P : Fronts n H}
  {u v : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}
  {T : Tree g C m s}

theorem terminal (schedule : Guided g C w K rank read a b θ B P u lag T)
    (r : Ready w g s K P read a b θ u) (p : Paths n m) :
    ∃ (Q : Fronts n H) (v : Frontier (Space n H) Y),
      Ready w g (land T p) K Q read a b θ v ∧
      ((a ≤ QueryBatch.entropy (mix w (land T p)) Sigma.fst v ∧ ∀ j, v.act j = false) ∨
        (QueryBatch.entropy (mix w (land T p)) Sigma.fst v < a ∧
          ∀ x, gains (mix w (land T p)) read v x < θ)) := by
  induction schedule with
  | stop batch => exact ⟨_,_,r.settled batch,batch.criterion⟩
  | @node m lag j s P u v F plus minus batch rates sizes common remaining delay _ _ left right =>
    have rv := r.settled batch
    simp only [land]
    split
    · exact left _ (Ready.move F _ true rv) _
    · exact right _ (Ready.move F _ false rv) _

theorem endpoint (schedule : Guided g C w K rank read a b θ B P u lag T)
    (r : Ready w g s K P read a b θ u) (p : Paths n m) (ht : 0 < θ) :
    let q := mix w (land T p)
    Cross.positive q ∧ push q.prob Sigma.fst = w.prob ∧
      ∃ v : Frontier (Space n H) Y,
        v.E.length ≤ ⌊(a + log 2)/θ⌋₊ ∧
        determines (fun i => (i.1,table read v.E i)) (fun i : Space n H => (i.1,v.f i)) ∧
        Cross.SmallLeaves q Sigma.fst v.f b (2 * (⌊(a+log 2)/θ⌋₊ : ℝ)) ∧
        Teaching.TraceEntropy.cond q Sigma.fst v.f ≤ a + log 2 ∧
        ((a ≤ Teaching.TraceEntropy.cond q Sigma.fst v.f ∧ ∀ j, v.act j = false) ∨
          (Teaching.TraceEntropy.cond q Sigma.fst v.f < a ∧
            ∀ x, gains q read v x < θ)) := by
  obtain ⟨Q,v,hv,stop⟩ := terminal schedule r p
  have he := hv.batch.cert.length ht
  refine ⟨hv.supported,GlobalQueries.parent w _,v,he,hv.batch.cert.decodes,?_,
    hv.batch.cert.cap,stop⟩
  obtain ⟨V,hV,hc⟩ := hv.batch.cert.small
  refine ⟨V,hV,fun c => (hc c).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num)) (exp_pos _).le

omit [DecidableEq Z] in
lemma fixed_one (w : Law Z) (F : Frames g Unit C s) (u : Frontier (Space n H) Y)
    (i : Fin n) (side : Bool) (x : Space n H) (off : u.act (u.f x) ≠ true) :
    (mix w (moveAll (GlobalQueries.install F u) i side)).prob x = (mix w s).prob x := by
  have hz : ((GlobalQueries.install F u x.1).move i).x x.2.1 x.2.2 = 0 := ite_eq_right off
  simp only [mix,moveAll,updated,hz]
  cases side <;> simp [StepTails.sign]

theorem fixed (schedule : Guided g C w K rank read a b θ B P u lag T)
    (r : Ready w g s K P read a b θ u) (p : Paths n m)
    (x : Space n H) (off : u.act (u.f x) ≠ true) :
    (mix w (land T p)).prob x = (mix w s).prob x := by
  induction schedule with
  | stop => rfl
  | @node m lag j s P u v F plus minus batch rates sizes common remaining delay _ _ left right =>
    have rv := r.settled batch
    have hv : v.act (v.f x) ≠ true := fun hx => off (batch.no_return r.supported r.batch x hx)
    have hn (i : Fin n) (side : Bool) :
        (freeze F K v i side).act (v.f x) ≠ true := by
      intro hx
      exact hv (((freeze_iff F (K := K) i side rv.batch.cert.parents x.1 x.2).mp hx).1)
    simp only [land]
    split
    · exact (left _ (Ready.move F _ true rv) _ (hn _ true)).trans (fixed_one w F v _ true x hv)
    · exact (right _ (Ready.move F _ false rv) _ (hn _ false)).trans (fixed_one w F v _ false x hv)

theorem early (schedule : Guided g C w K rank read a b θ B P u lag T)
    (r : Ready w g s K P read a b θ u) (p : Paths n m)
    (high : a ≤ QueryBatch.entropy (mix w s) Sigma.fst u) :
    (mix w (land T p)).prob = (mix w s).prob := by
  cases schedule with
  | stop => rfl
  | @node m lag j s P u v F plus minus batch rates sizes common remaining delay left right =>
    have off (x : Space n H) : v.act (v.f x) ≠ true := by
      cases batch with
      | early => simp [halt]
      | quiet low => exact False.elim (high.not_gt low)
      | query low => exact False.elim (high.not_gt low)
    have rv := r.settled batch
    funext x
    have hn (i : Fin n) (side : Bool) :
        (freeze F K v i side).act (v.f x) ≠ true := by
      intro hx
      exact off x (((freeze_iff F (K := K) i side rv.batch.cert.parents x.1 x.2).mp hx).1)
    simp only [land]
    split
    · exact (fixed (left _) (Ready.move F _ true rv) _ x (hn _ true)).trans
        (fixed_one w F v _ true x (off x))
    · exact (fixed (right _) (Ready.move F _ false rv) _ x (hn _ false)).trans
        (fixed_one w F v _ false x (off x))

end SampleCompression.QueryWalk
end
