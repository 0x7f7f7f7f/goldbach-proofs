import Conjectures.SampleCompression.QuadraticBound.QueryControl
import Conjectures.SampleCompression.QuadraticBound.QueryScale
import Conjectures.SampleCompression.QuadraticBound.WalkReset

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.QueryWalk

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.SegmentBudget SampleCompression.CoinEntropy SampleCompression.LeafMove
  SampleCompression.LeafAncestry SampleCompression.Drift SampleCompression.Query
  SampleCompression.ColumnStep SampleCompression.GlobalStep SampleCompression.Teaching.TraceEntropy
  SampleCompression.QueryBatch SampleCompression.Transcript SampleCompression.GlobalQueries
  SampleCompression.QueryControl SampleCompression.SharedSegment SampleCompression.SharedCost

variable {n m lag : ℕ} {Z Y : Type*} [Fintype Z] {H : Z → Type*} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {C : ℝ} {s : States n H} {a b B θ : ℝ}
  {K : Kernels n H} {P : Fronts n H}
  {u v : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}

abbrev Tree (g : Z → Base n) (C : ℝ) (m : ℕ) (s : States n H) :=
  Walk g (Finset (Space n H)) H C m s

inductive Guided (g : Z → Base n) (C : ℝ) (w : Law Z) (K : Kernels n H)
    (rank : Y → ℕ) (read : Y → Space n H → Bool) (a b θ B : ℝ) :
    {m : ℕ} → {s : States n H} → Fronts n H → Frontier (Space n H) Y → ℕ →
      Tree g C m s → Prop
  | stop {m lag : ℕ} {s : States n H} {P : Fronts n H} {u v : Frontier (Space n H) Y}
      (batch : Batch rank (mix w s) Sigma.fst read a b θ u v) :
      Guided g C w K rank read a b θ B P u lag (Walk.stop (m := m) (s := s))
  | node {m lag j : ℕ} {s : States n H} {P : Fronts n H} {u v : Frontier (Space n H) Y}
      (F : Frames g Unit C s)
      {plus : ∀ i, Tree g C m (moveAll (install F v) i true)}
      {minus : ∀ i, Tree g C m (moveAll (install F v) i false)}
      (batch : Batch rank (mix w s) Sigma.fst read a b θ u v)
      (rates : ∀ c, (F c).r = (P c).rates)
      (sizes : ∀ c i, |(F c).w i| ≤ B * (g c).a i)
      (common : ∀ c d, (F c).w = (F d).w)
      (remaining : j ≤ lag)
      (delay : a ≤ QueryBatch.entropy (mix w s) Sigma.fst v → j+1 ≤ lag)
      (left : ∀ i, Guided g C w K rank read a b θ B
        (QueryControl.after F K P v i true) (freeze F K v i true) j (plus i))
      (right : ∀ i, Guided g C w K rank read a b θ B
        (QueryControl.after F K P v i false) (freeze F K v i false) j (minus i)) :
      Guided g C w K rank read a b θ B P u lag (.node (install F v) plus minus)

variable {T : Tree g C m s}

theorem costs (schedule : Guided g C w K rank read a b θ B P u lag T)
    (r : Ready w g s K P read a b θ u) :
    T.Runs K b B P ∧ T.sameSteps ∧ Limits K w a b P T lag := by
  induction schedule with
  | stop => exact ⟨fun _ => trivial,trivial,trivial⟩
  | @node m lag j s P u v F plus minus batch rates sizes common remaining delay _ _ left right =>
    have rv := r.settled batch
    have p i := left i (Ready.move F i true rv)
    have q i := right i (Ready.move F i false rv)
    refine ⟨?_,?_,?_⟩
    · exact fun c => ⟨rv.control F rates sizes c,fun i => ⟨(p i).1 c,(q i).1 c⟩⟩
    · exact ⟨common,fun i => ⟨(p i).2.1,(q i).2.1⟩⟩
    · refine ⟨j,?_,fun i => ⟨(p i).2.2,(q i).2.2⟩⟩
      rcases batch.criterion with ⟨high,off⟩|⟨low,_⟩
      · exact .inr ⟨fun c x hx => Bool.false_ne_true ((off _).symm.trans hx),delay high⟩
      · have he := conditional_entropy w rv.parent rv.positive rv.batch.cert.parents
        exact .inl ⟨rv.classified F low,he.symm.trans_le low.le,remaining⟩

end SampleCompression.QueryWalk
end
