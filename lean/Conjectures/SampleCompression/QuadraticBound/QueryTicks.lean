import Conjectures.SampleCompression.QuadraticBound.QueryWalk
import Conjectures.SampleCompression.QuadraticBound.PublicWalk
import Conjectures.SampleCompression.QuadraticBound.ReturnHistory

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.QueryWalk

open Finset Real Potential Prefix SegmentBudget CoinEntropy LeafMove
  LeafAncestry Drift ColumnStep GlobalStep QueryBatch GlobalQueries
  QueryControl SharedSegment SharedCost QueryScale Finish StepTails

variable {n m lag : ℕ} {Z Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {C₀ : ℝ} {s : States n H} {a b : ℝ}
  {K : Kernels n H} {P : Fronts n H} {C d L t R width : ℝ}
  {u v : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}
  {T : Tree g C₀ m s}

def score (w : Law Z) (read : Y → Space n H → Bool) (s : States n H) (y : Y × Bool) :=
  sign y.2 (∑ x, (mix w s).prob x * Query.bit (read y.1) x)

omit [DecidableEq Z] in
theorem score_step (F : Frames g Unit C₀ s) (ω : Fin n × Bool) (y : Y × Bool) :
    output w (install F v) (read y.1) y.2 ω =
      score w read (SharedSegment.next (install F v) ω.1 ω.2) y - score w read s y := by
  rw [output,actual,score,score]
  cases h : y.2 <;> simp only [sign,Bool.false_eq_true,if_false,if_true]
  · rw [neg_sub,neg_sub_neg]
    rfl
  · rfl

theorem ticks (h : Scale C d L t R width n) (hc : 20000000 ≤ C) (hm : width ≤ 2*d^2)
    (schedule : Guided g C₀ w K rank read a b (theta d L width) (scaleB d L) P u lag T)
    (r : Ready w g s K P read a b (theta d L width) u) :
    PublicTree.Ticks (score w read) (Finish.variance C d L width / 2 * tick d n)
      (gamma d L) T := by
  induction schedule with
  | stop => trivial
  | @node m lag j s P u v F plus minus batch rates sizes common remaining delay _ _ left right =>
    have rv := r.settled batch
    refine ⟨?_,fun i => ⟨left i (Ready.move F i true rv),right i (Ready.move F i false rv)⟩⟩
    have hs := single_tick w F h hc hm r.parent r.positive r.batch batch K r.kernel
      sizes (r.checked F rates)
    simp_rw [score_step] at hs
    exact hs

section RealRows

open GlobalPotential GuardedWalk
variable {A : Type} [Fintype A] {z : A → Z}

def liftRead (z : A → Z) (read : Y → A → Bool) (y : Y)
    (x : Space n (Fiber z)) := read y x.2.2.val

theorem row_sum (w : Law Z) (s : Family z n) (f : A → ℝ) :
    (∑ x, (mix w s).prob x * f x.2.2.val) =
      ∑ i, (assemble w s).prob i * f i := by
  have he (c : Z) :
      (∑ x : Atom n (Fiber z c), (mix w s).prob ⟨c,x⟩ * f x.2.val) =
        ∑ i : Fiber z c, reconstruct w s i.val * f i.val := by
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [reconstruct_fiber,← State.row_sum]
    simp only [mix,atoms,mul_sum,sum_mul]
  rw [Fintype.sum_sigma]
  simp only [he,restrict_sum]
  rw [sum_comm]
  simp [cut,GuardedWalk.assemble]

theorem initialized {q r : Law A} {k : ℕ} {X : A → Mask n} {α : Fin n → ℝ}
    {hz : Function.Surjective z} {hq : ∀ i, 0 < q.prob i}
    {hr : ∀ i, 0 < r.prob i} {ha : ∀ i, 0 < α i ∧ α i < 1}
    {s : Family z n} {K : Kernels n (Fiber z)} {p : ∀ c, Fiber z c → ℝ}
    [DecidableEq (Space n (Fiber z))]
    (init : Initialized hz hq hr ha X k g s K p)
    (read : Y → A → Bool) (ha' : 0 ≤ a) (hb : 0 < b) (θ : ℝ) :
    QueryControl.Ready (weights z q) g s K (beginAt g (Fiber z)) (liftRead z read)
      a b θ (QueryBatch.first Sigma.fst Y) :=
  QueryControl.start (fun c => cell_pos hz hq c) (fun c => (init.ready c).positive)
    (fun c => (init.ready c).kernel) (fun c => (init.ready c).reference) ha' hb

end RealRows

section Sample

open Return GlobalPotential GuardedWalk MenuSeed Compactness

variable {A : Type} {V : Set (A → Bool)} [Fintype ↥V] {S : Sample A}
  {q : Law ↥V} {z : Rows q → Z}

theorem actual_score (w : Law Z) (s : Family z n) (y : ↥S × Bool) :
    score w (liftRead z (column (S := S) q)) s y =
      sign y.2 (expectation (assemble w s) y.1) := by
  have he := row_sum w s (Query.bit (column q y.1))
  unfold score
  apply congrArg (sign y.2)
  refine he.trans ?_
  exact sum_congr rfl fun i _ => by simp [Query.bit,mul_ite]

theorem history {s : Family z n} {K : Kernels n (Fiber z)} {P : Fronts n (Fiber z)}
    [DecidableEq (Space n (Fiber z))]
    {T : Tree g C₀ m s} {u : Frontier (Space n (Fiber z)) ↥S} {rank : ↥S → ℕ}
    (h : Scale C d L t R width n) (hc : 20000000 ≤ C) (hm : width ≤ 2*d^2)
    (schedule : Guided g C₀ w K rank (liftRead z (column q)) a b
      (theta d L width) (scaleB d L) P u lag T)
    (r : QueryControl.Ready w g s K P (liftRead z (column q)) a b (theta d L width) u)
    (α : Law (Fin n)) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) :
    History.Bound (WalkHistory.law α m).prob
      (fun path y => signed (S := S) (assemble w (WalkHistory.land T path)) y -
        signed (assemble w s) y)
      (fun path => Finish.variance C d L width / 2 * tick d n * PublicTree.elapsed T path)
      (gamma d L) := by
  have hb := PublicTree.moment α hun T (ticks h hc hm schedule r)
  refine ⟨hb.nonneg,hb.prob,?_⟩
  intro y
  apply le_trans _ (hb.mgf y)
  apply le_of_eq
  refine sum_congr rfl fun path _ => ?_
  rw [actual_score,actual_score]
  unfold signed
  cases y.2 <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring_nf

end Sample

end SampleCompression.QueryWalk
end
