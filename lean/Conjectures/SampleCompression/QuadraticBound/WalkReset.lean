import Conjectures.SampleCompression.QuadraticBound.WalkHistory

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.WalkReset

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.InitialCost SampleCompression.FinalCost SampleCompression.GibbsBudget
  SampleCompression.FrozenBudget SampleCompression.StepTails SampleCompression.RootEdges
  SampleCompression.LeafAncestry SampleCompression.ExitCapital SampleCompression.Exceptional
  SampleCompression.StoppedCost SampleCompression.EntryGuard SampleCompression.SharedSegment
  SampleCompression.SharedSegment.Walk SampleCompression.SharedCost SampleCompression.GlobalPotential
  SampleCompression.GuardedWalk SampleCompression.Teaching.TraceEntropy
  SampleCompression.GlobalWalk SampleCompression.WalkHistory

variable {H U D Z X V : Type*} [Fintype H] [Fintype U] [Fintype D] [DecidableEq U]
  {code : D → U} {ρ : Law D} {Q : D → Law H} {n m k lag : ℕ}

lemma decompose (hs : Function.Surjective code) (hp : ∀ d, 0 < ρ.prob d) (i : U)
    (f : D → ℝ) :
    (weights code ρ).prob i *
      ∑ d : Fiber code i, (localLaw hs hp i).prob d * f d.val =
      ∑ d, cut ρ.prob code i d * f d := inside_sum code i ρ _ f

theorem average (hs : Function.Surjective code) (hp : ∀ d, 0 < ρ.prob d) (f : D → ℝ) :
    ∑ i, (weights code ρ).prob i *
      (∑ d : Fiber code i, (localLaw hs hp i).prob d * f d.val) =
    ∑ d, ρ.prob d * f d := by
  simp only [decompose hs hp]
  rw [sum_comm]
  simp [cut]

def resetLaw (hs : Function.Surjective code) (hp : ∀ d, 0 < ρ.prob d)
    (Q : D → Law H) (i : U) : Law H where
  prob x := ∑ d : Fiber code i, (localLaw hs hp i).prob d * (Q d.val).prob x
  nonneg x := sum_nonneg fun d _ => mul_nonneg (Law.nonneg _ _) (Law.nonneg _ _)
  total := by
    rw [sum_comm]
    simp only [← mul_sum,Law.total,mul_one]

omit [Fintype U] in
lemma reset_pos (hs : Function.Surjective code) (hp : ∀ d, 0 < ρ.prob d)
    (hq : ∀ d h, 0 < (Q d).prob h) (i : U) (h : H) :
    0 < (resetLaw hs hp Q i).prob h := by
  obtain ⟨d,hd⟩ := hs i
  refine sum_pos' (fun e _ => mul_nonneg (Law.nonneg _ _) (Law.nonneg _ _))
    ⟨⟨d,hd⟩,mem_univ _,?_⟩
  exact mul_pos (inside_pos code i hp _) (hq _ _)

omit [Fintype U] in
lemma reset_keeps [DecidableEq Z] (hs : Function.Surjective code) (hp : ∀ d, 0 < ρ.prob d)
    (z : H → Z) (q : Law H) (same : ∀ d, push (Q d).prob z = push q.prob z) (i : U) :
    push (resetLaw hs hp Q i).prob z = push q.prob z := by
  funext y
  have he : push (resetLaw hs hp Q i).prob z y =
      ∑ d : Fiber code i, (localLaw hs hp i).prob d * push (Q d.val).prob z y := by
    unfold push mass
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    by_cases hh : z h = y
    · simp only [cut,ite_eq_left hh]
      rfl
    · simp [cut,hh]
  rw [he]
  simp only [same,← sum_mul,Law.total,one_mul]

variable [Fintype Z] [Fintype X] [Fintype V] [DecidableEq Z] [DecidableEq X] [DecidableEq V]

theorem merge_signal (hs : Function.Surjective code) (hp : ∀ d, 0 < ρ.prob d)
    (hq : ∀ d h, 0 < (Q d).prob h)
    (z : H → Z) (q : Law H) (same : ∀ d, push (Q d).prob z = push q.prob z)
    {r : Law H} (hr : ∀ h, 0 < r.prob h)
    (μ : U → Law (Mask n)) (hm : ∀ i d, 0 < (μ i).prob d)
    (x : H → X) (fine : U → H → V) (more : ∀ i, determines (fine i) x)
    (Y : H → Mask n) :
    ∑ d, ρ.prob d * GlobalPotential.value (Q d) r (μ (code d)) z x Y ≤
      ∑ i, (weights code ρ).prob i * GlobalPotential.value (resetLaw hs hp Q i) r (μ i) z (fine i) Y := by
  rw [← average hs hp (fun d => GlobalPotential.value (Q d) r (μ (code d)) z x Y)]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Law.nonneg _ _)
  have h (d : Fiber code i) : μ (code d.val) = μ i := congrArg μ d.property
  simp only [h]
  exact GlobalPotential.merge (reset_pos hs hp hq i) hr (hm i) z x (fine i) Y (more i)
    (localLaw hs hp i) (fun d => Q d.val) (fun _ => rfl)
    (fun d _ => (same d.val).trans (reset_keeps hs hp z q same i).symm)

open scoped Classical
variable {q r : Law H} {Y : H → Mask n} {a : Fin n → ℝ}
  {z : H → Z} {x : H → X} {J : Type*} [Fintype J] [DecidableEq J]
  {g : Cell z x → Base n} {s : Stage z x n} {K : Kernels n (Fiber (label z x))}
  {p : ∀ c, Fiber (label z x) c → ℝ} {b B C A t : ℝ}
  {T : Walk g J (Fiber (label z x)) C m s} {α : Law (Fin n)}
  {hq : ∀ h, 0 < q.prob h} {hr : ∀ h, 0 < r.prob h} {ha : ∀ i, 0 < a i ∧ a i < 1}

def terminalLaw (q : Law H) (T : Walk g J (Fiber (label z x)) C m s) (d : Paths n m) :=
  output q (land T d)

def updatedLaw (q : Law H) (T : Walk g J (Fiber (label z x)) C m s)
    (α : Law (Fin n)) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    {signal : Paths n m → U} (hs : Function.Surjective signal) :=
  resetLaw hs (law_pos α hun) (terminalLaw q T)

theorem global_reset (h : Initialized (onto z x) hq hr ha Y k g s K p)
    (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (hT : T.Runs K b B (beginAt g (Fiber (label z x)))) (hw : T.sameSteps)
    (hb : 0 < b) (ht : Params (12*B) t) (hc : 0 ≤ C)
    (hl : Limits K (weights (label z x) q) A b (beginAt g (Fiber (label z x))) T lag)
    (hA : 0 ≤ A) (c₀ : Cell z x)
    {signal : Paths n m → U} (hs : Function.Surjective signal)
    (μ : U → Law (Mask n)) (reveals : ∀ d, μ (signal d) = (land T d c₀).μ)
    (fine : U → H → V) (more : ∀ i, determines (fine i) x) :
    (∀ i h, 0 < (updatedLaw q T α hun hs i).prob h) ∧
    (∀ i, push (updatedLaw q T α hun hs i).prob (fun h => (z h,x h)) =
      push q.prob (fun h => (z h,x h))) ∧
    (∀ h, ∑ i, (weights signal (law α m)).prob i *
        (updatedLaw q T α hun hs i).prob h = q.prob h) ∧
    (∀ δ : ℝ, 0 < δ →
      ∑ d, (law α m).prob d *
        (if flagged K (weights (label z x) q) δ (beginAt g (Fiber (label z x))) T d
         then 1 else 0) ≤ Exceptional.tail n m b B t / δ) ∧
    GlobalPotential.value q r (product a ha) z x Y - budget n m k lag A b B C t ≤
      ∑ i, (weights signal (law α m)).prob i *
        GlobalPotential.value (updatedLaw q T α hun hs i) r (μ i) z (fine i) Y := by
  obtain ⟨hpos,hrow,hflag,hloss⟩ := GlobalWalk.segment h hun hT hw hb ht hc hl hA c₀
  have hp (d : Paths n m) := land_always T hpos d
  have hp' (d : Paths n m) : ∀ h, 0 < (terminalLaw q T d).prob h := (hp d).1
  have hm (i : U) (e : Mask n) : 0 < (μ i).prob e := by
    obtain ⟨d,rfl⟩ := hs i
    rw [reveals]
    exact (land T d c₀).μpos e
  have ht' := law_pos α hun (m := m)
  refine ⟨reset_pos hs ht' hp',?_,?_,?_,?_⟩
  · exact reset_keeps hs ht' (fun h => (z h,x h)) q (fun d => keep_pair q (land T d))
  · intro i
    refine (average hs ht' (fun d => (terminalLaw q T d).prob i)).trans ?_
    exact (realization α T (fun u => (output q u).prob i)).trans (hrow i)
  · intro δ hδ
    rw [flag_probability]
    exact hflag _ hδ
  · refine le_trans ?_ (merge_signal hs ht' hp' z q (fun d => keep_old q (land T d)) hr μ hm x
      fine more Y)
    simp only [reveals]
    rw [← realization] at hloss
    exact hloss

end SampleCompression.WalkReset
