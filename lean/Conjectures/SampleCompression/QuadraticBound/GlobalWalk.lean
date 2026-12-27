import Conjectures.SampleCompression.QuadraticBound.GuardedWalk

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GlobalWalk

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.InitialCost SampleCompression.FinalCost SampleCompression.GibbsBudget
  SampleCompression.FrozenBudget SampleCompression.StepTails SampleCompression.RootEdges
  SampleCompression.LeafAncestry SampleCompression.ExitCapital SampleCompression.Exceptional
  SampleCompression.StoppedCost SampleCompression.EntryGuard SampleCompression.SharedSegment
  SampleCompression.SharedSegment.Walk SampleCompression.SharedCost SampleCompression.GlobalPotential
  SampleCompression.GuardedWalk SampleCompression.Teaching.TraceEntropy

variable {n m k lag : ℕ} {H X Z J : Type*} [Fintype H] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z] {q r : Law H} {Y : H → Mask n} {a : Fin n → ℝ}
  {z : H → Z} {x : H → X}

abbrev Cell (z : H → Z) (x : H → X) := ↥(Set.range (fun h => (z h, x h)))

def label (z : H → Z) (x : H → X) : H → Cell z x :=
  Set.rangeFactorization (fun h => (z h, x h))

omit [Fintype H] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] in
lemma onto (z : H → Z) (x : H → X) : Function.Surjective (label z x) :=
  Set.rangeFactorization_surjective

abbrev Stage (z : H → Z) (x : H → X) (n : ℕ) := Family (label z x) n

def output (q : Law H) (u : Stage z x n) := assemble (weights (label z x) q) u

omit [Fintype Z] [Fintype X] in
lemma keeps (q : Law H) (u : Stage z x n) : push (output q u).prob (label z x) =
    push q.prob (label z x) := reconstruct_push _ _

omit [Fintype Z] [Fintype X] in
lemma keep_reading {U : Type*} [DecidableEq U] (q : Law H) (u : Stage z x n)
    (f : Cell z x → U) :
    push (output q u).prob (f ∘ label z x) = push q.prob (f ∘ label z x) := by
  have he (p : H → ℝ) (v : U) : push p (f ∘ label z x) v =
      ∑ c, push p (label z x) c * (if f c = v then 1 else 0) := by
    rw [push_sum]
    simp [push,mass,cut,Function.comp]
  funext v
  rw [he,he,keeps]

omit [Fintype Z] [Fintype X] in
theorem keep_old (q : Law H) (u : Stage z x n) :
    push (output q u).prob z = push q.prob z := keep_reading q u (fun c => c.val.1)

omit [Fintype Z] [Fintype X] in
theorem keep_pair (q : Law H) (u : Stage z x n) :
    push (output q u).prob (fun h => (z h,x h)) = push q.prob (fun h => (z h,x h)) :=
  keep_reading q u Subtype.val

theorem normalize (q r : Law H) (μ : Law (Mask n)) (z : H → Z) (x : H → X) (Y : H → Mask n) :
    GlobalPotential.value q r μ z x Y = full q r μ (label z x) Y - obs q z := by
  rw [GlobalPotential.value,full]
  refine congrArg (fun y => y - obs q z) ?_
  apply le_antisymm
  · apply refine_reading
    intro d i j he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact Prod.ext (congrArg Subtype.val h1) h2
  · apply refine_reading
    intro d i j he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext h1) h2

variable {g : Cell z x → Base n} {s : Stage z x n} {K : Kernels n (Fiber (label z x))}
  {p : ∀ c, Fiber (label z x) c → ℝ} {b B C A t : ℝ} [Fintype J] [DecidableEq J]
  {T : Walk g J (Fiber (label z x)) C m s} {α : Law (Fin n)}
  {hq : ∀ h, 0 < q.prob h} {hr : ∀ h, 0 < r.prob h} {ha : ∀ i, 0 < a i ∧ a i < 1}

omit [Fintype Z] [Fintype X] in
theorem setup (z : H → Z) (x : H → X)
    (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hs : ∀ i, a i ≤ 51/100) (hv : VC Y k) :
    ∃ g s K p, Initialized (onto z x) hq hr ha Y k g s K p :=
  GuardedWalk.setup (onto z x) hq hr ha hs hv

theorem segment (h : Initialized (onto z x) hq hr ha Y k g s K p)
    (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (hT : T.Runs K b B (beginAt g (Fiber (label z x)))) (hw : T.sameSteps)
    (hb : 0 < b) (ht : Params (12*B) t) (hc : 0 ≤ C)
    (hl : Limits K (weights (label z x) q) A b (beginAt g (Fiber (label z x))) T lag)
    (hA : 0 ≤ A) (c₀ : Cell z x) :
    T.always (fun u => (∀ i, 0 < (output q u).prob i) ∧ suitable u) ∧
    (∀ i, T.finish α (fun u => (output q u).prob i) = q.prob i) ∧
    (∀ δ : ℝ, 0 < δ →
      hit K (weights (label z x) q) α δ (beginAt g (Fiber (label z x))) T ≤
       Exceptional.tail n m b B t / δ) ∧
    GlobalPotential.value q r (product a ha) z x Y - budget n m k lag A b B C t ≤
      T.finish α (fun u => GlobalPotential.value (output q u) r (u c₀).μ z x Y) := by
  have hs := h.ending hT hw
  refine ⟨T.always_mono hs (fun u hu => ⟨assembled_positive (onto z x) hq hu,hu⟩),
    h.row hun T,fun _ hδ => h.flag hun hT hb ht hδ,?_⟩
  have hf (u : Stage z x n) (_ : suitable u) :
      GlobalPotential.value (output q u) r (u c₀).μ z x Y =
        full (output q u) r (u c₀).μ (label z x) Y + (-obs q z) := by
    rw [normalize,obs_entropy,keep_old,← obs_entropy,sub_eq_add_neg]
  rw [normalize,finish_eq T _ _ hs hf,finish_add,finish_const]
  unfold output
  linarith only [h.loss hun hT hw hb ht hc hl hA c₀]

end SampleCompression.GlobalWalk
