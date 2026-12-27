import Conjectures.SampleCompression.QuadraticBound.EntryGuard

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.SharedSegment

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.InitialCost SampleCompression.FinalCost SampleCompression.GibbsBudget
  SampleCompression.FrozenBudget SampleCompression.StepTails
  SampleCompression.LeafAncestry SampleCompression.ExitCapital SampleCompression.Exceptional
  SampleCompression.StoppedCost SampleCompression.EntryGuard

variable {n m k : ℕ} {I J : Type*} {H : I → Type*} [∀ c, Fintype (H c)]
  {g : I → Base n} {C b B t : ℝ}

abbrev States (n : ℕ) (H : I → Type*) [∀ c, Fintype (H c)] := ∀ c, State (H c) (Mask n)
abbrev Fronts (n : ℕ) (H : I → Type*) := ∀ c, Front n (H c)
abbrev Kernels (n : ℕ) (H : I → Type*) [∀ c, Fintype (H c)] := ∀ c, Kernel (Mask n) (H c)
abbrev Frames (g : I → Base n) (J : Type*) (C : ℝ) (s : States n H) :=
  ∀ c, Frame (g c) J C (s c)

variable [Fintype J] [DecidableEq J] {s : States n H}

def next (F : Frames g J C s) (i : Fin n) (a : Bool) : States n H :=
  fun c => (branch (F c) i a).next

def after (K : Kernels n H) (P : Fronts n H) (F : Frames g J C s) (i : Fin n) (a : Bool) :
    Fronts n H := fun c => child (F c) (K c) (P c) i a

def beginAt (g : I → Base n) (H : I → Type*) : Fronts n H := fun c => first (g c) (H c)

inductive Walk (g : I → Base n) (J : Type*) [Fintype J] [DecidableEq J]
    (H : I → Type*) [∀ c, Fintype (H c)] (C : ℝ) : ℕ → States n H → Type _ where
  | stop {m : ℕ} {s : States n H} : Walk g J H C m s
  | node {m : ℕ} {s : States n H} (F : Frames g J C s)
      (plus : ∀ i, Walk g J H C m (next F i true))
      (minus : ∀ i, Walk g J H C m (next F i false)) :
      Walk g J H C (m+1) s

namespace Walk

def project (c : I) : {m : ℕ} → {s : States n H} → Walk g J H C m s →
    Segment (g c) J (H c) C m (s c)
  | _, _, .stop => .stop
  | _, _, .node F a e => .node (F c) (fun i => project c (a i)) (fun i => project c (e i))

def finish (α : Law (Fin n)) (f : States n H → ℝ) :
    {m : ℕ} → {s : States n H} → Walk g J H C m s → ℝ
  | _, s, .stop => f s
  | _, _, .node _ a e => ∑ i, α.prob i * ((finish α f (a i) + finish α f (e i))/2)

theorem finish_cell (α : Law (Fin n)) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (c : I) (f : State (H c) (Mask n) → ℝ) (T : Walk g J H C m s) :
    finish α (fun s => f (s c)) T = Tree.finish f (T.project c).tree := by
  induction T with
  | stop => rfl
  | node F a e ha he =>
    rw [finish,project,Segment.tree.eq_def,Tree.finish]
    refine sum_congr rfl fun i _ => ?_
    rw [ha i,he i,hun,(F c).uniform]
    rfl

theorem finish_const (α : Law (Fin n)) (r : ℝ) (T : Walk g J H C m s) :
    T.finish α (fun _ => r) = r := by
  induction T with
  | stop => rfl
  | node F a e ha he =>
    rw [finish]
    simp only [ha,he,← sum_mul,α.total]
    ring

theorem finish_add (α : Law (Fin n)) (f h : States n H → ℝ) (T : Walk g J H C m s) :
    T.finish α (fun x => f x + h x) = T.finish α f + T.finish α h := by
  induction T with
  | stop => rfl
  | node F a e ha he =>
    rw [finish,finish,finish,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ha i,he i]
    ring

theorem finish_scale (α : Law (Fin n)) (f : States n H → ℝ) (r : ℝ) (T : Walk g J H C m s) :
    T.finish α (fun x => r * f x) = r * T.finish α f := by
  induction T with
  | stop => rfl
  | node F a e ha he =>
    rw [finish,finish,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ha i,he i]
    ring

theorem finish_sum {U : Type*} [Fintype U] (α : Law (Fin n)) (f : U → States n H → ℝ)
    (T : Walk g J H C m s) :
    T.finish α (fun x => ∑ c, f c x) = ∑ c, T.finish α (f c) := by
  induction T with
  | stop => rfl
  | node F a e ha he =>
    rw [finish]
    simp only [ha,he,← sum_add_distrib,div_eq_mul_inv,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by rw [finish]; simp only [div_eq_mul_inv]

theorem row_martingale (α : Law (Fin n)) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (c : I) (h : H c) (T : Walk g J H C m s) :
    T.finish α (fun x => (x c).q.prob h) = (s c).q.prob h := by
  rw [finish_cell α hun c (fun x => x.q.prob h)]
  exact Tree.finish_row _ _

def always (f : States n H → Prop) :
    {m : ℕ} → {s : States n H} → Walk g J H C m s → Prop
  | _, s, .stop => f s
  | _, _, .node _ a e => ∀ i, always f (a i) ∧ always f (e i)

theorem finish_mono (α : Law (Fin n)) (f h : States n H → ℝ) (T : Walk g J H C m s)
    (hle : T.always (fun x => f x ≤ h x)) : T.finish α f ≤ T.finish α h := by
  induction T with
  | stop => exact hle
  | node F a e ha he =>
    rw [always] at hle
    rw [finish,finish]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add (ha i (hle i).1) (he i (hle i).2)) (by norm_num)) (α.nonneg i)

variable {K : Kernels n H} {P : Fronts n H} {T : Walk g J H C m s}

def Runs (K : Kernels n H) (b B : ℝ) (P : Fronts n H) (T : Walk g J H C m s) :=
  ∀ c, Run (K c) b B (P c) (T.project c)

theorem runs_node {F : Frames g J C s}
    {a : ∀ i, Walk g J H C m (next F i true)} {e : ∀ i, Walk g J H C m (next F i false)}
    (hr : Runs K b B P (Walk.node F a e)) :
    (∀ c, Control (K c) (P c) (F c) b B) ∧
    ∀ i, Runs K b B (after K P F i true) (a i) ∧ Runs K b B (after K P F i false) (e i) := by
  have he' (c : I) := hr c
  simp only [project,Run] at he'
  exact ⟨fun c => (he' c).1,fun i =>
    ⟨fun c => ((he' c).2 i).1,fun c => ((he' c).2 i).2⟩⟩

def sameSteps : {m : ℕ} → {s : States n H} → Walk g J H C m s → Prop
  | _, _, .stop => True
  | _, _, .node F a e =>
    (∀ c d, (F c).w = (F d).w) ∧ ∀ i, sameSteps (a i) ∧ sameSteps (e i)

def suitable (s : States n H) : Prop :=
  (∀ c h, 0 < (s c).q.prob h) ∧ (∀ c, ProductLaw (s c).μ) ∧ ∀ c d, (s c).μ = (s d).μ

theorem suitable_end (hr : T.Runs K b B P) (hw : T.sameSteps) (hs : suitable s)
    (heq : ∀ c d, (P c).rates = (P d).rates) :
    T.always suitable := by
  induction T generalizing P with
  | stop => exact hs
  | @node m s F a e ha he =>
    obtain ⟨hh,hnext⟩ := runs_node hr
    rw [sameSteps] at hw
    have hc (i : Fin n) (u : Bool) (c d : I) :
        (after K P F i u c).rates = (after K P F i u d).rates := by
      change nextRates (F c) i u = nextRates (F d) i u
      rw [nextRates,nextRates,(hh c).rates,(hh d).rates,heq c d,hw.1 c d]
    have hn (i : Fin n) (u : Bool) : suitable (next F i u) := by
      refine ⟨fun c => row_next (hs.1 c) _,?_,?_⟩
      · intro c
        cases u
        · exact (product_next (F c) i).2
        · exact (product_next (F c) i).1
      · have hmask (c : I) : (next F i u c).μ.prob = weight (productCoins (after K P F i u c).rates) := by
          cases u
          · change ((F c).step i).move.flip.next.μ.prob = weight (productCoins
              (Function.update (F c).r i ((F c).r i + -(F c).w i)))
            rw [← sub_eq_add_neg]
            exact ((F c).step i).new_mask.2
          · exact ((F c).step i).new_mask.1
        intro c d
        have hprob : (next F i u c).μ.prob = (next F i u d).μ.prob := by
          rw [hmask,hmask,hc i u c d]
        have eqL {p q : Law (Mask n)} (h : p.prob = q.prob) : p = q := by
          cases p; cases q; cases h; rfl
        exact eqL hprob
    rw [always]
    exact fun i => ⟨ha i (hnext i).1 (hw.2 i).1 (hn i true) (hc i true),
      he i (hnext i).2 (hw.2 i).2 (hn i false) (hc i false)⟩

theorem always_mono (T : Walk g J H C m s) {f h : States n H → Prop}
    (hf : T.always f) (he : ∀ u, f u → h u) : T.always h := by
  induction T with
  | stop => exact he _ hf
  | node F a e ha hc =>
    rw [always] at hf ⊢
    exact fun i => ⟨ha i (hf i).1,hc i (hf i).2⟩

end Walk
end SampleCompression.SharedSegment
