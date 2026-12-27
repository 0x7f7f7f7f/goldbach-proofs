import Conjectures.SampleCompression.QuadraticBound.SharedCost
import Conjectures.SampleCompression.QuadraticBound.GlobalPotential

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GuardedWalk

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.InitialCost SampleCompression.FinalCost SampleCompression.GibbsBudget
  SampleCompression.FrozenBudget SampleCompression.StepTails SampleCompression.RootEdges
  SampleCompression.LeafAncestry SampleCompression.ExitCapital SampleCompression.Exceptional
  SampleCompression.StoppedCost SampleCompression.EntryGuard SampleCompression.SharedSegment
  SampleCompression.SharedSegment.Walk SampleCompression.SharedCost SampleCompression.GlobalPotential

variable {n m k lag : ℕ} {H I J : Type*} [Fintype H] [Fintype I] [DecidableEq I]
  {q r : Law H} {z : H → I} {Y : H → Mask n} {a : Fin n → ℝ}

def weights (z : H → I) (q : Law H) : Law I where
  prob := push q.prob z
  nonneg := Prices.push_nonneg q.nonneg z
  total := (mass_push _ _).trans q.total

omit [Fintype I] in
lemma cell_pos (hz : Function.Surjective z) (hq : ∀ h, 0 < q.prob h) (c : I) :
    0 < push q.prob z c := by
  obtain ⟨x,rfl⟩ := hz c
  exact push_pos q.nonneg z (hq x)

def localLaw (hz : Function.Surjective z) (hq : ∀ h, 0 < q.prob h) (c : I) :=
  inside z c q (cell_pos hz hq c)

abbrev Family (z : H → I) (n : ℕ) := States n (Fiber z)

def localTable (z : H → I) (Y : H → Mask n) (c : I) (h : Fiber z c) : Mask n := Y h.val

def reconstruct (w : Law I) (s : Family z n) (h : H) :=
  w.prob (z h) * (s (z h)).q.prob ⟨h,rfl⟩

lemma reconstruct_fiber (w : Law I) (s : Family z n) (c : I) (h : Fiber z c) :
    reconstruct w s h.val = w.prob c * (s c).q.prob h := by
  rcases h with ⟨x,hx⟩
  subst c
  rfl

lemma reconstruct_push (w : Law I) (s : Family z n) : push (reconstruct w s) z = w.prob := by
  funext c
  rw [← restrict_total]
  simp only [reconstruct_fiber,← mul_sum,Law.total,mul_one]

def assemble (w : Law I) (s : Family z n) : Law H where
  prob := reconstruct w s
  nonneg h := mul_nonneg (w.nonneg _) (Law.nonneg _ _)
  total := by
    change mass _ = 1
    rw [← mass_push (reconstruct w s) z,reconstruct_push]
    exact w.total

lemma law_ext {X : Type*} [Fintype X] {a b : Law X} (h : a.prob = b.prob) : a = b := by
  cases a; cases b; cases h; rfl

lemma assembled_positive (hz : Function.Surjective z) (hq : ∀ h, 0 < q.prob h)
    {s : Family z n} (hs : suitable s) (h : H) :
    0 < (assemble (weights z q) s).prob h := mul_pos (cell_pos hz hq _) (hs.1 _ _)

lemma assembled_inside {w : Law I} (hw : ∀ c, 0 < w.prob c) (s : Family z n) (c : I)
    (hp : 0 < push (assemble w s).prob z c) :
    inside z c (assemble w s) hp = (s c).q := by
  apply law_ext
  funext x
  change reconstruct w s x.val / push (reconstruct w s) z c = _
  rw [reconstruct_fiber w s c x,reconstruct_push,mul_div_cancel_left₀ _ (hw c).ne']

lemma assembled_start (hz : Function.Surjective z) (hq : ∀ h, 0 < q.prob h)
    {s : Family z n} (hs : ∀ c, (s c).q = localLaw hz hq c) :
    assemble (weights z q) s = q := by
  apply law_ext
  funext x
  change push q.prob z (z x) * (s (z x)).q.prob ⟨x,rfl⟩ = _
  rw [hs]
  exact mul_div_cancel₀ _ (cell_pos hz hq _).ne'

def overhead (q r : Law H) (z : H → I) :=
  entropy (push q.prob z) - kl (push q.prob z) (push r.prob z)

def full (q r : Law H) (μ : Law (Mask n)) (z : H → I) (Y : H → Mask n) :=
  valAt q r μ (fun d h => (z h, read Y d h))

theorem assembled_value (hz : Function.Surjective z) (hq : ∀ h, 0 < q.prob h)
    (hr : ∀ h, 0 < r.prob h) (Y : H → Mask n) (s : Family z n)
    {μ : Law (Mask n)} (hm : ∀ c, (s c).μ = μ) :
    full (assemble (weights z q) s) r μ z Y =
      overhead q r z + SharedCost.value (weights z q) (localLaw hz hr) (localTable z Y) s := by
  let w := weights z q
  have hw (c : I) : 0 < w.prob c := cell_pos hz hq c
  have he : push (assemble w s).prob z = push q.prob z := reconstruct_push _ _
  rw [full,GlobalPotential.split hr μ z (read Y),he]
  refine congrArg (fun x => overhead q r z + x) ?_
  unfold SharedCost.value avg
  refine sum_congr rfl fun c _ => ?_
  have hp : 0 < push (assemble w s).prob z c := by rw [he]; exact hw c
  rw [piece,inside_value z c _ _ hp (cell_pos hz hr c),assembled_inside hw,he]
  unfold Tree.value
  simp only [hm]
  rfl

variable {g : I → Base n} {s : Family z n} {K : Kernels n (Fiber z)}
  {p : ∀ c, Fiber z c → ℝ} {b B C A t : ℝ} [Fintype J] [DecidableEq J]
  {T : Walk g J (Fiber z) C m s} {α : Law (Fin n)}

structure Initialized (hz : Function.Surjective z) (hq : ∀ h, 0 < q.prob h)
    (hr : ∀ h, 0 < r.prob h) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (Y : H → Mask n) (k : ℕ) (g : I → Base n) (s : Family z n)
    (K : Kernels n (Fiber z)) (p : ∀ c, Fiber z c → ℝ) : Prop where
  rates : ∀ c, (g c).a = a
  mask : ∀ c, (s c).μ = product a ha
  rows : ∀ c, (s c).q = localLaw hz hq c
  ready : ∀ c, Ready (s c) (g c) (K c) (localLaw hz hr c) (localTable z Y c) (p c) k

omit [Fintype I] in
theorem setup (hz : Function.Surjective z) (hq : ∀ h, 0 < q.prob h)
    (hr : ∀ h, 0 < r.prob h) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hs : ∀ i, a i ≤ 51/100) (hv : VC Y k) :
    ∃ g s K p, Initialized hz hq hr ha Y k g s K p := by
  have existsAt (c : I) := initializer (q := localLaw hz hq c) (r := localLaw hz hr c)
    (inside_pos z c hq) (inside_pos z c hr) ha hs
    (Y := localTable z Y c) (restrict_vc hv Subtype.val)
  choose p D K hd using existsAt
  exact ⟨fun c => gibbsBase ha hs (r := localLaw hz hr c) (inside_pos z c hr) (localTable z Y c) (p c),
    fun c => SegmentBudget.start (localLaw hz hq c) ha (D c),K,p,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,hd⟩

omit [Fintype I] in
theorem finish_eq (T : Walk g J (Fiber z) C m s) (f h : Family z n → ℝ)
    (hf : T.always suitable) (he : ∀ u, suitable u → f u = h u) (α : Law (Fin n)) :
    T.finish α f = T.finish α h :=
  le_antisymm (T.finish_mono _ _ _ (T.always_mono hf (fun u hu => (he u hu).le)))
    (T.finish_mono _ _ _ (T.always_mono hf (fun u hu => (he u hu).symm.le)))

def budget (n m k lag : ℕ) (A b B C t : ℝ) :=
  costBound n m k b B C (m * (A/b + Exceptional.tail n m b B t) + lag)

section Fixed

variable {hz : Function.Surjective z} {hq : ∀ h, 0 < q.prob h}
  {hr : ∀ h, 0 < r.prob h} {ha : ∀ i, 0 < a i ∧ a i < 1}
  (h : Initialized hz hq hr ha Y k g s K p)

include h

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma Initialized.initial_suitable : suitable s := by
  refine ⟨?_,fun c => ⟨_,ha,h.mask c⟩,fun c d => (h.mask c).trans (h.mask d).symm⟩
  intro c
  rw [h.rows]
  exact inside_pos z c hq

omit [Fintype I] in
theorem Initialized.ending (hT : T.Runs K b B (beginAt g (Fiber z))) (hw : T.sameSteps) :
    T.always suitable := by
  refine T.suitable_end hT hw h.initial_suitable ?_
  exact fun c d => (h.rates c).trans (h.rates d).symm

theorem Initialized.row (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) (T : Walk g J (Fiber z) C m s) (x : H) :
    T.finish α (fun u => (assemble (weights z q) u).prob x) = q.prob x := by
  change T.finish α (fun u => (weights z q).prob (z x) * (u (z x)).q.prob ⟨x,rfl⟩) = _
  rw [finish_scale,T.row_martingale α hun]
  exact congrArg (fun P : Law H => P.prob x) (assembled_start hz hq h.rows)

theorem Initialized.flag (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (hT : T.Runs K b B (beginAt g (Fiber z))) (hb : 0 < b)
    (ht : Params (12*B) t) {δ : ℝ} (hδ : 0 < δ) :
    hit K (weights z q) α δ (beginAt g (Fiber z)) T ≤ Exceptional.tail n m b B t / δ :=
  flag_bound _ hun h.ready hT hb ht hδ

theorem Initialized.loss (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (hT : T.Runs K b B (beginAt g (Fiber z))) (hw : T.sameSteps)
    (hb : 0 < b) (ht : Params (12*B) t) (hc : 0 ≤ C)
    (hl : Limits K (weights z q) A b (beginAt g (Fiber z)) T lag) (hA : 0 ≤ A)
    (c₀ : I) :
    full q r (product a ha) z Y - budget n m k lag A b B C t ≤
      T.finish α (fun u => full (assemble (weights z q) u) r (u c₀).μ z Y) := by
  have he := joint_cost hun h.ready (fun c => inside_pos z c hr) hT hb ht hc hl hA
  have hs := assembled_value hz hq hr Y s h.mask
  rw [assembled_start hz hq h.rows] at hs
  have he' (u : Family z n) (hu : suitable u) :
      full (assemble (weights z q) u) r (u c₀).μ z Y = overhead q r z +
        SharedCost.value (weights z q) (localLaw hz hr) (localTable z Y) u :=
    assembled_value hz hq hr Y u (fun c => hu.2.2 c c₀)
  rw [hs,finish_eq T _ _ (h.ending hT hw) he',finish_add,finish_const]
  unfold budget
  linarith only [he]

end Fixed

end SampleCompression.GuardedWalk
