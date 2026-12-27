import Mathlib
import Conjectures.Erdos.P89.GraphLaw

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- LimitPoint -/
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {l : Filter ι} {k : Filter κ} {m n r : ι → Measure X} {μ : Measure X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Below (l : Filter ι) (m n : ι → Measure X) : Prop :=
  ∃ e : ι → ℝ≥0∞, Tendsto e l (𝓝 0) ∧
    ∀ᶠ i in l, ∀ s, MeasurableSet s → m i s ≤ n i s + e i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Below.comp (h : Below l m n) {φ : κ → ι} (hφ : Tendsto φ k l) :
    Below k (m ∘ φ) (n ∘ φ) := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨_,he.comp hφ,hφ.eventually hh⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Below.trans (h : Below l m n) (h' : Below l n r) : Below l m r := by
  obtain ⟨e,he,hh⟩ := h
  obtain ⟨f,hf,hf'⟩ := h'
  refine ⟨fun i => f i + e i,by simpa using hf.add he,?_⟩
  filter_upwards [hh,hf'] with i hi hi' s hs
  rw [← add_assoc]
  exact (hi s hs).trans (add_le_add_left (hi' s hs) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Below.map (h : Below l m n) {f : ι → X → Y} (hf : ∀ i, Measurable (f i)) :
    Below l (fun i => (m i).map (f i)) (fun i => (n i).map (f i)) := by
  obtain ⟨e,he,hh⟩ := h
  refine ⟨e,he,?_⟩
  filter_upwards [hh] with i hi s hs
  rw [Measure.map_apply (hf i) hs,Measure.map_apply (hf i) hs]
  exact hi _ (hf i hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem map_prob (h : IsProbabilityMeasure μ) {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (ProbabilityMeasure.map (⟨μ,h⟩ : ProbabilityMeasure X) f).2

variable [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def asProb (μ : Measure X) (hp : IsProbabilityMeasure μ) : ProbabilityMeasure X := ⟨μ,hp⟩

structure Weak (l : Filter ι) (m : ι → Measure X) (μ : Measure X) : Prop where
  prob : ∀ i, IsProbabilityMeasure (m i)
  limit : IsProbabilityMeasure μ
  tendsto : Tendsto (fun i => asProb (m i) (prob i))
    l (𝓝 (asProb μ limit))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.comp (h : Weak l m μ) {φ : κ → ι} (hφ : Tendsto φ k l) :
    Weak k (m ∘ φ) μ := ⟨fun i => h.prob (φ i),h.limit,h.tendsto.comp hφ⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.same (h : Weak l m μ) (he : m =ᶠ[l] n) (hp : ∀ i, IsProbabilityMeasure (n i)) :
    Weak l n μ := by
  refine ⟨hp,h.limit,h.tendsto.congr' ?_⟩
  exact he.mono fun _ hi => ProbabilityMeasure.toMeasure_injective hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.unique [T2Space (ProbabilityMeasure X)] [l.NeBot]
    (h : Weak l m μ) {ν : Measure X} (h' : Weak l m ν) : μ = ν :=
  congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h.tendsto h'.tendsto)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.test (h : Weak l m μ) (f : BoundedContinuousFunction X ℝ) :
    Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂μ)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto f

variable [HasOuterApproxClosed X]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.open_le (h : Weak l m μ) {s : Set X} (hs : IsOpen s) :
    μ s ≤ liminf (fun i => m i s) l :=
  ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.closed_le (h : Weak l m μ) {s : Set X} (hs : IsClosed s) :
    limsup (fun i => m i s) l ≤ μ s :=
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hs

variable [l.IsCountablyGenerated]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.of_below (h : Weak l m μ) (hb : Below l m n)
    (hp : ∀ i, IsProbabilityMeasure (n i)) : Weak l n μ := by
  obtain ⟨e,he,hh⟩ := hb
  refine ⟨hp,h.limit,tendsto_of_forall_isOpen_le_liminf' ?_⟩
  intro s hs
  change μ s ≤ liminf (fun i => n i s) l
  rw [← ENNReal.liminf_add_of_right_tendsto_zero he]
  exact (h.open_le hs).trans (liminf_le_liminf (hh.mono fun i hi => hi s hs.measurableSet))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.map (h : Weak l m μ) {f : X → Y} (hf : Measurable f)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) :
    Weak l (fun i => (m i).map f) (μ.map f) := by
  refine ⟨fun i => map_prob (h.prob i) hf,map_prob h.limit hf,
    tendsto_of_forall_isOpen_le_liminf' ?_⟩
  intro s hs
  change μ.map f s ≤ liminf (fun i => (m i).map f s) l
  simp only [Measure.map_apply hf hs.measurableSet]
  refine le_trans ?_ ((h.open_le (isOpen_interior (s:=f ⁻¹' s))).trans
    (liminf_le_liminf (Eventually.of_forall fun i => measure_mono interior_subset)))
  apply measure_mono_ae
  filter_upwards [hc] with x hx hxs
  exact mem_interior_iff_mem_nhds.mpr (hx (hs.mem_nhds hxs))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {l : Filter ι} {k : Filter κ} {m n r : ι → Measure X} {μ : Measure X}
variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [SecondCountableTopology X]
    [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [SecondCountableTopology Y]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.prod {p : ι → Measure Y} {ν : Measure Y} (h : Weak l m μ) (h' : Weak l p ν) :
    Weak l (fun i => (m i).prod (p i)) (μ.prod ν) := by
  exact ⟨fun i => (ProbabilityMeasure.prod (asProb _ (h.prob i))
    (asProb _ (h'.prob i))).2, (ProbabilityMeasure.prod (asProb _ h.limit)
      (asProb _ h'.limit)).2, (ProbabilityMeasure.continuous_prod.tendsto _).comp
        (h.tendsto.prodMk_nhds h'.tendsto)⟩

omit [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weak_dirac {u : ι → X} {a : X} (h : Tendsto u l (𝓝 a)) :
    Weak l (fun i => Measure.dirac (u i)) (Measure.dirac a) :=
  ⟨fun _ => inferInstance,inferInstance,(continuous_diracProba.tendsto _).comp h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.constant (h : Weak l m μ) {u : ι → Y} {a : Y} (hu : Tendsto u l (𝓝 a)) :
    Weak l (fun i => (m i).map (fun x => (x,u i))) (μ.map (fun x => (x,a))) := by
  have := h.limit
  have : ∀ i, IsProbabilityMeasure (m i) := h.prob
  simpa only [Measure.prod_dirac] using h.prod (weak_dirac hu)

variable [l.IsCountablyGenerated]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.vary [PseudoMetricSpace Z] [BorelSpace Z]
    (h : Weak l m μ) {u : ι → Y} {a : Y} (hu : Tendsto u l (𝓝 a))
    {f : X × Y → Z} (hf : Measurable f)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f (x,a)) :
    Weak l (fun i => (m i).map (fun x => f (x,u i))) (μ.map (fun x => f (x,a))) := by
  have hc' : ∀ᵐ z ∂μ.map (fun x => (x,a)), ContinuousAt f z :=
    (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_of_continuousAt f)).mpr hc
  have he (p : Measure X) (b : Y) :
      (p.map (fun x => (x,b))).map f = p.map (fun x => f (x,b)) :=
    Measure.map_map hf (measurable_id.prodMk measurable_const)
  simpa only [he] using (h.constant hu).map hf hc'

variable {M : ι → Measure (X × Y)} {P : Measure (X × Y)}
    {v : ι → Measure Y}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.independent [l.NeBot] (h : Weak l M P) (hm : ∀ i, IsProbabilityMeasure (m i))
    (hv : ∀ i, IsProbabilityMeasure (v i))
    (hb : Below l M (fun i => (m i).prod (v i))) :
    Weak l m P.fst ∧ Weak l v P.snd ∧ P = P.fst.prod P.snd := by
  have : ∀ i, IsProbabilityMeasure (m i) := hm
  have : ∀ i, IsProbabilityMeasure (v i) := hv
  have h₁ : Weak l m P.fst := by
    apply (h.map measurable_fst (Eventually.of_forall (fun _ => continuous_fst.continuousAt))).of_below _ hm
    have hb' := hb.map (f:=fun _ => Prod.fst) (fun _ => measurable_fst)
    simpa only [Measure.map_fst_prod,measure_univ,one_smul] using hb'
  have h₂ : Weak l v P.snd := by
    apply (h.map measurable_snd (Eventually.of_forall (fun _ => continuous_snd.continuousAt))).of_below _ hv
    have hb' := hb.map (f:=fun _ => Prod.snd) (fun _ => measurable_snd)
    simpa only [Measure.map_snd_prod,measure_univ,one_smul] using hb'
  exact ⟨h₁,h₂,(h.of_below hb (fun i => by infer_instance)).unique (h₁.prod h₂)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.iid [l.NeBot] {M : ι → Measure (X × X)} {P : Measure (X × X)}
    (h : Weak l M P) (hm : ∀ i, IsProbabilityMeasure (m i))
    (hb : Below l M (fun i => (m i).prod (m i))) :
    Weak l m P.fst ∧ P = P.fst.prod P.fst := by
  obtain ⟨h₁,h₂,he⟩ := h.independent hm hm hb
  rw [← h₁.unique h₂] at he
  exact ⟨h₁,he⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {l : Filter ι} {k : Filter κ} {m n r : ι → Measure X} {μ : Measure X}

variable [TopologicalSpace X] [BorelSpace X]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weak_subseq [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] {m : ℕ → Measure X}
    (hm : ∀ i, IsProbabilityMeasure (m i)) {s : Set X} (hs : IsCompact s)
    (hs' : ∀ i, ∀ᵐ x ∂m i, x ∈ s) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ), StrictMono φ ∧ Weak atTop (m ∘ φ) μ := by
  let u := fun i => asProb _ (hm i)
  have hc : IsCompact (closure (range u)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    refine fun ε _ => ⟨s,hs,?_⟩
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact (show m i sᶜ = 0 from hs' i).le.trans bot_le
  obtain ⟨ν,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x:=u) (fun i => subset_closure (mem_range_self i))
  exact ⟨ν,φ,hφ,fun i => hm (φ i),ν.2,ht⟩

variable [TopologicalSpace.PseudoMetrizableSpace X] [l.NeBot]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.open_bound (h : Weak l m μ) {s : Set X} (hs : IsOpen s)
    {a : ℝ≥0∞} (ha : ∀ᶠ i in l, m i s ≤ a) : μ s ≤ a :=
  (h.open_le hs).trans (liminf_le_of_frequently_le ha.frequently)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.closed_bound (h : Weak l m μ) {s : Set X} (hs : IsClosed s)
    {a : ℝ≥0∞} (ha : ∀ᶠ i in l, a ≤ m i s) : a ≤ μ s :=
  (le_limsup_of_frequently_le ha.frequently).trans (h.closed_le hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.support (h : Weak l m μ) {s : Set X} (hs : IsClosed s)
    (ha : ∀ᶠ i in l, ∀ᵐ x ∂m i, x ∈ s) : ∀ᵐ x ∂μ, x ∈ s := by
  apply le_bot_iff.mp
  exact h.open_bound hs.isOpen_compl (ha.mono fun i hi => (show m i sᶜ = 0 from hi).le)

omit [l.NeBot] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.map_cont [l.IsCountablyGenerated]
    [TopologicalSpace Y] [BorelSpace Y]
    (h : Weak l m μ) {f : X → Y} (hf : Continuous f) :
    Weak l (fun i => (m i).map f) (μ.map f) :=
  h.map hf.measurable (Eventually.of_forall fun _ => hf.continuousAt)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Pack (E : Type*) := ℝ × E

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pack (x : E) : Pack E := (window x,window x • x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def unpack (p : Pack E) : E := p.1⁻¹ • p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def shell (E : Type*) [NormedAddCommGroup E] :=
  {p : Pack E | 0 ≤ p.1 ∧ p.1 + ‖p.2‖ = 1}

omit [NormedSpace ℝ E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_cont : Continuous (window (E:=E)) :=
  (continuous_const.add continuous_norm).inv₀ (fun x => by change (1:ℝ)+‖x‖ ≠ 0; positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pack_cont : Continuous (pack (E:=E)) :=
  window_cont.prodMk (window_cont.smul continuous_id)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem unpack_pack (x : E) : unpack (pack x) = x :=
  inv_smul_smul₀ (window_pos x).ne' _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pack_shell (x : E) : pack x ∈ shell E := by
  refine ⟨(window_pos x).le,?_⟩
  simp only [pack,norm_smul,Real.norm_of_nonneg (window_pos x).le]
  conv_lhs => lhs; rw [← mul_one (window x)]
  rw [← mul_add]
  exact inv_mul_cancel₀ (by positivity : (1:ℝ)+‖x‖ ≠ 0)

omit [NormedSpace ℝ E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shell_closed : IsClosed (shell E) :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq (continuous_fst.add continuous_snd.norm) continuous_const)

omit [NormedSpace ℝ E] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shell_compact [ProperSpace E] : IsCompact (shell E) := by
  apply (isCompact_closedBall (0 : Pack E) 1).of_isClosed_subset shell_closed
  rintro ⟨a,x⟩ ⟨ha,he⟩
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
    abs_of_nonneg ha,max_le_iff]
  constructor <;> linarith [norm_nonneg x]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unpack_cont {p : Pack E} (h : p.1 ≠ 0) : ContinuousAt unpack p :=
  (continuous_fst.continuousAt.inv₀ h).smul continuous_snd.continuousAt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unpack_meas [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : Measurable (unpack (E:=E)) :=
  measurable_fst.inv.smul measurable_snd

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pack_subseq [ProperSpace E] (m : ℕ → Measure E) [∀ i, IsProbabilityMeasure (m i)] :
    ∃ (μ : Measure (Pack E)) (φ : ℕ → ℕ), StrictMono φ ∧
      Weak atTop (fun i => (m (φ i)).map pack) μ ∧ ∀ᵐ p ∂μ, p ∈ shell E := by
  have ha (i : ℕ) : ∀ᵐ p ∂(m i).map pack, p ∈ shell E :=
    (ae_map_iff pack_cont.measurable.aemeasurable shell_closed.measurableSet).mpr
      (Eventually.of_forall pack_shell)
  obtain ⟨μ,φ,hφ,h⟩ := weak_subseq (m:=fun i => (m i).map pack)
    (fun i => map_prob (by infer_instance) pack_cont.measurable) shell_compact ha
  exact ⟨μ,φ,hφ,h,h.support shell_closed (Eventually.of_forall fun i => ha _)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.expand {m : ℕ → Measure E} {μ : Measure (Pack E)}
    (h : Weak atTop (fun i => (m i).map pack) μ) (ha : ∀ᵐ p ∂μ, p.1 ≠ 0) :
    Weak atTop m (μ.map unpack) := by
  have he : unpack (E:=E) ∘ pack = id := funext unpack_pack
  simpa only [Measure.map_map unpack_meas pack_cont.measurable,he,Measure.map_id] using
    h.map unpack_meas (ha.mono fun _ hp => unpack_cont hp)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Label (K : Type) := K × Row K
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Line (K : Type) := Label K × Label K
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Record (K : Type) := Pack (Line K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def onLine (a : Line K) (t : K) := a.1 + t • a.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def evaluate (z : Line K × Row K) : Label K × Label K :=
  (onLine z.1 z.2.1,onLine z.1 z.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def probeNorm (a : Record K) (t : K) := a.1 / (a.1 + ‖onLine a.2 t‖)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def inspectPair (z : Record K × Row K) : ℝ × ℝ :=
  (probeNorm z.1 z.2.1,probeNorm z.1 z.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def record (z : Line K × Row K) : Record K × Row K := (pack z.1,z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem evaluate_cont : Continuous (evaluate (K:=K)) := by
  unfold evaluate onLine
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem record_cont : Continuous (record (K:=K)) := by
  exact (pack_cont.comp continuous_fst).prodMk continuous_snd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inspect_meas : Measurable (inspectPair (K:=K)) := by
  unfold inspectPair probeNorm onLine
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem onLine_smul (a : Line K) (r : ℝ) (t : K) :
    onLine (r • a) t = r • onLine a t := by
  simp only [onLine,Prod.smul_fst,Prod.smul_snd,smul_add,smul_comm t r]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem probe_pack (a : Line K) (t : K) : probeNorm (pack a) t = window (onLine a t) := by
  have hp := window_pos a
  simp only [probeNorm,pack,onLine_smul,norm_smul,Real.norm_of_nonneg hp.le]
  rw [show window a + window a * ‖onLine a t‖ = window a * (1+‖onLine a t‖) by ring,
    mul_comm (window a),div_mul_eq_div_div_swap,div_self hp.ne',one_div]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inspect_record (z : Line K × Row K) :
    inspectPair (record z) = Prod.map window window (evaluate z) := by
  simp [inspectPair,record,evaluate,probe_pack]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem onLine_zero {a : Line K} (ha : a ≠ 0) :
    ∀ᵐ t ∂volume, onLine a t ≠ 0 := by
  by_cases h : ∃ t, onLine a t = 0
  · obtain ⟨s,hs⟩ := h
    filter_upwards [units_ae s] with t ht he
    have hv : (t-s) • a.2 = 0 := by
      rw [sub_smul]
      unfold onLine at hs he
      exact sub_eq_zero.mpr (add_left_cancel (he.trans hs.symm))
    have hv' := (smul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr ht)
    rw [onLine,hv',smul_zero,add_zero] at hs
    exact ha (Prod.ext hs hv')
  exact Eventually.of_forall fun t ht => h ⟨t,ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def validAt (a : Record K) (t : K) : Prop := a.1 + ‖onLine a.2 t‖ ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem valid_ae {a : Record K} (ha : a ∈ shell (Line K)) :
    ∀ᵐ t ∂volume, validAt a t := by
  by_cases h : a.1 = 0
  · have h₂ : a.2 ≠ 0 := by
      intro he
      have := ha.2
      simp [h,he] at this
    filter_upwards [onLine_zero h₂] with t ht
    simpa [validAt,h] using ht
  exact Eventually.of_forall fun t =>
    ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha.1 (Ne.symm h)) (norm_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inspect_cont {z : Record K × Row K}
    (h : validAt z.1 z.2.1 ∧ validAt z.1 z.2.2) : ContinuousAt inspectPair z := by
  unfold inspectPair probeNorm onLine
  have h₁ : Continuous (fun x : Record K × Row K =>
      x.1.1 + ‖x.1.2.1 + x.2.1 • x.1.2.2‖) := by fun_prop
  have h₂ : Continuous (fun x : Record K × Row K =>
      x.1.1 + ‖x.1.2.1 + x.2.2 • x.1.2.2‖) := by fun_prop
  apply ContinuousAt.prodMk
  · exact continuous_fst.fst.continuousAt.div h₁.continuousAt h.1
  exact continuous_fst.fst.continuousAt.div h₂.continuousAt h.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inspect_valid {μ : Measure (Record K)} {ν : Measure (Row K)}
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ a ∂μ, a ∈ shell (Line K)) (hν : ν ≪ volume) :
    ∀ᵐ z ∂μ.prod ν, validAt z.1 z.2.1 ∧ validAt z.1 z.2.2 := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hμ] with a ha
    have h := valid_ae ha
    exact hν.ae_le (Eventually.and (Measure.quasiMeasurePreserving_fst.ae h)
      (Measure.quasiMeasurePreserving_snd.ae h))
  unfold validAt onLine
  have h₁ : Continuous (fun x : Record K × Row K =>
      x.1.1 + ‖x.1.2.1 + x.2.1 • x.1.2.2‖) := by fun_prop
  have h₂ : Continuous (fun x : Record K × Row K =>
      x.1.1 + ‖x.1.2.1 + x.2.2 • x.1.2.2‖) := by fun_prop
  exact (isOpen_ne_fun h₁ (continuous_const (y:=0))).measurableSet.inter
    (isOpen_ne_fun h₂ (continuous_const (y:=0))).measurableSet

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem iid_event {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s : Set X}
    (h : ∀ᵐ a ∂μ.prod μ, a.1 ∈ s → a.2 ∈ s)
    (hs : 0 < μ s) : ∀ᵐ x ∂μ, x ∈ s := by
  by_contra h'
  have hm : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx hxs
    exact h' (hx.mono fun y hy => hy hxs)
  apply hs.ne'
  simpa [ae_iff] using hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inspect_finite {μ : Measure (Record K)} {ν : Measure (Row K)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hμ : ∀ᵐ a ∂μ, a ∈ shell (Line K)) (hν : ν ≪ volume)
    (h : (μ.prod ν).map inspectPair = ρ.prod ρ)
    (hp : 0 < ρ (Ici (1/2))) :
    ∀ᵐ a ∂μ, a.1 ≠ 0 := by
  have ha := inspect_valid hμ hν
  have he : ∀ᵐ z ∂ρ.prod ρ, z.1 ≠ 0 → z.2 ≠ 0 := by
    rw [← h]
    apply (ae_map_iff inspect_meas.aemeasurable ?_).mpr
    · filter_upwards [ha] with z hz
      change probeNorm z.1 z.2.1 ≠ 0 → probeNorm z.1 z.2.2 ≠ 0
      simp only [probeNorm,ne_eq,div_eq_zero_iff,validAt] at *
      tauto
    simp only [imp_iff_not_or,not_not]
    exact (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hb : ∀ᵐ r ∂ρ, r ≠ 0 :=
    iid_event (s:={r | r ≠ 0}) he (hp.trans_le (measure_mono (fun x hx => by
      change 1/2 ≤ x at hx
      exact ne_of_gt (by linarith))))
  have he' : ∀ᵐ z ∂μ.prod ν, (inspectPair z).1 ≠ 0 := by
    apply ae_of_ae_map inspect_meas.aemeasurable (p:=fun z => z.1 ≠ 0)
    rw [h]
    exact Measure.quasiMeasurePreserving_fst.ae hb
  filter_upwards [Measure.ae_ae_of_ae_prod he'] with a haa
  obtain ⟨z,hz⟩ := haa.exists
  intro e
  simp [inspectPair,probeNorm,e] at hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Anchored (m : Measure (Label K)) :=
  (1:ℝ≥0∞)/4 ≤ m (closedBall 0 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Anchored.window_bound {m : Measure (Label K)} (h : Anchored m) :
    (1:ℝ≥0∞)/4 ≤ m.map window (Ici (1/2)) := by
  rw [Measure.map_apply window_cont.measurable measurableSet_Ici]
  apply h.trans (measure_mono _)
  intro x hx
  simp only [mem_closedBall,dist_zero_right] at hx
  change 1/2 ≤ (1+‖x‖)⁻¹
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

variable {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    {μ : Measure (Record K)} {ν : Measure (Row K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Below.push_norm (h : Below atTop (fun i => (M i).map evaluate)
    (fun i => (m i).prod (m i))) [∀ i, IsProbabilityMeasure (m i)] :
    Below atTop (fun i => ((M i).map record).map inspectPair)
      (fun i => ((m i).map window).prod ((m i).map window)) := by
  have he := h.map (f:=fun _ => Prod.map window window) (fun _ =>
    window_cont.measurable.prodMap window_cont.measurable)
  have hh : inspectPair ∘ (record (K:=K)) = (Prod.map window window) ∘ evaluate :=
    funext inspect_record
  simpa only [Measure.map_map inspect_meas record_cont.measurable,hh,
    Measure.map_map (window_cont.measurable.prodMap window_cont.measurable)
      evaluate_cont.measurable,Measure.map_prod_map _ _ window_cont.measurable
      window_cont.measurable] using he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_escape [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i, IsProbabilityMeasure (m i)]
    (hμ : ∀ᵐ a ∂μ, a ∈ shell (Line K)) (hν : ν ≪ volume)
    (h : Weak atTop (fun i => (M i).map record) (μ.prod ν))
    (hm : ∀ᶠ i in atTop, Anchored (m i))
    (hb : Below atTop (fun i => (M i).map evaluate) (fun i => (m i).prod (m i))) :
    ∀ᵐ a ∂μ, a.1 ≠ 0 := by
  have hw := h.map inspect_meas ((inspect_valid hμ hν).mono fun z hz => inspect_cont hz)
  obtain ⟨hv,he⟩ := hw.iid (fun i => map_prob (μ:=m i) (by infer_instance)
    window_cont.measurable) hb.push_norm
  have := hv.limit
  exact inspect_finite hμ hν he ((by norm_num : (0:ℝ≥0∞)<1/4).trans_le
    (hv.closed_bound isClosed_Ici (hm.mono fun _ hi => hi.window_bound)))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    {μ : Measure (Record K)} {ν : Measure (Row K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def restore (z : Record K × Row K) : Line K × Row K := (unpack z.1,z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Weak.restore_lines [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Weak atTop (fun i => (M i).map record) (μ.prod ν)) (hp : ∀ᵐ p ∂μ, p.1 ≠ 0) :
    Weak atTop M ((μ.map unpack).prod ν) := by
  have hm : Measurable (restore (K:=K)) := (unpack_meas.comp measurable_fst).prodMk measurable_snd
  have hc : ∀ᵐ x ∂μ.prod ν, ContinuousAt restore x := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with x hx
    exact ((unpack_cont hx).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have he : restore ∘ record (K:=K) = id := by
    ext1 z
    simp [Function.comp,restore,record]
  have he' : (μ.prod ν).map restore = (μ.map unpack).prod ν := by
    change (μ.prod ν).map (Prod.map unpack id) = _
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μ ν unpack_meas measurable_id).symm
  simpa only [Measure.map_map hm record_cont.measurable,he,Measure.map_id,he'] using h.map hm hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Standardized (M : ℕ → Measure (Line K × Row K)) (ν : Measure (Row K)) :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ μ : Measure (Record K),
    Weak atTop (fun i => (M (φ i)).fst.map pack) μ →
    Weak atTop (fun i => (M (φ i)).map record) (μ.prod ν)

structure Coupled (M : ℕ → Measure (Line K × Row K)) (m : ℕ → Measure (Label K))
    (ν : Measure (Row K)) : Prop where
  prob : ∀ i, IsProbabilityMeasure (M i)
  label : ∀ i, IsProbabilityMeasure (m i)
  slope : IsProbabilityMeasure ν
  ac : ν ≪ volume
  limit : Standardized M ν
  bound : ∀ᶠ i in atTop, Anchored (m i)
  joint : Below atTop (fun i => (M i).map evaluate) (fun i => (m i).prod (m i))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Coupled.converge (h : Coupled M m ν) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (Line K)) (P : Measure (Label K)),
      StrictMono φ ∧ IsProbabilityMeasure ρ ∧
      Weak atTop (fun i => (M (φ i)).fst) ρ ∧ Weak atTop (m ∘ φ) P ∧
      (ρ.prod ν).map evaluate = P.prod P := by
  have := h.prob
  have := h.slope
  obtain ⟨μ,φ,hφ,hw,hs⟩ := pack_subseq (fun i => (M i).fst)
  change Weak atTop (fun i => (M (φ i)).fst.map pack) μ at hw
  have hh : IsProbabilityMeasure μ := hw.limit
  have hl := h.limit φ hφ μ hw
  have hm : ∀ i, IsProbabilityMeasure ((m ∘ φ) i) := fun i => h.label (φ i)
  have hb : Below atTop (fun i => (M (φ i)).map evaluate)
      (fun i => ((m ∘ φ) i).prod ((m ∘ φ) i)) := h.joint.comp hφ.tendsto_atTop
  have hp := no_escape (m:=m ∘ φ) hs h.ac hl (hφ.tendsto_atTop.eventually h.bound) hb
  have ha := hw.expand hp
  have hf := (hl.restore_lines hp).map_cont evaluate_cont
  obtain ⟨hP,he⟩ := hf.iid hm hb
  exact ⟨φ,_,_,hφ,ha.limit,ha,hP,he⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Wide (m : Measure (Label K)) :=
  ∀ f : Label K →ₗ[K] K, f ≠ 0 → ∀ c, ¬∀ᵐ z ∂m, f z = c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Dispersed (m : ℕ → Measure (Label K)) :=
  ∀ f : Label K →ₗ[K] K, f ≠ 0 → ∀ c, ∃ r : ℝ, 0 < r ∧
    ∃ b : ℝ≥0∞, b < 1 ∧ ∀ᶠ i in atTop, m i {z | ‖f z - c‖ < r} ≤ b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Dispersed.wide {m : ℕ → Measure (Label K)}
    (h : Dispersed m) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : Weak atTop (m ∘ φ) P) : Wide P := by
  have := hw.limit
  intro f hf c he
  obtain ⟨r,hr,b,hb,hs⟩ := h f hf c
  have hl := hw.open_bound (isOpen_lt (f.continuous_of_finiteDimensional.sub
    (continuous_const (y:=c))).norm continuous_const) (hφ.tendsto_atTop.eventually hs)
  have hp : P univ ≤ P {z | ‖f z-c‖ < r} := by
    apply measure_mono_ae
    filter_upwards [he] with z hz _
    change ‖f z - c‖ < r
    simpa [hz] using hr
  rw [measure_univ] at hp
  exact hb.not_ge (hp.trans hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def decode (a : Line K) : Mat K :=
  let x := -a.2.1⁻¹ • a.2.2
  (x,a.1.2 + a.1.1 • x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def goodLine (a : Line K) : Prop := a.2.1 ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decode_cont {a : Line K} (ha : goodLine a) : ContinuousAt decode a := by
  unfold decode
  have hh : ContinuousAt (fun a : Line K => a.2.1⁻¹) a :=
    continuous_snd.fst.continuousAt.inv₀ ha
  exact (hh.neg.smul continuous_snd.snd.continuousAt).prodMk
    (continuous_fst.snd.continuousAt.add
      (continuous_fst.fst.continuousAt.smul (hh.neg.smul continuous_snd.snd.continuousAt)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decode_meas : Measurable (decode (K:=K)) := by
  unfold decode
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem normal_decode {a : Line K} (ha : goodLine a) (t : K) :
    normal (onLine a t).1 (decode a) = (onLine a t).2 := by
  simp only [normal_apply,onLine,decode,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,add_smul,mul_smul,neg_smul,smul_neg,smul_inv_smul₀
      (show a.2.1 ≠ 0 from ha)]
  abel

structure LimitPair (ρ : Measure (Line K)) (P : Measure (Label K)) (ν : Measure (Row K)) :
    Prop where
  source : IsProbabilityMeasure ρ
  label : IsProbabilityMeasure P
  slope : IsProbabilityMeasure ν
  diffuse : ν ≪ volume
  law : (ρ.prod ν).map evaluate = P.prod P
  wide : Wide P

namespace LimitPair

variable (h : LimitPair ρ P ν)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avoid (c : K) : ∀ᵐ z ∂P, z.1 ≠ c := by
  have := h.label
  have := h.slope
  have hp : ∀ᵐ z ∂P.prod P, z.1.1 = c → z.2.1 = c := by
    rw [← h.law]
    apply (ae_map_iff evaluate_cont.measurable.aemeasurable ?_).mpr
    · apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards with a
        by_cases ha : a.2.1 = 0
        · filter_upwards with x
          simp [evaluate,onLine,ha]
        have hu := units_ae ((c-a.1.1)/a.2.1)
        filter_upwards [h.diffuse.ae_le (Measure.quasiMeasurePreserving_fst.ae hu)] with z hz he
        exact False.elim (hz ((eq_div_iff ha).mpr (by
          change a.1.1 + z.1*a.2.1 = c at he
          linear_combination he)))
      simp only [imp_iff_not_or]
      have hE := (evaluate_cont (K:=K)).measurable
      exact (measurableSet_eq_fun hE.fst.fst (measurable_const (a:=c))).compl.union
        (measurableSet_eq_fun hE.snd.fst (measurable_const (a:=c)))
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  by_contra ha
  have h₀ : 0 < P {z | z.1 = c} := by simpa [ae_iff,pos_iff_ne_zero] using ha
  exact h.wide (LinearMap.fst K K _) (by
    intro he
    have hh := LinearMap.congr_fun he ((1,0) : Label K)
    exact one_ne_zero hh) c (iid_event (s:={z : Label K | z.1 = c}) hp h₀)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regular : ∀ᵐ a ∂ρ, goodLine a := by
  have := h.label
  have := h.slope
  have he : ∀ᵐ z ∂P.prod P, z.2.1 ≠ z.1.1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isOpen_ne_fun continuous_snd.fst continuous_fst.fst).measurableSet).mpr
    exact Eventually.of_forall fun x => h.avoid x.1
  rw [← h.law] at he
  have hp := ae_of_ae_map evaluate_cont.measurable.aemeasurable he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with a ha
  obtain ⟨z,hz⟩ := ha.exists
  intro e
  simp [evaluate,onLine,e] at hz

end LimitPair

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LimitPair.nonflat (h : LimitPair ρ P ν) : Nonflat (ρ.map decode) := by
  have := h.label
  have := h.slope
  intro f hf a b hh
  let l : Label K →ₗ[K] K :=
    f.comp (LinearMap.snd K K (Row K)) + a • (LinearMap.fst K K (Row K))
  have hl (z : Label K) : l z = f z.2 + a * z.1 := rfl
  have hn : l ≠ 0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro x
    simpa [hl] using LinearMap.congr_fun he ((0,x) : Label K)
  apply h.wide l hn b
  have he : ∀ᵐ z ∂ρ.prod ν, l (evaluate z).1 = b := by
    have hd := ae_of_ae_map decode_meas.aemeasurable hh
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.regular.and hd)] with z hz
    rw [hl]
    change f (onLine z.1 z.2.1).2 + a * (onLine z.1 z.2.1).1 = b
    rw [← normal_decode hz.1,scalar_offset,hz.2.1,hz.2.2,mul_comm a,sub_add_cancel]
  have hp : ∀ᵐ z ∂P.prod P, l z.1 = b := by
    rw [← h.law]
    exact (ae_map_iff evaluate_cont.measurable.aemeasurable
      (measurableSet_eq_fun (l.continuous_of_finiteDimensional.measurable.comp
        measurable_fst) measurable_const)).mpr he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with z hz
  exact hz.exists.choose_spec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Coupled.limit_pair
    {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    (h : Coupled M m ν) (hd : Dispersed m) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (Line K)) (P : Measure (Label K)),
      StrictMono φ ∧ LimitPair ρ P ν ∧
      Weak atTop (fun i => (M (φ i)).fst.map decode) (ρ.map decode) := by
  obtain ⟨φ,ρ,P,hφ,hρ,hw,hP,he⟩ := h.converge
  have hl : LimitPair ρ P ν :=
    ⟨hρ,hP.limit,h.slope,h.ac,he,hd.wide hφ hP⟩
  exact ⟨φ,ρ,P,hφ,hl,hw.map decode_meas (hl.regular.mono fun z hz => decode_cont hz)⟩

end Erdos89.Pencil

end
end


/- RowLimit -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def radial (n : ℕ) (s : K) := ENNReal.ofReal (((1+‖s‖^2)^n)⁻¹)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def slopePair (c : ℝ≥0∞) (z : Row K) :=
  jac z.1 z.2 * (c * (radial (2*dim K) z.1 * radial (2*dim K) z.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def reference (K : Type) [RCLike K] (c : ℝ≥0∞) : Measure (Row K) :=
  volume.withDensity (slopePair c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem slopePair_meas (c : ℝ≥0∞) : Measurable (slopePair (K:=K) c) := by
  unfold slopePair jac radial
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def stretch (a : Line K) := if a.2.1 = 0 then (1:K) else a.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stretch_ne (a : Line K) : stretch a ≠ 0 := by unfold stretch; split <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stretch_meas : Measurable (stretch (K:=K)) :=
  Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
    measurable_const (measurable_fst.comp measurable_snd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def chartForm (b : K) (r : ℝ) : Form K :=
  ⟨r+r⁻¹*‖b‖^2,(-r⁻¹) • b,r⁻¹⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chart_q (b t : K) (r : ℝ) : (chartForm b r).q t = r + r⁻¹*‖t-b‖^2 := by
  simp only [chartForm,Form.q,RCLike.smul_re,RCLike.smul_im,RCLike.norm_sq_eq_def,map_sub]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chart_normalized (b : K) {r : ℝ} (hr : 0 < r) : Normalized (chartForm b r) := by
  constructor
  · simp only [chartForm,Form.det,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hr)]
    field_simp
    ring
  intro t
  rw [chart_q]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pattern (a : Line K) : Form K := chartForm a.1.1 ‖stretch a‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pattern_shapes : Shapes (pattern (K:=K)) := by
  have hh : Measurable (fun a : Line K => ‖stretch a‖) := stretch_meas.norm
  refine ⟨?_,?_,?_,fun a => chart_normalized _ (norm_pos_iff.mpr (stretch_ne a))⟩ <;>
    unfold pattern chartForm <;> fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def slope (a : Line K) (s : K) := (onLine a s).1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def slopes (a : Line K) := Prod.map (slope a) (slope a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem slope_apply (a : Line K) (s : K) : slope a s = a.1.1 + a.2.1 * s := by
  simp [slope,onLine,mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem slope_volume {a : Line K} (ha : goodLine a) :
    MeasurePreserving (slopes a)
      (ENNReal.ofReal (‖a.2.1‖^(2*dim K)) • volume) volume := by
  have hs := (measurePreserving_add_left volume (a.1.1,a.1.1)).comp (scale_row _ ha)
  have he : slopes a = (fun x => (a.1.1,a.1.1) + x) ∘ (fun x => a.2.1 • x) := by
    ext1 z
    simp [slopes,Prod.ext_iff,slope_apply]
  rwa [he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inverseQ_slope {a : Line K} (ha : goodLine a) (s : K) (n : ℕ) :
    ENNReal.ofReal (‖a.2.1‖^n) * inverseQ pattern n (slope a s,a) = radial n s := by
  have hr := norm_pos_iff.mpr (show a.2.1 ≠ 0 from ha)
  have hq : (pattern a).q (slope a s) = ‖a.2.1‖ * (1+‖s‖^2) := by
    rw [pattern,chart_q,slope_apply,add_sub_cancel_left,norm_mul,stretch,if_neg ha]
    field_simp
  unfold inverseQ radial
  rw [← ENNReal.ofReal_mul (by positivity),hq,mul_pow,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem jac_slope (a : Line K) (s t : K) :
    jac (slope a s) (slope a t) = ENNReal.ofReal (‖a.2.1‖^(2*dim K)) * jac s t := by
  rw [jac,jac,slope_apply,slope_apply,add_sub_add_left_eq_sub,← mul_sub,
    norm_mul,mul_pow,ENNReal.ofReal_mul (by positivity)]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mixture_change {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {μ η : Measure B} [SFinite m] [SFinite μ] [SFinite η]
    {f : A → B → B} {q : B × A → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hq : Measurable q)
    (he : ∀ᵐ x ∂m, μ.map (f x) = η.withDensity (fun t => q (t,x))) :
    (m.prod μ).map (fun z => (f z.1 z.2,z.1)) = (η.prod m).withDensity q := by
  have ha : Measurable (fun z : A × B => (f z.1 z.2,z.1)) := hf.prodMk measurable_fst
  ext s hs
  rw [Measure.map_apply ha hs,Measure.prod_apply (ha hs),withDensity_apply q hs,
    ← lintegral_indicator hs,lintegral_prod_symm _ (hq.indicator hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  have hm : Measurable (f x) := hf.comp measurable_prodMk_left
  have h := congrArg (fun ν : Measure B => ν ((fun y => (y,x)) ⁻¹' s)) hx
  change (μ.map (f x)) _ = (_ : Measure B) _ at h
  rw [Measure.map_apply hm (measurable_prodMk_right hs),withDensity_apply _
    (measurable_prodMk_right hs),← lintegral_indicator (measurable_prodMk_right hs)] at h
  exact h

variable {c : ℝ≥0∞}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lineWeight (c : ℝ≥0∞) := pairWeight (inverseQ (pattern (K:=K)) (2*dim K)) c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_meas (c : ℝ≥0∞) : Measurable (lineWeight (K:=K) c) := by
  have hg := pattern_shapes.meas (K:=K) (2*dim K)
  unfold lineWeight pairWeight jac
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_regular (hc : Regular c) {s t : K} (h : s ≠ t) (a : Line K) :
    Regular (lineWeight c ((s,t),a)) :=
  Regular.mul ⟨jac_pos h,ENNReal.ofReal_lt_top⟩ (hc.mul
    ((pattern_shapes.reg _ _ _).mul (pattern_shapes.reg _ _ _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_change {a : Line K} (ha : goodLine a) (c : ℝ≥0∞) :
    (reference K c).map (slopes a) = volume.withDensity (fun z => lineWeight c (z,a)) := by
  have hm : Measurable (fun z => lineWeight c (z,a)) :=
    (weight_meas c).comp measurable_prodMk_right
  have he := pull_density (slope_volume ha) hm
  rw [withDensity_smul_measure,← withDensity_smul _
    (hm.comp (slope_volume ha).measurable)] at he
  apply Eq.trans _ he
  unfold reference
  congr 2
  ext1 z
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,slopes,Prod.map,
    lineWeight,pairWeight,slopePair,jac_slope,← inverseQ_slope ha]
  ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def setSlopes (z : Line K × Row K) := (slopes z.1 z.2,z.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem setSlopes_cont : Continuous (setSlopes (K:=K)) := by
  unfold setSlopes slopes Prod.map slope onLine
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LimitPair.slope_law (h : LimitPair ρ P (reference K c)) :
    (ρ.prod (reference K c)).map setSlopes = (volume.prod ρ).withDensity (lineWeight c) := by
  have := h.slope
  have := h.source
  have hm : Measurable (Function.uncurry (slopes (K:=K))) :=
    setSlopes_cont.measurable.fst
  exact mixture_change hm (weight_meas c) (h.regular.mono (fun _ ha => weight_change ha c))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def keepFirst {X A : Type*} (z : (X × X) × A) := (z.1.1,z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem keepFirst_meas {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] :
    Measurable (keepFirst (X:=X) (A:=A)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def firstWeight {X A : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : (X × X) × A → ℝ≥0∞) (x : X × A) :=
  ∫⁻ t, q ((x.1,t),x.2) ∂μ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem firstWeight_meas {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) [SFinite μ] {q : (X × X) × A → ℝ≥0∞} (hq : Measurable q) :
    Measurable (firstWeight μ q) :=
  Measurable.lintegral_prod_right' (f:=fun x : (X × A) × X => q ((x.1.1,x.2),x.1.2))
    (by fun_prop)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem firstWeight_project {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) (m : Measure A) [SFinite μ] [SFinite m]
    {q : (X × X) × A → ℝ≥0∞} (hq : Measurable q) :
    (((μ.prod μ).prod m).withDensity q).map keepFirst =
      (μ.prod m).withDensity (firstWeight μ q) := by
  ext s hs
  rw [Measure.map_apply keepFirst_meas hs,withDensity_apply _ (keepFirst_meas hs),
    withDensity_apply _ hs,← lintegral_indicator (keepFirst_meas hs),
    ← lintegral_indicator hs,lintegral_prod_symm _
      (hq.indicator (keepFirst_meas hs)).aemeasurable,
    lintegral_prod_symm _ ((firstWeight_meas μ hq).indicator hs).aemeasurable]
  apply lintegral_congr
  intro a
  have hm : Measurable (fun z => (keepFirst ⁻¹' s).indicator q (z,a)) :=
    (hq.indicator (keepFirst_meas hs)).comp measurable_prodMk_right
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : (x,a) ∈ s
  · simp [indicator,keepFirst,firstWeight,hx]
  simp [indicator,keepFirst,hx]

variable {c : ℝ≥0∞}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weights_nonzero (hc : Regular c) [IsProbabilityMeasure ρ] :
    (∀ᵐ x ∂(volume : Measure K).prod ρ, firstWeight volume (lineWeight c) x ≠ 0) ∧
    (∀ᵐ z ∂(volume : Measure (Row K)).prod ρ, lineWeight c z ≠ 0) := by
  constructor
  · filter_upwards with x he
    have hm : Measurable (fun t => lineWeight c ((x.1,t),x.2)) :=
      (weight_meas c).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    obtain ⟨t,ht,h⟩ := ((units_ae x.1).and ((lintegral_eq_zero_iff hm).mp he)).exists
    exact (weight_regular hc ht.symm x.2).1.ne' h
  have h : ∀ᵐ z : Row K ∂volume, z.2 ≠ z.1 :=
    (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_snd continuous_fst).measurableSet).mpr
      (Eventually.of_forall units_ae)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  exact (weight_regular hc hz.symm z.2).1.ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first_labels [IsProbabilityMeasure ρ]
    (c : ℝ≥0∞) :
    labels ρ decode (firstWeight volume (lineWeight c)) =
      (labeled volume ρ (doubleMap decode) (lineWeight c)).map
        (fun z => (z.1.1,z.2.1)) := by
  unfold labels labeled
  rw [← firstWeight_project volume ρ (weight_meas c),
    Measure.map_map (measurable_fst.prodMk (single_meas decode_meas)) keepFirst_meas,
    Measure.map_map (show Measurable (fun z : Row K × Mat K => (z.1.1,z.2.1))
      by fun_prop) (measurable_fst.prodMk (double_meas decode_meas))]
  rfl

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

namespace LimitPair

variable {c : ℝ≥0∞} (h : LimitPair ρ P (reference K c))
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_graph :
    labeled volume ρ (doubleMap decode) (lineWeight c) = (P.prod P).map interleave := by
  have := h.slope
  unfold labeled
  rw [← h.slope_law,← h.law,Measure.map_map
    (measurable_fst.prodMk (double_meas decode_meas)) setSlopes_cont.measurable,
    Measure.map_map interleave_meas evaluate_cont.measurable]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.regular] with z hz
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact normal_decode hz z.2.1
  exact normal_decode hz z.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem single_graph :
    labels ρ decode (firstWeight volume (lineWeight c)) = P := by
  have := h.source
  have := h.label
  rw [first_labels,h.pair_graph,Measure.map_map (show Measurable
    (fun z : Row K × Mat K => (z.1.1,z.2.1)) by fun_prop) interleave_meas]
  exact Measure.fst_prod

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem graphs (hc : Regular c) :
    IndependentLabels ρ decode (firstWeight volume (lineWeight c)) (lineWeight c) := by
  have := h.source
  obtain ⟨h₁,h₂⟩ := weights_nonzero (ρ:=ρ) hc
  refine ⟨decode_meas, firstWeight_meas _ (weight_meas c),weight_meas c,h₁,h₂,?_,?_⟩
  · have := h.label
    rw [h.single_graph]
    infer_instance
  rw [h.single_graph,h.pair_graph]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_split (hc : Regular c)
    {A B : Mat K →ₗ[ℝ] Row K} (ha : Function.Surjective A) (hb : Function.Surjective B)
    (hi : Split (ρ.map decode) A B) : False := by
  have := h.source
  have hsb : StandardBorelSpace (Line K) := ⟨⟨inferInstance,inferInstance,PolishSpace.mk⟩⟩
  have hn : 2 * dim K ≠ 0 := mul_ne_zero (by decide) Module.finrank_pos.ne'
  exact (h.graphs hc).no_split h.nonflat pattern_shapes hn hc ha hb hi

end LimitPair

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric Module
open scoped Classical ENNReal Topology InnerProductSpace

namespace Erdos89.Pencil

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orthogonal_rows [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (ha : Function.Surjective A) :
    ∃ (B : E →L[ℝ] F) (C : F →L[ℝ] E) (D : F →ₗ[ℝ] F),
      (∀ x, B x = D (A x)) ∧ (∀ y, B (C y) = y) ∧ ‖B‖ ≤ 1 ∧ ‖C‖ ≤ 1 := by
  have hr := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ha,finrank_top] at hr
  have hd : finrank ℝ A.kerᗮ = finrank ℝ F := by
    have := A.ker.finrank_add_finrank_orthogonal
    omega
  let f := ((stdOrthonormalBasis ℝ A.kerᗮ).reindex (finCongr hd)).repr.trans
    (stdOrthonormalBasis ℝ F).repr.symm
  let b := f.toContinuousLinearEquiv.toContinuousLinearMap.comp A.kerᗮ.orthogonalProjectionOnto
  let c := A.kerᗮ.subtypeL.comp f.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨g,hg⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  refine ⟨b,c,b.toLinearMap.comp g,?_,?_,?_,?_⟩
  · intro x
    have hm : x - g (A x) ∈ A.ker := by
      rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
    have hh := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hm
    rw [map_sub,sub_eq_zero] at hh
    exact congrArg f hh
  · intro y
    change f (A.kerᗮ.orthogonalProjectionOnto ↑(f.symm y)) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,f.apply_symm_apply]
  · refine b.opNorm_le_bound zero_le_one fun x => ?_
    change ‖f _‖ ≤ _
    rw [f.norm_map,one_mul]
    exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _
  · refine c.opNorm_le_bound zero_le_one fun y => ?_
    change ‖f.symm y‖ ≤ _
    rw [f.symm.norm_map,one_mul]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem row_bound (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ R : ℝ, ∀ A : E →ₗ[ℝ] F, Function.Surjective A →
      ∃ (B : E →L[ℝ] F) (C : F →L[ℝ] E) (D : F →ₗ[ℝ] F),
        (∀ x, B x = D (A x)) ∧ (∀ y, B (C y) = y) ∧ ‖B‖ ≤ R ∧ ‖C‖ ≤ R := by
  let u : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let v : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let U := u.toContinuousLinearMap
  let V := v.toContinuousLinearMap
  let X := u.symm.toContinuousLinearMap
  let Y := v.symm.toContinuousLinearMap
  refine ⟨max (‖Y‖ * ‖U‖) (‖X‖ * ‖V‖),fun A ha => ?_⟩
  obtain ⟨b,c,d,hb,hc,h₁,h₂⟩ := orthogonal_rows
    (v.toLinearEquiv.toLinearMap.comp (A.comp u.symm.toLinearEquiv.toLinearMap))
    (v.surjective.comp (ha.comp u.symm.surjective))
  refine ⟨Y.comp (b.comp U),X.comp (c.comp V),
    v.symm.toLinearEquiv.toLinearMap.comp (d.comp v.toLinearEquiv.toLinearMap),?_,?_,?_,?_⟩
  · intro x
    change v.symm (b (u x)) = v.symm (d (v (A x)))
    rw [hb]
    simp
  · intro y
    change v.symm (b (u (u.symm (c (v y))))) = y
    rw [u.apply_symm_apply,hc,v.symm_apply_apply]
  · exact (Y.opNorm_comp_le _).trans (le_max_of_le_left (mul_le_mul_of_nonneg_left
      ((b.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) h₁)) (norm_nonneg _)))
  exact (X.opNorm_comp_le _).trans (le_max_of_le_right (mul_le_mul_of_nonneg_left
    ((c.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) h₂)) (norm_nonneg _)))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric Module
open scoped Classical ENNReal Topology InnerProductSpace

namespace Erdos89.Pencil

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem row_subseq (A : ℕ → E →ₗ[ℝ] F) (ha : ∀ i, Function.Surjective (A i)) :
    ∃ (φ : ℕ → ℕ) (T : E →L[ℝ] F) (B : ℕ → E →L[ℝ] F) (D : ℕ → F →ₗ[ℝ] F),
      StrictMono φ ∧ Function.Surjective T ∧ Tendsto B atTop (𝓝 T) ∧
      ∀ i x, B i x = D i (A (φ i) x) := by
  obtain ⟨R,hR⟩ := row_bound E F
  choose B C D hB hC h₁ h₂ using fun i => hR (A i) (ha i)
  let g := fun i => (B i,C i)
  have hb (i) : g i ∈ closedBall 0 R := by
    simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,g] using
      And.intro (h₁ i) (h₂ i)
  obtain ⟨⟨T,S⟩,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hT : Tendsto (B ∘ φ) atTop (𝓝 T) := ht.fst_nhds
  have hc (y : F) : Continuous (fun z : (E →L[ℝ] F) × (F →L[ℝ] E) => z.1 (z.2 y)) :=
    continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)
  refine ⟨φ,T,B ∘ φ,D ∘ φ,hφ,?_,hT,fun i => hB _⟩
  exact fun y => ⟨S y,tendsto_nhds_unique (((hc y).tendsto _).comp ht)
    (tendsto_const_nhds.congr fun i => (hC (φ i) y).symm)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {A B : ℕ → E →ₗ[ℝ] F} {m : ℕ → Measure E}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Separate (m : ℕ → Measure E) (A B : ℕ → E →ₗ[ℝ] F) :=
  Below atTop (fun i => (m i).map ((A i).prod (B i)))
    (fun i => ((m i).map (A i)).prod ((m i).map (B i)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separate.transform (h : Separate m A B)
    [∀ i, IsProbabilityMeasure (m i)]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {U V : ℕ → E →L[ℝ] F} {d e : ℕ → F →ₗ[ℝ] F}
    (hu : ∀ i x, U i x = d i (A (φ i) x))
    (hv : ∀ i x, V i x = e i (B (φ i) x)) :
    Below atTop (fun i => (m (φ i)).map (fun x => (U i x,V i x)))
      (fun i => ((m (φ i)).map (U i)).prod ((m (φ i)).map (V i))) := by
  have hm (f : E →ₗ[ℝ] F) := f.continuous_of_finiteDimensional.measurable
  have hn (f : F →ₗ[ℝ] F) := f.continuous_of_finiteDimensional.measurable
  have ht := (Below.comp h hφ.tendsto_atTop).map (f:=fun i => Prod.map (d i) (e i))
    (fun i => (hn _).prodMap (hn _))
  have hl (i) : ((m (φ i)).map ((A (φ i)).prod (B (φ i)))).map
      (Prod.map (d i) (e i)) = (m (φ i)).map (fun x => (U i x,V i x)) := by
    rw [Measure.map_map ((hn _).prodMap (hn _))
      (LinearMap.continuous_of_finiteDimensional _).measurable]
    congr 1
    ext1 x
    exact Prod.ext (hu i x).symm (hv i x).symm
  have hr (i) : (((m (φ i)).map (A (φ i))).prod ((m (φ i)).map (B (φ i)))).map
      (Prod.map (d i) (e i)) =
      ((m (φ i)).map (U i)).prod ((m (φ i)).map (V i)) := by
    rw [← Measure.map_prod_map _ _ (hn _) (hn _),Measure.map_map (hn _) (hm _),
      Measure.map_map (hn _) (hm _),funext (hu i),funext (hv i)]
    rfl
  simpa only [Function.comp_apply,hl,hr] using ht

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric Module
open scoped Classical ENNReal Topology InnerProductSpace

namespace Erdos89.Pencil

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {A B : ℕ → E →ₗ[ℝ] F} {m : ℕ → Measure E} {μ : Measure E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E] [BorelSpace F] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separate.comp (h : Separate m A B) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Separate (m ∘ φ) (A ∘ φ) (B ∘ φ) := Below.comp h hφ.tendsto_atTop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separate.limit (h : Separate m A B) (hw : Weak atTop m μ)
    (ha : ∀ i, Function.Surjective (A i)) (hb : ∀ i, Function.Surjective (B i)) :
    ∃ U V : E →ₗ[ℝ] F, Function.Surjective U ∧ Function.Surjective V ∧
      μ.map (U.prod V) = (μ.map U).prod (μ.map V) := by
  have hprob := hw.prob
  obtain ⟨φ,U,u,d,hφ,hu,hu',hu''⟩ := row_subseq A ha
  obtain ⟨ψ,V,v,e,hψ,hv,hv',hv''⟩ := row_subseq (B ∘ φ) (fun i => hb _)
  have ht := h.transform (hφ.comp hψ) (U:=u ∘ ψ) (d:=d ∘ ψ) (fun i => hu'' _)
    (V:=v) (e:=e) hv''
  let f := fun z : E × (E →L[ℝ] F) × (E →L[ℝ] F) => (z.2.1 z.1,z.2.2 z.1)
  have hf : Continuous f :=
    (continuous_snd.fst.clm_apply continuous_fst).prodMk
      (continuous_snd.snd.clm_apply continuous_fst)
  have hl := (hw.comp (hφ.comp hψ).tendsto_atTop).vary
    ((hu'.comp hψ.tendsto_atTop).prodMk_nhds hv') hf.measurable
    (Eventually.of_forall fun _ => hf.continuousAt)
  obtain ⟨_,_,he⟩ := hl.independent
    (fun i => map_prob (hprob _) (u _).measurable)
    (fun i => map_prob (hprob _) (v _).measurable) ht
  have he' : μ.map (fun x => (U x,V x)) = (μ.map (fun x => (U x,V x))).fst.prod
      (μ.map (fun x => (U x,V x))).snd := he
  unfold Measure.fst Measure.snd at he'
  rw [Measure.map_map measurable_fst (U.measurable.prodMk V.measurable),
    Measure.map_map measurable_snd (U.measurable.prodMk V.measurable)] at he'
  exact ⟨U.toLinearMap,V.toLinearMap,hu,hv,he'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Coupled.impossible {K : Type} [RCLike K] {c : ℝ≥0∞} (hc : Regular c)
    {M : ℕ → Measure (Line K × Row K)} {p : ℕ → Measure (Label K)}
    (h : Coupled M p (reference K c)) (hd : Dispersed p)
    {U V : ℕ → Mat K →ₗ[ℝ] Row K}
    (ha : ∀ i, Function.Surjective (U i)) (hb : ∀ i, Function.Surjective (V i))
    (hs : Separate (fun i => (M i).fst.map decode) U V) : False := by
  obtain ⟨φ,ρ,P,hφ,hl,hw⟩ := h.limit_pair hd
  obtain ⟨A,B,hA,hB,hi⟩ := (hs.comp hφ).limit hw (fun _ => ha _) (fun _ => hb _)
  exact hl.no_split hc hA hB hi

end Erdos89.Pencil

end
end
