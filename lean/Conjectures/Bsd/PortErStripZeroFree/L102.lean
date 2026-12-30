import Conjectures.Bsd.PortErStripZeroFree.L091
import Conjectures.Bsd.PortErStripZeroFree.L097
import Conjectures.Bsd.PortErStripZeroFree.L101

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Packets/Frobenius.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {p : Nat.Primes} {z y : Z}
  {H : Subgroup GalQ}

scoped instance : (T.inertia p).Normal := T.normal p

@[simp] theorem galois_real (t : ℝ) : T.galois (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous _ (T.galois.continuous.comp Z.continuous_real) t 0

@[simp] theorem galois_phase (z : Z) : T.galois (Z.phase z) = T.galois z := by simp [Z.phase_apply]

theorem phase_conj (g z : Z) : Z.phase g * z * (Z.phase g)⁻¹ = g * z * g⁻¹ := by
  rw [Z.phase_apply, Z.real_comm, mul_assoc g, Z.real_comm]; group

def pre (H : Subgroup GalQ) : Subgroup Z := H.comap T.galois.toMonoidHom

@[simp] theorem mem_pre : z ∈ pre T H ↔ T.galois z ∈ H := .rfl

theorem real_mem_pre (t : ℝ) : Z.real t ∈ pre T H := by simp

theorem isOpen_pre (o : IsOpen (H : Set GalQ)) : IsOpen (pre T H : Set Z) := o.preimage T.galois.continuous

@[simp] theorem index_pre : (pre T H).index = H.index := H.index_comap_of_surjective T.surjective

instance [H.FiniteIndex] : (pre T H).FiniteIndex := ⟨by simpa using Subgroup.FiniteIndex.index_ne_zero⟩

instance [H.Normal] : (pre T H).Normal := Subgroup.normal_comap _

def orbit (p : Nat.Primes) (H : Subgroup GalQ) (z : Z) : Set Z := {y | ∃ g ∈ pre T H, (g * z * g⁻¹)⁻¹ * y ∈ T.inertia p}

theorem isClosed_orbit (o : IsOpen (H : Set GalQ)) : IsClosed (orbit T p H z) := by
  convert (T.isClosed_inertia p).mul_left_of_isCompact
    ((Z.isCompact_ker.inter_right ((pre T H).isClosed_of_isOpen (isOpen_pre T o))).image (f := fun g => g * z * g⁻¹) (by fun_prop))
  refine ext fun y => ⟨fun ⟨g, m, e⟩ => ⟨_, ⟨Z.phase g, by simpa using m, phase_conj ..⟩, _, e, mul_inv_cancel_left ..⟩, ?_⟩
  rintro ⟨_, ⟨g, m, rfl⟩, u, h, rfl⟩
  exact ⟨g, m.2, by rwa [inv_mul_cancel_left]⟩

theorem law_orbit (o : IsOpen (H : Set GalQ)) :
    placesOver D p {v | T.θ (p, v) ∈ orbit T p H z} = volume {g ∈ unitBand Z 0 | g * T.cls p * g⁻¹ ∈ orbit T p H z} :=
  T.law p (isClosed_orbit T o).measurableSet fun _ ⟨g, m, e⟩ _ h => ⟨g, m, by rw [← mul_assoc]; exact mul_mem e h⟩

theorem ae_inClass (p) : ∀ᵐ v ∂placesOver D p, T.InClass p (T.θ (p, v)) := by
  have m := (isClosed_orbit T (p := p) (z := T.cls p) (H := ⊤) isOpen_univ).measurableSet.preimage (T.measurable_θ.comp (measurable_prodMk_left (x := p)))
  refine mem_of_superset ((mem_ae_iff_prob_eq_one m).2 ((law_orbit T (H := ⊤) isOpen_univ).trans ?_)) fun v ⟨g, _, e⟩ => ⟨g, e⟩
  rw [sep_eq_self_iff_mem_true.2 fun g _ => ⟨g, trivial, by rw [inv_mul_cancel]; exact one_mem _⟩]
  simp [unitBand, Z.volume_preimage_pos]

theorem inClass_iff : T.InClass p z ↔ ∃ g : Z, (g * T.cls p * (g : Z ⧸ T.inertia p)⁻¹ : Z ⧸ T.inertia p) = z :=
  exists_congr fun _ => QuotientGroup.eq.symm

variable {T}

theorem pos_of_inClass (h : T.InClass p z) : Z.pos z = Real.log p := by
  obtain ⟨g, e⟩ := h
  have := T.pos_inertia p _ e
  simp [T.pos_cls] at this; linarith

theorem inClass_conj (h : T.InClass p z) (g : Z) : T.InClass p (g * z * g⁻¹) := by
  obtain ⟨a, e⟩ := (inClass_iff T).1 h
  exact (inClass_iff T).2 ⟨g * a, by simp [← e, mul_assoc]⟩

theorem exists_conj (h : T.InClass p z) (k : T.InClass p y) : ∃ g, (g * z * g⁻¹)⁻¹ * y ∈ T.inertia p := by
  obtain ⟨⟨a, e⟩, b, f⟩ := And.intro ((inClass_iff T).1 h) ((inClass_iff T).1 k)
  exact ⟨b * a⁻¹, QuotientGroup.eq.1 (by simp [← e, ← f, mul_assoc])⟩

theorem frequently_orbit (h : T.InClass p z) (o : IsOpen (H : Set GalQ)) : ∃ᵐ v ∂placesOver D p, T.θ (p, v) ∈ orbit T p H z := by
  obtain ⟨a, e⟩ := (inClass_iff T).1 h
  rw [frequently_ae_iff, law_orbit T o]
  refine fun null => ((isOpen_Ioo (a := 0) (b := 1)).preimage Z.continuous_pos |>.inter ((isOpen_pre T o).preimage (continuous_mul_const a⁻¹))).measure_ne_zero
    volume ⟨Z.real (1 / 2) * Z.phase a, by norm_num⟩ (measure_mono_null (fun g m => ?_) null)
  exact ⟨⟨m.1.1.le, by simpa using m.1.2⟩, g * a⁻¹, m.2, QuotientGroup.eq.1 (by simp [← e, mul_assoc])⟩

theorem isFrobMod_of_inClass (h : T.InClass p z) : IsFrobMod p (T.galois z) := by
  obtain ⟨v, k, f⟩ := ((ae_inClass T p).and (T.isFrobenius p)).exists
  obtain ⟨g, e⟩ := exists_conj k h
  simpa [mul_assoc] using (IsFrobMod.conj f (T.galois g)).mul (T.galois_inertia p _ e)

variable (T)

theorem integral_conj {f : Z → ℂ} (m : Measurable f) (u : T.inertia p ≤ kernel f) (a : Z) :
    ∫ v, f (a * T.θ (p, v) * a⁻¹) ∂placesOver D p = ∫ v, f (T.θ (p, v)) ∂placesOver D p := by
  have law {f : Z → ℂ} (m : Measurable f) (u : T.inertia p ≤ kernel f) :
      ∫ v, f (T.θ (p, v)) ∂placesOver D p = ∫ g in unitBand Z 0, f (g * T.cls p * g⁻¹) := by
    have θ := T.measurable_θ
    refine ProbabilityTheory.IdentDistrib.integral_eq ⟨by fun_prop, by fun_prop, Measure.ext fun s h => ?_⟩
    rw [Measure.map_apply (by fun_prop) h, Measure.map_apply (by fun_prop) h, Measure.restrict_apply (h.preimage (by fun_prop)), inter_comm]
    exact T.law p (m h) fun z k g i => by rwa [mem_preimage, u i]
  rw [law m u, law (f := fun z => f (a * z * a⁻¹)) (by fun_prop) fun g i z => by simpa [mul_assoc] using u ((T.normal p).conj_mem g i a) (a * z * a⁻¹)]
  refine .trans ?_ ((measurePreserving_mul_left volume (Z.phase a)).setIntegral_preimage_emb (measurableEmbedding_mulLeft _) _ _)
  simp only [← phase_conj a]
  simp [unitBand, preimage_preimage, mul_assoc]

theorem inertia_small {V : Set Z} (h : V ∈ 𝓝 1) : ∀ᶠ p in cofinite, ↑(T.inertia p) ⊆ V := by
  obtain ⟨n, ρ, c, -, k⟩ := Galois.exists_rep (G := Z.ker) ((continuous_subtype_val.tendsto 1) h)
  filter_upwards [T.eventually_good ⟨ρ.comp (Zeros.toKer Z), c.comp (Zeros.continuous_toKer Z)⟩] with p h u m
  simpa [Zeros.coe_toKer, Z.phase_apply, T.pos_inertia p u m] using k _ (h u m)

def cofiniteFrobeniusFilter : Filter Z := cofinite.bind fun p => 𝓟 {z | T.InClass p z}

variable {T} {Q : Z → Prop}

theorem eventually_frobs : (∀ᶠ z in cofiniteFrobeniusFilter T, Q z) ↔ ∀ᶠ p in cofinite, ∀ z, T.InClass p z → Q z := eventually_bind

theorem frobs_conj (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) (g : Z) : ∀ᶠ z in cofiniteFrobeniusFilter T, Q (g⁻¹ * z * g) :=
  eventually_frobs.2 ((eventually_frobs.1 h).mono fun _ h z k => h _ (by simpa using inClass_conj k g⁻¹))

theorem eventually_ae_of_eventually_frobs (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) (a : ℝ) : ∀ᶠ ξ in atTop, ∀ᵐ ω ∂weights D, ξ + a ≤ Real.log ω.1 → Q (T.θ ω) := by
  obtain ⟨B, le⟩ := ((eventually_cofinite.1 (eventually_frobs.1 h)).image fun p : Nat.Primes => Real.log p).bddAbove
  filter_upwards [eventually_gt_atTop (B - a)] with ξ l
  refine Measure.ae_sum_iff.2 fun p => Measure.ae_smul_measure ((measurableEmbedding_prodMk_left p).ae_map_iff.2 ?_) _
  filter_upwards [ae_inClass T p] with v k (m : _ ≤ Real.log p)
  by_contra no
  linarith [le ⟨p, fun h => no (h _ k), rfl⟩]

theorem ae_window (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) (a l : ℝ) : ∀ᶠ ξ in atTop, ∀ᵐ ω ∂window D l (ξ + a), Q (T.θ ω) ∧ Z.pos (T.θ ω * (Z.real ξ)⁻¹) ∈ Icc a (a + l) := by
  filter_upwards [eventually_ae_of_eventually_frobs h a] with ξ h
  rw [Means.window_eq, ae_restrict_iff' (by exact Means.measurable_log measurableSet_Ico)]
  exact h.mono fun ω h ⟨a, b⟩ => ⟨h a, by rw [Means.pos_div, Z.pos_real]; constructor <;> linarith⟩

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/Means.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set ComplexConjugate
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {l l' : Filter ℝ}
  {t t' φ ψ ψ' g : Z → ℂ}

variable (Z) in
abbrev positionSlab (a len : ℝ) : Set Z := Z.pos ⁻¹' Ico a (a + len)

instance (a len) : IsFiniteMeasure (volume.restrict (positionSlab Z a len)) := ⟨by simp [Z.volume_preimage_pos]⟩

theorem integrable_slab_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Z → E} {a len} (c : Continuous f := by fun_prop) : IntegrableOn f (positionSlab Z a len) :=
  (c.continuousOn.integrableOn_compact (Z.isCompact_setOf_pos_mem_Icc a (a + len))).mono_set fun _ m => ⟨m.1, m.2.le⟩

theorem integral_positionSlab_mul_right (f : Z → ℝ) (a len) (z : Z) : ∫ ζ in positionSlab Z a len, f (ζ * z) = ∫ ζ in positionSlab Z (a + Z.pos z) len, f ζ := by
  refine .trans ?_ ((measurePreserving_mul_right volume z).setIntegral_preimage_emb (measurableEmbedding_mulRight _) _ _)
  congr 2; ext; simp [add_right_comm a (Z.pos z)]

theorem positionSlab_pos {f : Z → ℝ} {a len} (z) (pos : ∀ z, 0 ≤ f z) (ne : f z ≠ 0) (c : Continuous f := by fun_prop)
    (m : a < Z.pos z ∧ Z.pos z < a + len := by grind) : 0 < ∫ z in positionSlab Z a len, f z :=
  (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall pos) integrable_slab_of_continuous).2 <| Measure.measure_pos_of_mem_nhds _ <|
    inter_mem (c.isOpen_support.mem_nhds ne) (Z.continuous_pos.continuousAt (Ico_mem_nhds m.1 m.2))

theorem tendsto_of_norm {X E : Type*} [NormedAddCommGroup E] {l : Filter X} {u : X → E} (K : ℝ) (h : ∀ ε > 0, ∀ᶠ x in l, ‖u x‖ ≤ K * ε) :
    Tendsto u l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (Means.tendsto_of_abs K (by simpa using h))

def Bdd (t : Z → ℂ) : Prop := Measurable t ∧ ∃ C, ∀ᶠ z in cofiniteFrobeniusFilter T, ‖t z‖ ≤ C

structure Mean (l : Filter ℝ) (t ψ : Z → ℂ) : Prop where
  le : l ≤ atTop
  bdd : Bdd T t
  continuous : Continuous ψ
  tendsto (a len) {g : Z → ℂ} : Continuous g →
    Tendsto (fun ξ => ∫ ω, t (T.θ ω) * g (T.θ ω * (Z.real ξ)⁻¹) ∂window D len (ξ + a)) l (𝓝 (∫ ζ in positionSlab Z a len, ψ ζ * g ζ))

def Lim (l : Filter ℝ) (φ ψ : Z → ℂ) : Prop := TendstoUniformly (fun ξ ζ => φ (ζ * Z.real ξ)) ψ l

theorem lim_iff : Lim l φ ψ ↔ ∀ ε > 0, ∀ᶠ ξ in l, ∀ ζ, ‖φ (ζ * Z.real ξ) - ψ ζ‖ < ε := by simp [Lim, Metric.tendstoUniformly_iff, dist_eq_norm']

variable {T}

theorem Bdd.of_bounded (h : φ ∈ bounded Z) : Bdd T φ := ⟨h.1.measurable, h.2.imp fun _ => .of_forall⟩

theorem Bdd.op (h : Bdd T t) (k : Bdd T t') (f : ℂ → ℂ → ℂ) (c : Continuous fun x : ℂ × ℂ => f x.1 x.2 := by fun_prop) :
    Bdd T fun z => f (t z) (t' z) := by
  obtain ⟨⟨m, A, a⟩, n, B, b⟩ := And.intro h k
  exact ⟨c.measurable.comp (m.prodMk n), (((isCompact_closedBall 0 A).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn c.continuousOn).imp
    fun C le => (a.and b).mono fun z h => le (t z, t' z) (by simpa)⟩

theorem Bdd.bound (h : Bdd T t) (c : Continuous g) (a len) :
    ∃ C ≥ 0, ∀ᶠ ξ in atTop, ∀ᵐ ω ∂window D len (ξ + a), ‖t (T.θ ω) * g (T.θ ω * (Z.real ξ)⁻¹)‖ ≤ C := by
  obtain ⟨-, A, h⟩ := h
  obtain ⟨B, le⟩ := (Z.isCompact_setOf_pos_mem_Icc a (a + len)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨_, abs_nonneg (A * B), (ae_window h a len).mono fun _ h => h.mono fun _ h => (norm_mul_le_of_le h.1 (le _ h.2)).trans (le_abs_self _)⟩

theorem Bdd.integrable (h : Bdd T t) (c : Continuous g) (a len) :
    ∀ᶠ ξ in atTop, Integrable (fun ω => t (T.θ ω) * g (T.θ ω * (Z.real ξ)⁻¹)) (window D len (ξ + a)) :=
  have ⟨C, _, le⟩ := h.bound c a len
  le.mono fun _ => .of_bound ((h.1.comp T.measurable_θ).mul (c.measurable.comp (T.measurable_θ.mul_const _))).aestronglyMeasurable C

namespace Mean

theorem of_real {ξ} {t φ : Z → ℝ} (h : T.HasMean ξ (fun _ => t) φ) (b : Bdd T (t ·)) (c : Continuous φ) : Mean T (map ξ atTop) (t ·) (φ ·) := by
  refine ⟨h.recedes, b, by fun_prop, fun a len g d => tendsto_map' ?_⟩
  have part (r : ℂ →L[ℝ] ℝ) : Tendsto (fun i => r (∫ ω, t (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂window D len (ξ i + a))) atTop
      (𝓝 (r (∫ ζ in positionSlab Z a len, φ ζ * g ζ))) := by
    have e (x : ℝ) (z : ℂ) : r (x * z) = x * r z := r.map_smul x z
    rw [← r.integral_comp_comm integrable_slab_of_continuous]; simp only [e]
    refine ((h.mul_continuous (r.continuous.comp d)).tendsto_window a len).congr' ((h.recedes.eventually (b.integrable d a len)).mono fun i k => ?_)
    simp [← r.integral_comp_comm k, e]
  simpa using! (part Complex.reCLM).ofReal.add ((part Complex.imCLM).ofReal.mul_const Complex.I)

theorem one (le : l ≤ atTop) : Mean T l 1 1 :=
  have b : Bdd T 1 := ⟨measurable_const, 1, by simp⟩
  ⟨le, b, continuous_const, fun a len _ c => .mono_left (tendsto_of_seq_tendsto fun _ r =>
    (of_real (T.hasMean_const r 1) b continuous_const).tendsto a len c) le⟩

variable (h : Mean T l t ψ)
include h

theorem mono (le : l' ≤ l) : Mean T l' t ψ := ⟨le.trans h.le, h.bdd, h.continuous, fun a len _ c => (h.tendsto a len c).mono_left le⟩

theorem congr (b : Bdd T t') (e : t =ᶠ[cofiniteFrobeniusFilter T] t') : Mean T l t' ψ := ⟨h.le, b, h.continuous, fun a len _ c => (h.tendsto a len c).congr' <|
  h.le ((ae_window e a len).mono fun _ e => integral_congr_ae (e.mono fun _ e => by simp only [e.1]))⟩

theorem smul (c : ℂ) : Mean T l (c • t) (c • ψ) := ⟨h.le, h.bdd.op h.bdd fun x _ => c * x, h.continuous.const_smul c,
  fun a len _ d => by simpa [mul_assoc, integral_const_mul] using (h.tendsto a len d).const_mul c⟩

theorem add (k : Mean T l t' ψ') : Mean T l (t + t') (ψ + ψ') := by
  refine ⟨h.le, h.bdd.op k.bdd (· + ·), h.continuous.add k.continuous, fun a len g c => ?_⟩
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_slab_of_continuous (h.continuous.fun_mul c)) (integrable_slab_of_continuous (k.continuous.fun_mul c))]
  refine ((h.tendsto a len c).add (k.tendsto a len c)).congr' (h.le ?_)
  filter_upwards [h.bdd.integrable c a len, k.bdd.integrable c a len] with ξ i j using (integral_add i j).symm

theorem sub (k : Mean T l t' ψ') : Mean T l (t - t') (ψ - ψ') := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

protected theorem star : Mean T l (star t) (star ψ) := ⟨h.le, h.bdd.op h.bdd fun x _ => star x, h.continuous.star,
  fun a len _ d => by
    have ic {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℂ) : (∫ x, conj (f x) ∂μ) = conj (∫ x, f x ∂μ) :=
      (@RCLike.conjLIE ℂ _).toLinearIsometry.integral_comp_comm f
    simpa [← ic] using (h.tendsto a len d.star).star⟩

theorem mul (b : φ ∈ bounded Z) (lim : Lim l φ ψ') (d : Continuous ψ') : Mean T l (t * φ) (ψ * ψ') := by
  have bdd := h.bdd.op (.of_bounded b) (· * ·)
  refine ⟨h.le, bdd, h.continuous.mul d, fun a len g c => ?_⟩
  obtain ⟨C, pos, le⟩ := h.bdd.bound c a len
  obtain ⟨K, mass⟩ := ((one (T := T) h.le).tendsto a len continuous_one).norm.isBoundedUnder_le
  simp only [Pi.mul_apply, mul_assoc (ψ _)]
  refine (h.tendsto a len (d.fun_mul c)).congr_dist (tendsto_of_norm (C * K) fun ε e => ?_)
  filter_upwards [h.le le, eventually_map.1 mass, lim_iff.1 lim ε e, h.le (bdd.integrable c a len), h.le (h.bdd.integrable (d.fun_mul c) a len)]
    with ξ le mass near i j
  rw [dist_eq_norm', norm_norm, ← integral_sub i j, mul_right_comm]
  refine (norm_integral_le_of_norm_le_const (C := C * ε) (Eventually.mono le fun ω le => ?_)).trans
    (mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg] using mass) (by positivity))
  refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le le (near (T.θ ω * (Z.real ξ)⁻¹)).le)
  rw [inv_mul_cancel_right]; ring

theorem defect (b : φ ∈ bounded Z) (lim : Lim l φ ψ) {a len c}
    (sq : Tendsto (fun ξ => ∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D len (ξ + a)) l (𝓝 c)) :
    Tendsto (fun ξ => ∫ ω, ‖(t - φ) (T.θ ω)‖ ^ 2 ∂window D len (ξ + a)) l (𝓝 (c - ∫ ζ in positionSlab Z a len, ‖ψ ζ‖ ^ 2)) := by
  have d := h.continuous
  have k := ((h.sub ((one h.le).mul b lim d)).star.mul b lim d).add (h.star.mul b lim d).star
  rw [show star (ψ - 1 * ψ) * ψ + star (star ψ * ψ) = fun z => ((‖ψ z‖ ^ 2 : ℝ) : ℂ) by ext; simp [Complex.mul_conj'],
    show star (t - 1 * φ) * φ + star (star t * φ) = fun z => ((‖t z‖ ^ 2 - ‖t z - φ z‖ ^ 2 : ℝ) : ℂ) by ext; simp [← Complex.mul_conj']; ring] at k
  have := k.tendsto a len continuous_one
  simp only [Pi.one_apply, mul_one, integral_complex_ofReal, tendsto_ofReal_iff] at this
  refine (sq.sub this).congr' (h.le ?_)
  filter_upwards [k.bdd.integrable continuous_one a len, (h.bdd.op h.bdd fun x _ => (‖x‖ ^ 2 : ℝ)).integrable continuous_one a len] with ξ i j
  simp only [Pi.one_apply, mul_one] at i j
  exact (integral_sub j.re i.re).symm.trans (integral_congr_ae (.of_forall fun _ => sub_sub_cancel ..))

variable [l.NeBot]

theorem le_re {ζ V S} {c : ℝ} (near : V ∈ 𝓝 ζ) (m : S ∈ cofiniteFrobeniusFilter T) (le : ∀ᶠ ξ in l, ∀ z ∈ S, z * (Z.real ξ)⁻¹ ∈ V → c ≤ (t z).re) : c ≤ (ψ ζ).re := by
  by_contra! no
  have d := h.continuous
  have k := ((one h.le).smul c).sub h
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.1 (inter_mem near ((Complex.continuous_re.comp d).continuousAt.eventually_lt_const no))
  let g (z : Z) := max (δ - dist z ζ) 0
  have cg : Continuous fun z => (g z : ℂ) := by fun_prop
  have alt (z) : g z = 0 ∨ 0 ≤ g z ∧ z ∈ V ∧ (ψ z).re < c := (le_or_gt δ (dist z ζ)).imp (by simp [g]) fun l => ⟨le_max_right .., sub l⟩
  refine (le_of_tendsto (b := 0) ((RCLike.continuous_re.tendsto _).comp (k.tendsto (Z.pos ζ - 1) 2 cg)) ?_).not_gt ?_
  · filter_upwards [le, h.le (ae_window m (Z.pos ζ - 1) 2), h.le (k.bdd.integrable cg (Z.pos ζ - 1) 2)] with ξ le m i
    refine (integral_re i).ge.trans (integral_nonpos_of_ae (Eventually.mono m fun ω m => ?_))
    obtain e | ⟨a, b, -⟩ := alt (T.θ ω * (Z.real ξ)⁻¹)
    · simp [e]
    · simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le _ m.1 b)) a
  rw [← integral_re (integrable_slab_of_continuous (k.continuous.fun_mul cg))]
  suffices 0 < ∫ z in positionSlab Z (Z.pos ζ - 1) 2, (c - (ψ z).re) * g z by simpa
  exact positionSlab_pos ζ (fun z => (alt z).elim (by simp +contextual) fun h => mul_nonneg (sub_pos.2 h.2.2).le h.1) (mul_pos (sub_pos.2 no) (by simpa [g])).ne'

theorem norm_le {ζ V} {C : ℝ} (pos : 0 ≤ C) (near : V ∈ 𝓝 (T.galois ζ)) (le : ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ V → ‖t z‖ ≤ C) : ‖ψ ζ‖ ≤ C := by
  have := (h.smul (-conj (ψ ζ))).le_re (c := -(‖ψ ζ‖ * C)) (T.galois.continuous.continuousAt near) le <| .of_forall fun ξ z le m =>
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (norm_mul_le_of_le (by simp) (le (by simpa using m))))
  rw [Pi.smul_apply, smul_eq_mul, neg_mul, Complex.conj_mul'] at this
  norm_cast at this
  nlinarith [norm_nonneg (ψ ζ)]

theorem mem_bounded : ψ ∈ bounded Z :=
  have ⟨C, le⟩ := h.bdd.2
  ⟨h.continuous, _, fun _ => h.norm_le (abs_nonneg C) univ_mem (le.mono fun _ h _ => h.trans (le_abs_self C))⟩

theorem unique (k : Mean T l t' ψ') (e : t =ᶠ[cofiniteFrobeniusFilter T] t') : ψ = ψ' := funext fun _ =>
  sub_eq_zero.1 (norm_le_zero_iff.1 ((h.sub k).norm_le le_rfl univ_mem (e.mono fun _ e _ => by simp [e])))

theorem mem_classes {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) (cls : t ∈ classes ℂ (pre T H))
    (u : ∀ᶠ p in cofinite, T.inertia p ≤ kernel t ∧ T.inertia p ≤ kernel ψ) : ψ ∈ classes ℂ (pre T H) := by
  have d := h.continuous
  refine ⟨fun ζ n => norm_le_zero_iff.1 (h.norm_le le_rfl ((H.isClosed_of_isOpen o).compl_mem_nhds n) (.of_forall fun z n => by simp [cls.1 z n])),
    fun a m ζ => ?_⟩
  let F (z) := conj (ψ z - ψ (a⁻¹ * z * a))
  have c : Continuous F := by fun_prop
  have c' : Continuous fun z => F (a * z * a⁻¹) := by fun_prop
  have eq := tendsto_nhds_unique (h.tendsto (Z.pos (a * ζ) - 1) 2 c) <| (h.tendsto _ 2 c').congr' <| h.le <| by
    obtain ⟨B, le⟩ := ((eventually_cofinite.1 u).image fun p : Nat.Primes => Real.log p).bddAbove
    filter_upwards [eventually_gt_atTop (B - (Z.pos (a * ζ) - 1)), h.bdd.integrable c (Z.pos (a * ζ) - 1) 2,
      h.bdd.integrable c' (Z.pos (a * ζ) - 1) 2] with ξ late i j
    refine (integral_sum_measure j).trans (.trans (tsum_congr fun p => ?_) (integral_sum_measure i).symm)
    have u : T.inertia p ≤ kernel t ∧ T.inertia p ≤ kernel ψ := by_contra fun n => by linarith [le ⟨p, n, rfl⟩, p.2.1]
    simp only [integral_smul_measure, (measurableEmbedding_prodMk_left p.1).integral_map]
    rw [← integral_conj T (f := fun z => t z * F (z * (Z.real ξ)⁻¹)) (h.bdd.1.mul (by fun_prop)) _ a]
    · congr! 4
      · simp [mul_assoc, cls.2 a m]
      · simp only [mul_assoc, ← Z.real_neg, Z.real_comm]
    intro g i z
    have e := (QuotientGroup.eq_one_iff g).2 i
    exact (let hCongr1 := u.1 i z; let hCongr2 := eq_of_mk_eq u.2 (by simp [e]); let hCongr3 := eq_of_mk_eq u.2 (by simp [e]); congr(($hCongr1) * conj (($hCongr2) - ($hCongr3))))
  have zero : ∫ z in positionSlab Z (Z.pos (a * ζ) - 1) 2, ‖ψ z - ψ (a⁻¹ * z * a)‖ ^ 2 = 0 := by
    refine Complex.ofReal_injective (integral_complex_ofReal.symm.trans ?_)
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', sub_mul]
    rw [integral_sub integrable_slab_of_continuous integrable_slab_of_continuous]
    refine sub_eq_zero.2 (eq.trans (.trans ?_ (((measurePreserving_mul_right volume a⁻¹).comp (measurePreserving_mul_left volume a)).setIntegral_preimage_emb
      ((measurableEmbedding_mulRight _).comp (measurableEmbedding_mulLeft _)) _ _)))
    simp [positionSlab, preimage_preimage, mul_assoc, F]
  exact by_contra fun no => zero.not_gt (positionSlab_pos (a * ζ) (fun _ => sq_nonneg _) (by simpa [sub_eq_zero]))

end Mean

theorem Mean.sum {I : Type*} (s : Finset I) {t ψ : I → Z → ℂ} (le : l ≤ atTop) (h : ∀ i, Mean T l (t i) (ψ i)) :
    Mean T l (∑ i ∈ s, t i) (∑ i ∈ s, ψ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (one le).smul 0
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/AlmostPeriodic.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window HoldsForMostPlaces)
open scoped ENNReal
variable {Z : Flow} {l : Filter ℝ} {t φ ψ χ : Z → ℂ} {H : Subgroup Z}

variable (Z) in
def periodic : Submodule ℂ (Z → ℂ) :=
  { carrier := {φ | φ ∈ bounded Z ∧ FiniteDimensional ℂ (translates ⊤ φ)}
    zero_mem' := ⟨zero_mem _, Submodule.finiteDimensional_of_le (S₂ := ⊥) (translates_le.2 fun _ _ => rfl)⟩, add_mem' := fun {φ ψ} ⟨a, _⟩ ⟨b, _⟩ => ⟨add_mem a b, Submodule.finiteDimensional_of_le (S₂ := translates ⊤ φ ⊔ translates ⊤ ψ)
      (translates_le.2 fun _ m => Submodule.add_mem_sup (translate_mem φ m) (translate_mem ψ m))⟩
    smul_mem' := fun c φ ⟨a, _⟩ => ⟨Submodule.smul_mem _ c a, Submodule.finiteDimensional_of_le (S₂ := translates ⊤ φ)
      (translates_le.2 fun _ m => Submodule.smul_mem _ c (translate_mem φ m))⟩ }

theorem translates_le_periodic (h : φ ∈ periodic Z) : translates H φ ≤ periodic Z := fun _ m =>
  have := h.2
  ⟨translates_le_bounded h.1 m, Submodule.finiteDimensional_of_le (translates_le_of_mem (translates_mono le_top m))⟩

theorem IsUnitary.periodic [Characters Z] [H.FiniteIndex] (h : IsUnitary H χ) (o : IsOpen (H : Set Z)) : χ ∈ periodic Z := by
  refine ⟨?_, (Characters.finrank_translates h.isIrr.isChar le_top (relIndex_ne_zero H ⊤)).1⟩
  obtain ⟨n, π, -, rfl⟩ := h
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, n, fun z => ?_⟩ <;> by_cases m : z ∈ H
  · exact (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, m⟩)).1
      (π.continuous.subtype_val.matrix_trace.congr fun g => (char_coe (fun g => (π g).1) g).symm).continuousAt
  · exact EventuallyEq.continuousAt (y := 0) (mem_of_superset ((H.isClosed_of_isOpen o).compl_mem_nhds m) fun _ => char_of_notMem _)
  · rw [char_of_mem _ m]
    exact (norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (π ⟨z, m⟩).2 i i).trans (by simp)
  · simp [char_of_notMem _ m]

theorem exists_lim (h : φ ∈ periodic Z) (u : Ultrafilter ℝ) : ∃ ψ, Lim u φ ψ := by
  obtain ⟨n, ρ, M, C, compact, mem, eq⟩ := exists_bounded_rep h.1 h.2
  obtain ⟨A, -, lim⟩ := compact.ultrafilter_le_nhds' (u.map fun ξ => ρ (Z.real ξ)) (Ultrafilter.mem_map.2 (Ultrafilter.mem_coe.1 (univ_mem' fun ξ => mem (Z.real ξ))))
  refine ⟨fun z => (M * (ρ z * A)).trace, lim_iff.2 fun ε pos => ?_⟩
  refine (Tendsto.eventually lim (compact.eventually_forall_of_forall_eventually (P := fun B X => ‖(M * (X * B)).trace - (M * (X * A)).trace‖ < ε)
    fun X _ => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))).mono fun ξ h z => by simpa [eq] using h _ (mem z)

theorem Lim.symm (h : Lim l φ ψ) : Lim (l.map (-·)) ψ φ := lim_iff.2 fun ε pos => eventually_map.2 <|
  (lim_iff.1 h ε pos).mono fun ξ h z => by simpa [Z.real_neg, norm_sub_rev] using h (z * Z.real (-ξ))

theorem Lim.mem (h : Lim l φ ψ) (p : φ ∈ periodic Z) {V : Submodule ℂ (Z → ℂ)} [l.NeBot] (m : ∀ ξ, (fun z => φ (z * Z.real ξ)) ∈ V) :
    ψ ∈ translates ⊤ φ ⊓ V :=
  have := p.2
  (translates ⊤ φ ⊓ V).closed_of_finiteDimensional.mem_of_tendsto (tendsto_pi_nhds.2 h.tendsto_at) (.of_forall fun ξ => ⟨translate_mem φ trivial, m ξ⟩)

theorem Lim.periodic (h : Lim l φ ψ) (p : φ ∈ periodic Z) [l.NeBot] : ψ ∈ periodic Z := translates_le_periodic p (h.mem p (V := ⊤) fun _ => trivial).1

theorem Lim.integral_positionSlab_norm_sq_mem (h : Lim l φ ψ) (p : φ ∈ Packets.periodic Z) [l.NeBot] {S len} (closed : IsClosed S) (m : ∀ a, ∫ z in positionSlab Z a len, ‖φ z‖ ^ 2 ∈ S) (a) :
    ∫ z in positionSlab Z a len, ‖ψ z‖ ^ 2 ∈ S := by
  obtain ⟨c, C, le⟩ := p.1
  choose ξ near using fun n : ℕ => (lim_iff.1 h (1 / (n + 1)) (by positivity)).exists
  have lim (z) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (near n z).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine closed.mem_of_tendsto (tendsto_integral_filter_of_norm_le_const (F := fun n z => ‖φ (z * Z.real (ξ n))‖ ^ 2)
    (.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop)) ⟨C ^ 2, .of_forall fun _ => .of_forall fun _ => ?_⟩
    (.of_forall fun z => (lim z).norm.pow 2)) (.of_forall fun ξ => (integral_positionSlab_mul_right (‖φ ·‖ ^ 2) ..).symm ▸ m _)
  simpa using pow_le_pow_left₀ (norm_nonneg _) (le _) 2

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z)

theorem unramified (h : φ ∈ periodic Z) : ∀ᶠ p in cofinite, T.inertia p ≤ kernel φ :=
  have ⟨_, ρ, _, _, _, _, eq⟩ := exists_bounded_rep h.1 h.2
  (T.eventually_good ρ).mono fun _ h u m z => by simp [eq, h u m]

theorem exists_approach (z : Z) : ∃ f ≤ cofiniteFrobeniusFilter T, f.NeBot ∧ Tendsto T.galois f (𝓝 (T.galois z)) ∧ ∀ φ ∈ periodic Z, Tendsto φ f (𝓝 (φ z)) := by
  obtain ⟨u, le⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  let b := u.bind fun a => u.map (· - a)
  have ev {Q : ℝ → Prop} : (∀ᶠ ξ in b, Q ξ) ↔ ∀ᶠ a in u, ∀ᶠ ξ in u, Q (ξ - a) := .rfl
  have top : ↑b ≤ (atTop : Filter ℝ) := fun _ m => ev.2 (.of_forall fun a => le (tendsto_atTop_add_const_right _ (-a) tendsto_id m))
  refine ⟨cofiniteFrobeniusFilter T ⊓ map (fun x => x.2 * Z.real x.1) (b ×ˢ 𝓝 z), inf_le_left, inf_neBot_iff.2 fun S m W k => by_contra fun no => ?_,
    tendsto_inf_right (tendsto_map' ?_), fun φ h => tendsto_inf_right (tendsto_map' ?_)⟩
  · obtain ⟨B, i, V, near, sub⟩ := mem_prod_iff.1 k
    have := (Mean.one (T := T) top).le_re (c := 2) near m <| mem_of_superset i fun ξ i y m j => (no ⟨y, m, by simpa using @sub (ξ, _) ⟨i, j⟩⟩).elim
    norm_num at this
  · simpa [Function.comp_def] using ((map_continuous T.galois).tendsto z).comp (tendsto_snd (f := (b : Filter ℝ)))
  obtain ⟨ψ, lim⟩ := exists_lim h u
  refine ((h.1.1.tendsto z).comp tendsto_snd).congr_dist (tendsto_of_norm 2 fun ε pos => ?_)
  have near := lim_iff.1 lim ε pos
  have : ∀ᶠ ξ in b, ∀ y, dist (φ y) (φ (y * Z.real ξ)) ≤ 2 * ε := ev.2 <| near.mono fun a h => near.mono fun ξ k y => by
    have := (dist_triangle_right ..).trans (add_le_add ((dist_eq_norm ..).trans_le (h (y * Z.real (-a))).le) ((dist_eq_norm ..).trans_le (k _).le))
    simpa [mul_assoc, ← Z.real_add, neg_add_eq_sub, two_mul] using this
  exact (this.prod_inl _).mono fun x h => by simpa using h x.2

def err (t : Z → ℂ) (B ξ : ℝ) : ℝ≥0∞ := ∫⁻ ω, .ofReal (‖t (T.θ ω)‖ ^ 2) ∂window D (2 * B) (ξ + -B)

def TendsToZeroInMeanSquare (l : Filter ℝ) (t : Z → ℂ) : Prop := ∀ B > 0, Tendsto (err T t B) l (𝓝 0)

variable {T}

theorem window_mono {a b a' b' : ℝ} (h : a' ≤ a) (k : a + b ≤ a' + b') : window D b a ≤ window D b' a' := by
  rw [Means.window_eq, Means.window_eq]
  exact Measure.restrict_mono (fun _ m => by exact Ico_subset_Ico h k m) le_rfl

theorem err_mono {B B' ξ ξ' : ℝ} (h : B + |ξ - ξ'| ≤ B') : err T t B ξ ≤ err T t B' ξ' :=
  lintegral_mono' (window_mono (by linarith [neg_abs_le (ξ - ξ')]) (by linarith [le_abs_self (ξ - ξ')])) le_rfl

theorem Bdd.tendsto_err (h : Bdd T t) (le : l ≤ atTop) {B} :
    Tendsto (err T t B) l (𝓝 0) ↔ Tendsto (fun ξ => ∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D (2 * B) (ξ + -B)) l (𝓝 0) := by
  rw [← tendsto_congr' (f₁ := fun ξ => .ofReal (∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D (2 * B) (ξ + -B))) (le _)]
  · exact ⟨fun h => ((ENNReal.tendsto_toReal (by simp)).comp h).congr fun _ => ENNReal.toReal_ofReal (by positivity),
      fun h => by simpa using ENNReal.tendsto_ofReal h⟩
  filter_upwards [(h.op h fun x _ => (‖x‖ ^ 2 : ℝ)).integrable continuous_one (-B) (2 * B)] with ξ i
  simp only [Pi.one_apply, mul_one] at i
  exact ofReal_integral_eq_lintegral_ofReal i.re (.of_forall fun _ => sq_nonneg _)

theorem TendsToZeroInMeanSquare.lim {u : Ultrafilter ℝ} (h : TendsToZeroInMeanSquare T u (t - φ)) (mean : Mean T u t ψ) (p : φ ∈ periodic Z) (q : ψ ∈ periodic Z) : Lim u φ ψ := by
  obtain ⟨χ, lim⟩ := exists_lim p u
  have r := sub_mem q (lim.periodic p)
  have k := mean.sub ((Mean.one mean.le).mul p.1 lim (lim.periodic p).1.1)
  rw [one_mul, one_mul] at k
  obtain ⟨f, back⟩ := exists_lim r (u.map (-·))
  convert lim
  refine funext fun z => by_contra fun no => ?_
  have := ge_of_tendsto' (b := 0) (k.defect (back.periodic r).1 (by simpa [-Filter.map_neg, Function.comp_def] using back.symm)
    ((k.bdd.tendsto_err k.le).1 (h (|Z.pos z| + 1) (by positivity)))) fun _ => by positivity
  exact (sub_nonneg.1 this).not_gt (positionSlab_pos z (fun _ => sq_nonneg _) (by simpa [sub_eq_zero]) (r.1.1.norm.fun_pow 2))

theorem TendsToZeroInMeanSquare.eq_zero (h : TendsToZeroInMeanSquare T l φ) (p : φ ∈ periodic Z) (le : l ≤ atTop) [l.NeBot] : φ = 0 := by
  obtain ⟨u, sub⟩ := Ultrafilter.exists_le l
  have := TendsToZeroInMeanSquare.lim (T := T) (t := 0) (fun B b => by simpa using (h B b).mono_left sub) (by simpa using (Mean.one (sub.trans le)).smul 0) (neg_mem p) (zero_mem _)
  exact neg_eq_zero.1 (this.symm.mem (zero_mem _) (V := ⊥) fun _ => rfl).2

variable (T) in
theorem le_err (p : φ ∈ periodic Z) (ne : φ ≠ 0) : ∀ᶠ n : ℕ in atTop, ∀ᶠ ξ in atTop, 4 * (n : ℝ≥0∞)⁻¹ < err T φ n ξ := by
  by_contra! no
  choose n large ξ late le using fun i : ℕ => (frequently_atTop.1 no i).imp fun _ => And.imp_right (frequently_atTop.1 · (i : ℝ))
  have top := tendsto_atTop_mono large tendsto_id
  refine ne (TendsToZeroInMeanSquare.eq_zero (T := T) (l := map ξ atTop) (fun B _ => tendsto_map' ?_) p (tendsto_atTop_mono late tendsto_natCast_atTop_atTop))
  refine tendsto_nhds_bot_mono (f := fun i => 4 * (n i : ℝ≥0∞)⁻¹)
    (by simpa using ENNReal.Tendsto.const_mul (a := 4) (ENNReal.tendsto_inv_nat_nhds_zero.comp top) (by simp)) ?_
  exact ((tendsto_natCast_atTop_atTop.comp top).eventually_ge_atTop B).mono fun i h => (err_mono (by simpa using h)).trans (le i)

theorem exists_tendsToZeroInMeanSquare {P : Set (Z → ℂ)} (m : Measurable t) (fin : P.Finite) (per : P ⊆ periodic Z)
    (h : ∀ S : Set ℝ, (∃ᶠ ξ in atTop, ξ ∈ S) → ∃ l ≤ atTop, l.NeBot ∧ S ∈ l ∧ ∃ φ ∈ P, TendsToZeroInMeanSquare T l (t - φ)) : ∃ φ ∈ P, TendsToZeroInMeanSquare T atTop (t - φ) := by
  obtain ⟨l, top, _, -, φ, mem, fade⟩ := h univ (.of_forall mem_univ)
  refine ⟨φ, mem, fun B pos => ENNReal.tendsto_nhds_zero.2 fun ε e => ?_⟩
  obtain ⟨n, far, (long : B ≤ n), small⟩ := (((fin.sdiff (t := {φ})).eventually_all.2 fun ψ k => le_err T (sub_mem (per k.1) (per mem)) (sub_ne_zero.2 k.2)).and <|
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop B).and (ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const e)).exists
  have inv : 0 < (n : ℝ≥0∞)⁻¹ := by simp
  have step : ∀ᶠ ξ in atTop, err T (t - φ) n ξ ≤ (n : ℝ≥0∞)⁻¹ → err T (t - φ) (n + 1) ξ ≤ (n : ℝ≥0∞)⁻¹ := by
    by_contra! no
    obtain ⟨l, top, _, bad, ψ, mem, fade⟩ := h {ξ | _} no
    obtain ⟨ξ, ⟨a, b⟩, c, far⟩ := (Eventually.and bad (((fade (n + 1) (by positivity)).eventually_le_const inv).and (top (fin.sdiff.eventually_all.2 far)))).exists
    refine (far ψ ⟨mem, by rintro rfl; exact b.not_ge c⟩).not_ge ?_
    calc _ ≤ 2 * (err T (t - ψ) n ξ + err T (t - φ) n ξ) := ?_
      _ ≤ 2 * ((n : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹) := by gcongr; exact (err_mono (by simp)).trans c
      _ = _ := by ring
    rw [err, err, err, ← lintegral_add_left (by exact (((m.sub (per mem).1.1.measurable).comp T.measurable_θ).norm.pow_const 2).ennreal_ofReal),
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans add_sq_le)
    simpa only [dist_eq_norm] using! dist_triangle_left (ψ (T.θ ω)) (φ (T.θ ω)) (t (T.θ ω))
  obtain ⟨a, start, step⟩ := (((fade n (pos.trans_le long)).eventually_le_const inv).and (top (eventually_forall_ge_atTop.2 step))).exists
  have all (i : ℕ) : ∀ ξ ∈ Icc a (a + i), err T (t - φ) n ξ ≤ (n : ℝ≥0∞)⁻¹ := by
    induction i with
    | zero => simpa only [Nat.cast_zero, add_zero, Icc_self, mem_singleton_iff, forall_eq]
    | succ i h => exact fun ξ m => (err_mono (by grind)).trans (step (max a (ξ - 1)) (le_max_left ..) (h _ (by grind)))
  filter_upwards [eventually_ge_atTop a] with ξ le
  exact (err_mono (by simpa)).trans ((all ⌈ξ - a⌉₊ ξ ⟨le, by linarith [Nat.le_ceil (ξ - a)]⟩).trans small)

theorem TendsToZeroInMeanSquare.most (h : TendsToZeroInMeanSquare T atTop t) (m : Measurable t) {ε : ℝ} (pos : 0 < ε) : HoldsForMostPlaces D fun ω => ‖t (T.θ ω)‖ ≤ ε := fun len => by
  have e : ENNReal.ofReal (ε ^ 2) ≠ 0 := by positivity
  have := ENNReal.Tendsto.div_const (h (|len| + 1) (by positivity)) (.inr e)
  rw [ENNReal.zero_div] at this
  refine tendsto_nhds_bot_mono' this fun ξ => .trans ?_ (meas_ge_le_lintegral_div ((m.comp T.measurable_θ).norm.pow_const 2).ennreal_ofReal.aemeasurable e (by simp))
  exact (window_mono (by linarith [abs_nonneg len]) (by linarith [le_abs_self len]) _).trans
    (measure_mono fun ω n => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ pos.le (not_le.1 n).le 2))

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/Counting.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Module Finset ComplexConjugate
open Integers (PrimePlace placesOver window HoldsForMostPlaces)

section
variable {G : Type} [Group G] {H : Subgroup G} {X : Finset (G → ℂ)} {φ χ : G → ℂ}

def packet (d : ℕ) (P : Finset (G → ℂ)) : G → ℂ := ∑ χ ∈ P, (dim χ / d : ℂ) • χ

structure IsPacket [TopologicalSpace G] (H : Subgroup G) (d : ℕ) (P : Finset (G → ℂ)) : Prop where
  unitary : ∀ χ ∈ P, IsUnitary H χ
  sum : ∑ χ ∈ P, dim χ ^ 2 = d ^ 2

variable [Characters G]

theorem mem_translates_sum (irr : ∀ χ ∈ X, IsIrr H χ) {a : (G → ℂ) → ℂ} (m : χ ∈ X) (ne : a χ ≠ 0) : χ ∈ translates H (∑ χ ∈ X, a χ • χ) := by
  obtain ⟨d, ρ, i, e⟩ := irr χ m
  obtain ⟨c, sub, one, zero⟩ := Characters.separate 1 X i
  simp only [mul_one, e] at one zero
  rw [← Submodule.smul_mem_iff _ ne]
  convert Submodule.sum_smul_mem _ (t := c.support) c fun g m => translate_mem (∑ χ ∈ X, a χ • χ) (sub m)
  trans ∑ ψ ∈ X, a ψ • convolve c ψ
  · rw [sum_eq_single_of_mem χ m fun ψ m n => by simp [zero ψ m (irr ψ m) n], one]
  ext σ
  simp only [Finset.sum_apply, Pi.smul_apply, convolve, Finsupp.sum, smul_eq_mul, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun g i => sum_congr rfl fun ψ m => by rw [(irr ψ m).isChar.mem_classes.2 g (sub i), mul_left_comm])

theorem pieces_finset (irr : ∀ χ ∈ X, IsIrr H χ) : pieces H (∑ χ ∈ X, χ) = X.1 := by rw [← Characters.pieces_sum irr, sum_val]; rfl

theorem finrank_finset [H.FiniteIndex] (irr : ∀ χ ∈ X, IsIrr H χ) : finrank ℂ (translates ⊤ (∑ χ ∈ X, χ)) = H.index * ∑ χ ∈ X, dim χ ^ 2 := by
  rw [(Characters.finrank_translates (.sum fun χ m => (irr χ m).isChar) le_top (relIndex_ne_zero H ⊤)).2]
  simp [parts, pieces_finset irr]

end

theorem tight {I J : Type} [Fintype I] {X : Finset J} {n : J → ℕ} {d : I → ℕ} {a : I → J → ℂ}
    (norm : ∑ j ∈ X, ‖∑ i, d i * a i j‖ ^ 2 ≤ ∑ i, (d i : ℝ) ^ 2) (one : ∀ i, d i ≤ ∑ j ∈ X, (a i j).re * n j) (le : ∑ j ∈ X, n j ^ 2 ≤ ∑ i, d i ^ 2) :
    ∑ i, d i ^ 2 ≤ ∑ j ∈ X, n j ^ 2 ∧ (∀ j ∈ X, ∑ i, d i * a i j = n j) ∧ ∀ i, (d i : ℝ) ^ 2 = ∑ j ∈ X, (d i * a i j).re * n j := by
  have each (i) (_ : i ∈ univ) : (d i : ℝ) ^ 2 ≤ ∑ j ∈ X, (d i * a i j).re * n j := by
    simpa [sq, mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (one i) (d i).cast_nonneg
  have e : ∑ j ∈ X, ‖∑ i, d i * a i j - n j‖ ^ 2 =
      ∑ j ∈ X, ‖∑ i, d i * a i j‖ ^ 2 + ∑ j ∈ X, (n j : ℝ) ^ 2 - 2 * ∑ i, ∑ j ∈ X, (d i * a i j).re * n j := by
    rw [sum_comm]; simp only [Complex.sq_norm, Complex.normSq_sub]
    simp [sum_add_distrib, sq, mul_sum, sum_mul]
  have pos : 0 ≤ ∑ j ∈ X, ‖∑ i, d i * a i j - n j‖ ^ 2 := by positivity
  have all := sum_le_sum each
  rify at le
  refine ⟨by rify; linarith, fun j m => ?_, fun i => (sum_eq_sum_iff_of_le each).1 (by linarith) i (mem_univ i)⟩
  simpa [sub_eq_zero] using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (pos.antisymm' (by linarith)) j m

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {H : Subgroup GalQ}
  {t φ ψ : Z → ℂ} {l : Filter ℝ} {u : Ultrafilter ℝ}

theorem volume_subgroup {H : Subgroup Z} [H.FiniteIndex] (o : IsOpen (H : Set Z)) (real : ∀ t, Z.real t ∈ H) {len : ℝ} (pos : 0 ≤ len) :
    (volume.restrict (positionSlab Z 0 len)).real H = len / H.index := by
  have i := relIndex_ne_zero H ⊤
  have mem (g z : Z) : Z.phase g⁻¹ * z ∈ H ↔ g⁻¹ * z ∈ H := by rw [Z.phase_apply, mul_assoc, H.mul_mem_cancel_left (real _)]
  have same (g : Z) : (volume.restrict (positionSlab Z 0 len)).real ((g⁻¹ * ·) ⁻¹' H) = (volume.restrict (positionSlab Z 0 len)).real H := by
    simp only [Measure.real, Measure.restrict_apply' (Z.measurable_pos measurableSet_Ico)]
    rw [← measure_preimage_mul volume (Z.phase g⁻¹) (H ∩ _)]
    congr 2; ext z; exact and_congr (mem g z).symm (by simp)
  have := measureReal_biUnion_finset (μ := volume.restrict (positionSlab Z 0 len)) (s := reps H ⊤) (f := fun g => (g⁻¹ * ·) ⁻¹' H)
    (fun a m b n ne => Set.disjoint_left.2 fun z x y => ne ((existsUnique_reps i (Subgroup.mem_top z)).unique ⟨m, x⟩ ⟨n, y⟩))
    fun g _ => measurable_const_mul _ o.measurableSet
  rw [Set.iUnion₂_eq_univ_iff.2 fun z => by simpa using (existsUnique_reps i (Subgroup.mem_top z)).exists] at this
  simp only [same, sum_const, card_reps i, H.relIndex_top_right, nsmul_eq_mul] at this
  refine eq_div_of_mul_eq (by simpa using i) ((mul_comm ..).trans (this.symm.trans ?_))
  simp [Measure.real, Z.volume_preimage_pos, pos]

theorem Lim.sum {I : Type} [Fintype I] {φ ψ : I → Z → ℂ} (h : ∀ i, Lim l (φ i) (ψ i)) (c : I → ℂ) : Lim l (∑ i, c i • φ i) (∑ i, c i • ψ i) := by
  induction (univ : Finset I) using cons_induction with
  | empty => simp +contextual [lim_iff]
  | cons i s _ k => rw [sum_cons, sum_cons]; exact ((uniformContinuous_const_smul (c i)).comp_tendstoUniformly (h i)).add k

theorem Mean.norm_eq [l.NeBot] [H.FiniteIndex] (h : Mean T l t ψ) (o : IsOpen (H : Set GalQ)) (p : φ ∈ periodic Z) (lim : Lim l φ ψ) {m c : ℝ}
    (norm : HasNorm (pre T H) φ m) (sq : ∀ len ≥ 0, Tendsto (fun P => ∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D len P) atTop (𝓝 (len / H.index * c))) :
    m ≤ c ∧ (c ≤ m → TendsToZeroInMeanSquare T l (t - φ)) := by
  have defect {len} (pos) (a) := h.defect p.1 lim (((sq len pos).comp (tendsto_atTop_add_const_right _ a tendsto_id)).mono_left h.le)
  have key {len} (pos) := norm (volume.restrict (positionSlab Z 0 len)) (len / H.index * c) fun g _ => (integral_positionSlab_mul_right (‖φ ·‖ ^ 2) ..).trans_le <|
    lim.symm.integral_positionSlab_norm_sq_mem (lim.periodic p) isClosed_Iic (fun a => sub_nonneg.1 (ge_of_tendsto' (defect pos a) fun _ => by positivity)) _
  have vol {len} := volume_subgroup (len := len) (isOpen_pre T o) (real_mem_pre T)
  have : (0 : ℝ) < H.index := mod_cast Subgroup.FiniteIndex.index_ne_zero.bot_lt
  rw [index_pre] at vol
  refine ⟨le_of_mul_le_mul_left (vol zero_le_one ▸ (key zero_le_one).1) (by positivity), fun le B b => ?_⟩
  have pos : 0 ≤ 2 * B := by positivity
  have eq := lim.integral_positionSlab_norm_sq_mem p isClosed_singleton (len := 2 * B) (S := {2 * B / H.index * c}) (fun a => by
    simpa [integral_positionSlab_mul_right (‖φ ·‖ ^ 2)] using (key pos).2 (by rw [vol pos]; gcongr) _ (real_mem_pre T a)) (-B)
  exact ((h.bdd.op (.of_bounded p.1) (· - ·)).tendsto_err h.le).2 (by simpa only [Set.mem_singleton_iff.1 eq, sub_self] using! defect pos (-B))

structure IsTrace (H : Subgroup GalQ) (d : ℕ) (t : Z → ℂ) (W : Submodule ℂ (Z → ℂ)) : Prop where
  pos : 0 < d
  bdd : Bdd T t
  mem_classes : t ∈ classes ℂ (pre T H)
  unramified : ∀ᶠ p in cofinite, T.inertia p ≤ kernel t
  stable : ∀ φ ∈ W, translates ⊤ φ ≤ W
  means {ξ : ℕ → ℝ} : Tendsto ξ atTop atTop → ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ ψ ∈ W, Mean T (map (ξ ∘ k) atTop) t ψ
  existsRecurrentHom : ∀ ε > 0, ∃ g : ℝ → Z, Continuous g ∧ (∀ a b, g (a + b) = g a * g b) ∧ ∃ δ > 0, ∀ᶠ z in cofiniteFrobeniusFilter T,
    dist (Z.phase z) 1 < δ → dist (Z.phase (g (Z.pos z))) 1 < δ → d - ε ≤ (t z).re

variable {T}

theorem IsTrace.le_one {d W} (h : IsTrace T H d t W) (mean : Mean T u t ψ) (lim : Lim u φ ψ) : d ≤ (φ 1).re := by
  refine le_of_forall_sub_le fun ε pos => ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (lim.symm.tendsto_at 1)) (eventually_map.2 ?_)
  obtain ⟨g, c, add, δ, pos, near⟩ := h.existsRecurrentHom ε pos
  obtain ⟨k, -, lim⟩ := Z.isCompact_ker.ultrafilter_le_nhds (u.map fun ξ => Z.phase (g ξ)) (by simp)
  have close := Metric.tendsto_nhds.1 lim (δ / 2) (half_pos pos)
  refine close.mono fun a h => mean.le_re (V := {y | dist (Z.phase y) 1 < δ ∧ dist (Z.phase (g (Z.pos y)) * k) 1 < δ / 2})
    (((isOpen_lt (Z.continuous_phase.dist continuous_const) continuous_const).and (isOpen_lt (((Z.continuous_phase.comp (c.comp Z.continuous_pos)).mul continuous_const).dist continuous_const) continuous_const)).mem_nhds ⟨by simpa [Z.phase_apply, Z.real_neg], ?_⟩)
    near (close.mono fun ξ h z near ⟨x, y⟩ => near (by simpa [show Z.phase (Z.real ξ) = 1 by simp [Z.phase_apply, Z.real_neg]] using x) ?_)
  · change dist (Z.phase (g (Z.pos (1 * Z.real (-a)))) * k) 1 < δ / 2
    rw [← dist_mul_left (Z.phase (g a)), ← mul_assoc, ← map_mul, ← add]
    simpa [show g 0 = 1 by simpa using add 0 0, dist_comm] using h
  rw [← dist_mul_left (Z.phase (g (Z.pos (z * (Z.real ξ)⁻¹)))), ← map_mul, ← add] at h
  simpa using (dist_triangle ..).trans_lt (add_lt_add h y)

variable [Characters Z]

theorem expand {H : Subgroup Z} (o : IsOpen (H : Set Z)) (p : φ ∈ periodic Z) (cls : φ ∈ classes ℂ H) :
    (∀ χ, coefs H φ χ ≠ 0 → IsUnitary H χ ∧ χ ∈ translates ⊤ φ) ∧
      ∀ X, (coefs H φ).support ⊆ X → φ = ∑ χ ∈ X, coefs H φ χ • χ ∧ HasNorm H φ (∑ χ ∈ X, ‖coefs H φ χ‖ ^ 2) := by
  obtain ⟨Y, a, un, eq, norm⟩ := expansion o p.1 p.2 cls
  have irr (χ m) := (un χ m).isIrr
  have e (χ) := eq ▸ coefs_sum (χ := χ) irr a
  have mem {χ} (n : coefs H φ χ ≠ 0) : χ ∈ Y ∧ a χ ≠ 0 := by simpa [e] using n
  refine ⟨fun χ n => ⟨un χ (mem n).1, translates_mono le_top (eq ▸ mem_translates_sum irr (mem n).1 (mem n).2)⟩, fun X sub => ?_⟩
  have same {M : Type} [AddCommMonoid M] (f : _ → ℂ → M) (z : ∀ χ, f χ 0 = 0) : ∑ χ ∈ X, f χ (coefs H φ χ) = ∑ χ ∈ Y, f χ (a χ) := by
    rw [← Finsupp.sum_of_support_subset _ sub f fun χ _ => z χ,
      Finsupp.sum_of_support_subset _ (fun χ m => (mem (Finsupp.mem_support_iff.1 m)).1) f fun χ _ => z χ]
    simp +contextual [e]
  rw [same (fun χ c => c • χ) (by simp), same (fun _ c => ‖c‖ ^ 2) (by simp)]
  exact ⟨eq, norm⟩

variable [H.FiniteIndex] {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {t : I → Z → ℂ} {W : I → Submodule ℂ (Z → ℂ)} {V : Submodule ℂ (Z → ℂ)}
  [FiniteDimensional ℂ V] (o : IsOpen (H : Set GalQ)) (h : ∀ i, IsTrace T H (d i) (t i) (W i))
  (orth : ∀ i j, ∀ len ≥ 0, Tendsto (fun P => ∫ ω, t i (T.θ ω) * conj (t j (T.θ ω)) ∂window D len P) atTop (𝓝 (if i = j then len / H.index else 0)))
  (sub : ∀ i, W i ≤ V) (le : finrank ℂ V ≤ H.index * ∑ i, d i ^ 2) (sep : H.index * ∑ i, d i ^ 2 ≤ finrank ℂ V → ∀ i j, ∀ φ ∈ W i, φ ∈ W j → φ ≠ 0 → i = j)

omit [Characters Z] [H.FiniteIndex] in
include h orth in
theorem tendsto_sq (c : I → ℂ) (len) (pos : len ≥ 0) :
    Tendsto (fun P => ∫ ω, ‖(∑ i, c i • t i) (T.θ ω)‖ ^ 2 ∂window D len P) atTop (𝓝 (len / H.index * ∑ i, ‖c i‖ ^ 2)) := by
  rw [← tendsto_ofReal_iff]
  convert (tendsto_finsetSum univ fun (x : I × I) _ => (orth x.1 x.2 len pos).const_mul (c x.1 * conj (c x.2))).congr' _
  · simp [Fintype.sum_prod_type, Complex.mul_conj', mul_sum, mul_comm]
  filter_upwards [eventually_all.2 fun x : I × I => ((h x.1).bdd.op (h x.2).bdd fun a b => a * conj b).integrable continuous_one 0 len] with ξ i
  simp only [Pi.one_apply, mul_one, add_zero] at i
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => (i x).const_mul _, ← integral_complex_ofReal]
  simp [← Complex.mul_conj', Fintype.sum_prod_type, sum_mul_sum, mul_mul_mul_comm]

include o h orth sub le sep

theorem packets_along (top : ↑u ≤ (atTop : Filter ℝ)) {ψ : I → Z → ℂ} (mem : ∀ i, ψ i ∈ W i) (mean : ∀ i, Mean T u (t i) (ψ i)) :
    H.index * ∑ i, d i ^ 2 ≤ finrank ℂ V ∧ ∀ i, ∃ P, IsPacket (pre T H) (d i) P ∧ (∀ χ ∈ P, χ ∈ W i) ∧ TendsToZeroInMeanSquare T u (t i - packet (d i) P) := by
  classical
  have this (i) : ∃ φ ∈ W i, φ ∈ periodic Z ∧ φ ∈ classes ℂ (pre T H) ∧ Lim u φ (ψ i) := by
    have p : ψ i ∈ periodic Z := ⟨(mean i).mem_bounded, Submodule.finiteDimensional_of_le (((h i).stable _ (mem i)).trans (sub i))⟩
    have cls := (mean i).mem_classes o (h i).mem_classes ((h i).unramified.and (unramified T p))
    obtain ⟨φ, lim⟩ := exists_lim p (u.map (-·))
    have m := lim.mem p (V := classes ℂ (pre T H)) fun ξ =>
      ⟨fun z n => cls.1 _ (by simpa using n), fun g m z => by beta_reduce; rw [mul_assoc, cls.2 g m, mul_assoc, Z.real_comm, mul_assoc]⟩
    exact ⟨φ, (h i).stable _ (mem i) m.1, lim.periodic p, m.2, by simpa [-Filter.map_neg, Function.comp_def] using lim.symm⟩
  choose φ mem per cls lim using this
  have ex (i) := expand (isOpen_pre T o) (per i) (cls i)
  let a (i) := coefs (pre T H) (φ i)
  let X := univ.biUnion fun i => (a i).support
  have inside (i) : (a i).support ⊆ X := subset_biUnion_of_mem (fun i => (a i).support) (mem_univ i)
  have member {i χ} (n : a i χ ≠ 0) : IsUnitary (pre T H) χ ∧ χ ∈ W i := ((ex i).1 χ n).imp_right ((h i).stable _ (mem i) ·)
  have occurs {χ} (m : χ ∈ X) : ∃ i, a i χ ≠ 0 := by simpa [X] using m
  have norm (c : I → ℂ) := by
    have p := Submodule.sum_smul_mem _ (t := univ) c fun i _ => per i
    refine (Mean.sum univ top fun i => (mean i).smul (c i)).norm_eq T o p (.sum lim c) (m := ∑ χ ∈ X, ‖∑ i, c i * a i χ‖ ^ 2) ?_ (tendsto_sq h orth c)
    simpa using ((expand (isOpen_pre T o) p (Submodule.sum_smul_mem _ c fun i _ => cls i)).2 X (by
      simpa using Finsupp.support_finsetSum.trans (biUnion_mono fun i _ => Finsupp.support_smul (b := c i) (g := a i)))).2
  have rank : H.index * ∑ χ ∈ X, dim χ ^ 2 ≤ finrank ℂ V := by
    rw [← index_pre T, ← finrank_finset fun χ m => (member (occurs m).choose_spec).1.isIrr]
    refine Submodule.finrank_mono (translates_le.2 fun g k => ?_)
    convert V.sum_mem (t := X) fun χ m => sub _ ((h _).stable _ (member (occurs m).choose_spec).2 (translate_mem χ k)) using 1
    ext; simp
  obtain ⟨full, sum, sq⟩ := tight (X := X) (n := dim) (d := d) (a := fun i => a i) (by simpa using (norm (d ·)).1)
    (fun i => ((h i).le_one (mean i) (lim i)).trans_eq (by
      conv_lhs => rw [((ex i).2 X (inside i)).1, Finset.sum_apply, Complex.re_sum]
      exact sum_congr rfl fun χ m => by simp [← (member (occurs m).choose_spec).1.isIrr.isChar.cast_dim, a]))
    (Nat.le_of_mul_le_mul_left (rank.trans le) Subgroup.FiniteIndex.index_ne_zero.bot_lt)
  have full := (Nat.mul_le_mul_left _ full).trans rank
  refine ⟨full, fun i => ?_⟩
  have ne := (h i).pos.ne'
  have val {χ} (m : χ ∈ (a i).support) : a i χ = dim χ / d i := by
    have k := member (Finsupp.mem_support_iff.1 m)
    rw [← sum χ (inside i m), Fintype.sum_eq_single i fun j n => mul_eq_zero_of_right _ <| by_contra fun z =>
      n (sep full j i χ (member z).2 k.2 k.1.isIrr.ne_zero)]
    simp [ne]
  have total : ∑ χ ∈ (a i).support, (dim χ : ℝ) ^ 2 = d i ^ 2 := by
    rw [sq i, ← sum_subset (inside i) (by simp +contextual)]
    exact sum_congr rfl fun χ m => by simp [val m, mul_div_cancel₀, ne, pow_two]
  refine ⟨(a i).support, ⟨fun χ m => (member (Finsupp.mem_support_iff.1 m)).1, mod_cast total⟩, fun χ m => (member (Finsupp.mem_support_iff.1 m)).2, ?_⟩
  have eq : ∑ χ ∈ (a i).support, a i χ • χ = packet (d i) (a i).support := sum_congr rfl fun χ m => by rw [val m]
  rw [← ((ex i).2 _ subset_rfl).1.trans eq]
  have := (norm (Pi.single i 1)).2
  simp only [Pi.single_apply, ite_mul, ite_smul, one_mul, zero_mul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true] at this
  refine this ?_
  rw [← sum_subset (inside i) (by simp +contextual), sum_congr (s₁ := (a i).support) rfl fun χ m => by rw [val m]]
  simp [div_pow, ← sum_div, total, ne, apply_ite (‖·‖ : ℂ → ℝ)]

theorem exists_packets : ∃ P : I → Finset (Z → ℂ), (∀ i j, ∀ χ ∈ P i, χ ∈ P j → i = j) ∧
    ∀ i, IsPacket (pre T H) (d i) (P i) ∧ TendsToZeroInMeanSquare T atTop (t i - packet (d i) (P i)) := by
  have along (S : Set ℝ) (often : ∃ᶠ ξ in atTop, ξ ∈ S) : ∃ u : Ultrafilter ℝ, ↑u ≤ (atTop : Filter ℝ) ∧ S ∈ u ∧ ∀ i ∈ univ, ∃ ψ ∈ W i, Mean T u (t i) ψ := by
    obtain ⟨ξ, top, m, all⟩ : ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧ (∀ n, ξ n ∈ S) ∧ ∀ i ∈ univ, ∃ ψ ∈ W i, Mean T (map ξ atTop) (t i) ψ := by
      induction (univ : Finset I) using cons_induction with
      | empty => simpa using exists_seq_forall_of_frequently often
      | cons i s _ k =>
        obtain ⟨ξ, top, m, all⟩ := k
        obtain ⟨k, sub, new⟩ := (h i).means top
        exact ⟨_, top.comp sub, fun _ => m _, (forall_mem_cons ..).2 ⟨new, fun j m => (all j m).imp fun _ => .imp_right (·.mono (tendsto_map.comp sub))⟩⟩
    obtain ⟨u, le⟩ := Ultrafilter.exists_le (map ξ atTop)
    exact ⟨u, le.trans top, le (univ_mem' (f := atTop) m), fun i m => (all i m).imp fun _ => .imp_right (·.mono le)⟩
  choose u top inside ψ mem mean using along
  have main (S often) := packets_along o h orth sub le sep (top S often) (fun i => mem S often i (mem_univ i)) fun i => mean S often i _
  have fin : {χ | IsIrr (pre T H) χ ∧ χ ∈ V}.Finite := LinearIndependent.finite (R := ℂ) (f := fun χ : {χ // _ ∧ χ ∈ V} => (⟨χ, χ.2.2⟩ : V))
    (.of_comp V.subtype ((Characters.independent (pre T H)).mono (t := {χ | IsIrr (pre T H) χ ∧ χ ∈ V}) fun _ h => h.1))
  have this (i) := exists_tendsToZeroInMeanSquare (T := T) (P := packet (d i) '' {P | IsPacket (pre T H) (d i) P ∧ ∀ χ ∈ P, χ ∈ W i}) (h i).bdd.1
    (.image _ (fin.toFinset.powerset.finite_toSet.subset fun P k => mem_powerset.2 fun χ m => fin.mem_toFinset.2 ⟨(k.1.1 χ m).isIrr, sub i (k.2 χ m)⟩))
    (Set.image_subset_iff.2 fun P k => Submodule.sum_smul_mem (periodic Z) _ fun χ m => (k.1.1 χ m).periodic (isOpen_pre T o)) fun S often =>
      have ⟨P, a, b, c⟩ := (main S often).2 i
      ⟨_, top S often, inferInstance, inside S often, _, ⟨P, ⟨a, b⟩, rfl⟩, c⟩
  simp only [Set.exists_mem_image] at this
  choose P k fade using this
  exact ⟨P, fun i j χ m n => sep (main .univ (.of_forall Set.mem_univ)).1 i j χ ((k i).2 χ m) ((k j).2 χ n) ((k i).1.1 χ m).isIrr.ne_zero,
    fun i => ⟨(k i).1, fade i⟩⟩

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Consequences/ExtendedCharacters.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Filter Topology Systems Matrix ComplexConjugate
open scoped Classical
open Motives (IsFrobMod inertia)
variable {G : Type} [Group G] [TopologicalSpace G] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime]
  {H H' : Subgroup GalQ} {f f' u u' : GalQ → ℂ} {φ φ' : G → ℂ} {w w' : ℤ} {g : G}

theorem radius_mul (h : p.Prime) : (radius p (w + w') : ℂ) = radius p w * radius p w' := by
  simp [radius, add_div, Real.rpow_add (Nat.cast_pos.2 h.pos)]

theorem radius_positive (h : p.Prime) (w) : 0 < radius p w := Real.rpow_pos_of_pos (mod_cast h.pos) _

theorem radius_even (j : ℤ) : (radius p (2 * j) : ℂ) = p ^ j := by simp [radius]

def matrices {n : ℕ} (π : G →ₜ* unitaryGroup (Fin n) ℂ) : G →* Matrix (Fin n) (Fin n) ℂ := (Submonoid.subtype _).comp π.toMonoidHom

@[simp] theorem matrices_apply {n : ℕ} (π : G →ₜ* unitaryGroup (Fin n) ℂ) : matrices π g = π g := rfl

theorem continuous_extend [IsTopologicalGroup G] {H : Subgroup G} (o : IsOpen (H : Set G)) (z : ∀ g ∉ H, φ g = 0) (c : Continuous fun g : H => φ g) :
    Continuous φ := continuous_iff_continuousAt.2 fun g => by
  by_cases m : g ∈ H
  exacts [(continuousOn_iff_continuous_domRestrict.2 c).continuousAt (o.mem_nhds m),
    EventuallyEq.continuousAt (eventually_of_mem ((H.isClosed_of_isOpen o).compl_mem_nhds m) z)]

namespace Lift
variable (𝒢 : Lift G) (ι : ℚ_[ℓ] →+* ℂ)

abbrev pre (H : Subgroup GalQ) : Subgroup G := H.comap 𝒢.galois.toMonoidHom

theorem isOpen_pre (o : IsOpen (H : Set GalQ)) : IsOpen (𝒢.pre H : Set G) := o.preimage 𝒢.galois.continuous

theorem index_pre : (𝒢.pre H).index = H.index := H.index_comap_of_surjective 𝒢.surjective

instance [h : H.FiniteIndex] : (𝒢.pre H).FiniteIndex := ⟨𝒢.index_pre ▸ h.1⟩

class IsDense : Prop where
  out (N : ℕ) : Dense {g | ∃ p ≥ N, p.Prime ∧ IsConj (𝒢.frob p) g}

class Carries : Prop where
  out {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} (U : Motive S ι) : ∃ π : 𝒢.above k →ₜ* unitaryGroup (Fin U.d) ℂ,
    𝒢.Matches U.ρ π ∧ IsIrreducible (matrices π) ∧ ∃ N : Subgroup GalQ, N ≤ k.fixingSubgroup ∧ IsPreconnected (char (matrices π) '' 𝒢.pre N)

def largePrimeFrobeniusFilter : Filter (ℕ × G) := comap Prod.fst atTop ⊓ 𝓟 {x | x.1.Prime ∧ IsConj (𝒢.frob x.1) x.2}

variable {𝒢 ι}

theorem eventually_frobs {P : ℕ × G → Prop} : (∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, P x) ↔ ∀ᶠ p in atTop, p.Prime → ∀ g, IsConj (𝒢.frob p) g → P (p, g) := by
  rw [largePrimeFrobeniusFilter, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun p => ⟨fun h a g b => h _ rfl ⟨a, b⟩, by rintro h ⟨_, g⟩ rfl m; exact h m.1 g m.2⟩)

theorem isFrobMod (h : p.Prime) (c : IsConj (𝒢.frob p) g) : IsFrobMod p (𝒢.galois g) := by
  obtain ⟨x, rfl⟩ := isConj_iff.1 c; simpa using IsFrobMod.conj (𝒢.isFrobenius h) (𝒢.galois x)

variable (𝒢) in
theorem large {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → Q p) : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, x.1.Prime ∧ Q x.1 ∧ IsFrobMod x.1 (𝒢.galois x.2) :=
  eventually_frobs.2 (h.mono fun _ h prime _ c => ⟨prime, h prime, isFrobMod prime c⟩)

variable (𝒢) in
theorem primes : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, x.1.Prime := eventually_frobs.2 (.of_forall fun _ h _ _ => h)

theorem frobs_conj {P : ℕ × G → Prop} (h : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, P x) : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ g, P (x.1, g⁻¹ * x.2 * g) :=
  eventually_frobs.2 ((eventually_frobs.1 h).mono fun _ h prime _ c g => h prime _ (c.trans (isConj_iff.2 ⟨g⁻¹, by simp⟩)))

theorem at_frob {P : ℕ × G → Prop} (h : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, P x) : ∀ᶠ p in atTop, p.Prime → P (p, 𝒢.frob p) :=
  (eventually_frobs.1 h).mono fun _ h prime => h prime _ (.refl _)

def graded (x : ℕ × G) : (ℤ →₀ C(G, ℂ)) →+ ℂ := Finsupp.liftAddHom fun w => .mk' (fun φ => radius x.1 w * φ x.2) fun _ _ => mul_add ..

omit [Group G] in
@[simp] theorem graded_single (x : ℕ × G) (φ) : graded x (.single w φ) = radius x.1 w * φ x.2 := Finsupp.liftAddHom_apply_single ..

theorem graded_injective [𝒢.IsDense] {Φ Ψ} (h : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, graded x Φ = graded x Ψ) : Φ = Ψ := by
  simp only [← sub_eq_zero (a := graded _ Φ), ← map_sub] at h
  rw [← sub_eq_zero]; generalize Φ - Ψ = Φ at h; by_contra ne
  obtain ⟨w, m, top⟩ := Φ.support.exists_max_image id (Finsupp.support_nonempty_iff.2 ne)
  refine Finsupp.mem_support_iff.1 m (ContinuousMap.ext fun g => ?_)
  have : (𝒢.largePrimeFrobeniusFilter ⊓ comap Prod.snd (𝓝 g)).NeBot := inf_neBot_iff.2 fun s a t ⟨V, n, sub⟩ => by
    obtain ⟨N, h⟩ := eventually_atTop.1 (eventually_frobs.1 a)
    obtain ⟨x, ⟨p, l, prime, c⟩, i⟩ := (IsDense.out (𝒢 := 𝒢) N).inter_nhds_nonempty n
    exact ⟨(p, x), h p l prime x c, sub i⟩
  have lim (v) (i : v ∈ Φ.support) : Tendsto (fun p : ℕ => (radius p (v - w) : ℂ)) atTop (𝓝 (if v = w then 1 else 0)) := by
    split_ifs with e
    · simp [e, radius]
    have l : (v : ℝ) < w := mod_cast (top v i).lt_of_ne e
    simpa [radius, ← neg_div] using ((tendsto_rpow_neg_atTop (half_pos (sub_pos.2 l))).comp tendsto_natCast_atTop_atTop).ofReal
  have T := tendsto_finsetSum (x := 𝒢.largePrimeFrobeniusFilter ⊓ comap Prod.snd (𝓝 g)) Φ.support fun v i =>
    ((lim v i).comp (tendsto_inf_left (tendsto_inf_left tendsto_comap))).mul (((Φ v).continuous.tendsto g).comp (tendsto_inf_right tendsto_comap))
  refine Eq.trans (by simp [Finsupp.mem_support_iff.1 m]) (tendsto_nhds_unique_of_eventuallyEq T (tendsto_const_nhds (x := 0)) (.filter_mono ?_ inf_le_left))
  filter_upwards [h, 𝒢.primes] with x (h : ∑ v ∈ _, radius x.1 v * Φ v x.2 = 0) prime
  simp only [Function.comp, sub_eq_neg_add, radius_mul prime, mul_assoc, ← Finset.mul_sum, h, mul_zero]

variable (𝒢) in
theorem induce_comp [H.FiniteIndex] (c : f ∈ classes ℂ H) : induce H ⊤ f (𝒢.galois g) = induce (𝒢.pre H) ⊤ (f ∘ 𝒢.galois) g := by
  choose r hr uniq using fun σ => existsUnique_reps (relIndex_ne_zero H ⊤) (Subgroup.mem_top σ)
  have up (x : G) := existsUnique_reps (relIndex_ne_zero (𝒢.pre H) ⊤) (Subgroup.mem_top x)
  rw [induce_apply, induce_apply]
  refine (Finset.sum_nbij (fun x => r (𝒢.galois x)) (fun x _ => (hr _).1) (fun x a y b e => (up y).unique ⟨a, ?_⟩ ⟨b, by simp⟩) (fun σ m => ?_) fun x _ => ?_).symm
  · simpa [show r _ = r _ from e, mul_assoc] using H.mul_mem (H.inv_mem (hr (𝒢.galois x)).2) (hr (𝒢.galois y)).2
  · obtain ⟨y, rfl⟩ := 𝒢.surjective σ
    obtain ⟨x, a, b⟩ := (up y).exists
    exact ⟨x, a, (uniq _ _ ⟨m, by simpa using H.inv_mem b⟩).symm⟩
  · simpa [conjugate, mul_assoc] using congrFun (conjugate_of_mem c (hr (𝒢.galois x)).2) ((r (𝒢.galois x))⁻¹ * 𝒢.galois g * r (𝒢.galois x))

variable (𝒢) in
structure Gives (H : Subgroup GalQ) (f : GalQ → ℂ) (w : ℤ) (φ : G → ℂ) : Prop where
  isChar : IsChar (𝒢.pre H) φ
  continuous : Continuous φ
  eq : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ j : ℕ, f (𝒢.galois x.2 ^ j) = radius x.1 w ^ j * φ (x.2 ^ j)

namespace Gives

theorem unique [𝒢.IsDense] (h : 𝒢.Gives H f w φ) (k : 𝒢.Gives H' f w' φ') : φ = φ' ∧ (φ ≠ 0 → w = w') := by
  obtain ⟨e, c⟩ | ⟨a, b⟩ := (Finsupp.single_eq_single_iff ..).1 <| graded_injective (Φ := .single w ⟨φ, h.2⟩) (Ψ := .single w' ⟨φ', k.2⟩) <|
    (h.eq.and k.eq).mono fun x e => by simpa using (e.1 1).symm.trans (e.2 1)
  exacts [⟨congr(⇑$c), fun _ => e⟩, ⟨(let hCongr1 := a.trans b.symm; congr(⇑($hCongr1))), absurd congr(⇑$a)⟩]

theorem mul (h : 𝒢.Gives H f w φ) (k : 𝒢.Gives H f' w' φ') : 𝒢.Gives H (f * f') (w + w') (φ * φ') := ⟨h.1.mul k.1, h.2.mul k.2, by
  filter_upwards [h.eq, k.eq, 𝒢.primes] with x h k prime j; simp only [Pi.mul_apply, h, k, radius_mul prime]; ring⟩

variable (ι) in
theorem twist [Calculus] (h : 𝒢.Gives H f w φ) (j : ℤ) : 𝒢.Gives H (⇑(cycloPow ι j) * f) (2 * j + w) φ := ⟨h.1, h.2, by
  filter_upwards [h.eq, 𝒢.large ((eventually_ne_atTop ℓ).mono fun _ h _ => h)] with x h ⟨prime, ne, m⟩ i
  rw [Pi.mul_apply, h, map_pow, cycloPow_apply, Operations.cyclo_frob prime ne m, radius_mul prime, radius_even]; ring⟩

variable [IsTopologicalGroup G]

variable (𝒢) in
protected theorem unit (o : IsOpen (H : Set GalQ)) : 𝒢.Gives H (unit H) 0 (unit (𝒢.pre H)) :=
  have e : (unit (𝒢.pre H) : G → ℂ) = unit H ∘ 𝒢.galois := by ext; simp [unit_apply]
  ⟨isChar_unit, e ▸ (continuous_unit o).comp 𝒢.galois.continuous, by simp [radius, e]⟩

theorem restrict (h : 𝒢.Gives ⊤ f w φ) (o : IsOpen (H : Set GalQ)) : 𝒢.Gives H (unit H * f) w (unit (𝒢.pre H) * φ) :=
  ⟨h.1.restrict le_top, (Gives.unit 𝒢 o).2.mul h.2, h.eq.mono fun x h j => by simp [unit_apply, h]⟩

protected theorem induce [H.FiniteIndex] (h : 𝒢.Gives H f w φ) (c : IsChar H f) : 𝒢.Gives ⊤ (induce H ⊤ f) w (induce (𝒢.pre H) ⊤ φ) := by
  refine ⟨h.1.induce le_top, (continuous_finsetSum _ fun g _ => h.2.comp (by fun_prop)).congr fun _ => induce_apply.symm, (frobs_conj h.eq).mono fun x h j => ?_⟩
  rw [← map_pow, 𝒢.induce_comp c.mem_classes, induce_apply, induce_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : (g⁻¹ * x.2 * g) ^ j = g⁻¹ * x.2 ^ j * g := by simpa using conj_pow (a := g⁻¹) (b := x.2) (i := j)
  simpa only [← map_pow, this, Function.comp] using h g j

end Gives

variable [IsTopologicalGroup G] [Calculus] [Weights] {S : GaloisData k ℓ}

theorem Matches.gives {U : Motive S ι} {n} {π : 𝒢.above k →ₜ* unitaryGroup (Fin n) ℂ} (h : 𝒢.Matches U.ρ π) (pure : OfWeight U.char w) :
    𝒢.Gives k.fixingSubgroup U.char w (char (matrices π)) := by
  refine ⟨isChar_char (matrices π), continuous_extend (H := 𝒢.above k) (𝒢.isOpen_pre k.fixingSubgroup_isOpen) (fun _ => char_of_notMem _)
    (by simp only [char_coe, matrices_apply]; fun_prop), eventually_frobs.2 ?_⟩
  filter_upwards [h, Links.eventually_good (S := S)] with p h good prime g c j
  rw [← map_pow]
  by_cases m : g ^ j ∈ 𝒢.above k
  swap; rw [char_of_notMem _ m, Motive.char, char_of_notMem (σ := 𝒢.galois _) _ m, mul_zero]
  have norm := PureSystem.norm_eigen (j := j) U.char_mem pure (good prime) (isFrobMod prime c) (by rwa [← map_pow])
  rw [← map_pow, show eigen U.char (𝒢.galois (g ^ j)) = _ from eigen_char U.ρ ⟨_, m⟩] at norm
  rw [char_of_mem _ m, Motive.char, char_of_mem (σ := 𝒢.galois _) _ m, trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, matrices_apply,
    h prime j _ (c.pow j), angles, ← Multiset.sum_map_mul_left, Multiset.map_congr rfl (g := id), Multiset.map_id]
  intro z i
  rw [norm z i, Complex.ofReal_pow]; exact mul_div_cancel₀ z (pow_ne_zero _ (mod_cast (radius_positive prime w).ne'))

variable (𝒢) in
theorem exists_gives [𝒢.Carries ι] (h : IsMotive ι H u) : ∃ w φ, 𝒢.Gives H u w φ ∧ IsIrr (𝒢.pre H) φ ∧ OfWeight u w ∧ 0 ≤ w := by
  obtain ⟨w, pos, pure⟩ := PureMotives.exists_weight h
  obtain ⟨f, ⟨k, _, S, rfl, rfl⟩, m⟩ := h
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  obtain ⟨π, h, irr, -⟩ := Carries.out (𝒢 := 𝒢) U
  exact ⟨w, _, h.gives pure, ⟨_, matrices π, irr, rfl⟩, pure, pos⟩

theorem Gives.eq_iff [𝒢.IsDense] [𝒢.Carries ι] (h : 𝒢.Gives H u w φ) (k : 𝒢.Gives H u' w' φ') (m : IsMotive ι H u) (m' : IsMotive ι H u') :
    φ = φ' ↔ ∃ j, u' = ⇑(cycloPow ι j) * u := by
  refine ⟨?_, fun ⟨j, e⟩ => ((h.twist ι j).unique (e ▸ k)).1⟩
  rintro rfl
  have := m.finiteIndex
  have pure {u w} (h : 𝒢.Gives H u w φ) (m : IsMotive ι H u) : OfWeight u w := by
    obtain ⟨_, _, k, irr, pure, -⟩ := 𝒢.exists_gives m; exact (k.unique h).2 irr.ne_zero ▸ pure
  have mean {v n} (k : 𝒢.Gives H v n φ) (i : IsMotive ι H v) := (PureMotives.mean_mul m i (pure h m) (pure k i)).congr
    (b := fun p => induce (𝒢.pre H) ⊤ (φ * conj φ) (𝒢.frob p)) <| by
      have c := m.isChar.mul (i.isChar.map conj)
      filter_upwards [Motives.eventually_primes_iff.2 (at_frob ((frobs_conj (h.eq.and k.eq)).and
        ((𝒢.large m.eventually_good).and (𝒢.large i.eventually_good))))] with p ⟨e, ⟨_, a, f⟩, _, b, _⟩
      have := ((a.mul (b.comp conj)).induce (H := H) (H' := ⊤)).frob_pow (c.induce le_top).mem_classes (isFrobenius_frobOf p.2).mod f 1
      rw [pow_one, pow_one, 𝒢.induce_comp c.mem_classes] at this
      refine div_eq_of_eq_mul (mod_cast (radius_positive p.2 _).ne') (this.trans ?_)
      rw [induce_apply, induce_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      have e := And.intro ((e g).1 1) ((e g).2 1)
      simp only [pow_one] at e
      simp only [Function.comp, Pi.mul_apply, e, radius_mul p.2]; simp; ring
  have := (mean h m).unique (mean k m')
  rw [ite_eq_left ⟨0, by simp⟩] at this
  obtain ⟨j, e⟩ : Twists ι u u' := by_contra fun n => by simp [n] at this
  exact ⟨j, e.trans (mul_comm ..)⟩

end GaussianFoundations.SlidingFunctions.Consequences.Lift
end
end

-- SlidingFunctions/Consequences/Riemann.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Filter Topology Matrix NumberField IsDedekindDomain Module
open Systems hiding frobAt
open scoped ContDiff Classical
variable {G : Type} [Group G] [TopologicalSpace G] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ}
  {φ φ' : G → ℂ} {α α' : HeightOneSpectrum (𝓞 k) → Multiset ℂ} {w : ℤ} {S : GaloisData k ℓ} {n : Type} [Fintype n] [DecidableEq n] {d d' r r' : ℕ}

theorem angles_bound (A : Matrix n n ℂ) : (angles A).card ≤ Fintype.card n ∧ ∀ z ∈ angles A, ‖z‖ ≤ 1 :=
  ⟨by simpa [angles] using A.charpoly.card_roots', Multiset.forall_mem_map_iff.2 fun z _ => by simpa using div_self_le_one _⟩

theorem hasSum_orbit {f : ℕ} (pos : 0 < f) {x : ℂ} (l : ‖x‖ < 1) (A : Multiset ℂ) (b : ∀ z ∈ A, ‖z‖ ≤ 1) :
    ∃ y, HasSum (fun j : ℕ => (if f ∣ j then f * (A.map (· ^ (j / f))).sum else 0) / j * x ^ j) y ∧ Complex.exp y = (A.map fun z => 1 - z * x ^ f).prod⁻¹ := by
  induction A using Multiset.induction with
  | empty => exact ⟨0, by simp⟩
  | cons z A ih =>
    obtain ⟨y, s, e⟩ := ih fun z m => b z (by simp [m])
    have lt : ‖z * x ^ f‖ < 1 := by grw [norm_mul, b z (by simp), one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) l pos.ne'
    have : HasSum (fun j : ℕ => (if f ∣ j then f * z ^ (j / f) else 0) / j * x ^ j) _ := ((mul_right_injective₀ pos.ne').hasSum_iff fun j m => by
      simp [show ¬f ∣ j from fun ⟨i, e⟩ => m ⟨i, e.symm⟩]).1 ((Complex.hasSum_taylorSeries_neg_log lt).congr_fun fun j => by
        simp [pos, mul_div_mul_left, pos.ne']; ring)
    refine ⟨_, (this.add s).congr_fun fun j => by split_ifs <;> simp; ring, ?_⟩
    simp [Complex.exp_add, e, Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one lt).ne_zero, mul_comm]

theorem factorAt_eq [Ideals k] {a : ℝ → ℂ} (prime : p.Prime) (b : ∀ 𝔭, ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) {s : ℂ} (l : 0 < s.re)
    (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * ((α 𝔭).map (· ^ (j / degOf 𝔭))).sum) :
    Statement.factorAt a p s = factorsOver univ α p s := by
  choose y sum exp using fun 𝔭 => hasSum_orbit (Ideals.degOf_pos 𝔭) (x := p ^ (-s)) (by
    rw [Complex.norm_natCast_cpow_of_pos prime.pos]; exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast prime.one_lt) (by simpa)) (α 𝔭) (b 𝔭)
  have := (PNat.coe_injective.hasSum_iff fun j m => by simp [show j = 0 from by_contra fun n => m ⟨⟨j, by omega⟩, rfl⟩]).2
    (hasSum_sum (s := idealsOver k p) fun 𝔭 _ => sum 𝔭)
  rw [Statement.factorAt, (this.congr_fun fun j => ?_).tsum_eq, Complex.exp_sum, factorsOver, ← finprod_mem_coe_finset]
  · refine finprod_mem_congr (by ext; simp [Ideals.mem_idealsOver, Ideals.natCast_mem prime]) fun 𝔭 m => ?_
    rw [exp, eulerFactor, Ideals.normOf_eq, (Ideals.natCast_mem prime).1 m.2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · simp only [e j j.2, Finset.sum_filter, Finset.sum_div, Finset.sum_mul, Function.comp, neg_mul_comm, Complex.cpow_nat_mul]

namespace Lift
variable (𝒢 : Lift G)

def HasFormula (φ : G → ℂ) (z : ℝ → ℕ) : Prop :=
  ∃ a, Zeros.Zeta.Obeys a ‖φ 1‖ (mult ⊤ φ 1) z ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j * Real.log p) = φ (𝒢.frob p ^ j)

class Analytic : Prop where
  out {ι : Type} [Fintype ι] (φ : ι → G → ℂ) : (∀ i, IsChar ⊤ (φ i) ∧ Continuous (φ i)) → ∃ z : ι → ℝ → ℕ, (∀ i, 𝒢.HasFormula (φ i) (z i)) ∧
    ∀ (f : ι → ℝ → ℂ) (B : ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) → Continuous B → HasCompactSupport B →
      (∀ ξ g, ∑ i, (f i ξ * φ i g).re ∈ Icc 0 (B ξ)) → ∑ i, (f i 0 * φ i 1).re = 0 →
        ∑ i, ∑' t, z i t * (transform (f i) t).re ≤ (∫ ξ, B ξ) + ∫ ξ, Real.exp ξ * B ξ

theorem exists_formula [𝒢.Analytic] (h : IsChar ⊤ φ ∧ Continuous φ) : ∃ z, 𝒢.HasFormula φ z :=
  let ⟨_, h, _⟩ := Analytic.out (𝒢 := 𝒢) (fun _ : Unit => φ) fun _ => h; ⟨_, h ()⟩

structure Has (φ : G → ℂ) (α : HeightOneSpectrum (𝓞 k) → Multiset ℂ) (d r : ℕ) : Prop where
  isChar : IsChar (𝒢.pre k.fixingSubgroup) φ
  continuous : Continuous φ
  dim : φ 1 = d
  fixed : mult (𝒢.pre k.fixingSubgroup) φ (unit (𝒢.pre k.fixingSubgroup)) = r
  bound (𝔭) : (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1
  eq : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, induce (𝒢.pre k.fixingSubgroup) ⊤ φ (𝒢.frob p ^ j) =
    ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * ((α 𝔭).map (· ^ (j / degOf 𝔭))).sum

variable {𝒢}

theorem Gives.one {H f} (h : 𝒢.Gives H f w φ) : φ 1 = f 1 := by
  obtain ⟨p, prime, e⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually (at_frob h.eq)).exists
  simpa using (e prime 0).symm

theorem Has.induce_one (h : 𝒢.Has φ α d r) : induce (𝒢.pre k.fixingSubgroup) ⊤ φ 1 = (finrank ℚ k * d : ℕ) := by
  simp [induce_apply, card_reps (relIndex_ne_zero _ _), h.dim, 𝒢.index_pre, IntermediateField.finrank_eq_fixingSubgroup_index, -ContinuousMonoidHom.coe_toMonoidHom]

theorem Has.induced [IsTopologicalGroup G] (h : 𝒢.Has φ α d r) :
    IsChar ⊤ (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) ∧ Continuous (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) :=
  ⟨h.1.induce le_top, (continuous_finsetSum _ fun g _ => h.2.comp (by fun_prop)).congr fun _ => induce_apply.symm⟩

variable [Calculus]

theorem Has.add (h : 𝒢.Has φ α d r) (k : 𝒢.Has φ' α' d' r') : 𝒢.Has (φ + φ') (fun 𝔭 => α 𝔭 + α' 𝔭) (d + d') (r + r') := by
  refine ⟨h.1.add k.1, h.2.add k.2, by simp [h.dim, k.dim], by rw [h.1.mult_add k.1, h.fixed, k.fixed], fun 𝔭 => ?_, ?_⟩
  · have := h.bound 𝔭; have := k.bound 𝔭; simp; grind
  filter_upwards [h.eq, k.eq] with p h k prime j
  simp only [Multiset.map_add, Multiset.sum_add, mul_add, Finset.sum_add_distrib, ← h prime, ← k prime, induce_apply, Pi.add_apply]

theorem Gives.has [IsTopologicalGroup G] {ρ : k.fixingSubgroup →* Matrix n n ℂ} (h : 𝒢.Gives k.fixingSubgroup (char ρ) w φ) (good : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ (char ρ) p)
    (pure : ∀ᶠ 𝔭 in cofinite, ∀ z ∈ (ρ (frobAt 𝔭)).charpoly.roots, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2)) :
    𝒢.Has φ (fun 𝔭 => angles (ρ (frobAt 𝔭))) (Fintype.card n) (mult (𝒢.pre k.fixingSubgroup) φ (unit (𝒢.pre k.fixingSubgroup))) := by
  refine ⟨h.1, h.2, h.one.trans (char_one ρ), rfl, fun _ => angles_bound _, ?_⟩
  filter_upwards [at_frob (h.induce (isChar_char ρ)).eq, good, eventually_over.1 pure, Motives.eventually_inertia_le k] with p e good pure le prime j
  have ne : (radius p w : ℂ) ^ j ≠ 0 := pow_ne_zero _ (mod_cast (radius_positive prime w).ne')
  rw [← mul_right_inj' ne, ← e prime, Ideals.induce_pow prime (𝒢.isFrobenius prime) (le prime) (isChar_char ρ).mem_classes (good prime).le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun 𝔭 m => ?_
  simp only [Finset.mem_filter, Ideals.mem_idealsOver] at m
  rw [mul_left_comm, char_pow, angles, Multiset.map_map, ← Multiset.sum_map_mul_left (a := _ ^ j)]
  refine congrArg (_ * Multiset.sum ·) (Multiset.map_congr rfl fun z i => ?_)
  rw [Function.comp, pure prime 𝔭 ((Ideals.natCast_mem prime).2 m.1) z i, Ideals.normOf_eq, m.1, Nat.cast_pow, ← Real.rpow_pow_comm p.cast_nonneg, div_pow,
    Complex.ofReal_pow, ← pow_mul, Nat.mul_div_cancel' m.2]
  exact (mul_div_cancel₀ _ ne).symm

variable [IsTopologicalGroup G]

theorem Has.continues (h : 𝒢.Has φ α d r) {z} : 𝒢.HasFormula (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) z →
    Continues (factorsOver univ α) (finrank ℚ k * d) r z := fun ⟨a, o, e⟩ => by
  rw [h.induce_one, Products.mult_induce h.1 le_top (by simpa using isIrr_unit (H := (⊤ : Subgroup G))), show φ * dual 1 = φ from mul_one φ, h.fixed, Complex.norm_natCast] at o
  exact ⟨a, o, (e.and h.eq).mono fun p e prime s l => factorAt_eq prime (fun 𝔭 => (h.bound 𝔭).2) l fun j pos => (e.1 prime j pos).trans (e.2 prime j)⟩

theorem Has.exists_isLFunction (h : 𝒢.Has φ α d r) {z} (f : 𝒢.HasFormula (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) z) {good} (m : good ∈ cofinite) :
    ∃ F, IsLFunction good α d r F ∧ zerosAt F = z :=
  ((h.continues f).change (eventually_of_mem m fun _ m => ⟨by simpa, rfl⟩)).exists_isLFunction fun 𝔭 _ => h.bound 𝔭

variable (𝒢) [Weights] [𝒢.IsDense] [𝒢.Carries ι]

theorem exists_has (U : Motive S ι) : ∃ w φ, 𝒢.Gives k.fixingSubgroup U.char w φ ∧ U.HasWeight w ∧
    𝒢.Has φ (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d (if U.IsPower then 1 else 0) := by
  obtain ⟨w, φ, h, irr, pure, -⟩ := 𝒢.exists_gives U.isMotive
  replace pure := PureSystem.hasWeight_iff.2 pure
  have := h.has U.isMotive.eventually_good (S.eventually_goodAt.mono fun 𝔭 g => pure 𝔭 _ g (Ideals.isFrobAt_frobAt 𝔭))
  have o := k.fixingSubgroup_isOpen
  exact ⟨w, φ, h, pure, by simpa only [Fintype.card_fin, irr.mult_eq, (Gives.unit 𝒢 o).eq_iff h (.unit o) U.isMotive, U.isPower_iff, mul_comm] using this⟩

omit [Weights] in
theorem poles_eq : poles S ι = (pieces k.fixingSubgroup (S.char ι)).countP fun u => ∃ j, u = unit k.fixingSubgroup * ⇑(cycloPow ι j) := by
  convert occurrences_eq (S.isChar ι) (.refl _) (range fun (j : ℤ) (σ : k.fixingSubgroup) => cyclo ι σ ^ j) using 1
  · simp [poles, GaloisData.char, GaloisData.f]
  refine Multiset.countP_congr rfl fun u m => propext (exists_congr fun j => ⟨by rintro rfl; simp, fun e => funext fun σ => ?_⟩)
  by_cases i : σ ∈ k.fixingSubgroup
  exacts [by simpa [i] using (congrFun e ⟨σ, i⟩).symm, by simp [i, (isIrr_of_mem m).isChar.eq_zero]]

variable (S ι) in
theorem exists_has_system : ∃ φ, 𝒢.Has φ (fun 𝔭 => angles ((S.ρ (frobAt 𝔭)).map ι)) S.r (poles S ι) := by
  have (s) (sub : s ⊆ pieces k.fixingSubgroup (S.char ι)) : ∃ φ, ∃ d : ℕ, s.sum 1 = d ∧ 𝒢.Has φ (fun 𝔭 : HeightOneSpectrum (𝓞 k) =>
      (s.bind (eigen · (frobAt 𝔭).1)).map fun z => z / ‖z‖) d (s.countP fun u => ∃ j, u = unit k.fixingSubgroup * ⇑(cycloPow ι j)) := by
    induction s using Multiset.induction with
    | empty => exact ⟨0, 0, by simp, .zero, continuous_const, by simp, by simp [mult], by simp, by simp [induce_apply]⟩
    | cons u s ih =>
      obtain ⟨m, rest⟩ := Multiset.cons_subset.1 sub
      obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
      obtain ⟨φ, d, e, h⟩ := ih rest
      obtain ⟨-, ψ, -, -, g⟩ := 𝒢.exists_has U
      exact ⟨ψ + φ, U.d + d, by simp [e, char_one], by simpa [Multiset.countP_cons, eigen_char, U.isPower_iff, angles, add_comm (ite ..)] using g.add h⟩
  obtain ⟨φ, d, e, h⟩ := this _ (Multiset.Subset.refl _)
  obtain rfl : S.r = d := by rw [(S.isChar ι).sum_pieces, ← (S.isChar ι).cast_dim] at e; simpa using e
  exact ⟨φ, by simpa only [← (S.isChar ι).eigen_eq_bind (frobAt _).2, S.eigen_char, poles_eq, angles, charpoly_map] using h⟩

end Lift

variable [IsTopologicalGroup G] [Calculus] [Weights] (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Analytic] [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι]
include 𝒢

theorem riemannForMotives : RiemannForMotives := fun k _ ℓ _ S ι U => by
  obtain ⟨-, φ, -, -, h⟩ := 𝒢.exists_has U
  obtain ⟨z, f⟩ := 𝒢.exists_formula h.induced
  exact (h.exists_isLFunction f S.eventually_goodAt).imp fun _ => And.left

theorem riemannForSystems : RiemannForSystems := fun k _ ℓ _ S ι => by
  obtain ⟨φ, h⟩ := 𝒢.exists_has_system ι S
  obtain ⟨z, f⟩ := 𝒢.exists_formula h.induced
  exact (h.exists_isLFunction f S.eventually_goodAt).imp fun _ => And.left

theorem lFunctions : LFunctions where
  system S ι := let ⟨_, h⟩ := 𝒢.exists_has_system ι S; (𝒢.exists_formula h.induced).imp fun _ => h.continues
  pole {k _ ℓ _ S ι} n := by
    obtain ⟨_, m, j, rfl⟩ := Multiset.countP_pos.1 (Lift.poles_eq (S := S) ▸ Nat.pos_of_ne_zero n)
    refine ⟨j, fun σ => ?_⟩
    rw [charpoly_map, ← S.eigen_char, (S.isChar ι).eigen_eq_bind σ.2]
    exact Multiset.mem_bind.2 ⟨_, m, by rw [eigen_eq (s := {cycloPow ι j σ}) fun i => by simp [pow_mem σ.2, -cycloPow_apply]]; simp⟩

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/Conductor.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Systems hiding frobAt
open Filter Topology Matrix MeasureTheory Module
open Complex (I)
open scoped ContDiff Kronecker
variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {φ φ' : G → ℂ} {η : ℝ → ℝ} {z z' : ℝ → ℕ} {d d' r r' : ℕ} {F F' : ℂ → ℂ}

theorem zerosAt_eq (h : DifferentiableOn ℂ F {s | 0 < s.re}) (h' : DifferentiableOn ℂ F' {s | 0 < s.re})
    (e : ∀ s : ℂ, 1 < s.re → F s / (s - 1) ^ r = F' s / (s - 1) ^ r') : zerosAt F = zerosAt F' := funext fun t => by
  have o := Zeros.LFun.isOpen_re
  have p : 0 < (1 / 2 + t * I : ℂ).re := by simp
  have a (r : ℕ) (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r) s := by fun_prop
  have eq := ((h.analyticOnNhd (o 0)).mul fun s _ => a r' s).eqOn_of_preconnected_of_eventuallyEq ((h'.analyticOnNhd (o 0)).mul fun s _ => a r s)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) (eventually_of_mem ((o 1).mem_nhds (by simp)) fun s l =>
      have n : s - 1 ≠ 0 := Complex.slitPlane_ne_zero (Zeros.LFun.slit l).2; (div_eq_div_iff (pow_ne_zero _ n) (pow_ne_zero _ n)).1 (e s l))
  have order {F : ℂ → ℂ} (h : DifferentiableOn ℂ F {s | 0 < s.re}) (r : ℕ) :
      analyticOrderAt (fun s => F s * (s - 1) ^ r) (1 / 2 + t * I) = analyticOrderAt F (1 / 2 + t * I) :=
    (analyticOrderAt_mul (h.analyticOnNhd (o 0) _ p) (a r _)).trans (by
      rw [(a r _).analyticOrderAt_eq_zero.2 (pow_ne_zero _ (by norm_num [Complex.ext_iff])), add_zero])
  exact congrArg ENat.toNat (order h r' ▸ order h' r ▸ analyticOrderAt_congr (eq.eventuallyEq_of_mem ((o 0).mem_nhds p)))

theorem IsLFunction.zerosAt_eq {k : Type} [Field k] [NumberField k] {good α} (h : IsLFunction (k := k) good α d r F) (h' : IsLFunction good α d' r' F') :
    zerosAt F = zerosAt F' := Consequences.zerosAt_eq h.holomorphic h'.holomorphic fun s l => (h.hasProd s l).unique (h'.hasProd s l)

def modulatedFunction (η : ℝ → ℝ) (c t ξ : ℝ) : ℂ := (η ξ * Real.exp (-ξ / 2) * c : ℝ) * Complex.exp ((-t * ξ : ℝ) * I)

theorem contDiff_and_hasCompactSupport_wave (h : IsWindow η) (c t) : ContDiff ℝ ∞ (modulatedFunction η c t) ∧ HasCompactSupport (modulatedFunction η c t) :=
  have := h.smooth
  ⟨(Complex.ofRealCLM.contDiff.comp (f := fun ξ => η ξ * Real.exp (-ξ / 2) * c) (by fun_prop)).mul
    ((Complex.ofRealCLM.contDiff.comp (f := fun ξ => -t * ξ) (by fun_prop)).mul contDiff_const).cexp,
    (h.compact.mul_right.mul_right.comp_left Complex.ofReal_zero).mul_right⟩

theorem transform_truncatedCharacter (h : IsWindow η) (c t γ) : (transform (modulatedFunction η c t) γ).re = cosine η (γ - t) * c := by
  rw [transform, ← RCLike.re_to_complex, ← integral_re, cosine, ← integral_mul_const]
  · congr 1; ext ξ; simp only [modulatedFunction, mul_assoc, ← Complex.exp_add, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_re]
    simp [neg_div, Real.exp_neg, inv_mul_eq_div, neg_add_eq_sub, sub_mul]; left; field_simp
  · exact ((contDiff_and_hasCompactSupport_wave h c t).1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (contDiff_and_hasCompactSupport_wave h c t).2.mul_right

def near (η : ℝ → ℝ) (z : ℝ → ℕ) (t : ℝ) : ℝ := ∑' γ, z γ * cosine η (γ - t)

theorem near_nonneg (h : IsWindow η) (z t) : 0 ≤ near η z t := tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (h.cosine_nonneg _)

theorem near_le (h : IsWindow η) {a d r} (o : Zeros.Zeta.Obeys a d r z) :
    ∃ C, ∀ t, (Summable fun γ => z γ * cosine η (γ - t)) ∧ near η z t ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C, count⟩ := exists_count o
  obtain ⟨D, decay⟩ := transform_decay (contDiff_and_hasCompactSupport_wave h 1 0).1 (contDiff_and_hasCompactSupport_wave h 1 0).2
  have : 0 ≤ D := le_trans (by positivity) (decay 0)
  refine ⟨D * C, fun t => ?_⟩
  have n (γ) := mul_nonneg (z γ).cast_nonneg (h.cosine_nonneg (γ - t))
  suffices le : ∀ s, ∑ γ ∈ s, z γ * cosine η (γ - t) ≤ D * C * Real.log (2 + |t|) from ⟨summable_of_sum_le n le, Real.tsum_le_of_sum_le n le⟩
  intro s
  grw [mul_assoc, ← count t s, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  grw [← decay (γ - t), ← Complex.re_le_norm, transform_truncatedCharacter h]; exact le_of_eq (by rw [sub_zero]; field_simp)

theorem triangle {x y : ℂ} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : 3 - 2 * x.re - 2 * y.re + (x * y).re ∈ Icc 0 8 := by
  have re {x : ℂ} (a : ‖x‖ ≤ 1) := abs_le.1 (x.abs_re_le_norm.trans a)
  have sq {x : ℂ} (a : ‖x‖ ≤ 1) : x.re * x.re + x.im * x.im ≤ 1 := x.normSq_eq_norm_sq.trans_le (pow_le_one₀ (norm_nonneg x) a)
  exact ⟨by rw [Complex.mul_re]; nlinarith [sq a, sq b, sq_nonneg (x.im - y.im), sq_nonneg (x.re + y.re - 2)],
    by linarith [(re a).1, (re b).1, (re ((norm_mul_le_of_le a b).trans_eq (one_mul 1))).2]⟩

structure IsUnitary (H : Subgroup G) (φ : G → ℂ) (d : ℕ) : Prop where
  isChar : IsChar H φ
  continuous : Continuous φ
  one : φ 1 = d
  pos : 0 < d
  le (g) : ‖φ g‖ ≤ d

theorem IsUnitary.mul (h : IsUnitary H φ d) (k : IsUnitary H φ' d') : IsUnitary H (φ * φ') (d * d') :=
  ⟨h.1.mul k.1, h.2.mul k.2, by simp [h.one, k.one], mul_pos h.pos k.pos, fun g => Nat.cast_mul (α := ℝ) d d' ▸ norm_mul_le_of_le (h.le g) (k.le g)⟩

variable [IsTopologicalGroup G]

theorem isUnitary_unit (o : IsOpen (H : Set G)) : IsUnitary H (unit H) 1 :=
  ⟨isChar_unit, continuous_extend o (fun _ => unit_of_notMem) (by simpa using continuous_const), by simp, one_pos, fun g => by by_cases m : g ∈ H <;> simp [m]⟩

protected theorem IsUnitary.induce [i : H.FiniteIndex] (h : IsUnitary H φ d) : IsUnitary ⊤ (induce H ⊤ φ) (H.index * d) :=
  have c := card_reps (relIndex_ne_zero H ⊤)
  ⟨h.1.induce le_top, (continuous_finsetSum _ fun g _ => h.2.comp (by fun_prop)).congr fun _ => induce_apply.symm, by simp [induce_apply, c, h.one],
    mul_pos (Nat.pos_of_ne_zero i.1) h.pos, fun g => by rw [induce_apply]; exact (norm_sum_le_of_le _ fun _ _ => h.le _).trans (by simp [c])⟩

namespace Lift
variable (𝒢 : Lift G)

def zeros (φ : G → ℂ) : ℝ → ℕ := Classical.epsilon (𝒢.HasFormula φ)

omit [IsTopologicalGroup G] in
variable {𝒢} in
set_option maxHeartbeats 1800000 in
theorem HasFormula.zeros_eq (h : 𝒢.HasFormula φ z) : 𝒢.zeros φ = z := by
  obtain ⟨a, o, e⟩ : 𝒢.HasFormula φ (𝒢.zeros φ) := Classical.epsilon_spec ⟨z, h⟩
  obtain ⟨a', o', e'⟩ := h
  obtain ⟨N, e⟩ := eventually_atTop.1 (e.and e')
  obtain ⟨F, prod, holo, -, order, -⟩ := exists_completed o.formula N
  obtain ⟨F', prod', holo', -, order', -⟩ := exists_completed o'.formula N
  have eq : zerosAt F = zerosAt F' := by
    apply zerosAt_eq (r := mult ⊤ φ 1) (r' := mult ⊤ φ 1) holo holo'
    intro s l
    apply (prod s l).unique
    apply (prod' s l).congr_fun
    intro p
    unfold Statement.factorAt
    apply congrArg Complex.exp
    apply tsum_congr
    intro j
    rw [(e p p.2.2).1 p.2.1 j j.2, (e p p.2.2).2 p.2.1 j j.2]
  funext y
  have h := congrFun eq y
  simpa only [zerosAt, analyticOrderNatAt, order, order', ENat.toNat_natCast] using h

def conductor (η : ℝ → ℝ) (H : Subgroup G) (φ : G → ℂ) (d : ℕ) (t : ℝ) : ℝ := near η (𝒢.zeros (induce H ⊤ φ)) t / (H.index * d : ℕ)

theorem conductor_mul [𝒢.Analytic] (w : IsWindow η) : ∃ C, ∀ {H : Subgroup G} [H.FiniteIndex] {φ φ' d d'}, IsOpen (H : Set G) → IsUnitary H φ d →
    IsUnitary H φ' d' → ∀ t t', 𝒢.conductor η H (φ * φ') (d * d') (t + t') ≤ 2 * 𝒢.conductor η H φ d t + 2 * 𝒢.conductor η H φ' d' t' + C := by
  let B (ξ) := η ξ * Real.exp (-ξ / 2) * 8
  refine ⟨(∫ ξ, B ξ) + ∫ ξ, Real.exp ξ * B ξ, fun {H i φ φ' d d'} o h h' t t' => ?_⟩
  have card := (card_reps (relIndex_ne_zero H ⊤)).trans H.relIndex_top_right
  have := Nat.pos_of_ne_zero i.1; have := h.pos; have := h'.pos
  let ψ := ![unit H, φ, φ', φ * φ']
  have u : ∀ i, IsUnitary H (ψ i) (![1, d, d', d * d'] i) := Fin.forall_fin_succ.2 ⟨isUnitary_unit o, Fin.forall_fin_succ.2 ⟨h, Fin.forall_fin_two.2 ⟨h', h.mul h'⟩⟩⟩
  obtain ⟨z, formula, max⟩ := Analytic.out (𝒢 := 𝒢) (fun i => induce H ⊤ (ψ i)) fun i => ⟨(u i).induce.1, (u i).induce.2⟩
  let f (i) := modulatedFunction η (![(3 : ℝ), -2 / d, -2 / d', 1 / (d * d')] i / H.index) (![0, t, t', t + t'] i)
  have := max f B (fun _ => contDiff_and_hasCompactSupport_wave w _ _) (by have := w.smooth.continuous; fun_prop) w.compact.mul_right.mul_right (fun ξ g => ?_) ?_
  · simp only [f, transform_truncatedCharacter w, ← mul_assoc, tsum_mul_right, ← (formula _).zeros_eq, ← near.eq_1, Fin.sum_univ_four, ψ, Matrix.cons_val] at this
    have p := mul_nonneg (near_nonneg w (𝒢.zeros (induce H ⊤ (unit H))) 0) (show (0 : ℝ) ≤ 3 / H.index by positivity)
    simp only [conductor, Nat.cast_mul]; linear_combination this + p
  · have p : 0 ≤ η ξ * Real.exp (-ξ / 2) / H.index := by have := w.nonneg ξ; positivity
    have each (g) : ∑ i, (f i ξ * ψ i g).re ∈ Icc 0 (η ξ * Real.exp (-ξ / 2) / H.index * 8) := by
      by_cases m : g ∈ H
      swap; simpa [(u _).1.eq_zero m]
      have le {φ d} (h : IsUnitary H φ d) (t : ℝ) : ‖(d : ℝ)⁻¹ • (Complex.exp ((-t * ξ : ℝ) * I) * φ g)‖ ≤ 1 := by
        grw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, h.le]; simp [h.pos.ne']
      have T := triangle (le h t) (le h' t')
      convert mem_Icc.2 ⟨mul_nonneg p T.1, mul_le_mul_of_nonneg_left T.2 p⟩ using 1
      simp only [f, ψ, modulatedFunction, Fin.sum_univ_four, Matrix.cons_val, unit_of_mem m, neg_add, add_mul, Complex.ofReal_add, Complex.exp_add, neg_zero, zero_mul,
        Complex.ofReal_zero, Complex.exp_zero, Pi.mul_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul, Complex.one_re, Complex.one_im]
      ring
    simp only [induce_apply, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    exact ⟨Finset.sum_nonneg fun _ _ => (each _).1, (Finset.sum_le_sum fun _ _ => (each _).2).trans_eq (by simp [card, B]; field_simp)⟩
  · simp only [(u _).induce.one]; simp [f, modulatedFunction, Fin.sum_univ_four, -Complex.ofReal_div]; field_simp; ring

variable [Calculus] [Weights] [𝒢.IsDense] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : GaloisData k ℓ}

variable {𝒢} in
theorem Gives.isUnitary [𝒢.Carries ι] {U : Motive S ι} {w} (h : 𝒢.Gives k.fixingSubgroup U.char w φ) : IsUnitary (𝒢.pre k.fixingSubgroup) φ U.d := by
  refine ⟨h.1, h.2, by simp [h.one, char_one], U.irreducible.1, fun g => ?_⟩
  obtain ⟨π, m, -⟩ := Carries.out (𝒢 := 𝒢) U
  obtain ⟨_, -, pure⟩ := PureMotives.exists_weight U.isMotive
  rw [(h.unique (m.gives pure)).1, char]; split
  exacts [(norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (π _).2 i i).trans (by simp), by simp]

end Lift

theorem conductorOfProduct [Calculus] [Weights] (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Analytic] [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι] :
    ConductorOfProduct := fun η win => by
  obtain ⟨C, mul⟩ := 𝒢.conductor_mul win
  have formula {φ : G → ℂ} {d} (h : IsUnitary ⊤ φ d) : 𝒢.HasFormula φ (𝒢.zeros φ) := Classical.epsilon_spec (𝒢.exists_formula ⟨h.1, h.2⟩)
  have le {φ : G → ℂ} {d} (h : IsUnitary ⊤ φ d) := near_le win (formula h).choose_spec.1
  have one := isUnitary_unit (H := (⊤ : Subgroup G)) isOpen_univ
  obtain ⟨D, zeta⟩ := le one.induce
  refine ⟨6 * |C| + 4 * |D|, fun k _ ℓ ℓ' _ _ S S' ι ι' U U' r r' F F' L L' => ?_⟩
  obtain ⟨w, φ, g, pure, h⟩ := 𝒢.exists_has U
  obtain ⟨w', φ', g', pure', h'⟩ := 𝒢.exists_has U'
  have u := g.isUnitary; have u' := g'.isUnitary
  have e := (h.exists_isLFunction (formula u.induce) S.eventually_goodAt).elim fun _ e => (L.zerosAt_eq e.1).trans e.2
  have e' := (h'.exists_isLFunction (formula u'.induce) S'.eventually_goodAt).elim fun _ e => (L'.zerosAt_eq e.1).trans e.2
  let ρ : k.fixingSubgroup →* Matrix _ _ ℂ := ⟨⟨fun σ => U.ρ σ ⊗ₖ U'.ρ σ, by simp⟩, by simp [mul_kronecker_mul]⟩
  have prod : char ρ = U.char * U'.char := char_eq (by simp +contextual [char_of_notMem]) fun σ => (trace_kronecker ..).trans (by simp)
  have good := S.eventually_goodAt.and S'.eventually_goodAt
  obtain ⟨F'', L'', e''⟩ := (Lift.Gives.has (ℓ := ℓ) (ρ := ρ) (prod ▸ g.mul g')
    ((U.isMotive.eventually_good.and U'.isMotive.eventually_good).mono fun p h prime => prod ▸ (h.1 prime).mul ⟨prime, (h.1 prime).ne, (h.2 prime).le⟩)
    (good.mono fun 𝔭 h z m => by
      rw [← eigen_char, prod, (isChar_char U.ρ).eigen_mul (frobAt 𝔭).2 (isChar_char U'.ρ)] at m
      simp only [Multiset.mem_bind, Multiset.mem_map, eigen_char] at m
      obtain ⟨a, i, b, j, rfl⟩ := m
      rw [norm_mul, pure 𝔭 _ h.1 (Ideals.isFrobAt_frobAt 𝔭) a i, pure' 𝔭 _ h.2 (Ideals.isFrobAt_frobAt 𝔭) b j, Int.cast_add, add_div,
        Real.rpow_add (mod_cast two_pos.trans_le (two_le_normOf 𝔭))])).exists_isLFunction (formula (u.mul u').induce) good
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at L''
  have sum {φ : G → ℂ} {d} (h : IsUnitary ⊤ φ d) (t) := ((le h).choose_spec t).1
  refine ⟨_, F'', L'', by simpa [e, e', e''] using ⟨sum u.induce, sum u'.induce, sum (u.mul u').induce⟩, ?_⟩
  simp only [lowZeros, ZeroCountNearHeightLE, e, e', e'', IntermediateField.finrank_eq_fixingSubgroup_index, ← 𝒢.index_pre, ← near.eq_1, ← Lift.conductor.eq_1]
  have main := mul (𝒢.isOpen_pre k.fixingSubgroup_isOpen) u u'
  refine ⟨fun t t' => by linarith [main t t', le_abs_self C, abs_nonneg C, abs_nonneg D], fun t s close => ?_⟩
  refine (Finset.sum_le_sum fun γ m => le_mul_of_one_le_right (Nat.cast_nonneg _) (win.one_le (close γ m))).trans
    (((sum (u.mul u').induce t).sum_le_tsum s fun _ _ => mul_nonneg (Nat.cast_nonneg _) (win.cosine_nonneg _)).trans ?_)
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← div_le_iff₀' (mod_cast (u.mul u').induce.pos), ← near, ← Lift.conductor]
  have twist := mul isOpen_univ u.induce one 0 t
  have same (t) : 𝒢.conductor η ⊤ (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) ((𝒢.pre k.fixingSubgroup).index * U.d) t = 𝒢.conductor η (𝒢.pre k.fixingSubgroup) φ U.d t := by
    have := induce_mul (H := ⊤) (f := unit ⊤) u.induce.1.mem_classes
    rw [induce_unit, unit_top, one_mul, Subgroup.relIndex_self, one_smul, one_mul] at this
    rw [Lift.conductor, this, Subgroup.index_top, one_mul]; rfl
  rw [show induce _ ⊤ φ * unit ⊤ = _ by rw [unit_top, mul_one], mul_one, same, same, zero_add] at twist
  have z : 𝒢.conductor η ⊤ (unit ⊤) 1 t ≤ D * Real.log (2 + |t|) := by simpa [Lift.conductor] using (zeta t).2
  have l : 1 / 2 ≤ Real.log (2 + |t|) := by grw [← abs_nonneg t, add_zero]; linarith [Real.log_two_gt_d9]
  have p : 0 ≤ 𝒢.conductor η (𝒢.pre k.fixingSubgroup) φ' U'.d 0 := div_nonneg (near_nonneg win ..) (Nat.cast_nonneg _)
  nlinarith [add_zero t ▸ main t 0, le_abs_self C, le_abs_self D, abs_nonneg C]

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/Cancellation.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Matrix Systems Asymptotics Polynomial
open Motives (IsFrobenius InInertia inertia)
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ℓ r p : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {θ : ℝ} {w : ℤ}
  {ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]} {u : GalQ → ℂ} {φ : G → ℂ} {σ : GalQ}

theorem mem_rational (σ : GalQ) : σ ∈ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by simp

theorem selects_rational {𝔭} (h : Selects (k := ⊥) σ 𝔭) : degOf 𝔭 = 1 := Nat.dvd_one.1 (h.pow_mem.1 (mem_rational _))

variable [Calculus]

theorem HasExponent.exists_system (h : HasExponent ρ θ) :
    ∃ S : GaloisData ⊥ ℓ, (∀ σ, S.f σ = (ρ σ).trace) ∧ SmallTraces S.ρ θ ∧ ∀ p, IsGoodPrime ρ p → S.Good p := by
  let ρ' := ρ.comp ⟨(⊥ : IntermediateField ℚ Qbar).fixingSubgroup.subtype, continuous_subtype_val⟩
  have small : SmallTraces ρ' θ := h.small.imp fun C s => Densities.densityOne_iff.2 <| usual_of_eventually <| by
    filter_upwards [s, h.unramified] with p s u prime 𝔭 e σ f
    obtain ⟨τ, t, i⟩ := Ideals.isFrobAt_exists_pow f fun _ _ => mem_rational _
    obtain rfl : primeOf 𝔭 = p := by rw [← e, Ideals.normOf_eq, selects_rational t, pow_one]
    rw [selects_rational t, pow_one] at i
    rw [show ρ' σ = ρ τ from ρ.toMonoidHom.eq_iff.2 (Motives.map_inertia ρ (u prime) i), e]
    exact s prime τ t.isFrobenius
  obtain ⟨S, -, e⟩ := Calculus.semisimplify ρ' ((tendsto_primeOf.eventually h.unramified).mono fun 𝔭 u σ i =>
    u (Ideals.prime_primeOf 𝔭) _ (@Ideals.inInertiaAt_inInertia ⊥ inferInstance _ _ _ i)) ⟨θ, small⟩
  exact ⟨S, fun σ => (dite_eq_left (mem_rational σ)).trans (e _).1, by simpa only [SmallTraces, (e _).1] using small,
    fun p g => ⟨g.1, g.2.1, fun i => ⟨mem_rational _, (e _).2.2 (g.2.2 _ i)⟩⟩⟩

theorem rational_traces (int : IntegerTraces) {S : GaloisData ⊥ ℓ} (small : SmallTraces S.ρ θ) (good : S.Good p) (f : IsFrobenius p σ) (ι : ℚ_[ℓ] →+* ℂ) :
    (∃ a : ℤ, S.f σ = a) ∧ ∀ z ∈ eigen (S.char ι) σ, ‖z‖ ≤ (p : ℝ) ^ θ := by
  obtain ⟨𝔭, all, s, -⟩ := Ideals.exists_selects good.prime f good.inertia_le
  have e := (all _).2 ⟨1, rfl⟩
  obtain ⟨Q, poly, le⟩ := int ⊥ ℓ S (𝔭 1) (GaloisData.goodAt_iff.2 (e ▸ good))
  replace poly := poly ⟨σ, mem_rational σ⟩ (by simpa [selects_rational (s 1)] using (s 1).isFrobAt)
  refine ⟨⟨-Q.nextCoeff, (dite_eq_left (mem_rational σ)).trans ?_⟩, fun z m => ?_⟩
  · rw [trace_eq_neg_charpoly_nextCoeff, poly, nextCoeff_map (RingHom.injective_int _)]; simp
  · rw [S.eigen_char ι ⟨σ, mem_rational σ⟩, poly, Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)] at m
    simpa [Ideals.normOf_eq, selects_rational (s 1), e] using le θ small z m

theorem error_mono {β : ℝ} (l : β ≤ θ) : (fun x : ℝ => x ^ β * error x) =O[atTop] fun x => x ^ θ * error x :=
  .mul (.of_norm_eventuallyLE ((eventually_ge_atTop 1).mono fun x one => (Real.norm_of_nonneg (by positivity)).trans_le (Real.rpow_le_rpow_of_exponent_le one l)))
    (isBigO_refl _ _)

variable [Weights] (𝒢 : Lift G) [𝒢.IsDense]

variable {𝒢} (ι) in
theorem Lift.gives_cyclo (j : ℤ) : 𝒢.Gives ⊤ (cycloPow ι j) (2 * j) 1 := by simpa using (Lift.Gives.unit 𝒢 (H := ⊤) isOpen_univ).twist ι j

variable [𝒢.Analytic]

theorem sum_motive [𝒢.Carries ι] (m : IsMotive ι ⊤ u) (le : ∀ w, OfWeight u w → w / 2 ≤ θ) {good : ℕ → Prop} (prime : ∀ p, good p → p.Prime)
    (most : ∀ᶠ p in atTop, p.Prime → good p) :
    (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with good p, u (𝒢.galois (𝒢.frob p)) * Real.log p) -
      if u = cyclo ι ^ ⌊θ⌋₊ then (x : ℂ) ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1) else 0) =O[atTop] fun x => x ^ θ * error x := by
  obtain ⟨w, φ, h, irr, pure, pos⟩ := 𝒢.exists_gives m
  replace le := le w pure
  obtain ⟨z, a, o, e⟩ := 𝒢.exists_formula ⟨h.1, h.2⟩
  have main : (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with good p, u (𝒢.galois (𝒢.frob p)) * Real.log p) -
      mult ⊤ φ 1 * (x ^ (w / 2 + 1 : ℝ) / (w / 2 + 1) : ℝ)) =O[atTop] fun x => x ^ θ * error x := by
    refine ((sum_rpow (by positivity) (sum_primes o (c := fun p => if good p then Real.log p * (u (𝒢.galois (𝒢.frob p)) / radius p w) else 0) ?_)).trans
      (error_mono le)).congr_left fun x => congrArg (· - _) ?_
    · filter_upwards [most, e, Lift.at_frob h.eq] with p most e h
      refine if_ctx_congr ⟨prime p, most⟩ (fun prime => congrArg _ (div_eq_of_eq_mul (mod_cast (radius_positive prime w).ne') ?_)) fun _ => rfl
      simpa only [← e prime 1 one_pos, mul_comm, Nat.cast_one, one_mul, pow_one (𝒢.galois _), pow_one (_ : ℂ)] using h prime 1
    · simp only [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext p; simpa using fun g _ => (prime p g).pos) fun p m => ?_
      rw [← radius, mul_left_comm, mul_div_cancel₀ _ (mod_cast (radius_positive (prime p (Finset.mem_filter.1 m).2) w).ne'), mul_comm]
  have iff := (Lift.Gives.unit 𝒢 (H := ⊤) isOpen_univ).eq_iff h (.unit isOpen_univ) m
  simp only [Subgroup.comap_top, unit_top, mul_one] at iff
  rw [IsIrr.mult_eq (H := ⊤) irr] at main
  by_cases one : 1 = φ
  swap; simpa [one, show u ≠ cyclo ι ^ ⌊θ⌋₊ from fun e => one (iff.2 ⟨⌊θ⌋₊, e⟩)] using main
  have weight {j} (e : u = cycloPow ι j) : 2 * j = w := ((Lift.gives_cyclo ι j).unique (e ▸ h)).2 one_ne_zero
  obtain ⟨j, eq⟩ := iff.1 one
  obtain rfl := weight eq
  lift j to ℕ using by omega
  simp only [Int.cast_mul, Int.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), Int.cast_natCast, ← Nat.cast_succ, Real.rpow_natCast] at le main
  obtain rfl | lt := (Nat.le_floor le).eq_or_lt
  · simpa [one, show u = cyclo ι ^ ⌊θ⌋₊ from eq] using main
  have small : (fun x : ℝ => (x : ℂ) ^ (j + 1)) =O[atTop] fun x => x ^ θ * error x := .of_norm_eventuallyLE <| by
    filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x one big
    grw [error, ← big, ← Real.one_le_sqrt.2 one, ← (Nat.le_floor_iff' j.succ_ne_zero).1 lt, Real.rpow_natCast]
    simp [abs_of_pos (one_pos.trans_le one)]
  refine (main.add (small.const_mul_left (j + 1 : ℂ)⁻¹)).congr_left fun x => ?_
  rw [ite_eq_right (c := u = _) fun e => by have := weight (j := ⌊θ⌋₊) e; omega]; simp [one]; ring

include 𝒢 in
theorem squareRootCancellation [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι] (int : IntegerTraces) : SquareRootCancellation := by
  intro ℓ r _ ρ θ ι h
  obtain ⟨S, e, small, good⟩ := h.exists_system
  have most : ∀ᶠ p in atTop, p.Prime → IsGoodPrime ρ p := (h.unramified.and (eventually_ne_atTop ℓ)).mono fun _ h prime => ⟨prime, h.2, h.1 prime⟩
  have traces (p) (g : IsGoodPrime ρ p) := rational_traces int small (good p g) (isFrobenius_frobOf g.1) ι
  choose! a ha using fun p g => (traces p g).1
  have sys : IsSystem ι ⊤ (S.char ι) := by simpa using S.isSystem ι
  have val {p σ} (g : IsGoodPrime ρ p) (f : Motives.IsFrobMod p σ) : S.char ι σ = a p := by
    simpa [GaloisData.char, ha p g] using ((good p g).isGood ι).frob_pow sys.isChar.mem_classes f (isFrobenius_frobOf g.1).mod 1
  simp only [← e]
  refine ⟨a, fun p σ g f => ι.injective ((val g f.mod).trans (map_intCast ..).symm), Complex.isBigO_ofReal_left.1 ?_⟩
  refine (IsBigO.fun_sum (s := parts ⊤ (S.char ι)) fun u m => (sum_motive 𝒢 (θ := θ) ⟨_, sys, mem_parts.1 m⟩ (fun w pure => ?_)
    (fun _ => And.left) most).const_mul_left (mult ⊤ (S.char ι) u : ℂ)).congr' (.of_forall fun x => ?_) ((eventually_gt_atTop 0).mono fun x p => ?_)
  · obtain ⟨p, prime, g⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually most).exists
    have i := isIrr_of_mem (mem_parts.1 m)
    obtain ⟨z, root⟩ := Multiset.card_pos_iff_exists_mem.1 (i.dim_pos.trans_eq (i.isChar.card_eigen (σ := frobOf p) trivial).symm)
    have := PureSystem.norm_eigen (S := S) (ι := ι) (j := 1) (by simpa using m) pure (good p (g prime)) (isFrobenius_frobOf prime).mod (mem_rational _) z (by simpa)
    refine (Real.rpow_le_rpow_left_iff (Nat.one_lt_cast.2 prime.one_lt)).1 ((this.trans (pow_one _)).ge.trans ((traces p (g prime)).2 z ?_))
    rw [sys.isChar.eigen_eq_bind trivial]; exact Multiset.mem_bind.2 ⟨u, mem_parts.1 m, root⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_sum]
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr (by congr) fun p m => ?_
      have g := (Finset.mem_filter.1 m).2
      simpa [Finset.sum_mul, mul_assoc] using congrArg (· * (Real.log p : ℂ)) ((congrFun sys.isChar.sum_parts _).trans (val g (𝒢.isFrobenius g.1)))
    · rw [show (fun σ => ι (S.f σ)) = S.char ι from rfl, occurrences_single sys.isChar]
      simp +contextual [mul_div_assoc, mult_eq_zero.2]
  · simp [error, Real.rpow_add p, Real.sqrt_eq_rpow, mul_assoc]

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/Independence.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Matrix Systems
open scoped Classical
variable {G : Type} [Group G] {ℓ ℓ' r r' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime] {ι : ℚ_[ℓ] →+* ℂ} {ι' : ℚ_[ℓ'] →+* ℂ} {f f' u : GalQ → ℂ}

open Polynomial in
theorem trace_zpow {ρ : G →* Matrix (Fin r) (Fin r) ℂ} {ρ' : G →* Matrix (Fin r') (Fin r') ℂ} {g} (h : ∀ j : ℕ, (ρ (g ^ j)).trace = (ρ' (g ^ j)).trace) (j : ℤ) :
    (ρ (g ^ j)).trace = (ρ' (g ^ j)).trace := by
  let P := (ρ g).charpoly * (ρ' g).charpoly
  have ne {r} (ρ : G →* Matrix (Fin r) (Fin r) ℂ) : (ρ g).charpoly.coeff 0 ≠ 0 :=
    right_ne_zero_of_mul ((det_eq_sign_charpoly_coeff (ρ g)).symm.trans_ne ((Group.isUnit g).map (detMonoidHom.comp ρ)).ne_zero)
  have sum {r} (ρ : G →* Matrix (Fin r) (Fin r) ℂ) (h : aeval (ρ g) P = 0) (j : ℤ) : ∑ i ∈ .range (P.natDegree + 1), P.coeff i * (ρ (g ^ (j + i))).trace = 0 := by
    simpa [aeval_eq_sum_range, Finset.mul_sum, zpow_add g] using congr((ρ (g ^ j) * $h).trace)
  induction n : (-j).toNat using Nat.strong_induction_on generalizing j with | _ m ih
  obtain l | l := le_or_gt 0 j
  · lift j to ℕ using l; simpa only [zpow_natCast] using h j
  have := (sum ρ (by simp [P, aeval_self_charpoly]) j).trans (sum ρ' (by simp [P, aeval_self_charpoly]) j).symm
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => by rw [ih _ (by omega) _ rfl]] at this
  simpa [P, ne] using this

variable [Calculus]

theorem cycloPow_add (i j : ℤ) (f : GalQ → ℂ) : ⇑(cycloPow ι (i + j)) * f = cycloPow ι i * (cycloPow ι j * f) := by ext; simp [zpow_add₀ cyclo_ne_zero, mul_assoc]

theorem cycloPow_zero : ⇑(cycloPow ι 0) = 1 := by ext; simp

variable (ι) in
def twisted : Subsemiring (GalQ → ℂ) :=
  { carrier := {f | ∃ j : ℕ, IsSystem ι ⊤ (cycloPow ι j * f)}
    zero_mem' := ⟨0, by simpa using Operations.zero (H := ⊤) isOpen_univ⟩
    one_mem' := ⟨0, IsSystem.twist Operations.one 0⟩, add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert (a.twist j).add (b.twist i) using 1; rw [Nat.cast_add, cycloPow_add]; ring⟩
    mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert a.mul b using 1; rw [Nat.cast_add, cycloPow_add]; ring⟩ }

theorem exists_of_twisted : f ∈ twisted ι → ∃ j g, IsSystem ι ⊤ g ∧ f = cycloPow ι j * g :=
  fun ⟨j, h⟩ => ⟨-j, _, h, by simp [← cycloPow_add, cycloPow_zero]⟩

variable (ι) in
def entries : Subalgebra ℂ (GalQ → ℂ) := coefs (twisted ι) fun _ h => let ⟨_, _, s, e⟩ := exists_of_twisted h; e ▸ s.isChar.twist _

theorem twist_mem (h : IsMotive ι ⊤ u) (j) : cycloPow ι j * u ∈ entries ι := by
  obtain ⟨f, s, m⟩ := h
  obtain ⟨n, e⟩ : ∃ n : ℕ, j.natAbs + j = n := Int.eq_ofNat_of_zero_le (by omega)
  exact mul_mem ⟨_, ⟨j.natAbs, by simpa only [← e, cycloPow_add, mul_one (⇑(cycloPow ι j))] using IsSystem.twist (ι := ι) Operations.one n⟩, self_mem_translates⟩
    ⟨f, ⟨0, s.twist 0⟩, s.isChar.mem_translates m⟩

theorem exists_motive (c : IsChar ⊤ f) (h : f ∈ entries ι) (m : u ∈ pieces ⊤ f) : ∃ j v, IsMotive ι ⊤ v ∧ u = cycloPow ι j * v := by
  obtain ⟨_, t, m⟩ := (mem_coefs c).1 h u m
  obtain ⟨j, g, s, rfl⟩ := exists_of_twisted t
  obtain ⟨v, i, rfl⟩ := Multiset.mem_map.1 (s.isChar.pieces_twist _ ▸ m)
  exact ⟨j, v, ⟨g, s, i⟩, rfl⟩

variable [Weights]

theorem isMotive_dual {H w} (h : IsMotive ι H u) (pure : OfWeight u w) : IsMotive ι H (cycloPow ι w * dual u) :=
  h.imp fun _ m => ⟨m.1, mul_comm (dual u) _ ▸ mult_pos.1 ((mult_pos.2 m.2).trans_eq (PureMotives.mult_dual m.1 m.2 pure).symm)⟩

theorem dual_mem_entries : f ∈ entries ι → dual f ∈ entries ι := dual_mem_coefs fun f t => by
  have c : IsChar ⊤ f := let ⟨_, _, s, e⟩ := exists_of_twisted t; e ▸ s.isChar.twist _
  rw [← c.dual.sum_pieces, c.pieces_dual]
  refine multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun u m => ?_)
  obtain ⟨j, v, h, rfl⟩ := exists_motive c ⟨f, t, self_mem_translates⟩ m
  obtain ⟨w, -, pure⟩ := PureMotives.exists_weight h
  have := twist_mem (isMotive_dual h pure) (-j - w)
  rwa [← cycloPow_add, sub_add_cancel, show ⇑(cycloPow ι (-j)) = dual (cycloPow ι j) by ext; rw [dual, map_inv]; simp] at this

theorem power_mem (S : GaloisData ⊥ ℓ) (j : ℤ) : (fun σ => S.char ι (σ ^ j)) ∈ entries ι := by
  let ρ : GalQ →* _ := (S.hom ι).comp ((MonoidHom.id _).codRestrict _ mem_rational)
  have one (a b) : (ρ · a b) ∈ entries ι := by
    obtain ⟨x, m, e⟩ := entry_mem (ρ := S.hom ι) (Links.semisimple_map ι) a b
    exact ⟨S.char ι, ⟨0, IsSystem.twist (by simpa using S.isSystem ι) 0⟩, funext (fun σ => e ⟨σ, mem_rational σ⟩) ▸ S.char_hom ι ▸ translates_mono le_top m⟩
  have all (n : ℕ) (a b) : (fun σ => ρ (σ ^ n) a b) ∈ entries ι := by
    induction n generalizing b with
    | zero => exact (entries ι).algebraMap_mem (ρ 1 a b)
    | succ n ih => simpa only [pow_succ, map_mul, Matrix.mul_apply, Finset.sum_fn, Pi.mul_apply] using sum_mem (t := .univ) fun c _ => mul_mem (ih c) (one c b)
  have (n : ℕ) : (fun σ => S.char ι (σ ^ n)) ∈ entries ι := by
    convert sum_mem (t := .univ) fun a _ => all n a a
    rw [← S.char_hom, char_of_mem _ (mem_rational _), Finset.sum_apply]; rfl
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using this n
  · convert dual_mem_entries (this n); simp [dual]

variable [TopologicalSpace G] [IsTopologicalGroup G] (𝒢 : Lift G)

def Lift.image (u : GalQ → ℂ) : ℤ × C(G, ℂ) := Classical.epsilon fun y => 𝒢.Gives ⊤ u y.1 y.2 ∧ IsIrr ⊤ y.2

theorem image_spec [𝒢.Carries ι] (c : IsChar ⊤ f) (h : f ∈ entries ι) (m : u ∈ pieces ⊤ f) : 𝒢.Gives ⊤ u (𝒢.image u).1 (𝒢.image u).2 ∧ IsIrr ⊤ (𝒢.image u).2 := by
  obtain ⟨j, v, mot, rfl⟩ := exists_motive c h m
  obtain ⟨w, φ, g, i, -⟩ := 𝒢.exists_gives mot
  exact Classical.epsilon_spec (p := fun y : ℤ × C(G, ℂ) => 𝒢.Gives ⊤ _ y.1 y.2 ∧ IsIrr ⊤ y.2) ⟨(_, ⟨φ, g.2⟩), g.twist ι j, i⟩

theorem eq_sum_image [𝒢.Carries ι] (c : IsChar ⊤ f) (h : f ∈ entries ι) :
    ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ j : ℕ, f (𝒢.galois x.2 ^ j) = (((pieces ⊤ f).map 𝒢.image).map fun y => (radius x.1 y.1 : ℂ) ^ j * y.2 (x.2 ^ j)).sum :=
  ((eventually_all_finset (parts ⊤ f)).2 fun _ m => (image_spec 𝒢 c h (mem_parts.1 m)).1.eq).mono fun x e j => by
    rw [← congrFun c.sum_pieces, Pi.multiset_sum_apply, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun u m => e u (mem_parts.2 m) j)

variable [𝒢.IsDense]

theorem images_eq [𝒢.Carries ι] [𝒢.Carries ι'] (c : IsChar ⊤ f) (c' : IsChar ⊤ f') (h : f ∈ entries ι) (h' : f' ∈ entries ι')
    (e : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, f (𝒢.galois x.2) = f' (𝒢.galois x.2)) : (pieces ⊤ f).map 𝒢.image = (pieces ⊤ f').map 𝒢.image := by
  let Φ (s : Multiset (ℤ × C(G, ℂ))) := (s.map fun y => Finsupp.single y.1 y.2).sum
  have count (s) (i : ∀ y ∈ s, IsIrr ⊤ ⇑(Prod.snd y : C(G, ℂ))) (y : ℤ × C(G, ℂ)) : IsChar ⊤ ⇑(Φ s y.1) ∧ mult ⊤ (Φ s y.1) y.2 = s.count y := by
    induction s using Multiset.induction with
    | empty => exact ⟨.zero, by simp [Φ, mult]⟩
    | cons z s ih =>
      obtain ⟨i, rest⟩ := Multiset.forall_mem_cons.1 i
      obtain ⟨c, e⟩ := ih rest
      rw [show Φ (z ::ₘ s) = .single z.1 z.2 + Φ s by simp [Φ]]
      by_cases same : y.1 = z.1
      · simp [← same, i.isChar.add c, i.isChar.mult_add c, i.mult_eq, e, Multiset.count_cons, Prod.ext_iff, add_comm (ite ..)]
      · simp [same, c, e, Prod.ext_iff]
  have : Φ ((pieces ⊤ f).map 𝒢.image) = Φ ((pieces ⊤ f').map 𝒢.image) := 𝒢.graded_injective <| by
    filter_upwards [e, eq_sum_image 𝒢 c h, eq_sum_image 𝒢 c' h'] with x e a b
    simpa [Φ, map_multiset_sum] using (a 1).symm.trans (Eq.trans (by rwa [pow_one]) (b 1))
  ext y
  rw [← (count _ (Multiset.forall_mem_map_iff.2 fun _ m => (image_spec 𝒢 c h m).2) y).2, this,
    (count _ (Multiset.forall_mem_map_iff.2 fun _ m => (image_spec 𝒢 c' h' m).2) y).2]

theorem occurrences_cyclo [𝒢.Carries ι] (c : IsChar ⊤ f) (h : f ∈ entries ι) (j : ℤ) : occurrences f {cyclo ι ^ j} = ((pieces ⊤ f).map 𝒢.image).count (2 * j, 1) := by
  rw [occurrences_single c, mult, Multiset.count_map, Multiset.count_eq_card_filter_eq]
  refine congrArg _ (Multiset.filter_congr fun u m => ?_)
  have g := (image_spec 𝒢 c h m).1
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨a, b⟩ := (𝒢.gives_cyclo ι j).unique (cast (congrArg (𝒢.Gives ⊤ · _ _) e.symm) g)
    exact Prod.ext (b one_ne_zero) (DFunLike.coe_injective a)
  obtain ⟨i, v, mot, rfl⟩ := exists_motive c h m
  obtain ⟨w, φ, k, -⟩ := 𝒢.exists_gives mot
  rw [← e] at g
  obtain ⟨n, rfl⟩ := ((Lift.Gives.unit 𝒢 (H := ⊤) isOpen_univ).eq_iff k (.unit isOpen_univ) mot).1 (by simpa using (g.unique (k.twist ι i)).1)
  rw [← cycloPow_add, unit_top, mul_one] at g ⊢
  exact congrArg (cyclo ι ^ ·) (mul_left_cancel₀ two_ne_zero ((g.unique (𝒢.gives_cyclo ι _)).2 one_ne_zero))

include 𝒢 in
theorem independenceOfL [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι] : IndependenceOfEll := by
  intro ℓ ℓ' r r' _ _ ρ ρ' θ θ' h h' e ι ι'
  have tr {ℓ r} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) (ρ : GalQ →* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (σ) :
    ((ι.mapMatrix.toMonoidHom.comp ρ) σ).trace = ι (ρ σ).trace := (AddMonoidHom.map_trace ι _).symm
  have c {ℓ r} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) (ρ : GalQ →* Matrix (Fin r) (Fin r) ℚ_[ℓ]) : IsChar ⊤ fun σ => ι (ρ σ).trace :=
    funext (tr ι ρ) ▸ isChar_trace _
  have along {ℓ r} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) (ρ : GalQ → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (P σ) :
    ι (tensorTrace P ρ σ) = P.aeval fun j : ℤ => ι (ρ (σ ^ j)).trace := MvPolynomial.comp_aeval_apply _ ι.toRatAlgHom P
  have mem {ℓ r θ} [Fact (Nat.Prime ℓ)] (ι : ℚ_[ℓ] →+* ℂ) {ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]} (h : HasExponent ρ θ) (P) :
      (fun σ => ι (tensorTrace P ρ σ)) ∈ entries ι := by
    obtain ⟨S, e, -⟩ := h.exists_system
    simp only [along, ← e]
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C]; exact (entries ι).algebraMap_mem _
    | add P Q a b => simp only [map_add]; exact add_mem a b
    | mul_X P j a => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem a (power_mem S j)
  have m : (fun σ => ι (ρ σ).trace) ∈ entries ι := by simpa [tensorTrace] using mem ι h (.X 1)
  have m' : (fun σ => ι' (ρ' σ).trace) ∈ entries ι' := by simpa [tensorTrace] using mem ι' h' (.X 1)
  have same := images_eq 𝒢 (c ι ρ.1) (c ι' ρ'.1) m m' <| by
    filter_upwards [𝒢.large e, 𝒢.large h.unramified, 𝒢.large h'.unramified] with x ⟨_, e, σ, f, i⟩ u u'
    obtain ⟨a, e, e'⟩ := e σ f
    rw [ρ.1.eq_iff.2 (Motives.map_inertia ρ u.2.1 i), ρ'.1.eq_iff.2 (Motives.map_inertia ρ' u'.2.1 i)]
    simp [e, e']
  have powers : ∀ᶠ x in 𝒢.largePrimeFrobeniusFilter, ∀ j : ℤ, ι (ρ (𝒢.galois x.2 ^ j)).trace = ι' (ρ' (𝒢.galois x.2 ^ j)).trace := by
    filter_upwards [eq_sum_image 𝒢 (c ι ρ.1) m, eq_sum_image 𝒢 (c ι' ρ'.1) m'] with x a b j
    exact (tr ι ρ.1 _).symm.trans ((trace_zpow (fun j => by rw [tr, tr, a, b, same]) j).trans (tr ι' ρ'.1 _))
  have key {f f'} (c : IsChar ⊤ f) (c' : IsChar ⊤ f') (P) (e : ∀ σ, f σ = ι (tensorTrace P ρ σ)) (e' : ∀ σ, f' σ = ι' (tensorTrace P ρ' σ)) (j : ℤ) :
      occurrences f {cyclo ι ^ j} = occurrences f' {cyclo ι' ^ j} := by
    obtain rfl := funext e; obtain rfl := funext e'
    rw [occurrences_cyclo 𝒢 c (mem ι h P), occurrences_cyclo 𝒢 c' (mem ι' h' P),
      images_eq 𝒢 c c' (mem ι h P) (mem ι' h' P) (powers.mono fun x e => by simp only [along, e])]
  refine ⟨fun a b => ?_, fun W W' P j e e' => key (c ι W) (c ι' W') P (by simp [e]) (by simp [e']) j, fun i => ?_⟩
  · have pow {f : GalQ → ℂ} (c : IsChar ⊤ f) (a : ℕ) : IsChar ⊤ (f ^ a) := by
      cases a; exacts [by simpa using isChar_unit (H := (⊤ : Subgroup GalQ)) (K := ℂ), c.pow (Nat.succ_ne_zero _)]
    exact key ((pow (c ι ρ.1) a).mul (pow (c ι ρ.1).dual b) |> cast (by congr; ext; simp [dual]))
      ((pow (c ι' ρ'.1) a).mul (pow (c ι' ρ'.1).dual b) |> cast (by congr; ext; simp [dual])) (.X 1 ^ a * .X (-1) ^ b) (by simp [tensorTrace]) (by simp [tensorTrace])
  have one := congrArg Multiset.card same
  rw [Multiset.card_map, Multiset.card_map, ← funext (tr ι ρ.1), (isIrr_trace (ρ := ι.mapMatrix.toMonoidHom.comp ρ.1) i).pieces_eq] at one
  obtain ⟨u, e⟩ := Multiset.card_eq_one.1 one.symm
  refine irreducible_of_isIrr (ρ := ι'.mapMatrix.toMonoidHom.comp ρ'.1) ?_
  rw [funext (tr ι' ρ'.1), ← (c ι' ρ'.1).sum_pieces, e, Multiset.sum_singleton]
  exact isIrr_of_mem (e ▸ Multiset.mem_singleton_self u)

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/Functoriality.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences.Lift
open Systems Matrix
variable {G : Type} [Group G] [TopologicalSpace G] {𝒢 : Lift G} {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {f u v : GalQ → ℂ}
  {φ : G → ℂ} {w : ℤ} {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {g : G}

variable (𝒢) in
def real (H : Subgroup GalQ) (u : GalQ → ℂ) : G → ℂ := Classical.epsilon fun φ => ∃ w, 𝒢.Gives H u w φ

variable [𝒢.IsDense]

theorem Gives.real_eq (h : 𝒢.Gives H u w φ) : 𝒢.real H u = φ :=
  (Classical.epsilon_spec (p := fun φ => ∃ w, 𝒢.Gives H u w φ) ⟨φ, w, h⟩).elim fun _ k => (k.unique h).1

variable [IsTopologicalGroup G] [Calculus] [Weights]

theorem Matches.real_eq {U : Motive S ι} {n} {π : 𝒢.above k →ₜ* unitaryGroup (Fin n) ℂ} (h : 𝒢.Matches U.ρ π) :
    𝒢.real k.fixingSubgroup U.char = char (matrices π) := (PureMotives.exists_weight U.isMotive).elim fun _ p => (h.gives p.2).real_eq

variable (𝒢) [𝒢.Carries ι]

theorem gives_real (m : IsMotive ι H u) (pure : OfWeight u w) : 𝒢.Gives H u w (𝒢.real H u) := by
  obtain ⟨_, _, h, -, p, -⟩ := 𝒢.exists_gives m
  have := m.finiteIndex
  rwa [h.real_eq, pure.unique p m.isIrr]

theorem isIrr_real (m : IsMotive ι H u) : IsIrr (𝒢.pre H) (𝒢.real H u) := let ⟨_, _, h, i, _⟩ := 𝒢.exists_gives m; h.real_eq ▸ i

theorem continuous_real (m : IsMotive ι H u) : Continuous (𝒢.real H u) := let ⟨_, _, h, _⟩ := 𝒢.exists_gives m; h.real_eq ▸ h.2

theorem star_real (m : IsMotive ι H u) : star (𝒢.real H u) = dual (𝒢.real H u) := by
  obtain ⟨f, ⟨k, _, S, rfl, rfl⟩, m⟩ := m
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  obtain ⟨π, h, -⟩ := Carries.out (𝒢 := 𝒢) U
  ext g; rw [h.real_eq, Pi.star_apply, dual]
  by_cases m : g ∈ 𝒢.above k
  · rw [char_of_mem _ m, char_of_mem _ (inv_mem m), ← trace_conjTranspose]; exact congrArg (·.1.trace) (map_inv π ⟨g, m⟩).symm
  · rw [char_of_notMem _ m, char_of_notMem _ (mt inv_mem_iff.1 m), star_zero]

variable {𝒢} in
theorem Gives.pieces_eq (h : 𝒢.Gives H f w φ) (c : IsChar H f) (pure : OfWeight f w) (m : ∀ u ∈ pieces H f, IsMotive ι H u) :
    pieces (𝒢.pre H) φ = (pieces H f).map (𝒢.real H) := by
  have (s) (sub : s ⊆ pieces H f) : 𝒢.Gives H s.sum w (s.map (𝒢.real H)).sum := by
    induction s using Multiset.induction with
    | empty => exact ⟨.zero, continuous_const, by simp⟩
    | cons u s ih =>
      obtain ⟨i, sub⟩ := Multiset.cons_subset.1 sub
      have h := 𝒢.gives_real (m u i) (pure.of_mem c i)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ⟨h.1.add (ih sub).1, h.2.add (ih sub).2, (h.eq.and (ih sub).eq).mono fun x e j => by simp only [Pi.add_apply, e, mul_add]⟩
  rw [(h.unique (c.sum_pieces ▸ this _ (Multiset.Subset.refl _) :)).1, Characters.pieces_sum (Multiset.forall_mem_map_iff.2 fun u i => 𝒢.isIrr_real (m u i))]

theorem pieces_mul (m : IsMotive ι H u) (n : IsMotive ι H v) : pieces (𝒢.pre H) (𝒢.real H u * 𝒢.real H v) = (pieces H (u * v)).map (𝒢.real H) :=
  let ⟨_, _, p⟩ := PureMotives.exists_weight m; let ⟨_, _, q⟩ := PureMotives.exists_weight n
  ((𝒢.gives_real m p).mul (𝒢.gives_real n q)).pieces_eq (m.isChar.mul n.isChar) (p.mul q) fun _ => m.of_mul n

theorem pieces_restrict (m : IsMotive ι ⊤ u) (o : IsOpen (H : Set GalQ)) :
    pieces (𝒢.pre H) (unit (𝒢.pre H) * 𝒢.real ⊤ u) = (pieces H (unit H * u)).map (𝒢.real H) := let ⟨_, _, p⟩ := PureMotives.exists_weight m
  ((𝒢.gives_real m p).restrict o).pieces_eq (m.isChar.restrict le_top) p.restrict fun _ => m.of_restrict le_top o

theorem pieces_induce (m : IsMotive ι H u) : pieces ⊤ (induce (𝒢.pre H) ⊤ (𝒢.real H u)) = (pieces ⊤ (induce H ⊤ u)).map (𝒢.real ⊤) :=
  let ⟨_, _, p⟩ := PureMotives.exists_weight m; have := m.finiteIndex
  ((𝒢.gives_real m p).induce m.isChar).pieces_eq (m.isChar.induce le_top) p.induce fun _ => m.of_induce le_top

theorem real_twist (m : IsMotive ι H u) (j) : 𝒢.real H (cycloPow ι j * u) = 𝒢.real H u :=
  let ⟨_, _, p⟩ := PureMotives.exists_weight m; ((𝒢.gives_real m p).twist ι j).real_eq

theorem real_dual (m : IsMotive ι H u) {j} (n : IsMotive ι H (cycloPow ι j * dual u)) : 𝒢.real H (cycloPow ι j * dual u) = dual (𝒢.real H u) := by
  have : unit (𝒢.pre H) ∈ pieces (𝒢.pre H) (𝒢.real H (cycloPow ι j * dual u) * dual (dual (𝒢.real H u))) := by
    rw [dual_dual, 𝒢.pieces_mul n m, mul_assoc, (m.isChar.dual.mul m.isChar).pieces_twist, ← (Gives.unit 𝒢 m.isOpen).real_eq,
      ← 𝒢.real_twist (ι := ι) (.unit m.isOpen) j, mul_comm _ u]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (mult_pos.1 (by simp [m.isIrr.mult_mul_dual m.isIrr])))
  rw [← mult_pos, (𝒢.isIrr_real n).mult_mul_dual (𝒢.isIrr_real m).dual] at this
  exact (of_not_not fun n => by simp only [n, ite_false, lt_irrefl] at this : dual _ = _).symm

variable (ι) in
def null : Subgroup G := ⨅ (u) (_ : IsMotive ι ⊤ u), kernel (𝒢.real ⊤ u)

omit [𝒢.IsDense] [IsTopologicalGroup G] [Calculus] [Weights] [𝒢.Carries ι] in
theorem mem_null : g ∈ 𝒢.null ι ↔ ∀ u, IsMotive ι ⊤ u → g ∈ kernel (𝒢.real ⊤ u) := by simp [null]

instance : (𝒢.null ι).Normal := ⟨fun g h x => 𝒢.mem_null.2 fun u m => by
  simpa using conj_mem_kernel (𝒢.isIrr_real m).isChar.mem_classes (𝒢.mem_null.1 h u m) x⁻¹ trivial⟩

theorem isClosed_null : IsClosed (𝒢.null ι : Set G) := by
  simp only [null, Subgroup.coe_iInf]
  refine isClosed_iInter fun u => isClosed_iInter fun m => ?_
  have c := 𝒢.continuous_real m
  exact (congrArg IsClosed (Set.ofPred_forall _)).mpr (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)

theorem null_le_induce (m : IsMotive ι H u) : 𝒢.null ι ≤ kernel (induce (𝒢.pre H) ⊤ (𝒢.real H u)) := fun g h x => by
  have := m.finiteIndex
  rw [← ((𝒢.isIrr_real m).isChar.induce le_top).sum_pieces, 𝒢.pieces_induce m]
  simp only [Pi.multiset_sum_apply, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun v i => 𝒢.mem_null.1 h v (m.of_induce le_top i) x)

theorem galois_null (h : g ∈ 𝒢.null ι) : 𝒢.galois g = 1 := by_contra fun ne => by
  obtain ⟨E, _, _, sub⟩ := Motives.GalQ.exists_field (compl_singleton_mem_nhds (Ne.symm ne))
  have o := E.fixingSubgroup_isOpen
  have : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois E).2 ‹_›
  have := 𝒢.null_le_induce (.unit o) h 1
  rw [(Gives.unit 𝒢 o).real_eq, induce_unit, one_mul, Pi.smul_apply, Pi.smul_apply, unit_of_notMem (σ := g) (H := 𝒢.pre _) fun m => sub m rfl, unit_of_mem (one_mem _)] at this
  exact relIndex_ne_zero (𝒢.pre E.fixingSubgroup) ⊤ (by simpa using this.symm)

theorem null_le (m : IsMotive ι H u) : 𝒢.null ι ≤ kernel (𝒢.real H u) := fun g h => by
  have := m.finiteIndex
  have i := 𝒢.isIrr_real m
  refine ((i.isChar.induce le_top).restrict le_top).kernel_le_of_mem (i.mem_restrict_induce le_top) fun x => ?_
  classical simp [𝒢.null_le_induce m h x, unit_apply, 𝒢.galois_null h]

end GaussianFoundations.SlidingFunctions.Consequences.Lift
end
end

