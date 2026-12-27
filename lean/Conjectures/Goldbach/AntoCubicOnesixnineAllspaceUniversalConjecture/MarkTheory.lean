import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.Separation
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FourierTools
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.LeafDichotomy
import Mathlib
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.LocalWave

section

/-! Finite marks over the dual torus. The coefficients are normalized by the
total mass of the sampling probability, then multiplied by the group order.
In particular the same definition makes sense on finite empirical measures
and on their weak limits. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace Cubic169.Fejer.Marked
open Rank

variable {H : Type} [CommGroup H] {t : ℝ} (r : Root t) (q : Expo →* H)

def op (g : Expo) (y : H × Torus) : H × Torus :=
  (q g * y.1,r.frame.model.op g y.2)

lemma op_mul (g g' : Expo) (y : H × Torus) :
    op r q (g*g') y = op r q g (op r q g' y) := by
  simp only [op,map_mul,mul_assoc,Model.op_mul]

def scale (M : ℕ) (y : H × Torus) : Torus := M • y.2

lemma scale_op (M : ℕ) (g : Expo) (y : H × Torus) :
    scale M (op r q g y) = r.frame.model.op g (scale M y) := (r.op_nsmul g M y.2).symm

def part (h : H) : Set (H × Torus) := {y | y.1 = h}

def light (z : Triple) (h : H) : H × Torus → ℂ :=
  (part h).indicator fun y => chi y.2 z

omit [CommGroup H] in
lemma light_eq (z : Triple) (h : H) (y : H × Torus) [Decidable (y.1 = h)] :
    light z h y = if y.1 = h then chi y.2 z else 0 := by
  by_cases he : y.1 = h
  · rw [ite_eq_left he]
    exact Set.indicator_of_mem he _
  · rw [ite_eq_right he]
    exact Set.indicator_of_notMem he _

omit [CommGroup H] in
lemma light_bound (z : Triple) (h : H) (y : H × Torus) : ‖light z h y‖ ≤ 1 := by
  classical
  rw [light_eq]
  split <;> simp [chi_norm]

variable [TopologicalSpace H] [DiscreteTopology H]

lemma op_cont (g : Expo) : Continuous (op r q g) :=
  ((show Continuous (fun h : H => q g * h) from continuous_of_discreteTopology).comp
    continuous_fst).prodMk ((r.frame.model.op g).continuous.comp continuous_snd)

omit [CommGroup H] [DiscreteTopology H] in
lemma scale_cont (M : ℕ) : Continuous (scale (H := H) M) := continuous_snd.const_smul M

omit [CommGroup H] in
lemma part_clopen (h : H) : IsClopen (part h) := by
  have hs : IsClopen ({h} : Set H) :=
    ⟨isClosed_discrete _,isOpen_discrete _⟩
  exact hs.preimage continuous_fst

omit [CommGroup H] in
lemma light_cont (z : Triple) (h : H) : Continuous (light z h) :=
  (part_clopen h).continuous_indicator ((continuous_chi z).comp continuous_snd)

variable [MeasurableSpace H] [BorelSpace H] [Fintype H]

omit [CommGroup H] [Fintype H] in
lemma part_meas (h : H) : MeasurableSet (part h) := (part_clopen h).isOpen.measurableSet

omit [CommGroup H] in
lemma light_int (z : Triple) (h : H) (μ : Measure (H × Torus)) [IsFiniteMeasure μ] :
    Integrable (light z h) μ :=
  (light_cont z h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def coeff (z : Triple) (μ : Measure (H × Torus)) (h : H) : ℂ :=
  (Fintype.card H : ℂ) * ∫ y, light z h y ∂μ

omit [CommGroup H] in
lemma coeff_part (z : Triple) (μ : Measure (H × Torus)) (h : H) :
    coeff z μ h = (Fintype.card H : ℂ) * ∫ y in part h, chi y.2 z ∂μ := by
  rw [coeff,light,integral_indicator (part_meas h)]

omit [CommGroup H] in
lemma coeff_cont (z : Triple) :
    Continuous (fun μ : ProbabilityMeasure (H × Torus) => coeff z (μ : Measure (H × Torus))) := by
  apply continuous_pi
  intro h
  apply continuous_const.mul
  let f := light z h
  let fr : C(H × Torus, ℝ) := ⟨fun y => (f y).re,Complex.continuous_re.comp (light_cont z h)⟩
  let fi : C(H × Torus, ℝ) := ⟨fun y => (f y).im,Complex.continuous_im.comp (light_cont z h)⟩
  have hr := ProbabilityMeasure.continuous_integral_continuousMap fr
  have hi := ProbabilityMeasure.continuous_integral_continuousMap fi
  apply ((Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul (continuous_const (y := Complex.I)))).congr
  intro μ
  have hf : Integrable f (μ : Measure (H × Torus)) := light_int _ _ _
  have er : (∫ y, fr y ∂μ) = (∫ y, f y ∂μ).re := integral_re hf
  have ei : (∫ y, fi y ∂μ) = (∫ y, f y ∂μ).im := integral_im hf
  change (↑(∫ y, fr y ∂μ) + ↑(∫ y, fi y ∂μ) * Complex.I : ℂ) = (∫ y, f y ∂μ)
  rw [er,ei,Complex.re_add_im]

def Invariant (μ : Measure (H × Torus)) : Prop :=
  ∀ g, MeasurePreserving (op r q g) μ μ

def family : Set (ProbabilityMeasure (H × Torus)) := {μ | Invariant r q μ}

omit [Fintype H] in
lemma family_closed : IsClosed (family r q) := by
  let A : Expo → Set (ProbabilityMeasure (H × Torus)) :=
    fun g => {μ | μ.map (op r q g) = μ}
  have he : family r q = ⋂ g, A g := by
    ext μ
    rw [Set.mem_iInter]
    exact ⟨fun h g => ProbabilityMeasure.toMeasure_injective (h g).map_eq,
      fun h g => ⟨(op_cont r q g).measurable,congrArg ProbabilityMeasure.toMeasure (h g)⟩⟩
  rw [he]
  exact isClosed_iInter fun g =>
    isClosed_eq (ProbabilityMeasure.continuous_map (op_cont r q g)) continuous_id

lemma family_compact : CompactSpace (family r q) :=
  isCompact_iff_compactSpace.mp (family_closed r q).isCompact

def proj (M : ℕ) (y : family r q) : ProbabilityMeasure Torus :=
  y.val.map (scale M)

omit [DiscreteTopology H] [Fintype H] in
lemma proj_cont (M : ℕ) : Continuous (proj r q M) :=
  (ProbabilityMeasure.continuous_map (scale_cont M)).comp continuous_subtype_val

omit [DiscreteTopology H] [Fintype H] in
lemma proj_inv (M : ℕ) (y : family r q) : r.frame.model.Invariant (proj r q M y) := by
  intro g
  have hM := (scale_cont (H := H) M).measurable
  have hg := (r.frame.model.op g).continuous.measurable
  have he : r.frame.model.op g ∘ scale (H := H) M = scale M ∘ op r q g :=
    funext fun x => (scale_op r q M g x).symm
  refine ⟨hg,?_⟩
  rw [proj,ProbabilityMeasure.toMeasure_map,Measure.map_map hg hM,he,
    ← Measure.map_map hM (y.property g).measurable,(y.property g).map_eq]

def values (z : Triple) (y : family r q) : H → ℂ := coeff z y.val.toMeasure

lemma values_cont (z : Triple) : Continuous (values r q z) :=
  (coeff_cont z).comp continuous_subtype_val

omit [CommGroup H] in
lemma coeff_mix (z : Triple) (μ ν : Measure (H × Torus)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coeff z (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) =
      a • coeff z μ + b • coeff z ν := by
  funext h
  have hm := (light_int z h μ).smul_measure (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
  have hn := (light_int z h ν).smul_measure (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top
  simp only [coeff,integral_add_measure hm hn,integral_smul_measure,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  ring

lemma compatible (M : ℕ) (z : Triple) {L : (H → ℂ) → ℝ}
    (hl : ∀ x y : H → ℂ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      L (a • x + b • y) = a * L x + b * L y) :
    Compatible (proj r q M) (fun y => L (values r q z y)) := by
  intro x y a b ha hb hab
  let ν := ENNReal.ofReal a • x.val.toMeasure + ENNReal.ofReal b • y.val.toMeasure
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp only [ν,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
  let w : family r q := ⟨⟨ν,hν⟩, fun g => ((x.property g).smul_measure _).add_measure
    ((y.property g).smul_measure _)⟩
  refine ⟨w,?_,?_⟩
  · change L (coeff z ν) = a * L (coeff z x.val.toMeasure) + b * L (coeff z y.val.toMeasure)
    rw [show coeff z ν = _ from coeff_mix z _ _ ha hb,hl _ _ a b ha hb hab]
  · have hm := (scale_cont (H := H) M).measurable
    change ν.map (scale M) = _ • x.val.toMeasure.map (scale M) + _ • y.val.toMeasure.map (scale M)
    unfold ν
    rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,Measure.map_smul _ hm.aemeasurable]

end Cubic169.Fejer.Marked

end
end

section

/-! The detector only needs a continuous cost with affine lower supports on
the coefficient vectors that actually arise. A coupled vector supplies a
common mass and a joint law of seven phases for each allowed cycle. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Cubic169.Fejer.Marked
open Rank

variable {H : Type} [CommGroup H] {t : ℝ} (r : Root t) (q : Expo →* H)

structure Coupled (b : H → ℂ) (d : ℝ) : Prop where
  pos : 0 ≤ d
  le : d ≤ 1
  bound : ∀ h, ‖b h‖ ≤ d
  cycle : ∀ u v w : H, ∃ κ : Measure (Fin 7 → ℂ), IsFiniteMeasure κ ∧
    κ.real Set.univ = d ∧
    (∀ᵐ p ∂κ, (∀ i, ‖p i‖ = 1) ∧ ∏ i, p i = 1) ∧
    (∀ i, Integrable (fun p => p i) κ) ∧
    ∀ i, (∫ p, p i ∂κ) = b (![u,v,q turn*u,w,q (flip*grow)*u,q flip*v,q flip*w] i)

structure Cost (c : (H → ℂ) → ℝ) : Prop where
  cont : Continuous c
  bound : ∀ b d, Coupled q b d → c b ≤ d
  support : ∀ b d, Coupled q b d → ∀ ε : ℝ, 0 < ε →
    ∃ L : (H → ℂ) → ℝ, Continuous L ∧
      (∀ x y : H → ℂ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
        L (a • x + b • y) = a * L x + b * L y) ∧
      (∀ b' d', Coupled q b' d' → L b' ≤ c b') ∧ c b < L b + ε

variable [Fintype H] [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]

structure Ready (M : ℕ) (z : Triple) (c : (H → ℂ) → ℝ) (ε : ℝ) : Prop where
  hh : Continuous (fun y => c (values r q z y))
  hle : ∀ y, c (values r q z y) ≤ 1
  hl : ∀ y, ∀ {A : Type} [Fintype A] {P : Torus → A}, Rank.Label P →
    lowComponent (proj r q M y) (r.frame.model.op grow) P (c (values r q z y))
  hsup : ∀ y, ∃ f : family r q → ℝ, Continuous f ∧ Compatible (proj r q M) f ∧
    (∀ y', f y' ≤ c (values r q z y')) ∧ c (values r q z y) < f y + ε

def Defect (M : ℕ) (z : Triple) : Prop :=
  ∀ y, ∃ d, Coupled q (values r q z y) d ∧
    ∀ {A : Type} [Fintype A] {P : Torus → A}, Rank.Label P →
      lowComponent (proj r q M y) (r.frame.model.op grow) P d

theorem ready_of_defect {M : ℕ} {z : Triple} (hd : Defect r q M z)
    {c : (H → ℂ) → ℝ} (hc : Cost q c) {ε : ℝ} (hε : 0 < ε) : Ready r q M z c ε := by
  refine ⟨hc.cont.comp (values_cont r q z),?_,?_,?_⟩
  · intro y
    obtain ⟨d,hb,_⟩ := hd y
    exact (hc.bound _ d hb).trans hb.le
  · intro y A hA P hP hpos
    obtain ⟨d,hb,h⟩ := hd y
    have hle := hc.bound _ d hb
    obtain ⟨ν,hν,hg,hzero,hdom⟩ := h hP (hpos.trans_le hle)
    refine ⟨ν,hν,hg,hzero,fun s hs => ?_⟩
    exact (mul_le_mul_of_nonneg_right hle measureReal_nonneg).trans (hdom s hs)
  · intro y
    obtain ⟨d,hb,_⟩ := hd y
    obtain ⟨L,hc',ha,hle,he⟩ := hc.support _ d hb ε hε
    refine ⟨fun v => L (values r q z v),hc'.comp (values_cont r q z),compatible r q M z ha,?_,he⟩
    intro v
    obtain ⟨d',hb',_⟩ := hd v
    exact hle _ d' hb'

end Cubic169.Fejer.Marked

end
end

section

/-! The uniform mark marginal, and equivariance of restriction above an
almost invariant subset of the dilated torus. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Function

namespace Cubic169.Fejer.Marked
open Rank

variable {H : Type} [CommGroup H] {t : ℝ} (r : Root t) (q : Expo →* H)
  [Fintype H] [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]

lemma family_nonempty : Nonempty (family r q) := by
  let m := Measure.sum (fun k : H => Measure.dirac (k,(0 : Torus)))
  have hm : m Set.univ = (Fintype.card H : ℝ≥0∞) := by
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp
  have h0 : (Fintype.card H : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  let ν := (Fintype.card H : ℝ≥0∞)⁻¹ • m
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [smul_apply,smul_eq_mul,hm]
    exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)
  have hinv : Invariant r q m := by
    intro g
    have he : r.frame.model.op g 0 = 0 := by
      simpa only [mul_zero,map_zero] using (r.frame.model.equiv g 0).symm
    have hg := (op_cont r q g).measurable
    refine ⟨hg,?_⟩
    unfold m
    rw [Measure.map_sum hg.aemeasurable]
    ext s hs
    simp only [Measure.sum_apply _ hs,tsum_fintype,Measure.map_dirac,op,he]
    exact Equiv.sum_comp (Equiv.mulLeft (q g)) fun k => Measure.dirac (k,(0 : Torus)) s
  exact ⟨⟨⟨ν,hν⟩,fun g => (hinv g).smul_measure _⟩⟩

omit [Fintype H] [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma preimage_part (g : Expo) (h : H) : op r q g ⁻¹' part (q g * h) = part h := by
  ext y
  exact mul_left_cancel_iff

variable {r q} {μ : Measure (H × Torus)}

omit [Fintype H] in
lemma Invariant.part_map (hμ : Invariant r q μ) (g : Expo) (h : H) :
    MeasurePreserving (op r q g) (μ.restrict (Marked.part h))
      (μ.restrict (Marked.part (q g * h))) := by
  have hu := (hμ g).restrict_preimage (part_meas (q g * h))
  rwa [preimage_part] at hu

lemma Invariant.part_mass (hμ : Invariant r q μ) [IsFiniteMeasure μ]
    (hq : Function.Surjective q) (h : H) :
    (Fintype.card H : ℝ) * μ.real (part h) = μ.real Set.univ := by
  have he (k : H) : μ.real (part k) = μ.real (part h) := by
    obtain ⟨g,hg⟩ := hq (k / h)
    have hkg : q g * h = k := by rw [hg,div_mul_cancel]
    have hp := (hμ g).measure_preimage (part_meas (q g * h)).nullMeasurableSet
    rw [preimage_part,hkg] at hp
    exact congrArg ENNReal.toReal hp.symm
  have hv : ⋃ k : H, part k = Set.univ := Set.eq_univ_of_forall fun y =>
    Set.mem_iUnion.mpr ⟨y.1,rfl⟩
  have hd : Pairwise (Disjoint on (part (H := H))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  rw [← hv,measureReal_iUnion_fintype hd part_meas]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def fiber (μ : Measure (H × Torus)) (h : H) : Measure (H × Torus) :=
  (Fintype.card H : ℝ≥0∞) • μ.restrict (part h)

omit [DiscreteTopology H] [TopologicalSpace H] [BorelSpace H] [CommGroup H] in
lemma fiber_finite (μ : Measure (H × Torus)) [IsFiniteMeasure μ] (h : H) :
    IsFiniteMeasure (fiber μ h) := by
  constructor
  rw [fiber,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)

lemma Invariant.fiber_map (hμ : Invariant r q μ) (g : Expo) (h : H) :
    MeasurePreserving (op r q g) (fiber μ h) (fiber μ (q g * h)) :=
  (hμ.part_map g h).smul_measure _

lemma Invariant.fiber_mass (hμ : Invariant r q μ) [IsFiniteMeasure μ]
    (hq : Function.Surjective q) (h : H) :
    (fiber μ h).real Set.univ = μ.real Set.univ := by
  rw [fiber,Measure.real,smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  exact hμ.part_mass hq h

omit [CommGroup H] in
lemma fiber_coeff (z : Triple) (μ : Measure (H × Torus)) (h : H) :
    (∫ y, chi y.2 z ∂fiber μ h) = coeff z μ h := by
  rw [coeff_part,fiber,integral_smul_measure,ENNReal.toReal_natCast,Complex.real_smul,
    Complex.ofReal_natCast]

lemma Invariant.coeff_bound (hμ : Invariant r q μ) [IsFiniteMeasure μ]
    (hq : Function.Surjective q) (z : Triple) (h : H) : ‖coeff z μ h‖ ≤ μ.real Set.univ := by
  have := fiber_finite μ h
  rw [← fiber_coeff]
  have hb : ∀ᵐ y ∂fiber μ h, ‖chi y.2 z‖ ≤ 1 := Eventually.of_forall fun _ => (chi_norm _ _).le
  exact (norm_integral_le_of_norm_le_const hb).trans (by rw [one_mul,hμ.fiber_mass hq])

def above (M : ℕ) (E : Set Torus) (μ : Measure (H × Torus)) : Measure (H × Torus) :=
  μ.restrict (scale M ⁻¹' E)

omit [CommGroup H] [Fintype H] [TopologicalSpace H] [DiscreteTopology H] [BorelSpace H] in
lemma above_finite (M : ℕ) (E : Set Torus) (μ : Measure (H × Torus)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (above M E μ) := by unfold above; infer_instance

omit [Fintype H] [DiscreteTopology H] in
lemma above_inv (M : ℕ) (y : family r q) {E : Set Torus} (he : MeasurableSet E)
    (hs : ∀ g, r.frame.model.op g ⁻¹' E =ᵐ[(proj r q M y).toMeasure] E) :
    Invariant r q (above M E y.val.toMeasure) := by
  intro g
  have hM := (scale_cont (H := H) M).measurable
  have hpre : op r q g ⁻¹' (scale M ⁻¹' E) =ᵐ[y.val.toMeasure] scale M ⁻¹' E := by
    have hsg : r.frame.model.op g ⁻¹' E =ᵐ[y.val.toMeasure.map (scale M)] E := hs g
    filter_upwards [ae_of_ae_map hM.aemeasurable hsg] with x hx
    change scale M (op r q g x) ∈ E ↔ _
    rw [scale_op]
    exact hx
  have hh := (y.property g).restrict_preimage (hM he)
  rwa [Measure.restrict_congr_set hpre] at hh

omit [Fintype H] [DiscreteTopology H] in
lemma above_map (M : ℕ) (y : family r q) {E : Set Torus} (he : MeasurableSet E) :
    (above M E y.val.toMeasure).map (scale M) = (proj r q M y).toMeasure.restrict E :=
  (Measure.restrict_map (scale_cont M).measurable he).symm

end Cubic169.Fejer.Marked

end
end

section

/-! Coupling three equal-mass marginal measures. The same sample is used for
all unit translates of a given step. Distinct base steps need not have distinct
marks. No division by the common mass is made in the zero-mass case. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Cubic169.Fejer.Marked
open Rank

lemma triple_join {Z : Type} [MeasurableSpace Z] (μ ν ξ : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (hν : ν.real Set.univ = μ.real Set.univ) (hξ : ξ.real Set.univ = μ.real Set.univ) :
    ∃ κ : Measure (Z × Z × Z), IsFiniteMeasure κ ∧ κ.real Set.univ = μ.real Set.univ ∧
      MeasurePreserving Prod.fst κ μ ∧ MeasurePreserving (Prod.fst ∘ Prod.snd) κ ν ∧
      MeasurePreserving (Prod.snd ∘ Prod.snd) κ ξ := by
  let d := μ Set.univ
  have hn : ν Set.univ = d :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hν
  have hx : ξ Set.univ = d :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hξ
  by_cases hd : d = 0
  · have hm0 := Measure.measure_univ_eq_zero.mp (show μ Set.univ = 0 from hd)
    have hn0 := Measure.measure_univ_eq_zero.mp (hn.trans hd)
    have hx0 := Measure.measure_univ_eq_zero.mp (hx.trans hd)
    rw [hm0,hn0,hx0]
    exact ⟨0,inferInstance,by simp,⟨measurable_fst,Measure.map_zero _⟩,
      ⟨measurable_fst.comp measurable_snd,Measure.map_zero _⟩,
      ⟨measurable_snd.comp measurable_snd,Measure.map_zero _⟩⟩
  have hd' : d ≠ ∞ := measure_ne_top μ _
  have hp (ρ : Measure Z) (hρ : ρ Set.univ = d) : IsProbabilityMeasure (d⁻¹ • ρ) := by
    constructor
    rw [smul_apply,smul_eq_mul,hρ,ENNReal.inv_mul_cancel hd hd']
  let a := d⁻¹ • μ
  let b := d⁻¹ • ν
  let c := d⁻¹ • ξ
  have ha : IsProbabilityMeasure a := hp μ rfl
  have hb : IsProbabilityMeasure b := hp ν hn
  have hc : IsProbabilityMeasure c := hp ξ hx
  let ρ := a.prod (b.prod c)
  have hρ : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hmass : (d • ρ) Set.univ = μ Set.univ := by rw [smul_apply,measure_univ,smul_eq_mul,mul_one]
  refine ⟨d • ρ,⟨by rw [hmass]; exact measure_lt_top _ _⟩,congrArg ENNReal.toReal hmass,?_,?_,?_⟩
  · have he : MeasurePreserving Prod.fst ρ a := measurePreserving_fst
    simpa only [a,smul_smul,ENNReal.mul_inv_cancel hd hd',one_smul] using he.smul_measure d
  · have he : MeasurePreserving (Prod.fst ∘ Prod.snd) ρ b :=
      measurePreserving_fst.comp measurePreserving_snd
    simpa only [b,smul_smul,ENNReal.mul_inv_cancel hd hd',one_smul] using he.smul_measure d
  · have he : MeasurePreserving (Prod.snd ∘ Prod.snd) ρ c :=
      measurePreserving_snd.comp measurePreserving_snd
    simpa only [c,smul_smul,ENNReal.mul_inv_cancel hd hd',one_smul] using he.smul_measure d

variable {H : Type} [CommGroup H] {t : ℝ} (r : Root t) (q : Expo →* H)

abbrev Samples (H : Type) := (H × Torus) × (H × Torus) × (H × Torus)

def steps (y : Samples H) : Fin 7 → H × Torus :=
  ![y.1,y.2.1,op r q turn y.1,y.2.2,op r q (flip*grow) y.1,
    op r q flip y.2.1,op r q flip y.2.2]

def phases (z : Triple) (y : Samples H) (i : Fin 7) := chi (steps r q y i).2 z

lemma act_grow (z : Triple) : act grow z = z + act turn z := by
  rw [act_apply,unitVec_grow,act_apply,unitVec_turn]
  ext <;> simp [prod] <;> ring

lemma act_flip (z : Triple) : act flip z = -z := by
  simpa only [mul_one,act_one] using act_neg 1 z

lemma phases_closed (z : Triple) (y : Samples H) : ∏ i, phases r q z y i = 1 := by
  rw [Fin.prod_univ_seven]
  change chi y.1.2 z * chi y.2.1.2 z * chi (r.frame.model.op turn y.1.2) z *
    chi y.2.2.2 z * chi (r.frame.model.op (flip*grow) y.1.2) z *
    chi (r.frame.model.op flip y.2.1.2) z * chi (r.frame.model.op flip y.2.2.2) z = _
  simp only [r.chi_act,act_neg,act_flip,act_grow]
  have hx (x : Torus) (v : Triple) : chi x v * chi x (-v) = 1 := by
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  calc
    _ = (chi y.1.2 (z + act turn z) * chi y.1.2 (-(z + act turn z))) *
      (chi y.2.1.2 z * chi y.2.1.2 (-z)) * (chi y.2.2.2 z * chi y.2.2.2 (-z)) := by
      rw [AddChar.map_add_eq_mul]
      ring
    _ = 1 := by rw [hx,hx,hx,one_mul,one_mul]

variable [TopologicalSpace H] [DiscreteTopology H]

lemma steps_cont (i : Fin 7) : Continuous (fun y => steps r q y i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact (op_cont r q turn).comp continuous_fst
  · exact continuous_snd.comp continuous_snd
  · exact (op_cont r q (flip*grow)).comp continuous_fst
  · exact (op_cont r q flip).comp (continuous_fst.comp continuous_snd)
  · exact (op_cont r q flip).comp (continuous_snd.comp continuous_snd)

lemma phases_cont (z : Triple) : Continuous (phases r q z) :=
  continuous_pi fun i => (continuous_chi z).comp (continuous_snd.comp (steps_cont r q i))

variable {r q} [Fintype H] [MeasurableSpace H] [BorelSpace H] {μ : Measure (H × Torus)}

lemma Invariant.margins (hμ : Invariant r q μ) [IsFiniteMeasure μ]
    (hq : Function.Surjective q) (u v w : H) :
    ∃ ρ : Measure (Samples H), IsFiniteMeasure ρ ∧ ρ.real Set.univ = μ.real Set.univ ∧
      ∀ i, MeasurePreserving (fun y => steps r q y i) ρ
        (fiber μ (![u,v,q turn*u,w,q (flip*grow)*u,q flip*v,q flip*w] i)) := by
  have := fiber_finite μ u
  have := fiber_finite μ v
  have := fiber_finite μ w
  have hu := hμ.fiber_mass hq u
  obtain ⟨ρ,hρ,hm,h1,h2,h3⟩ := triple_join (fiber μ u) (fiber μ v) (fiber μ w)
    ((hμ.fiber_mass hq v).trans hu.symm) ((hμ.fiber_mass hq w).trans hu.symm)
  refine ⟨ρ,hρ,hm.trans hu,fun i => ?_⟩
  fin_cases i
  · exact h1
  · exact h2
  · exact (hμ.fiber_map turn u).comp h1
  · exact h3
  · exact (hμ.fiber_map (flip*grow) u).comp h1
  · exact (hμ.fiber_map flip v).comp h2
  · exact (hμ.fiber_map flip w).comp h3

theorem Invariant.coupled (hμ : Invariant r q μ) [IsFiniteMeasure μ]
    (hq : Function.Surjective q) (hm : μ.real Set.univ ≤ 1) (z : Triple) :
    Coupled q (coeff z μ) (μ.real Set.univ) := by
  refine ⟨measureReal_nonneg,hm,hμ.coeff_bound hq z,fun u v w => ?_⟩
  obtain ⟨ρ,hρ,hρm,hπ⟩ := hμ.margins hq u v w
  let f := phases r q z
  have hf : Continuous f := phases_cont r q z
  have hf' : Measurable f := Measurable.of_eval fun i =>
    (continuous_chi z).measurable.comp (measurable_snd.comp (hπ i).measurable)
  let κ := ρ.map f
  have hκ : IsFiniteMeasure κ := by unfold κ; infer_instance
  have hae : ∀ᵐ p ∂κ, (∀ i, ‖p i‖ = 1) ∧ ∏ i, p i = 1 := by
    have hr : MeasurableSet (Set.range f) := (isCompact_range hf).isClosed.measurableSet
    filter_upwards [ae_map_mem_range hr hf'.aemeasurable] with p hp
    obtain ⟨y,rfl⟩ := hp
    exact ⟨fun _ => chi_norm _ _,phases_closed r q z y⟩
  refine ⟨κ,hκ,?_,hae,?_,?_⟩
  · unfold κ
    rw [Measure.real,Measure.map_apply hf' MeasurableSet.univ,Set.preimage_univ]
    exact hρm
  · intro i
    exact (integrable_const (1 : ℝ)).mono' (continuous_apply i).aestronglyMeasurable
      (hae.mono fun _ hp => (hp.1 i).le)
  · intro i
    unfold κ
    rw [integral_map hf'.aemeasurable (continuous_apply i).aestronglyMeasurable,
      ← fiber_coeff]
    let g := fun y : H × Torus => chi y.2 z
    have hg : Continuous g := (continuous_chi z).comp continuous_snd
    have he := integral_map (μ := ρ) (hπ i).measurable.aemeasurable hg.aestronglyMeasurable
    rw [(hπ i).map_eq] at he
    exact he.symm

end Cubic169.Fejer.Marked

end
end

section

/-! A finite Bessel estimate and its consequence for a common correlation
along infinitely many mutually orthogonal characters. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace Cubic169.Fejer.Marked

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
  [OpensMeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]

lemma variance_bound (hm : μ.real Set.univ ≤ 1) {f : Z → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have hg : Integrable (fun x => f x ^ 2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hh := hfi.const_mul (2*a)
  have he : 0 ≤ ∫ x, f x ^ 2 - 2*a * f x + a^2 ∂μ :=
    integral_nonneg fun x => by dsimp; nlinarith [sq_nonneg (f x - a)]
  have hdiff : Integrable (fun x => f x ^ 2 - 2*a * f x) μ := hg.sub hh
  rw [integral_add hdiff (integrable_const _),integral_sub hg hh,
    integral_const_mul,integral_const,smul_eq_mul] at he
  have hl := mul_le_mul_of_nonneg_right hm (sq_nonneg a)
  change a^2 ≤ _
  change 0 ≤ _ - 2*a*a + _ at he
  linarith

lemma square_sum (u : ℕ → Z → ℂ) (hc : ∀ i, Continuous (u i)) (hu : ∀ i x, ‖u i x‖ = 1)
    (ho : ∀ i j, i ≠ j → (∫ x, u i x * conj (u j x) ∂μ) = 0) (N : ℕ) :
    (∫ x, ‖∑ i ∈ Finset.range N, u i x‖ ^ 2 ∂μ) = N * μ.real Set.univ := by
  have hprod (i j : ℕ) : Integrable (fun x => u i x * conj (u j x)) μ :=
    ((hc i).mul (hc j).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrow (i : ℕ) : Integrable (fun x => ∑ j ∈ Finset.range N, u i x * conj (u j x)) μ :=
    integrable_finsetSum _ fun j _ => hprod i j
  have hrow' (i : ℕ) (hi : i ∈ Finset.range N) :
      (∫ x, ∑ j ∈ Finset.range N, u i x * conj (u j x) ∂μ) = (μ.real Set.univ : ℂ) := by
    rw [integral_finsetSum _ (fun j _ => hprod i j),
      Finset.sum_eq_single_of_mem i hi (fun j _ hji => ho _ _ hji.symm)]
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one,
      integral_const,Complex.real_smul,mul_one]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hrow i), Finset.sum_congr rfl hrow']
  simp

lemma common_zero (hm : μ.real Set.univ ≤ 1)
    (u v : ℕ → Z → ℂ) (hc : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i))
    (hu : ∀ i x, ‖u i x‖ = 1)
    (ho : ∀ i j, i ≠ j → (∫ x, u i x * conj (u j x) ∂μ) = 0)
    (hle : ∀ (N : ℕ) x, ‖∑ i ∈ Finset.range N, v i x‖ ≤ ‖∑ i ∈ Finset.range N, u i x‖)
    {c : ℂ} (he : ∀ i, (∫ x, v i x ∂μ) = c) : c = 0 := by
  by_contra hne
  have hp := norm_pos_iff.mpr hne
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ‖c‖^2)
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  let S (x : Z) := ∑ i ∈ Finset.range N, u i x
  let T (x : Z) := ∑ i ∈ Finset.range N, v i x
  have hs : Continuous S := continuous_finsetSum _ fun i _ => hc i
  have ht : Continuous T := continuous_finsetSum _ fun i _ => hv i
  have hT : (∫ x, T x ∂μ) = N * c := by
    unfold T
    rw [integral_finsetSum _ (fun i _ =>
      (hv i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp [he]
  have h1 : (N:ℝ)*‖c‖ ≤ ∫ x, ‖S x‖ ∂μ := by
    have he' := norm_integral_le_integral_norm (μ := μ) T
    rw [hT,norm_mul,Complex.norm_natCast] at he'
    exact he'.trans (integral_mono
      (ht.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hs.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hle N))
  have h2 : ((N:ℝ)*‖c‖)^2 ≤ N * μ.real Set.univ :=
    (pow_le_pow_left₀ (by positivity) h1 2).trans
      ((variance_bound hm hs.norm).trans_eq (square_sum u hc hu ho N))
  have h3 : ((N:ℝ)*‖c‖)^2 ≤ N := h2.trans (mul_le_of_le_one_right hN'.le hm)
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith [mul_lt_mul_of_pos_left hN hN']

end Cubic169.Fejer.Marked

end
end

section

/-! A fibre over a line-invariant factor has no marked Fourier coefficient at
a nonzero argument. An infinite subsequence with a common mark and a common
residue is sufficient, independently of the modulus of the mark homomorphism. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate

namespace Cubic169.Fejer.Marked
open Rank

variable {t : ℝ} (r : Root t) {H : Type} [CommGroup H] [Fintype H] (q : Expo →* H)

lemma diff_nsmul {M : ℕ} {v w : Triple}
    (he : ∀ j, (entries v j : ZMod M) = (entries w j : ZMod M)) :
    ∃ x : Triple, v - w = M • x := by
  have hd (j : Axis) : (M : ℤ) ∣ entries v j - entries w j :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (he j).symm)
  obtain ⟨a,ha⟩ := hd 0
  obtain ⟨b,hb⟩ := hd 1
  obtain ⟨c,hc⟩ := hd 2
  refine ⟨(a,b,c),?_⟩
  ext
  · change v.1 - w.1 = M • a
    rw [nsmul_eq_mul]
    exact ha
  · change v.2.1 - w.2.1 = M • b
    rw [nsmul_eq_mul]
    exact hb
  · change v.2.2 - w.2.2 = M • c
    rw [nsmul_eq_mul]
    exact hc

include r in
lemma orbit_inj {z : Triple} (hz : z ≠ 0) :
    Function.Injective (fun g : Expo => act g z) := by
  intro g g' he
  have hn : realPlaces t 0 z ≠ 0 := by
    rw [← map_zero (realPlaces t 0)]
    exact (r.places_inj 0).ne hz
  have he' : realPlaces t 0 (act g z) = realPlaces t 0 (act g' z) :=
    congrArg (realPlaces t 0) he
  rw [r.act_place,r.act_place] at he'
  exact r.place_inj 0 (mul_right_cancel₀ hn he')

include r in
lemma marked_orbit {M : ℕ} (hM : 0 < M) {z : Triple} (hz : z ≠ 0) :
    ∃ u : ℕ → Expo, (∀ i, q (u i) = q (u 0)) ∧
      ∀ i j, i ≠ j → ∃ x : Triple, x ≠ 0 ∧ act (u i) z - act (u j) z = M • x := by
  have : NeZero M := ⟨hM.ne'⟩
  let R (g : Expo) : H × (Axis → ZMod M) := (q g,fun k => (entries (act g z) k : ZMod M))
  obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber R
  let e := Infinite.natEmbedding (R ⁻¹' {a})
  let u (n : ℕ) : Expo := (e n).val
  have hu (i j : ℕ) : R (u i) = R (u j) := Eq.trans (e i).property (Eq.symm (e j).property)
  refine ⟨u,fun i => congrArg Prod.fst (hu i 0),fun i j hij => ?_⟩
  have he (k : Axis) : (entries (act (u i) z) k : ZMod M) = (entries (act (u j) z) k : ZMod M) :=
    congrFun (congrArg Prod.snd (hu i j)) k
  obtain ⟨x,hx⟩ := diff_nsmul he
  refine ⟨x,?_,hx⟩
  intro h0
  rw [h0,smul_zero,sub_eq_zero] at hx
  exact hij (e.injective (Subtype.ext (orbit_inj r hz hx)))

variable {r q}

lemma line_zero {ν : Measure Torus} {i : Axis} (h : r.frame.model.LineInvariant i ν)
    {v : Triple} (hv : v ≠ 0) : (∫ x, chi x v ∂ν) = 0 := by
  obtain ⟨s,hs⟩ := r.chi_half i hv
  have he : (∫ x, chi (x + r.frame.model.π (along i s)) v ∂ν) = ∫ x, chi x v ∂ν := by
    rw [← integral_map (h s).measurable.aemeasurable (continuous_chi v).aestronglyMeasurable,
      (h s).map_eq]
  simp only [chi_add,hs,mul_neg_one,integral_neg] at he
  exact neg_eq_self.mp he

variable [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure (H × Torus)}

omit [DiscreteTopology H] [Fintype H] [CommGroup H] in
lemma line_ortho {M : ℕ} {i : Axis}
    (h : r.frame.model.LineInvariant i (μ.map (scale M)))
    {v w x : Triple} (hx : x ≠ 0) (he : v-w = M • x) :
    (∫ y, chi y.2 v * conj (chi y.2 w) ∂μ) = 0 := by
  have hh := line_zero h hx
  rw [integral_map (scale_cont M).measurable.aemeasurable
    (continuous_chi x).aestronglyMeasurable] at hh
  simpa only [scale,chi_nsmul,← he,chi_sub] using hh

lemma Invariant.coeff_zero (hμ : Invariant r q μ) [IsFiniteMeasure μ]
    (hm : μ.real Set.univ ≤ 1) {M : ℕ} (hM : 0 < M) {i : Axis}
    (h : r.frame.model.LineInvariant i (μ.map (scale M))) {z : Triple} (hz : z ≠ 0) (k : H) :
    coeff z μ k = 0 := by
  classical
  obtain ⟨u,hu,hx⟩ := marked_orbit r q hM hz
  let U (n : ℕ) (y : H × Torus) := chi y.2 (act (u n) z)
  let V (n : ℕ) (y : H × Torus) := light z k (op r q (u n) y)
  have hc (n : ℕ) : Continuous (U n) := (continuous_chi _).comp continuous_snd
  have hv (n : ℕ) : Continuous (V n) := (light_cont z k).comp (op_cont r q _)
  have ho (n m : ℕ) (hn : n ≠ m) : (∫ y, U n y * conj (U m y) ∂μ) = 0 := by
    obtain ⟨x,hx0,hd⟩ := hx n m hn
    exact line_ortho h hx0 hd
  have hle (N : ℕ) (y : H × Torus) :
      ‖∑ n ∈ Finset.range N, V n y‖ ≤ ‖∑ n ∈ Finset.range N, U n y‖ := by
    by_cases hy : q (u 0) * y.1 = k
    · simp only [V,light_eq,op,hu,hy,ite_true,r.chi_act,U,le_refl]
    · simp only [V,light_eq,op,hu,hy,ite_false,Finset.sum_const_zero,norm_zero,norm_nonneg]
  have he (n : ℕ) : (∫ y, V n y ∂μ) = ∫ y, light z k y ∂μ := by
    have hm' := hμ (u n)
    have he' := integral_map (μ := μ) hm'.measurable.aemeasurable
      (light_cont z k).aestronglyMeasurable
    rw [hm'.map_eq] at he'
    exact he'.symm
  rw [coeff,common_zero hm U V hc hv (fun _ _ => chi_norm _ _) ho hle he,mul_zero]

end Cubic169.Fejer.Marked

end
end

section

/-! Detection data on the full compact space of jointly invariant probabilities.
The projected action is the fixed expanding unit on the dilated torus. -/

noncomputable section
open MeasureTheory

namespace Cubic169.Fejer.Marked
open Rank

variable {H : Type} [CommGroup H] [Fintype H] {t : ℝ} (r : Root t) (q : Expo →* H)
  [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]

omit [Fintype H] [DiscreteTopology H] in
lemma above_mass (M : ℕ) (y : family r q) {E : Set Torus} (he : MeasurableSet E) :
    (above M E y.val.toMeasure).real Set.univ = (proj r q M y).toMeasure.real E := by
  rw [above,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,proj,
    ProbabilityMeasure.toMeasure_map,Measure.real,Measure.real,
    Measure.map_apply (scale_cont M).measurable he]

omit [CommGroup H] in
lemma coeff_add (z : Triple) (μ ν : Measure (H × Torus)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (k : H) :
    coeff z (μ + ν) k = coeff z μ k + coeff z ν k := by
  rw [coeff,coeff,coeff,integral_add_measure (light_int z k μ) (light_int z k ν),mul_add]

theorem defect (hq : Function.Surjective q) {M : ℕ} (hM : 0 < M)
    {z : Triple} (hz : z ≠ 0) : Defect r q M z := by
  intro y
  have : Countable Expo := (inferInstance : Countable (ℤ × ℤ × ZMod 2))
  have hg : Expands (r.frame.model.α grow) 0 := r.expands
  obtain ⟨E,w⟩ := r.frame.model.split (proj_inv r q M y) hg
  let μ := y.val.toMeasure
  let ν := (proj r q M y).toMeasure
  let m₁ := above M E μ
  let m₀ := above M Eᶜ μ
  have hm₁ : IsFiniteMeasure m₁ := above_finite _ _ _
  have hm₀ : IsFiniteMeasure m₀ := above_finite _ _ _
  have hi₁ : Invariant r q m₁ := above_inv M y w.measurable w.stable
  have hi₀ : Invariant r q m₀ := above_inv M y w.measurable.compl (fun g => (w.stable g).compl)
  have he : m₁ + m₀ = μ := by
    unfold m₁ m₀ above
    rw [Set.preimage_compl]
    exact Measure.restrict_add_restrict_compl ((scale_cont M).measurable w.measurable)
  have hl : r.frame.model.LineInvariant 0 (m₁.map (scale M)) := by
    rw [show m₁.map (scale M) = _ from above_map M y w.measurable]
    exact w.line
  have hm₁ : m₁.real Set.univ = ν.real E := above_mass r q M y w.measurable
  have hm₀ : m₀.real Set.univ = ν.real Eᶜ := above_mass r q M y w.measurable.compl
  have hb₁ : m₁.real Set.univ ≤ 1 := hm₁.trans_le measureReal_le_one
  have hb₀ : m₀.real Set.univ ≤ 1 := hm₀.trans_le measureReal_le_one
  have hval : values r q z y = coeff z m₀ := by
    funext k
    change coeff z μ k = _
    rw [← he,coeff_add,hi₁.coeff_zero hb₁ hM hl hz,zero_add]
  refine ⟨m₀.real Set.univ,?_,?_⟩
  · rw [hval]
    exact hi₀.coupled hq hb₀ z
  · intro A hA P hp hd
    obtain ⟨η,hη,hi,hzero,hdom⟩ := w.normalized hd hm₀
    exact ⟨η,hη,hi grow,hzero hp,hdom⟩

theorem cost_ready (hq : Function.Surjective q) {M : ℕ} (hM : 0 < M)
    {z : Triple} (hz : z ≠ 0) {c : (H → ℂ) → ℝ} (hc : Cost q c)
    {ε : ℝ} (hε : 0 < ε) : Ready r q M z c ε :=
  ready_of_defect r q (defect r q hq hM hz) hc hε

end Cubic169.Fejer.Marked

end
end

section

/-! Positive inequalities on invariant measures hold uniformly for sufficiently large pools. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open MeasureTheory
open scoped ENNReal

theorem translate_error (S : Finset Expo) (g : Expo) {C : ℝ} (f : Expo → ℝ)
    (hf : ∀ u, |f u| ≤ C) :
    |(∑ u ∈ S, f (g*u)) - ∑ u ∈ S, f u| ≤ (escape g S).card * (2*C) := by
  let T := S.map (Equiv.mulLeft g).toEmbedding
  have he : T \ S = (escape g S).map (Equiv.mulLeft g).toEmbedding := by
    rw [show T \ S = T.filter (fun x => x ∉ S) by ext x; simp]
    exact filter_map
  have hT : T.card = S.card := card_map _
  have h₀ : (∑ u ∈ S, f (g*u)) = ∑ u ∈ T, f u :=
    (sum_map S (Equiv.mulLeft g).toEmbedding f).symm
  have hc : (T \ S).card = (escape g S).card := by rw [he,card_map]
  have hd : (S \ T).card = (escape g S).card := (card_sdiff_comm hT.symm).trans hc
  have hm (R : Finset Expo) : |∑ u ∈ R, f u| ≤ R.card * C := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := R) fun u _ => hf u)
  have hh : (∑ u ∈ T, f u) - ∑ u ∈ S, f u =
      (∑ u ∈ T \ S, f u) - ∑ u ∈ S \ T, f u := by
    have ht := sum_sdiff_eq_sub (f := f) (inter_subset_left (s₁ := T) (s₂ := S))
    have hs := sum_sdiff_eq_sub (f := f) (inter_subset_right (s₁ := T) (s₂ := S))
    rw [sdiff_inter_self_left] at ht
    rw [sdiff_inter_self_right] at hs
    rw [ht,hs]
    ring
  rw [h₀,hh]
  apply (abs_sub _ _).trans
  have ht := hm (T \ S)
  have hs := hm (S \ T)
  rw [hc] at ht
  rw [hd] at hs
  linarith

variable {Z : Type*} [MeasurableSpace Z]

def sample (S : Finset Expo) (op : Expo → Z → Z) (z : Z) : Measure Z :=
  if 0 < S.card then (S.card : ℝ≥0∞)⁻¹ • ∑ u ∈ S, Measure.dirac (op u z)
  else Measure.dirac z

def empirical (S : Finset Expo) (op : Expo → Z → Z) (z : Z) : ProbabilityMeasure Z :=
  ⟨sample S op z, by
    unfold sample
    split
    · rename_i h
      constructor
      rw [smul_apply, sum_apply]
      simp only [measure_univ,sum_const,nsmul_eq_mul,mul_one,smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (by simp)
    · infer_instance⟩

theorem empirical_eq [MeasurableSingletonClass Z] {S : Finset Expo} (hS : 0 < S.card)
    (op : Expo → Z → Z) (z : Z) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (f : Z → B) :
    (∫ y, f y ∂(empirical S op z : Measure Z)) =
      ((S.card : ℝ)⁻¹) • ∑ u ∈ S, f (op u z) := by
  change (∫ y, f y ∂(sample S op z)) = _
  rw [sample, ite_eq_left hS]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (μ := fun u => Measure.dirac (op u z)) (f := f)
      (fun _ _ => integrable_dirac (by simp))]
  simp

variable [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [BorelSpace Z]
  {t η : ℝ}

def imbalance (op : Expo → Z → Z) (g : Expo) (a : C(Z,ℝ)) (μ : ProbabilityMeasure Z) :=
  |(∫ y, a (op g y) ∂μ) - ∫ y, a y ∂μ|

omit [T2Space Z] in
theorem imbalance_cont {op : Expo → Z → Z} (ho : ∀ g, Continuous (op g))
    (g : Expo) (a : C(Z,ℝ)) : Continuous (imbalance op g a) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap (a.comp ⟨op g,ho g⟩)).sub
    (ProbabilityMeasure.continuous_integral_continuousMap a)).abs

theorem Root.empirical_close (h : Root t) (hη : regular η) (op : Expo → Z → Z)
    (hm : ∀ g u z, op (g*u) z = op g (op u z)) (g : Expo) (a : C(Z,ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∀ z, imbalance op g a (empirical (pool t η T) op z) < δ := by
  have ht := (h.pool_folner hη g).mul_const (2*‖a‖)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_ge_atTop 2] with T hb hT z
  have hp := h.pool_pos hη hT
  let S := pool t η T
  have hb' : ((escape g S).card : ℝ) / S.card * (2*‖a‖) < δ := hb
  rw [imbalance, empirical_eq hp, empirical_eq hp, smul_eq_mul, smul_eq_mul, ←mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((pool t η T).card : ℝ)⁻¹)]
  apply lt_of_le_of_lt _ hb'
  have hu : |(∑ u ∈ S, a (op g (op u z))) - ∑ u ∈ S, a (op u z)| ≤
      (escape g S).card * (2*‖a‖) := by
    simpa only [hm] using translate_error S g (fun u => a (op u z))
      (fun u => by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm (op u z))
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (S.card:ℝ)⁻¹)).trans
    (le_of_eq (by ring))


variable [SecondCountableTopology Z]

/-- A continuous strict inequality on invariant laws holds for all large empirical laws,
with a cutoff independent of the starting point of the orbit. -/
theorem Root.empirical_bound (h : Root t) (hη : regular η) (op : Expo → Z → Z)
    (ho : ∀ g, Continuous (op g)) (hm : ∀ g u z, op (g*u) z = op g (op u z))
    {f : ProbabilityMeasure Z → ℝ} (hf : Continuous f)
    (hpos : ∀ μ : ProbabilityMeasure Z,
      (∀ g, MeasurePreserving (op g) (μ : Measure Z) μ) → 0 < f μ) :
    ∀ᶠ T : ℕ in atTop, ∀ z, 0 < f (empirical (pool t η T) op z) := by
  let K := {μ : ProbabilityMeasure Z | f μ ≤ 0}
  let I := Expo × C(Z,ℝ) × {δ : ℝ // 0 < δ}
  let U : I → Set (ProbabilityMeasure Z) := fun i =>
    {μ | i.2.2.val < imbalance op i.1 i.2.1 μ}
  have hu : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt continuous_const (imbalance_cont ho i.1 i.2.1)
  have hk : IsCompact K := (isClosed_le hf continuous_const).isCompact
  have hc : K ⊆ ⋃ i, U i := by
    intro μ hμ
    by_contra hbad
    refine (not_lt.mpr (show f μ ≤ 0 from hμ)) (hpos μ ?_)
    intro g
    refine ⟨(ho g).measurable,?_⟩
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro a
    rw [integral_map (f := fun x => a x) (ho g).measurable.aemeasurable
      a.continuous.aestronglyMeasurable]
    by_contra hne
    have hδ : 0 < imbalance op g a.toContinuousMap μ := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact hbad (Set.mem_iUnion.mpr ⟨(g,a.toContinuousMap,⟨_,half_pos hδ⟩),half_lt_self hδ⟩)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U hu hc
  have ha : ∀ᶠ T : ℕ in atTop, ∀ i ∈ s, ∀ z, empirical (pool t η T) op z ∉ U i := by
    apply (eventually_all_finset s).mpr
    intro i _
    filter_upwards [h.empirical_close hη op hm i.1 i.2.1 i.2.2.property] with T ht z
    exact not_lt.mpr (ht z).le
  filter_upwards [ha] with T ht z
  by_contra hle
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (show empirical (pool t η T) op z ∈ K from
    not_lt.mp hle))
  obtain ⟨hi,hb⟩ := Set.mem_iUnion.mp hi
  exact ht i hi z hb

end Cubic169.Fejer

end
end

section

/-! Realize balanced detectors on the marked torus and identify the finite coefficients. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open MeasureTheory Edge

variable {t η : ℝ} {H : Type} [CommGroup H] {M N n : ℕ} {γ ε : ℝ}

def pool3 (t η : ℝ) (T : ℕ) : Finset Triple :=
  (pool t η T).map ⟨unitVec, unitVec_inj⟩

def poolLabel (q : Expo →* H) (v : Triple) := q (Function.invFun unitVec v)

theorem poolLabel_eq (q : Expo →* H) (u : Expo) :
    poolLabel q (unitVec u) = q u := by
  rw [poolLabel, Function.leftInverse_invFun unitVec_inj u]

theorem pool3_card (t η : ℝ) (T : ℕ) : (pool3 t η T).card = (pool t η T).card := card_map _

theorem mem_pool3 {T : ℕ} {x : Triple} :
    x ∈ pool3 t η T ↔ ∃ g ∈ pool t η T, unitVec g = x := mem_map

theorem packet_eq [DecidableEq H] (q : Expo →* H) (h : H) (t η : ℝ) (T : ℕ) :
    Cell.packet (poolLabel q) (pool3 t η T) h =
      ((pool t η T).filter (fun g => q g = h)).map ⟨unitVec,unitVec_inj⟩ := by
  rw [Cell.packet,pool3,filter_map]
  congr 1
  apply filter_congr
  intro a _
  exact iff_of_eq (congrArg (fun x => x = h) (poolLabel_eq q a))

def rotor (r : Root t) : ∀ n, Tile t n → Torus → ℝ :=
  gridTest (mesh (step t)) (aligned r.frame.model (balanced t)
    (fun j x => chi x (axisVec j)))

theorem rotor_cont (r : Root t) (n : ℕ) (j : Tile t n) : Continuous (rotor r n j) :=
  gridTest_cont (fun k i => (continuous_chi (axisVec i)).comp
    (r.frame.model.op (balanced t k)).continuous) n j

theorem rotor_sum (r : Root t) (n : ℕ) (x : Torus) : ∑ j, rotor r n j x = 1 :=
  gridTest_sum (fun _ _ _ => chi_norm _ _) n x

theorem rotor_range (r : Root t) (d : Choice (Tile t) N γ) (x : Torus) :
    0 ≤ d.test (rotor r) x ∧ d.test (rotor r) x ≤ 1 :=
  d.test_bounds (gridTest_nonneg _) (fun n x => (rotor_sum r n x).le) x

def pulseAt (r : Root t) (M : ℕ) (d : Choice (Tile t) n γ) (u : Expo) (x : Torus) :=
  d.test (rotor r) (r.frame.model.op u (M • x))

variable [Fintype H] [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]

theorem Root.empirical_coeff (r : Root t) (hη : regular η) (z : Triple) (q : Expo →* H)
    [DecidableEq H] [NeZero N] {T : ℕ} (hT : 2 ≤ T) (ξ : Freq N) {x : Torus}
    (hx : ∀ v, chi x v = ξ (reduce N v)) :
    Marked.coeff z (empirical (pool t η T) (Marked.op r q) (1,x)) =
      Cell.adjusted z (poolLabel q) (pool3 t η T) ξ := by
  funext h
  rw [Cell.adjust_sum, packet_eq, pool3_card, sum_map, sum_filter, Marked.coeff,
    empirical_eq (r.pool_pos hη hT)]
  simp only [Marked.light_eq,Marked.op,mul_one,r.chi_act,hx,act_apply,
    Function.Embedding.coeFn_mk,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem Root.rank_spectrum (r : Root t) (q : Expo →* H) (z : Triple)
    {c : (H → ℂ) → ℝ} (he : Marked.Ready r q M z c ε)
    (n : ℕ) (hγ : 0 < γ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (s : Finset (Choice (Tile t) n γ)) (p : s → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ y, c (Marked.values r q z y) - 4*ε <
        ∑ j : s, p j * ∫ x, j.val.test (rotor r) x ∂(Marked.proj r q M y) := by
  let _ := Marked.family_compact r q
  let _ := Marked.family_nonempty r q
  obtain ⟨K,hK,hV⟩ := r.chi_lipschitz
  exact rank_detector (i := 0) (M := r.frame.model) (g := grow)
    (m := mesh (step t)) (u := balanced t) (V := fun j x => chi x (axisVec j))
    (Marked.proj_cont r q M) he.hh he.hle he.hl n hγ hε hε' he.hsup
    (fun j => continuous_chi (axisVec j)) (fun _ _ => chi_norm _ _)
    (factor_pos t).le hK (Eventually.of_forall r.balanced_bound) hV


variable [NeZero N]

def freqAxis (ξ : Freq N) (i : Axis) : Circle :=
  ⟨ξ (reduce N (axisVec i)), by
    change ξ (reduce N (axisVec i)) ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact AddChar.norm_apply _ _⟩

def freqLift (ξ : Freq N) : Torus := fun i =>
  (AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)).symm (freqAxis ξ i)

theorem freqLift_axis (ξ : Freq N) (i : Axis) :
    chi (freqLift ξ) (axisVec i) = ξ (reduce N (axisVec i)) := by
  rw [chi_apply,pairing_axis, ← AddCircle.homeomorphCircle_apply (by norm_num : (1:ℝ) ≠ 0)]
  unfold freqLift
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem chi_freqLift (ξ : Freq N) (v : Triple) :
    chi (freqLift ξ) v = ξ (reduce N v) := by
  have hv : v = v.1 • axisVec 0 + v.2.1 • axisVec 1 + v.2.2 • axisVec 2 := by
    ext <;> simp [axisVec]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_add,map_zsmul,AddChar.map_add_eq_mul,AddChar.map_zsmul_eq_zpow,
    freqLift_axis]

omit [TopologicalSpace H] [DiscreteTopology H] [BorelSpace H] [MeasurableSpace H] [Fintype H] in
theorem packet_card [DecidableEq H] (q : Expo →* H) (h : H) (t η : ℝ) (T : ℕ) :
    (Cell.packet (poolLabel q) (pool3 t η T) h).card =
      ((pool t η T).filter fun u => q u = h).card := by
  rw [packet_eq, card_map]

theorem Root.finite_cost (r : Root t) (hη : regular η) (q : Expo →* H) (z : Triple)
    [DecidableEq H] {c : (H → ℂ) → ℝ} (hc : Continuous c) (he : Marked.Ready r q M z c ε)
    (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N),
        c (Cell.adjusted z (poolLabel q) (pool3 t η T) ξ) < 1 + ε := by
  let f (μ : ProbabilityMeasure (H × Torus)) := 1+ε - c (Marked.coeff z μ)
  have hf : Continuous f := continuous_const.sub (hc.comp (Marked.coeff_cont z))
  have hp : ∀ μ : ProbabilityMeasure (H × Torus),
      (∀ g, MeasurePreserving (Marked.op r q g) (μ : Measure (H × Torus)) μ) → 0 < f μ := by
    intro μ hμ
    exact sub_pos.mpr ((he.hle ⟨μ,hμ⟩).trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [r.empirical_bound hη (Marked.op r q) (Marked.op_cont r q)
    (Marked.op_mul r q) hf hp, eventually_ge_atTop 2] with T ht hT N hn ξ
  rw [← r.empirical_coeff hη z q hT ξ (chi_freqLift ξ)]
  exact sub_pos.mp (ht (1,freqLift ξ))

/-- The mixture catches the requested mass for every finite character, with no modulus cutoff. -/
theorem Root.finite_detection (r : Root t) (hη : regular η) (q : Expo →* H) (z : Triple)
    [DecidableEq H] {c : (H → ℂ) → ℝ} (hc : Continuous c) (he : Marked.Ready r q M z c ε)
    (n : ℕ) (hγ : 0 < γ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (s : Finset (Choice (Tile t) n γ)) (p : s → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N),
        c (Cell.adjusted z (poolLabel q) (pool3 t η T) ξ) - 4 * ε <
          ∑ j : s, p j * (𝔼 u ∈ pool t η T, pulseAt r M j.val u (freqLift ξ)) := by
  obtain ⟨s,p,hp,hs,hd⟩ := r.rank_spectrum q z he n hγ hε hε'
  let k (j : s) : C(H × Torus, ℝ) :=
    ⟨j.val.test (rotor r) ∘ Marked.scale M,
      (j.val.test_cont (rotor_cont r)).comp (Marked.scale_cont M)⟩
  let f (μ : ProbabilityMeasure (H × Torus)) :=
    (∑ j : s, p j * ∫ y, k j y ∂μ) - (c (Marked.coeff z μ) - 4*ε)
  have hf : Continuous f :=
    (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ProbabilityMeasure.continuous_integral_continuousMap (k j)))).sub
      ((hc.comp (Marked.coeff_cont z)).sub continuous_const)
  have hpos : ∀ μ : ProbabilityMeasure (H × Torus),
      (∀ g, MeasurePreserving (Marked.op r q g) (μ : Measure (H × Torus)) μ) → 0 < f μ := by
    intro μ hμ
    apply sub_pos.mpr
    apply (hd ⟨μ,hμ⟩).trans_le
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    rw [Marked.proj,ProbabilityMeasure.toMeasure_map,integral_map
      (Marked.scale_cont M).measurable.aemeasurable (j.val.test_cont (rotor_cont r)).aestronglyMeasurable]
    rfl
  refine ⟨s,p,hp,hs,?_⟩
  filter_upwards [r.empirical_bound hη (Marked.op r q) (Marked.op_cont r q)
    (Marked.op_mul r q) hf hpos, eventually_ge_atTop 2] with T ht hT N hn ξ
  rw [← r.empirical_coeff hη z q hT ξ (chi_freqLift ξ)]
  have hj := ht (1,freqLift ξ)
  unfold f at hj
  apply (sub_pos.mp hj).trans_le
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [empirical_eq (r.pool_pos hη hT),expect_eq_sum_div_card,smul_eq_mul,div_eq_inv_mul]
  simp only [k,ContinuousMap.coe_mk,Function.comp_apply,Marked.op,pulseAt,Marked.scale,r.op_nsmul]

end Cubic169.Fejer

end
end

section

/-! Equidistribution of the pool on any fixed finite quotient. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

variable {t η : ℝ} {H : Type} [CommGroup H] [DecidableEq H] {q : Expo →* H}

theorem packet_difference {a b : H} {g : Expo} (hg : q g * a = b)
    (t η : ℝ) (T : ℕ) :
    |((Cell.packet (poolLabel q) (pool3 t η T) a).card : ℝ) -
       (Cell.packet (poolLabel q) (pool3 t η T) b).card| ≤
         (escape g (pool t η T)).card * (2:ℝ) := by
  rw [packet_card,packet_card]
  have he (u : Expo) : q (g*u) = b ↔ q u = a := by
    rw [map_mul,←hg,mul_right_inj]
  have hh := translate_error (pool t η T) g (C := 1)
    (fun u => if q u = b then (1:ℝ) else 0) (fun u => by split <;> simp)
  simpa only [he,←sum_filter,sum_const,nsmul_eq_mul,mul_one] using hh

variable [Fintype H]

theorem Root.packet_ratio (r : Root t) (hη : regular η) (hq : Function.Surjective q)
    (a : H) : Tendsto (fun T => Cell.ratio (poolLabel q) (pool3 t η T) a) atTop (𝓝 1) := by
  let F (a : H) (T : ℕ) : ℝ := (Cell.packet (poolLabel q) (pool3 t η T) a).card
  let A (T : ℕ) : ℝ := (pool t η T).card
  have hh (b : H) : Tendsto (fun T => (F a T - F b T) / A T) atTop (𝓝 0) := by
    obtain ⟨g,hg⟩ := hq (b/a)
    have hb : q g * a = b := by rw [hg,div_mul_cancel]
    have hl := (r.pool_folner hη g).mul_const 2
    rw [zero_mul] at hl
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ))) hl
    · exact fun _ => abs_nonneg _
    intro T
    have ha : 0 ≤ A T := Nat.cast_nonneg _
    dsimp only
    rw [Real.norm_eq_abs,abs_div, abs_of_nonneg ha, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (packet_difference hb t η T) ha
  have hs (T : ℕ) : ∑ b, F b T = A T := by
    have ha : (pool3 t η T).card =
        ∑ b : H, (Cell.packet (poolLabel q) (pool3 t η T) b).card :=
      card_eq_sum_card_fiberwise (f := poolLabel q) (fun _ _ => mem_univ _)
    rw [pool3_card] at ha
    unfold F A
    exact_mod_cast ha.symm
  have hh' := tendsto_finsetSum univ fun b _ => hh b
  rw [sum_const_zero] at hh'
  have h' := hh'.add_const 1
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hA : 0 < A T := Nat.cast_pos.mpr (r.pool_pos hη hT)
  rw [← sum_div, sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, sub_div,
    div_self hA.ne', sub_add_cancel, Cell.ratio,pool3_card]

theorem Root.packet_balanced (r : Root t) (hη : regular η) (hq : Function.Surjective q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a : H, |Cell.ratio (poolLabel q) (pool3 t η T) a - 1| < ε := by
  apply eventually_all.mpr
  intro a
  exact (Metric.tendsto_nhds.mp (r.packet_ratio hη hq a) ε hε).mono fun _ h => by
    rwa [Real.dist_eq] at h

theorem Root.packet_pos (r : Root t) (hη : regular η) (hq : Function.Surjective q) :
    ∀ᶠ T : ℕ in atTop, ∀ a : H,
      0 < (Cell.packet (poolLabel q) (pool3 t η T) a).card := by
  filter_upwards [r.packet_balanced hη hq (by norm_num : (0:ℝ)<1)] with T ht a
  by_contra ha
  have hh := ht a
  simp [Cell.ratio, Nat.eq_zero_of_not_pos ha] at hh

theorem Root.packet_mass (r : Root t) (hη : regular η) (hq : Function.Surjective q) (a : H) :
    Tendsto (fun T => (Fintype.card H : ℝ) *
       ((pool t η T).filter (fun u => q u = a)).card / (logSize T)^2)
       atTop (𝓝 (4*(1-5*η)*η/(3*step t*depth t))) := by
  have hh := (r.packet_ratio hη hq a).mul (r.pool_ratio hη)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hp : (0:ℝ) < (pool t η T).card := Nat.cast_pos.mpr (r.pool_pos hη hT)
  rw [Cell.ratio,packet_card,pool3_card,←mul_div_assoc,div_mul_cancel₀ _ hp.ne']


theorem logSize_mul (T K : ℕ) : logSize (T^K) = K * logSize T := by
  rw [logSize, Nat.cast_pow, Real.log_pow, logSize]
  ring

theorem Root.packet_dilate (r : Root t) (hη : regular η) (hq : Function.Surjective q)
    {K : ℕ} (hK : 0 < K) :
    ∀ᶠ T : ℕ in atTop, ∀ a : H, (((pool t η (T ^ K)).filter fun g => q g = a).card : ℝ) ≤
      4*(K : ℝ)^2 * ((pool t η T).filter fun g => q g = a).card := by
  let c := 4*(1-5*η)*η/(3*step t*depth t)
  have hc : 0 < c := by
    have := hη.1
    have := sub_pos.mpr hη.2
    have := r.step_pos
    have := r.depth_pos
    unfold c
    positivity
  let N (a : H) (T : ℕ) : ℝ := ((pool t η T).filter fun g => q g = a).card
  let m := (Fintype.card H:ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hev : ∀ᶠ T : ℕ in atTop, ∀ a : H,
      c / 2 * (logSize T)^2 ≤ m * N a T ∧ m * N a T ≤ 2*c * (logSize T)^2 := by
    apply eventually_all.mpr
    intro a
    have hh := (r.packet_mass hη hq a).eventually
      (Ioo_mem_nhds (half_lt_self hc) (by linarith : c < 2*c))
    filter_upwards [hh, eventually_ge_atTop 2] with T ht hT
    have ht' := pow_pos (logSize_pos hT) 2
    exact ⟨((lt_div_iff₀ ht').mp ht.1).le,((div_lt_iff₀ ht').mp ht.2).le⟩
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_ge_atTop T₀] with T hT a
  have hu := (hT₀ (T^K) (hT.trans (Nat.le_self_pow hK.ne' T)) a).2
  rw [logSize_mul] at hu
  refine le_of_mul_le_mul_left ?_ hm
  change m * N a (T^K) ≤ m * (4*(K : ℝ)^2 * N a T)
  linarith [mul_le_mul_of_nonneg_left (hT₀ T hT a).1 (sq_nonneg (K:ℝ))]

theorem Root.power_dilate (r : Root t) (hη : regular η) (g : Expo) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T,
      ∀ j : ℕ, (j:ℝ) ≤ logSize T → g^j * u ∈ pool t η (T^K) := by
  let W := 3*slack t + |logPlace t g 0| + |logPlace t g 2|
  have hw : 0 ≤ W := by
    have := slack_nonneg t
    unfold W
    positivity
  have hη₁ := hη.1
  have hη₂ := sub_pos.mpr hη.2
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1+3*W/(1-5*η)) (1+3*W/η))
  have h₁ := (le_max_left _ _).trans_lt hK
  have h₂ := (le_max_right _ _).trans_lt hK
  have hA : 3*W ≤ ((K:ℝ)-1)*(1-5*η) :=
    (div_le_iff₀ hη₂).mp (by linarith)
  have hB : 3*W ≤ ((K:ℝ)-1)*η :=
    (div_le_iff₀ hη₁).mp (by linarith)
  have hK' : 0 < (K:ℝ) := lt_trans (by positivity) h₁
  refine ⟨K,by exact_mod_cast hK',?_⟩
  filter_upwards [logSize_lim.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2]
    with T hh hT u hu j hj
  have hp := logSize_pos hT
  have hT' : 0 ≤ Real.log (T:ℝ) := by unfold logSize at hp; linarith
  let p := (shear t).symm u
  let v := (shear t).symm (g^j * u)
  have he : shear t v = g^j * shear t p := by simp [p,v]
  have hl (i : Axis) : |logPlace t (g^j) i| ≤ |logPlace t g i| * logSize T := by
    rw [←zpow_natCast, r.log_zpow, Int.cast_natCast, abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
  have hsl := mul_le_mul_of_nonneg_left hh (slack_nonneg t)
  have hk : |(v.1 : ℝ) - (p.1 : ℝ)| * step t ≤ W * logSize T := by
    refine (r.site_shift_k _ he).trans ?_
    unfold W
    linarith [slack_nonneg t,hl 0,mul_nonneg (abs_nonneg (logPlace t g 2)) hp.le]
  have hd : |(v.2.1 : ℝ) - (p.2.1 : ℝ)| * depth t ≤ W * logSize T := by
    refine (r.site_shift_j _ he).trans ?_
    unfold W
    linarith [hl 0,hl 2,mul_nonneg (abs_nonneg (logPlace t g 0)) hp.le]
  rw [←abs_of_pos r.step_pos,←abs_mul,abs_le] at hk
  rw [←abs_of_pos r.depth_pos,←abs_mul,abs_le] at hd
  rw [pool, mem_region,r.mem_rows,r.mem_lanes] at hu ⊢
  change (_ ≤ p.1 * step t ∧ (p.1:ℝ) * step t ≤ _) ∧ |(p.2.1:ℝ) * depth t| ≤ _ at hu
  change (_ ≤ v.1 * step t ∧ (v.1:ℝ) * step t ≤ _) ∧ |(v.2.1:ℝ) * depth t| ≤ _
  rw [abs_le] at hu ⊢
  simp only [arm,breadth,Nat.cast_pow,Real.log_pow] at hu ⊢
  unfold logSize at hk hd
  have ha := mul_le_mul_of_nonneg_right hA hT'
  have hb := mul_le_mul_of_nonneg_right hB hT'
  have h₀ : 0 ≤ W * (3 * Real.log T) := by positivity
  constructor
  · constructor <;> linarith only [hk.1,hk.2,hu.1.1,hu.1.2,ha,h₀]
  · constructor <;> linarith only [hd.1,hd.2,hu.2.1,hu.2.2,hb]

end Cubic169.Fejer

end
end

section

/-! The finite Fourier detector equals the pulse on the marked torus. -/

noncomputable section
open Finset Filter Cubic169.Rank
open scoped Classical BigOperators Topology
namespace Cubic169.Fejer

open Edge

variable {t η γ : ℝ} {M N n : ℕ}

def Choice.channel (d : Choice (Tile t) n γ) (j : d.keep) (x : Tile t d.length) :=
  rootPhase j.val x

theorem Choice.channel_norm (d : Choice (Tile t) n γ) (j : d.keep) (x : Tile t d.length) :
    ‖d.channel j x‖ = 1 := rootPhase_norm _ _

def Choice.shift (d : Choice (Tile t) n γ) (M N : ℕ) (u : Expo) (x : Tile t d.length) :=
  reduce N (shot M u x)

theorem Choice.shift_zero (d : Choice (Tile t) n γ) (M N : ℕ) (u : Expo) :
    d.shift M N u 0 = 0 := by
  rw [Choice.shift, shot_zero, map_zero]

theorem pulse_bounds (r : Root t) (M : ℕ) (d : Choice (Tile t) n γ) (u : Expo) (x : Torus) :
    0 ≤ pulseAt r M d u x ∧ pulseAt r M d u x ≤ 1 :=
  rotor_range _ _ _

theorem Root.detect_eq (r : Root t) [NeZero N] (M : ℕ) (d : Choice (Tile t) n γ) (u : Expo)
    (ξ : Freq N) : detect (d.shift M N u) d.channel ξ = pulseAt r M d u (freqLift ξ) := by
  let w (i : Axis) := M • act (u * balanced t d.length) (axisVec i)
  have he : d.shift M N u = cube (fun i => reduce N (w i)) := by
    funext x
    rw [Choice.shift, shot_eq,cube_map]
  rw [he]
  refine (cube_detect _ d.keep ξ).trans ?_
  unfold pulseAt Choice.test rotor gridTest
  apply sum_congr rfl
  intro j _
  have hh (i : Axis) :
      ξ (reduce N (w i)) = chi (r.frame.model.op (balanced t d.length)
        (r.frame.model.op u (M • freqLift ξ))) (axisVec i) := by
    rw [r.chi_act, r.chi_act, chi_nsmul, chi_freqLift, ←act_mul]
  simp only [hh,aligned]

theorem Root.detect_le (r : Root t) [NeZero N] (M : ℕ) (d : Choice (Tile t) n γ)
    (u : Expo) (ξ : Freq N) : detect (d.shift M N u) d.channel ξ ≤ 1 := by
  rw [r.detect_eq]
  exact (pulse_bounds r M d u _).2

theorem tile_log (t : ℝ) (n : ℕ) :
    Real.log (Fintype.card (Tile t n) : ℝ) = meshScore (step t) n := rfl

end Cubic169.Fejer

end
end
