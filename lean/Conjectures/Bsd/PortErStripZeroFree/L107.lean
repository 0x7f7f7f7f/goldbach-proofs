import Conjectures.Bsd.PortErStripZeroFree.L094
import Conjectures.Bsd.PortErStripZeroFree.L098
import Conjectures.Bsd.PortErStripZeroFree.L101

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Values/NearlyAllPoints.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
end GaussianFoundations.SlidingFunctions.Cells
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Cells
open Filter Topology MeasureTheory Set

def GaussianFoundations.SlidingFunctions.Cells.Nearly {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε : ℝ) (P : Ω → Prop) : Prop := μ.real {x | ¬P x} ≤ ε

abbrev GaussianFoundations.SlidingFunctions.Cells.onBand (Z : Flow) (ξ : ℝ) : Measure Z := volume.restrict (unitBand Z ξ)

namespace GaussianFoundations.SlidingFunctions.Cells.Nearly
end GaussianFoundations.SlidingFunctions.Cells.Nearly
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Cells GaussianFoundations.SlidingFunctions.Cells.Nearly
variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {ε η c B : ℝ} {P Q : Ω → Prop} {f g : Ω → ℝ}

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.nonneg (h : Nearly μ ε P) : 0 ≤ ε := measureReal_nonneg.trans h
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.le (h : Nearly μ ε P) (l : ε ≤ η) : Nearly μ η P := le_trans h l
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.of_ae (h : ∀ᵐ x ∂μ, P x) (p : 0 ≤ ε) : Nearly μ ε P := by simpa [Nearly, Measure.real, ae_iff.1 h]
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.of_forall (h : ∀ x, P x) (p : 0 ≤ ε) : Nearly μ ε P := of_ae (.of_forall h) p
protected theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.existsModel (h : Nearly μ ε P) (l : ε < μ.real univ) : ∃ x, P x := by
  by_contra! n; exact l.not_ge (by simpa [Nearly, n] using h)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.iff_le (p : 0 ≤ ε) : Nearly μ ε P ↔ μ {x | ¬P x} ≤ .ofReal ε := (ENNReal.le_ofReal_iff_toReal_le (by finiteness) p).symm
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.mono_ae (h : Nearly μ ε P) (l : ε ≤ η) (k : ∀ᵐ x ∂μ, P x → Q x) : Nearly μ η Q :=
  (ENNReal.toReal_mono (by finiteness) (measure_mono_ae (k.mono fun _ => mt))).trans (h.le l)
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.mono (h : Nearly μ ε P) (l : ε ≤ η) (k : ∀ x, P x → Q x) : Nearly μ η Q := h.mono_ae l (.of_forall k)
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.imp (h : Nearly μ ε P) (k : ∀ x, P x → Q x) : Nearly μ ε Q := h.mono le_rfl k
protected theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.and (h : Nearly μ ε P) (k : Nearly μ η Q) : Nearly μ (ε + η) fun x => P x ∧ Q x := by
  simp only [Nearly, not_and_or, ofPred_or]; exact (measureReal_union_le ..).trans (add_le_add h k)
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.all {P : I → Ω → Prop} (s : Finset I) (h : ∀ i ∈ s, Nearly μ ε (P i)) : Nearly μ (s.card * ε) fun x => ∀ i ∈ s, P i x := by
  induction s using Finset.cons_induction with
  | empty => simp [Nearly]
  | cons i s n ih => simp only [Finset.forall_mem_cons] at h ⊢; exact (h.1.and (ih h.2)).le (by simp; linarith)

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.exists_set (h : Nearly μ ε P) : ∃ S, MeasurableSet S ∧ μ.real S ≤ ε ∧ ∀ x ∉ S, P x :=
  ⟨_, measurableSet_toMeasurable μ {x | ¬P x}, by rwa [Measure.real, measure_toMeasurable], fun _ n => by_contra fun k => n (subset_toMeasurable _ _ k)⟩

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.of_integral (i : Integrable f μ) (n : ∀ᵐ x ∂μ, 0 ≤ f x) (p : 0 < c) (h : ∫ x, f x ∂μ ≤ c * ε) : Nearly μ ε (f · ≤ c) :=
  (measureReal_mono fun _ k => le_of_not_ge k).trans (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg n i c).trans h) p)

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.integral_le_add (h : Nearly μ ε fun x => f x ≤ g x) (i : Integrable g μ) (n : ∀ x, 0 ≤ g x) (p : 0 ≤ B) (b : ∀ x, f x ≤ B) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ + ε * B := by
  obtain ⟨S, m, l, k⟩ := h.exists_set
  by_cases j : Integrable f μ
  · have s := (integrable_const (μ := μ) B).indicator m
    refine (integral_mono j (i.add s) fun x => ?_).trans (by grw [integral_add' i s, integral_indicator_const _ m, smul_eq_mul, l])
    by_cases e : x ∈ S <;> simp [e, k]; linarith [n x, b x]
  · rw [integral_undef j]; exact add_nonneg (integral_nonneg n) (mul_nonneg h.nonneg p)

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.integral_le (h : Nearly μ ε (f · ≤ c)) (n : 0 ≤ c) (p : 0 ≤ B) (b : ∀ x, f x ≤ B) : ∫ x, f x ∂μ ≤ μ.real univ * c + ε * B := by
  simpa using h.integral_le_add (integrable_const c) (fun _ => n) p b

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.swap {P : Ω → Ω' → Prop} (m : MeasurableSet {x : Ω × Ω' | P x.1 x.2}) (h : ∀ᵐ y ∂ν, Nearly μ ε (P · y)) (p : 0 < c)
    (l : ν.real univ * ε ≤ c * η) : Nearly μ η fun x => Nearly ν c (P x) := by
  have i := (integrable_const (μ := μ.prod ν) (1 : ℝ)).indicator m.compl
  have e (x) : ∫ y, {x : Ω × Ω' | P x.1 x.2}ᶜ.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν = ν.real {y | ¬P x y} :=
    integral_indicator_one (measurable_prodMk_left m.compl)
  have e' (y) : ∫ x, {x : Ω × Ω' | P x.1 x.2}ᶜ.indicator (fun _ => (1 : ℝ)) (x, y) ∂μ = μ.real {x | ¬P x y} :=
    integral_indicator_one (measurable_prodMk_right m.compl)
  refine (of_integral i.integral_prod_left (.of_forall fun x => e x ▸ measureReal_nonneg) p ?_).imp fun x k => (e x).ge.trans k
  rw [← integral_prod _ i, integral_prod_symm _ i]
  exact (integral_mono_ae i.integral_prod_right (integrable_const ε) (h.mono fun y k => (e' y).le.trans k)).trans (by simpa)

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.comp {φ : Ω' → Ω} (h : Nearly μ ε P) (m : MeasurePreserving φ ν μ) : Nearly ν ε fun y => P (φ y) :=
  (ENNReal.toReal_mono (by finiteness) (m.measure_preimage_le {x | ¬P x})).trans h

open Motives Real
open GaussianFoundations.Integers (PrimePlace placesOver window)
variable {Z Z' : Flow} {P : Z → Prop} {ξ : ℝ}

theorem GaussianFoundations.SlidingFunctions.Cells.preserving_mul (u : Z) (ξ) : MeasurePreserving (· * u) (onBand Z ξ) (onBand Z (ξ + Z.pos u)) := by
  convert (measurePreserving_mul_right volume u).restrict_preimage (band_measurableSet Z (ξ + Z.pos u))
  ext; simp [unitBand, add_right_comm ξ _ 1]

theorem GaussianFoundations.SlidingFunctions.Cells.preserving_onto (q : Onto Z' Z) (ξ) : MeasurePreserving q (onBand Z' ξ) (onBand Z ξ) := by
  convert q.measurePreserving.restrict_preimage (band_measurableSet Z ξ)
  ext; simp [unitBand, q.pos_hom]

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.mul (u : Z) (h : Nearly (onBand Z (ξ + Z.pos u)) ε P) : Nearly (onBand Z ξ) ε fun z => P (z * u) := h.comp (preserving_mul u ξ)
theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.onto (h : Nearly (onBand Z ξ) ε P) (q : Onto Z' Z) : Nearly (onBand Z' ξ) ε fun z => P (q z) := h.comp (preserving_onto q ξ)

theorem GaussianFoundations.SlidingFunctions.Cells.Nearly.translates [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] {θ : Ω → Z} {i : Ω → I} (s : I → ℝ) (m : Measurable θ)
    (m' : Measurable i) (e : ∀ x, Z.pos (θ x) = s (i x)) (h : ∀ᵐ x ∂μ, Nearly (onBand Z (ξ + s (i x))) ε P) (p : 0 < c)
    (l : μ.real univ * ε ≤ c * η) : Nearly (onBand Z ξ) η fun z => Nearly μ c fun x => P (z * θ x) := by
  choose S a b d using fun j => exists_set (μ := onBand Z (ξ + s j)) (P := P) le_rfl
  have : MeasurableSet {x : Z × I | x.1 ∉ S x.2} := measurableSet_setOfPred.2 (measurable_from_prod_countable_left fun j => (a j).compl.mem)
  refine (swap (P := fun z x => z * θ x ∉ S (i x)) (this.preimage (f := fun x : Z × Ω => (x.1 * θ x.2, i x.2)) (by fun_prop))
    (h.mono fun x k => mul (P := (· ∉ S (i x))) _ ?_) p l).imp fun _ k => k.imp fun _ => d _ _
  simpa only [e, Nearly, not_not, ofPred_mem_eq] using (b _).trans k

end
end
end
end

-- SlidingFunctions/Values/BackgroundMarking/Colours.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open Filter Topology MeasureTheory Set Metric
open scoped ENNReal
variable {Y Y' : Flow} {ν G : ℝ}

theorem integral_preimage_pos_eq_mul_integral_band {f : Y → ℝ} (m : Measurable f) (b : ∀ z, f z ∈ Icc 0 1) (i : ∀ z t, f (z * Y.real t) = f z) {I : Set ℝ} (s : MeasurableSet I) :
    ∫ z in Y.pos ⁻¹' I, f z = volume.real I * ∫ z in unitBand Y 0, f z := by
  let μ := (volume.withDensity fun z => .ofReal (f z)).map Y.pos
  have e {I} (s : MeasurableSet I) : μ I = ∫⁻ z in Y.pos ⁻¹' I, .ofReal (f z) := by
    rw [Measure.map_apply Y.measurable_pos s, withDensity_apply _ (Y.measurable_pos s)]
  have : SigmaFinite μ := Measure.sigmaFinite_of_le volume <| Measure.le_iff.2 fun I s => by
    rw [e s, ← Y.volume_preimage_pos s, ← setLIntegral_one]; exact lintegral_mono fun z => ENNReal.ofReal_le_one.2 (b z).2
  have : μ.IsAddLeftInvariant := ⟨fun t => Measure.ext fun I s => by
    rw [Measure.map_apply (by fun_prop) s, e s, e (s.preimage (by fun_prop)),
      ← (measurePreserving_mul_right volume (Y.real t)).setLIntegral_comp_preimage (Y.measurable_pos s) m.ennreal_ofReal]
    simp [i, preimage, add_comm]⟩
  simp only [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => (b z).1) m.aestronglyMeasurable, unitBand, ← e s, ← e measurableSet_Ico]
  conv_lhs => rw [measure_eq_sub_vadd μ volume (s := Ico 0 1) (by simp) (by simp)]
  simp [Measure.real, mul_comm]

structure IsColour (χ : Y → ℝ) : Prop where
  continuous : Continuous χ
  mem (z) : χ z ∈ Icc 0 1
  mul_real (z t) : χ (z * Y.real t) = χ z

theorem IsColour.phase {χ : Y → ℝ} (h : IsColour χ) (z) : χ (Y.phase z) = χ z := by rw [Y.phase_apply, Y.real_comm, h.mul_real]

structure CellColouring (P : (Y → ℝ) → Prop) (W : Set Y) (ν G : ℝ) where
  n : ℕ
  n_le : n ≤ G
  χ : Fin n → Y → ℝ
  (outer inner : Y → ℝ)
  smooth (i) : P (χ i)
  smooth_outer : P outer
  smooth_inner : P inner
  disjoint {i j z} : 0 < χ i z → 0 < χ j z → i = j
  near {i z z'} : 0 < χ i z → 0 < χ i z' → z * z'⁻¹ ∈ W
  core : Set Y
  measurable : MeasurableSet core
  mul_real (z t) : z * Y.real t ∈ core ↔ z ∈ core
  loss : Nearly (onBand Y 0) ν (· ∈ core)
  plateau {x} : x ∈ core → ∃ i, χ i x = 1 ∧ ∀ s s', 0 < outer s → 0 < outer s' → χ i (s * s'⁻¹ * x) = 1
  outer_eq {z} : 0 < inner z → outer z = 1
  le_inner : G⁻¹ ≤ ∫ z in unitBand Y 0, inner z
  outer_le : ∫ z in unitBand Y 0, outer z ≤ (1 + ν) * ∫ z in unitBand Y 0, inner z

def CellColouring.comap {P P'} {W : Set Y} (A : CellColouring P W ν G) (q : Y'.Hom Y) (c : ∀ χ, P χ → Continuous χ) (h : ∀ χ, P χ → P' (χ ∘ q)) :
    CellColouring P' (q ⁻¹' W) ν G :=
  have e {χ} (p : P χ) : ∫ z in unitBand Y' 0, (χ ∘ q) z = ∫ z in unitBand Y 0, χ z := by
    have m := preserving_onto (.ofHom q) 0
    exact (integral_map m.aemeasurable (c χ p).aestronglyMeasurable).symm.trans (by rw [m.map_eq])
  { n := A.n, n_le := A.n_le, χ i := A.χ i ∘ q, outer := A.outer ∘ q, inner := A.inner ∘ q, smooth i := h _ (A.smooth i)
    smooth_outer := h _ A.smooth_outer, smooth_inner := h _ A.smooth_inner, disjoint := A.disjoint, near a b := by simpa using A.near a b
    core := q ⁻¹' A.core, measurable := A.measurable.preimage (map_continuous q).measurable, mul_real := by simp [A.mul_real]
    loss := A.loss.onto (.ofHom q), plateau m := (A.plateau m).imp fun i k => ⟨k.1, fun _ _ a b => by simpa using k.2 _ _ a b⟩
    outer_eq := A.outer_eq, le_inner := e A.smooth_inner ▸ A.le_inner, outer_le := by rw [e A.smooth_inner, e A.smooth_outer]; exact A.outer_le }

def CellColouring.one {P : (Y → ℝ) → Prop} (h : P 1) (p : 0 ≤ ν) (l : 1 ≤ G) : CellColouring P univ ν G :=
  { n := 1, n_le := by simpa, χ _ := 1, outer := 1, inner := 1, smooth _ := h, smooth_outer := h, smooth_inner := h
    disjoint _ _ := Subsingleton.elim .., near _ _ := trivial, core := univ, measurable := .univ, mul_real := by simp
    loss := .of_forall mem_univ p, plateau := by simp, outer_eq _ := rfl, le_inner := by simpa [Measure.real] using inv_le_one_of_one_le₀ l
    outer_le := by simpa [Measure.real] }

theorem exists_compacts (μ : Measure Y) [IsFiniteMeasure μ] {r : ℝ} (p : 0 < r) (q : 0 < ν) : ∃ (n : ℕ) (K : Fin n → Set Y),
    (∀ i, IsCompact (K i) ∧ ∃ c, K i ⊆ ball c r) ∧ Pairwise (fun i j => Disjoint (K i) (K j)) ∧ Nearly μ ν fun z => Y.pos z = 0 → ∃ i, z ∈ K i := by
  obtain ⟨t, -, fin, cov⟩ := finite_approx_of_totallyBounded Y.isCompact_ker.totallyBounded _ p
  obtain ⟨n, c, rfl⟩ := fin.fin_embedding
  let B := disjointed fun i => ball (c i) r
  have m i : MeasurableSet (B i) := disjointedRec (fun _ _ h => h.diff measurableSet_ball) measurableSet_ball
  choose K s k l using fun i => (m i).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ε := .ofReal (ν / (n + 1))) (by positivity)
  refine ⟨n, K, fun i => ⟨k i, _, (s i).trans (disjointed_subset _ i)⟩, fun i j h => (disjoint_disjointed _ h).mono (s i) (s j), ?_⟩
  refine (Nearly.all (P := fun i z => z ∉ B i \ K i) (ε := ν / (n + 1)) .univ fun i _ => (Nearly.iff_le (by positivity)).2
    (by simpa only [not_not, ofPred_mem_eq] using (l i).le)).mono (by simp; field_simp; linarith) fun z h e => ?_
  obtain ⟨i, b⟩ := mem_iUnion.1 (show z ∈ ⋃ i, B i by rw [iUnion_disjointed]; simpa using cov e)
  exact ⟨i, by simpa [b] using h i⟩

theorem eventually_nonempty_cellColouring {P : ℝ → (Y → ℝ) → Prop} (h : ∀ {A U : Set Y}, IsClosed A → IsOpen U → A ⊆ U →
    ∃ χ, IsColour χ ∧ (∀ᶠ G in atTop, P G χ) ∧ (∀ z, Y.phase z ∈ A → χ z = 1) ∧ ∀ z, 0 < χ z → Y.phase z ∈ U) {ρ : ℝ} (p : 0 < ρ) (q : 0 < ν) :
    ∀ᶠ G in atTop, Nonempty (CellColouring (P G) {z | dist (Y.phase z) 1 < ρ} ν G) := by
  let μ := (onBand Y 0).map Y.phase
  have mp : MeasurePreserving Y.phase (onBand Y 0) μ := ⟨Y.continuous_phase.measurable, rfl⟩
  obtain ⟨n, K, k, d, loss⟩ := exists_compacts μ (by positivity : 0 < ρ / 4) q
  have : ∀ᶠ r in 𝓝[>] 0, ∀ i j, i ≠ j → Disjoint (thickening r (K i)) (thickening r (K j)) := by
    simp only [eventually_all]; intro i j e
    obtain ⟨r, p, s⟩ := (d e).exists_thickenings (k i).1 (k j).1.isClosed
    filter_upwards [Ioc_mem_nhdsGT p] with _ l using s.mono (thickening_mono l.2 _) (thickening_mono l.2 _)
  obtain ⟨r, dis, r0, r1⟩ := (this.and (Ioc_mem_nhdsGT (by positivity : 0 < ρ / 4))).exists
  choose χ _ sm one zero using fun i => h isClosed_cthickening isOpen_thickening (cthickening_subset_thickening' r0 (half_lt_self r0) (K i))
  have pos : 0 < μ.real (ball 1 (r / 4)) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
    rw [Measure.map_apply mp.measurable measurableSet_ball, Measure.restrict_apply' (band_measurableSet ..)]
    refine mt (measure_mono_null (inter_subset_inter_right _ (preimage_mono Ioo_subset_Ico_self)))
      (((isOpen_ball.preimage Y.continuous_phase).inter (isOpen_Ioo.preimage Y.continuous_pos)).measure_ne_zero _ ⟨Y.real 2⁻¹, ?_, by norm_num⟩)
    simpa [Y.phase_apply, Y.real_neg]
  obtain ⟨A, sub, cA, big⟩ := isOpen_ball.exists_lt_isCompact (μ := μ) (r := .ofReal (μ.real (ball (1 : Y) (r / 4)) / (1 + ν)))
    ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ _)).2 (div_lt_self pos (by linarith)))
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ _), ← Measure.real] at big
  obtain ⟨s, s0, sub'⟩ := cA.exists_cthickening_subset_open isOpen_ball sub
  obtain ⟨f, cf, sf, f1, f0⟩ := h isClosed_cthickening isOpen_ball sub'
  obtain ⟨g, cg, sg, g1, g0⟩ := h cA.isClosed isOpen_thickening (self_subset_thickening s0 A)
  have e {A} (m : MeasurableSet A) : μ.real A = ∫ z in unitBand Y 0, (Y.phase ⁻¹' A).indicator 1 z := by
    rw [integral_indicator_one (mp.measurable m), map_measureReal_apply mp.measurable m]
  have lg : μ.real A ≤ ∫ z in unitBand Y 0, g z := (e cA.measurableSet).trans_le <| integral_mono_of_nonneg (.of_forall (indicator_nonneg (by simp)))
    (.of_mem_Icc 0 1 cg.1.aemeasurable (.of_forall cg.2)) (.of_forall (indicator_le' (fun z m => (g1 z m).ge) fun z _ => (cg.2 z).1))
  have lf : ∫ z in unitBand Y 0, f z ≤ μ.real (ball 1 (r / 4)) := (integral_mono_of_nonneg (.of_forall fun z => (cf.2 z).1)
    ((integrable_const 1).indicator (mp.measurable measurableSet_ball))
    (.of_forall (le_indicator (fun z _ => (cf.2 z).2) fun z m => not_lt.1 (mt (f0 z) m)))).trans (e measurableSet_ball).ge
  have pg := (lt_of_le_of_lt (by positivity) big).trans_le (a := 0) lg
  filter_upwards [eventually_all.2 sm, sf, sg, eventually_ge_atTop (n : ℝ), tendsto_inv_atTop_zero.eventually_le_const pg] with G sm sf sg l l'
  refine ⟨n, l, χ, f, g, sm, sf, sg, fun a b => by_contra fun e => disjoint_left.1 (dis _ _ e) (zero _ _ a) (zero _ _ b), fun {i z z'} a b => ?_,
    Y.phase ⁻¹' ⋃ i, K i, mp.measurable (.iUnion fun i => (k i).1.measurableSet), fun z t => ?_, (loss.comp mp).imp (by simp), fun {x} m => ?_,
    fun a => f1 _ (thickening_subset_cthickening _ _ (g0 _ a)), l', ?_⟩
  · obtain ⟨c, s⟩ := (k i).2
    have (z) (a : 0 < χ i z) := mem_ball.1 (thickening_ball c r _ (thickening_subset_of_subset r s (zero i z a)))
    rw [mem_ofPred_eq, map_mul, map_inv, ← dist_mul_right _ _ (Y.phase z'), inv_mul_cancel_right, one_mul]
    linarith [this z a, this z' b, dist_triangle_right (Y.phase z) (Y.phase z') c]
  · rw [mem_preimage, map_mul, show Y.phase (Y.real t) = 1 by simp [Y.phase_apply, Y.real_neg], mul_one]; rfl
  · obtain ⟨i, m⟩ := mem_iUnion.1 m
    refine ⟨i, one i _ (self_subset_cthickening _ m), fun s s' a b => one i _ (mem_cthickening_of_dist_le _ _ _ _ m ?_)⟩
    have := Y.dist_mul_mul_le (Y.phase s) (Y.phase s')⁻¹ 1 1⁻¹
    rw [dist_inv_inv, ← dist_mul_right _ _ (Y.phase x), mul_inv_cancel, one_mul] at this
    simp only [map_mul, map_inv]; linarith [mem_ball.1 (f0 _ a), mem_ball.1 (f0 _ b)]
  · exact lf.trans ((div_le_iff₀' (by positivity)).1 (big.le.trans lg))

end GaussianFoundations.SlidingFunctions.Cells.Build
end
end

-- SlidingFunctions/Values/CellTranslates.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L]

def share {L : Lin} [Ranked L] (N X : L.Sub Unit) : ℝ := exc X N / (1 - rk N)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow}

variable (D Z) in
structure Stage where
  C : FullCurve D Z
  [sharp : C.Sharp]
  w : ℕ
  (t ε R b ι : ℝ)
  whole : ∃ n : ℕ, R = n
  big : 10000 ≤ R
  small : ε ≤ 1 / 10000
  inv_le : R⁻¹ ≤ ε
  one_le_b : 1 ≤ b
  wide : 4 * b ≤ w
  w_le : w ≤ R
  ι_le : ι ≤ (R ^ 3)⁻¹
  good (p : Nat.Primes) : R ≤ p → p ∈ C.good
  weight {P} : R ≤ exp P → |(window D 1 P).real univ - 1| ≤ ε
  (outer inner : Z → ℝ)
  open_outer : IsOpenProfile outer
  open_inner : IsOpenProfile inner
  outer_le (z) : outer z ≤ 1
  inner_le (z) : inner z ≤ outer z
  outer_eq {z} : 0 < inner z → outer z = 1
  pos_mem {z} : 0 < outer z → Z.pos z + t ∈ Ioo 0 ι
  mass_pos : 0 < mass inner
  mass_le : mass outer ≤ (1 + ε) * mass inner
  energy_outer : C.energy outer ≤ .ofReal (R * mass outer * exp (-t))
  energy_inner : C.energy inner ≤ .ofReal (R * mass inner * exp (-t))
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint S C.sites
  Y : Z → L.SubspaceFlag
  measurable_Y : SqMeasurable Y
  cellLawSupportedInIcc (z) : (Y z).LawSupportedIn (Icc (-b) b)
  mean_Y (z) : (Y z).mean = 0
  on_Y (z τ) : On S (Y z τ)
  cellSubbundle (z τ) : Bdl (Y z τ)
  ht_Y (z τ) : ht (Y z τ) ≤ R * exp (Z.pos z - t)
  free : Set ℝ
  mem_free {ξ} : R ≤ exp ξ → ξ ∈ free

instance fgx1442_1 : FoundationFieldType (@Stage.sharp) := @Stage.sharp

namespace Stage
variable (A : Stage D Z)

def K (h : ℝ) (z : Z) : L.Sub Unit := A.C.K A.w (Z.shift z (h • A.outer))

def K' (h : ℝ) (z : Z) : L.Sub Unit := A.C.K A.w (Z.shift z (h • A.inner))

def Under (u : ℝ) (z : Z) (X y : L.Sub Unit) : Prop := exc X (A.K' u z ⊔ y) ≤ A.ε * (1 - rk (A.K' u z))

structure Low (F τ : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (A.R ^ 4 * exp (-A.t)) X
  on : On (A.C.sites ∪ A.S) X
  under {u ξ} : u ≤ A.R⁻¹ → A.R ^ 6 ≤ u * exp ξ → F ≤ ξ → Nearly (onBand Z ξ) (A.ε ^ 2) fun z => A.Under u z X (A.Y z τ)

def IsMultiples (p : Nat.Primes) (T : ℝ → L.Sub Unit) : Prop := Antitone T ∧ (∀ a, Neutral (T a) ∧ On A.C.sites (T a)) ∧
  (∀ a ∈ Icc (0 : ℝ) A.w, rk (T a) = 1 - a / A.w) ∧ ∀ᵐ v ∂placesOver D p, ∀ (a h ξ : ℝ) (α : Z → ℝ), IsOpenProfile α → mass α < A.w →
    0 < h → α ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + 1 / 2)) → a ∈ Ioc (h * log p) A.w → ReductionLE v ((a - h * log p) * exp ξ * D.ord p v) (T a) (A.C.K A.w α)

structure Level (τ r : ℝ) (X : L.Sub Unit) : Prop extends A.Low 0 τ X where
  mem : r ∈ Icc 0 1
  rk_eq {ξ} : A.R ^ 7 ≤ exp ξ → Nearly (onBand Z ξ) (A.ε ^ 2) fun z => |rk (A.Y z τ) - r| ≤ A.ε
  le_share {h} (ξ) : h ∈ Icc A.R⁻¹ A.R → Nearly (onBand Z ξ) A.ε fun z => Z.pos z ∈ A.free → r - A.ε ≤ share (A.K h z) X
  le_rk : r * (A.w - 4 * A.b) - A.ε ≤ A.w * rk X
  chain {p : Nat.Primes} {T c} : log p ≤ A.ε⁻¹ → A.IsMultiples p T → c ∈ Icc 0 (A.w - 4 * A.b) →
    ∃ F Ξ, A.Low F τ Ξ ∧ r * c - A.ε ≤ A.w * exc Ξ (T c)

def HasLevels : Prop := ∀ c, ∃ τ ∈ Icc c (c + A.ε), ∃ r X, A.Level τ r X

structure Tiles : Prop where
  finite : Finite Z.ker
  eq_real {z} : 0 < A.outer z → z = Z.real (Z.pos z)
  le_mass : (1 - A.ε) * A.ι ≤ Nat.card Z.ker * mass A.outer

end Stage

variable (T : Tower D Z)

structure Models (m : Z → L.SubspaceFlag) (t η : ℝ) (S : Set Site) (q : Onto Z Z') (A : Stage D Z') : Prop where
  levels : A.HasLevels
  frob (ω) : A.C.frob ω = q (T.θ ω)
  t_eq : A.t = t
  subset : S ⊆ A.S
  near (ξ) : ∫ z in unitBand Z ξ, d2 (A.Y (q z)) (T.avg m t z) ≤ η

class HasModels : Prop where
  fine (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ (t) (S : Set Site), S.Countable →
    ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t ((j : ℝ) ^ a)⁻¹ S q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧
      A.R = j ^ K ∧ A.Tiles ∧ ∀ p : Nat.Primes, inertia p ≤ H → p ∈ A.C.good
  steady (B : ℝ) : ∀ η > 0, ∃ b : ℕ, ∃ δ > 0, ∀ w ≥ 4 * b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000), ∀ U ∈ 𝓝 (1 : Z), ∃ K > (0 : ℕ), ∀ᶠ j : ℕ in atTop,
    ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m → ∀ (t) (S : Set Site) (p : Nat.Primes), S.Countable →
    ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t η S q A ∧ A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = j ^ K ∧ Icc (-2) (-1) ⊆ A.free ∧
      (inertia p ≤ H → (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) → p ∈ A.C.good)
  fixed {B ξ m} {x y : ℝ} : IsMarking B ξ m → (∀ ζ, -Z.pos ζ ∈ Icc x y → m ζ = 0) → ∀ η > 0, ∃ b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ (t) (S : Set Site), S.Countable → ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t η S q A ∧ A.b = b ∧ A.ε = ε ∧ Icc x y ⊆ A.free

end GaussianFoundations.SlidingFunctions.Cells
end
end

-- SlidingFunctions/Values/Cell.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
open Rules (IsOpenProfile mass comass)

section
variable {L : Lin} [Ranked L] {N X Y : L.Sub Unit}

theorem share_nonneg (N X : L.Sub Unit) : 0 ≤ share N X := div_nonneg (exc_nonneg ..) (sub_nonneg.2 (rk_le_one N))
theorem share_le_one (N X : L.Sub Unit) : share N X ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right (rk_le_one _) _) (sub_nonneg.2 (rk_le_one N))
theorem share_mono (h : X ≤ Y) : share N X ≤ share N Y := div_le_div_of_nonneg_right (excess_mono₃ h le_rfl) (sub_nonneg.2 (rk_le_one N))
@[simp] theorem share_sup_self : share N (X ⊔ N) = share N X := by simp [share, exc]

end

namespace Stage
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (A : Stage D Z) {h u d P : ℝ} {ψ : Z → ℝ}
  {ω : PrimePlace L}

theorem R_pos : 0 < A.R := by linarith [A.big]
theorem one_le_R : 1 ≤ A.R := by linarith [A.big]
theorem ε_pos : 0 < A.ε := (inv_pos.2 A.R_pos).trans_le A.inv_le
theorem b_pos : 0 < A.b := one_pos.trans_le A.one_le_b
theorem four_le_w : (4 : ℝ) ≤ A.w := by linarith [A.wide, A.one_le_b]
theorem w_pos : (0 : ℝ) < A.w := four_pos.trans_le A.four_le_w
theorem pow_le (m n : ℕ) (l : m ≤ n := by norm_num) : A.R ^ m ≤ A.R ^ n := pow_le_pow_right₀ A.one_le_R l
theorem le_pow (n : ℕ) (l : n ≠ 0 := by norm_num) : A.R ≤ A.R ^ n := le_self_pow₀ A.one_le_R l
theorem gap (m n : ℕ) (l : m < n := by norm_num) : 10000 * A.R ^ m ≤ A.R ^ n := by
  have := A.R_pos; grw [A.big, ← pow_succ', A.pow_le _ n l]

theorem ι_pos : 0 < A.ι := by
  by_contra! n
  exact A.mass_pos.not_ge (integral_nonpos fun z => (A.inner_le z).trans (not_lt.1 fun p => by have := A.pos_mem p; linarith [this.1, this.2]))

theorem ι_le_inv : A.ι ≤ A.R⁻¹ := A.ι_le.trans (inv_anti₀ A.R_pos (A.le_pow 3))
theorem ι_small : A.ι ≤ 1 / 10000 := A.ι_le_inv.trans (A.inv_le.trans A.small)

theorem exp_ι : exp A.ι ≤ 1 + 2 * A.ι := by
  have := abs_exp_sub_one_le (x := A.ι); rw [abs_of_pos A.ι_pos] at this; linarith [(abs_le.1 (this (by linarith [A.ι_small]))).2]

theorem mass_inner_le : mass A.inner ≤ mass A.outer := Rules.mass_mono A.open_inner.profile A.open_outer.profile A.inner_le

theorem mass_outer_le : mass A.outer ≤ A.ι := by
  have m : MeasurableSet (Z.pos ⁻¹' Ioo (-A.t) (A.ι - A.t)) := Z.measurable_pos measurableSet_Ioo
  refine (integral_mono_of_nonneg (g := indicator _ 1) (.of_forall A.open_outer.nonneg) ((integrable_indicator_iff m).2
    (integrableOn_const (by simp [Z.volume_preimage_pos]))) (.of_forall fun z => le_indicator_apply (fun _ => A.outer_le z) fun n => not_lt.1 fun p => n ?_)).trans ?_
  · have := A.pos_mem p; constructor <;> linarith [this.1, this.2]
  · simp [integral_indicator_one m, Measure.real, Z.volume_preimage_pos, A.ι_pos.le]

def μ : ℝ := mass A.outer / A.w
def μ' : ℝ := mass A.inner / A.w

theorem μ'_pos : 0 < A.μ' := div_pos A.mass_pos A.w_pos
theorem μ'_le : A.μ' ≤ A.μ := div_le_div_of_nonneg_right A.mass_inner_le A.w_pos.le
theorem μ_pos : 0 < A.μ := A.μ'_pos.trans_le A.μ'_le
theorem μ_le : A.μ ≤ (1 + A.ε) * A.μ' := by unfold μ μ'; grw [A.mass_le, mul_div_assoc]

theorem isOpen_outer (p : 0 ≤ h) (z) : IsOpenProfile (Z.shift z (h • A.outer)) := (A.open_outer.smul p).shift z
theorem isOpen_inner (p : 0 ≤ h) (z) : IsOpenProfile (Z.shift z (h • A.inner)) := (A.open_inner.smul p).shift z

theorem mul_outer_le (l : h ≤ A.R) : h * mass A.outer ≤ (A.R ^ 2)⁻¹ := by
  have := A.R_pos; have := A.mass_pos.trans_le A.mass_inner_le
  grw [l, A.mass_outer_le, A.ι_le]; field_simp; rfl

theorem mul_outer_le_one (l : h ≤ A.R) : h * mass A.outer ≤ 1 := (A.mul_outer_le l).trans (inv_le_one_of_one_le₀ (one_le_pow₀ A.one_le_R))

theorem mul_inner_le_one (l : h ≤ A.R) : h * mass A.inner ≤ 1 := by
  have := A.R_pos; have := A.mass_pos; grw [l, A.mass_inner_le, A.mul_outer_le_one le_rfl]

theorem fits (l : h ≤ A.R) (z) : mass (Z.shift z (h • A.outer)) < A.w := by simp; linarith [A.mul_outer_le_one l, A.four_le_w]
theorem fits' (l : h ≤ A.R) (z) : mass (Z.shift z (h • A.inner)) < A.w := by simp; linarith [A.mul_inner_le_one l, A.four_le_w]

theorem rk_K (p : 0 ≤ h) (l : h ≤ A.R) (z) : rk (A.K h z) = 1 - h * A.μ := by
  rw [K, A.C.rk_K (A.isOpen_outer p z) (A.fits l z)]; simp [μ, mul_div_assoc]
theorem rk_K' (p : 0 ≤ h) (l : h ≤ A.R) (z) : rk (A.K' h z) = 1 - h * A.μ' := by
  rw [K', A.C.rk_K (A.isOpen_inner p z) (A.fits' l z)]; simp [μ', mul_div_assoc]

@[simp] theorem K_zero (z) : A.K 0 z = ⊤ := eq_of_le_of_rk_le le_top (by simp [A.rk_K le_rfl A.R_pos.le])
theorem on_K (h z) : On A.Sᶜ (A.K h z) := On.mono (A.C.on_K ..) A.disjoint.subset_compl_left
theorem on_K' (h z) : On A.Sᶜ (A.K' h z) := On.mono (A.C.on_K ..) A.disjoint.subset_compl_left

theorem K_anti (p : 0 ≤ u) (k : u ≤ h) (l : h ≤ A.R) (z) : A.K h z ≤ A.K u z :=
  A.C.K_anti (A.isOpen_outer p z) (A.isOpen_outer (p.trans k) z) (A.fits l z) fun _ => mul_le_mul_of_nonneg_right k (A.open_outer.nonneg _)

theorem K_le_K' (p : 0 ≤ u) (k : u ≤ h) (l : h ≤ A.R) (z) : A.K h z ≤ A.K' u z :=
  A.C.K_anti (A.isOpen_inner p z) (A.isOpen_outer (p.trans k) z) (A.fits l z) fun _ => mul_le_mul k (A.inner_le _) (A.open_inner.nonneg _) (p.trans k)

theorem uniformContinuous_K (p : 0 ≤ h) (l : h ≤ A.R) : UniformContinuous (A.K h) :=
  A.C.uniformContinuous_K (A.open_outer.smul p) (by simpa using A.fits l 1)
theorem uniformContinuous_K' (p : 0 ≤ h) (l : h ≤ A.R) : UniformContinuous (A.K' h) :=
  A.C.uniformContinuous_K (A.open_inner.smul p) (by simpa using A.fits' l 1)

private theorem ht_cell (o : IsOpenProfile ψ) (s : ∀ z, ψ z ≤ A.outer z) (e : A.C.energy ψ ≤ .ofReal (A.R * mass ψ * exp (-A.t))) (p : 0 < h) (l : h ≤ A.R)
    (z) (f : mass (Z.shift z (h • ψ)) < A.w) :
    Bdl (A.C.K A.w (Z.shift z (h • ψ))) ∧ ht (A.C.K A.w (Z.shift z (h • ψ))) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (h * (mass ψ / A.w)) := by
  have := A.R_pos; have := A.w_pos; have := Rules.mass_nonneg o.profile
  rw [Rules.mass_shift] at f
  have n : A.C.energy (h • ψ) ≠ ⊤ := A.C.energy_const_smul o p ▸ ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (by simp) e)
  have c : comass ψ ≤ 2 * exp (-A.t) * mass ψ := by
    rw [mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (Z.exp_pos x).le (o.nonneg x)) (o.profile.integrable.const_mul _) (.of_forall fun x => ?_)
    obtain k | k := (o.nonneg x).eq_or_lt
    · simp [← k]
    refine mul_le_mul_of_nonneg_right ?_ k.le
    grw [Flow.exp, show Z.pos x ≤ A.ι + -A.t by linarith [(A.pos_mem (k.trans_le (s x))).2], exp_add, show exp A.ι ≤ 2 by linarith [A.exp_ι, A.ι_small]]
  refine (A.C.ht_K_shift (o.smul p.le) f n z).imp_right fun k => ?_
  have := Z.exp_pos z
  grw [k, A.C.ht_K_le (o.smul p.le) f n, Rules.comass_smul, c, A.C.energy_const_smul o p, ENNReal.toReal_ofReal_mul _ _ (by positivity),
    ENNReal.toReal_le_of_le_ofReal (by positivity) e]
  calc _ = (2 * A.w + h * A.R) * exp (Z.pos z - A.t) * (h * (mass ψ / A.w)) := by rw [sub_eq_add_neg, exp_add, Flow.exp]; field_simp
    _ ≤ _ := by gcongr; grw [A.w_le, l]; nlinarith [A.gap 2 3, A.gap 1 3]

theorem ht_K (p : 0 ≤ h) (l : h ≤ A.R) (z) : Bdl (A.K h z) ∧ ht (A.K h z) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (h * A.μ) := by
  obtain rfl | p := p.eq_or_lt
  · simp
  · exact A.ht_cell A.open_outer (fun _ => le_rfl) A.energy_outer p l z (A.fits l z)

theorem ht_K' (p : 0 < h) (l : h ≤ A.R) (z) : Bdl (A.K' h z) ∧ ht (A.K' h z) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (h * A.μ') :=
  A.ht_cell A.open_inner A.inner_le A.energy_inner p l z (A.fits' l z)

structure At (ω : PrimePlace L) : Prop extends LiesOver D ω.1 ω.2 where
  sharp : A.C.SharpAt ω.1 ω.2

theorem ae_at {p} (g : p ∈ A.C.good) : ∀ᵐ v ∂placesOver D p, A.At (p, v) := by
  filter_upwards [ae_liesOver D p, A.C.sharp g] with v a b using ⟨a, b⟩

theorem ae_window (f : A.R ≤ exp P) {ι} : ∀ᵐ ω ∂window D ι P, A.At ω := Marks.ae_window fun p m =>
  A.ae_at (A.good p (f.trans ((le_log_iff_exp_le (Integers.prime_pos p)).1 m.1)))

theorem window_le (f : A.R ≤ exp P) : (window D 1 P).real univ ≤ 2 := by linarith [(abs_le.1 (A.weight f)).2, A.small]

variable {A} in
theorem At.crosses (o : A.At ω) (p : 0 ≤ u) (q : 0 < d) (e : u + d ≤ h) (l : h ≤ A.R) (z) (k : ℕ) :
    ReductionLE ω.2 (D.thick d (Z.pos z - A.t) ω) (A.K h z) (A.K' u (z * A.C.frob ω ^ k)) := by
  rw [PrimeDivisors.thick, mul_right_comm d]
  refine o.sharp.crossing k (A.isOpen_outer (by linarith) z) (A.isOpen_inner p _) (A.fits l z) (by positivity) fun x => ?_
  change 0 < u * A.inner _ → u * A.inner _ + _ ≤ h * A.outer (x * z⁻¹)
  rw [Prod.mk.eta, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  intro s
  have a := A.outer_eq (pos_of_mul_pos_right s p)
  have b := (A.pos_mem (a ▸ one_pos)).1
  grw [A.inner_le, a, Flow.exp, mul_div_assoc, ← exp_sub, exp_le_one_iff.2 (by simp at b; linarith)]; simpa

theorem bddFlags_Y : BddFlags A.Y := ⟨A.measurable_Y, A.b, fun z => sqrt_le_iff.2 ⟨A.b_pos.le,
  (integral_mono_ae (A.Y z).integrable_sq (integrable_const (A.b ^ 2)) (Eventually.mono (A.cellLawSupportedInIcc z) fun _ k => sq_le_sq' k.1 k.2)).trans (by simp)⟩⟩

end GaussianFoundations.SlidingFunctions.Cells.Stage
end
end

-- SlidingFunctions/Values/Layers.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos locDist)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {v : L.Place} {s d Δ a h u x y P : ℝ}
  {ω : PrimePlace L} {X : L.Sub Unit}

theorem Nearly.of_meanLE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {c ε : ℝ} (h : Marks.MeanLE μ a f)
    (n : ∀ x, 0 ≤ f x) (p : 0 < c) (l : a ≤ c * ε) : Nearly μ ε (f · ≤ c) :=
  let ⟨_, i, j, k⟩ := h; (Nearly.of_integral i (k.mono fun x => (n x).trans) p (j.trans l)).mono_ae le_rfl (k.mono fun _ => le_trans)

theorem exc_redAt_le_exc_redAt_of_le (r : RegularPlace v) (p : 0 < s) (l : s ≤ d) (X Y : L.Sub Unit) :
    exc (redAt v s X) (redAt v s Y) ≤ exc (redAt v d X) (redAt v d Y) := by
  have := Integers.monotone_locDist v X Y l
  simpa [r.locDist_eq p, r.locDist_eq (p.trans_le l), dist_eq_two_mul_excess] using this

theorem excess_redAt_le (v a) (X Y : L.Sub Unit) : exc (redAt v a X) (redAt v a Y) ≤ exc X Y := by
  simpa [exc] using rk_mono ((redAt v a).sup_le X Y)

theorem thick_eq (h ξ) (ω : PrimePlace L) : D.thick h ξ ω = h * D.thick 1 ξ ω := by simp [PrimeDivisors.thick, mul_assoc]

theorem layer_step {A A₁ A₂ B : L.Sub Unit} {W : (Loc v Δ).Sub Unit} (r : RegularPlace v) (p : 0 < s) (sd : s ≤ d) (dΔ : d ≤ Δ) (x : X ≤ A) (b : B ≤ A)
    (a : A₂ ≤ A) (one : ReductionLE v s A₁ B) (two : ReductionLE v d A₂ B) (xw : redAt v Δ X ≤ W) (bw : redAt v Δ B ≤ W) :
    Δ * exc (redAt v Δ A) W + d * (exc (redAt v s X) (redAt v s A₁) - (rk B - rk A₁)) ≤
      Δ * exc (redAt v Δ A₂) W + Δ * (rk A - rk (redAt v Δ A₂ ⊔ redAt v Δ B)) := by
  have q := p.trans_le sd
  have e₁ := mul_excess_layerAt_le v (.lower q dΔ) (redAt v Δ X) (redAt v Δ A₂ ⊔ redAt v Δ B)
  simp only [lower_sup, layerAt_redAt, sup_of_le_right (two.le r q)] at e₁
  have e₂ := excess_triangle₄ (redAt v s X) (redAt v s B) (redAt v s A₁)
  grw [excess_of_ge₂ (one.le r p), exc_redAt_le_exc_redAt_of_le r p sd X B, Spec.rk_eq, Spec.rk_eq] at e₂
  have e₃ := excess_triangle₄ (redAt v Δ A) (redAt v Δ X ⊔ (redAt v Δ A₂ ⊔ redAt v Δ B)) W
  grw [excess_sup_le₂, excess_sup_le₂, excess_eq_zero₂.2 xw, excess_eq_zero₂.2 bw,
    excess_of_ge₂ (sup_le ((redAt v Δ).mono x) (sup_le ((redAt v Δ).mono a) ((redAt v Δ).mono b))), Spec.rk_eq] at e₃
  have := q.trans_le dΔ
  grw [e₂, e₃, add_sub_cancel_right, e₁]; unfold exc; linarith

namespace Stage
variable {A : Stage D Z}

theorem At.corank_le (o : A.At ω) (p : 0 ≤ y) (l : y ≤ A.R) (q : 0 ≤ u) (k : u ≤ A.R) (n : 0 < a) (z) :
    a * (1 - rk (redAt ω.2 a (A.K y z) ⊔ redAt ω.2 a (A.K' u (z * A.C.frob ω)))) ≤ D.thick y (Z.pos z - A.t) ω * (1 + 2 * A.ι) * (u * A.μ') := by
  have f := A.isOpen_outer p z; have g := A.isOpen_inner q (z * A.C.frob ω)
  have e (x) : Z.shift (z * A.C.frob ω) (u • A.inner) (x * A.C.frob (ω.1, ω.2)) = u * A.inner (x * z⁻¹) := by
    change u * _ = _; rw [Prod.mk.eta, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  have m {x} (s : 0 < A.outer (x * z⁻¹)) : Z.pos x ∈ Icc (Z.pos z - A.t) (Z.pos z - A.t + A.ι) := by
    have := A.pos_mem s; simp at this; constructor <;> linarith
  have s : Icc (Z.pos z - A.t) (Z.pos z - A.t + A.ι) ⊆ Icc (Z.pos z - A.t) (Z.pos z - A.t + 1 / 2) := by gcongr; linarith [A.ι_small]
  have c := o.sharp.corank_le (w := A.w) f g (by
    have := Rules.mass_sup_add_inf f.profile g.profile; simp only [Rules.mass_shift, Rules.mass_smul] at this
    linarith [Rules.mass_nonneg (f.inf g).profile, A.mul_outer_le_one l, A.mul_inner_le_one k, A.four_le_w]) o.regular
    (fun x i => s (m (pos_of_mul_pos_right i p))) (fun x i => s (m ((pos_of_mul_pos_right (e x ▸ i) q).trans_le (A.inner_le _)))) n
  have i : ∫ x, Z.exp x * Z.shift z (y • A.outer) x * (u * A.inner (x * z⁻¹)) ≤ exp (Z.pos z - A.t + A.ι) * y * mass (Z.shift z (u • A.inner)) := by
    rw [mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (mul_nonneg (Z.exp_pos x).le (f.nonneg x)) ((A.isOpen_inner q z).nonneg x))
      ((A.isOpen_inner q z).profile.integrable.const_mul _) (.of_forall fun x => ?_)
    change exp _ * (y * _) * _ ≤ _ * (u * _)
    obtain j | j := (A.open_inner.nonneg (x * z⁻¹)).eq_or_lt
    · simp [← j]
    · have : 0 < A.inner (x * z⁻¹) := j
      rw [A.outer_eq j, mul_one]; gcongr; exact (m (j.trans_le (A.inner_le _))).2
  have := o.pos; have := log_prime_pos ω.1; have := A.w_pos; have := A.mass_pos
  simp only [e] at c
  grw [i, Rules.mass_shift, Rules.mass_smul, exp_add, A.exp_ι, mul_assoc] at c
  exact le_of_mul_le_mul_left (c.trans_eq (by unfold PrimeDivisors.thick μ'; field_simp)) A.w_pos

theorem At.step (o : A.At ω) (z) (X : L.Sub Unit) (px : 0 ≤ x) (pu : 0 ≤ u) (ua : u < a) (ay : a ≤ y) (yh : y ≤ h) (l : x + y ≤ A.R) :
    letI r (h) := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
    h * exc (r h (A.K x z)) (r h X ⊔ r h (A.K' u (z * A.C.frob ω))) +
      (y - u) * (exc (r (a - u) (X ⊓ A.K x z)) (r (a - u) (A.K (x + a) z)) - (a * A.μ - u * A.μ')) ≤
        h * exc (r h (A.K (x + y) z)) (r h X ⊔ r h (A.K' u (z * A.C.frob ω))) + y * (1 + 2 * A.ι) * (u * A.μ') := by
  have f := A.isOpen_outer px z; have g := A.isOpen_inner pu (z * A.C.frob ω)
  have xR : x ≤ A.R := by linarith
  have uR : u ≤ A.R := by linarith
  have ph := Marks.thick_pos o.1 (h := h) (by linarith) (Z.pos z - A.t)
  have m : mass (Z.shift z (x • A.outer) + Z.shift (z * A.C.frob ω) (u • A.inner)) = x * mass A.outer + u * mass A.inner := by
    simp [Rules.mass_add f.profile g.profile]
  have w : _ < (A.w : ℝ) := m.trans_lt (by linarith [A.mul_outer_le_one xR, A.mul_inner_le_one uR, A.four_le_w])
  obtain ⟨B, rB, b₁, b₂, same⟩ : ∃ B, rk B = 1 - x * A.μ - u * A.μ' ∧ B ≤ A.K x z ∧ B ≤ A.K' u (z * A.C.frob ω) ∧ ∀ c ∈ Icc 0 y, ∀ d > 0,
      locDist ω.2 d (A.K (x + c) z) B = locDist ω.2 d (A.K c z) (A.K' u (z * A.C.frob ω)) := by
    refine ⟨_, (A.C.rk_K (f.add g) w).trans (by rw [m, μ, μ']; ring), A.C.K_anti f (f.add g) w (le_add_of_nonneg_right g.nonneg),
      A.C.K_anti g (f.add g) w (le_add_of_nonneg_left f.nonneg), fun c k d p => ?_⟩
    have j := A.isOpen_outer k.1 z
    rw [K, add_smul]
    refine o.sharp.locDist_add (χ := Z.shift z (x • A.outer)) (φ := Z.shift z (c • A.outer)) j g f ?_ p
    have := Rules.mass_sup_add_inf j.profile g.profile; simp only [Rules.mass_shift, Rules.mass_smul] at this ⊢
    linarith [Rules.mass_nonneg (j.inf g).profile, A.mul_outer_le_one (h := x + c) (by linarith [k.2]), A.mul_inner_le_one uR, A.four_le_w]
  have cross (c) (p : u < c) (k : c ≤ y) : ReductionLE ω.2 (D.thick (c - u) (Z.pos z - A.t) ω) (A.K (x + c) z) B := by
    have := o.crosses (h := c) pu (sub_pos.2 p) (by simp) (by linarith) z 1
    rw [pow_one] at this
    rw [ReductionLE, same c ⟨by linarith, k⟩ _ (Marks.thick_pos o.1 (sub_pos.2 p) _), this, rB, A.rk_K, A.rk_K, A.rk_K'] <;> linarith
  have key := layer_step (X := X ⊓ A.K x z) (W := redAt ω.2 (D.thick h (Z.pos z - A.t) ω) X ⊔ redAt _ _ (A.K' u (z * A.C.frob ω))) o.regular
    (Marks.thick_pos o.1 (sub_pos.2 ua) _) (Marks.thick_le o.1 (by linarith) (by linarith) le_rfl) (Marks.thick_le o.1 (by linarith) (by linarith) le_rfl)
    inf_le_right b₁ (A.K_anti px (by linarith) l z) (cross a ua ay) (cross y (by linarith) le_rfl)
    (le_sup_of_le_left ((redAt _ _).mono inf_le_left)) (le_sup_of_le_right ((redAt _ _).mono b₂))
  have e := same y ⟨by linarith, le_rfl⟩ _ ph
  simp only [o.regular.locDist_eq ph, dist_eq_two_mul_excess, exc, Spec.rk_eq] at e
  rw [rB, A.rk_K (by linarith) l, A.rk_K (by linarith) (by linarith), A.rk_K' pu uR] at e
  have c := o.corank_le (y := y) (by linarith) (by linarith) pu uR ph z
  rw [rB, A.rk_K px xR, A.rk_K (h := x + a) (by linarith) (by linarith)] at key
  refine le_of_mul_le_mul_left ?_ (Marks.thick_pos o.1 one_pos (Z.pos z - A.t))
  generalize exc (redAt ω.2 (D.thick h _ ω) (A.K x z)) _ = c₁, exc (redAt ω.2 (D.thick h _ ω) (A.K (x + y) z)) _ = c₂,
    rk (redAt ω.2 (D.thick h _ ω) (A.K (x + y) z) ⊔ redAt _ _ B) = r₁, rk (redAt ω.2 (D.thick h _ ω) (A.K y z) ⊔ _) = r₂ at key e c ⊢
  rw [show 1 - x * A.μ - r₁ = 1 - r₂ by linarith] at key
  grw [c, thick_eq h, thick_eq y, thick_eq (y - u)] at key; linarith

variable (A) in
def probe (h : ℝ) : ℝ := h / A.R ^ 2 - h / A.R ^ 3

theorem testHeight_mem_Ico (p : 0 < h) : A.probe h ∈ Ico (h / A.R ^ 2 / 2) (h / A.R ^ 2) := by
  have := A.R_pos; exact ⟨by unfold probe; field_simp; linarith [A.big], sub_lt_self _ (by positivity)⟩

theorem probe_pos_of_pos (p : 0 < h) : 0 < A.probe h := lt_of_lt_of_le (by have := A.R_pos; positivity) (testHeight_mem_Ico p).1

theorem probe_le_inv (p : 0 < h) (l : h ≤ A.R) : A.probe h ≤ A.R⁻¹ := by have := A.R_pos; grw [(testHeight_mem_Ico p).2.le, l]; field_simp; rfl

theorem rank_kernel_probe (p : 0 < h) (l : h ≤ A.R) (z) : rk (A.K' (A.probe h) z) = 1 - A.probe h * A.μ' :=
  A.rk_K' (probe_pos_of_pos p).le (by linarith [probe_le_inv p l, A.inv_le, A.small, A.big]) z

theorem At.le_image (o : A.At ω) (z) (p : 0 < h) (l : 2 * h ≤ A.R) :
    letI r (h) := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
    letI K (i : ℕ) := A.K (i * (h / A.R ^ 2)) z
    ∑ i ∈ .range (⌊A.R⌋₊ ^ 2 + 1), (exc (X ⊓ K i) (K (i + 1)) - exc (r (h / A.R ^ 3) (X ⊓ K i)) (r _ (K (i + 1)))) ≤ A.R * (A.probe h * A.μ') →
      share (A.K h z) X ≤ share (r h (A.K' (A.probe h) (z * A.C.frob ω))) (r h X) + 9 * A.ε := by
  obtain ⟨n, hn⟩ := A.whole
  have pR := A.R_pos; have big := A.big; have pu := A.probe_pos_of_pos p; have pμ := A.μ'_pos; have pε := A.ε_pos
  have hR : h ≤ A.R := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = h / A.R ^ 2 := ⟨_, rfl⟩
  have pa : 0 < a := by rw [ha]; positivity
  have eh : h = A.R ^ 2 * a := by rw [ha]; field_simp
  have ua : A.probe h < a := ha ▸ (testHeight_mem_Ico p).2
  have top {x} (k : x ≤ A.R ^ 2 + 1 + A.R) : x * a ≤ A.R := by grw [k, show A.R ^ 2 + 1 + A.R ≤ 2 * A.R ^ 2 by nlinarith]; linarith
  rw [show h / A.R ^ 3 = a - A.probe h by simp [probe, ha], ← ha, show ⌊A.R⌋₊ = n by simp [hn], Finset.sum_sub_distrib]
  set K' := A.K' (A.probe h) (z * A.C.frob ω)
  let r := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
  let c (i : ℕ) := exc (r (A.K (i * a) z)) (r X ⊔ r K')
  have ph := Marks.thick_pos o.1 p (Z.pos z - A.t)
  have len : A.R * (1 + 2 * A.ι) ≤ A.R + 2 := by grw [A.ι_le_inv]; field_simp; rfl
  have step (i) (m : i ∈ Finset.range (n ^ 2 + 1)) : A.R ^ 2 * c i + (A.R - 1) * (exc (redAt ω.2 (D.thick (a - A.probe h) (Z.pos z - A.t) ω)
      (X ⊓ A.K (i * a) z)) (redAt _ _ (A.K (↑(i + 1) * a) z))) ≤ A.R ^ 2 * c (n + i) + (A.R * (a * A.μ) + 2 * (A.probe h * A.μ')) := by
    have : (i : ℝ) ≤ A.R ^ 2 + 1 := hn ▸ mod_cast (Finset.mem_range.1 m).le
    have k := o.step (h := h) (x := i * a) (y := A.R * a) z X (by positivity) pu.le ua (by nlinarith) (by rw [eh]; gcongr; exact A.le_pow 2)
      (by rw [← add_mul]; exact top (by linarith))
    rw [show i * a + a = ↑(i + 1) * a by push_cast; ring, show i * a + A.R * a = ↑(n + i) * a by push_cast [hn]; ring] at k
    change h * c i + _ ≤ h * c (n + i) + _ at k
    have q := exc_nonneg (redAt ω.2 (D.thick (a - A.probe h) (Z.pos z - A.t) ω) (X ⊓ A.K (i * a) z)) (redAt _ _ (A.K (↑(i + 1) * a) z))
    have g : A.probe h * A.μ' ≤ a * A.μ := by grw [ua, A.μ'_le]
    refine le_of_mul_le_mul_left ?_ pa
    linear_combination k + (c (n + i) - c i) * eh + mul_le_mul_of_nonneg_right ua.le q + A.probe h * g + a * (A.probe h * A.μ') * len
  have last (i) (m : i ∈ Finset.range n) : c (n ^ 2 + 1 + i) = 0 := by
    have : (i : ℝ) ≤ A.R := hn ▸ mod_cast (Finset.mem_range.1 m).le
    refine excess_eq_zero₂.2 (le_sup_of_le_right ?_)
    simpa only [pow_one] using (o.crosses (h := ((n ^ 2 + 1 + i : ℕ) : ℝ) * a) pu.le p (by push_cast [← hn]; linarith [mul_nonneg i.cast_nonneg pa.le])
      (top (by push_cast [← hn]; linarith)) z 1).le o.regular ph
  have first (i) (m : i ∈ Finset.range n) : A.R ^ 2 * c 0 - (A.R + 2) * (A.probe h * A.μ') ≤ A.R ^ 2 * c i := by
    have : (i : ℝ) ≤ A.R := hn ▸ mod_cast (Finset.mem_range.1 m).le
    have k := o.corank_le (y := i * a) (by positivity) (top (by nlinarith)) pu.le (by linarith [top (x := 1) (by nlinarith)]) ph z
    have t := excess_triangle₄ ⊤ (r (A.K (i * a) z) ⊔ r K') (r X ⊔ r K')
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, excess_of_ge₂ (le_top (a := r (A.K _ z) ⊔ _))] at t
    have t : c 0 - c i ≤ 1 - rk (r (A.K (i * a) z) ⊔ r K') := by simpa [c] using t
    have := Marks.thick_pos o.1 one_pos (Z.pos z - A.t); have := A.ι_pos
    replace k := (mul_le_mul_of_nonneg_left t ph.le).trans k
    grw [thick_eq h, thick_eq (i * a), ‹(i : ℝ) ≤ A.R›] at k
    refine le_of_mul_le_mul_left (a := a * D.thick 1 (Z.pos z - A.t) ω) ?_ (by positivity)
    linear_combination k + (c i - c 0) * D.thick 1 (Z.pos z - A.t) ω * eh + a * D.thick 1 (Z.pos z - A.t) ω * (A.probe h * A.μ') * len
  have total : h * A.μ * share (A.K h z) X ≤ ∑ i ∈ .range (n ^ 2 + 1), exc (X ⊓ A.K (i * a) z) (A.K (↑(i + 1) * a) z) := by
    rw [Finset.sum_congr rfl (g := fun i : ℕ => rk (X ⊓ A.K (i * a) z) - rk (X ⊓ A.K (↑(i + 1) * a) z)) fun i m => by
      have : (↑(i + 1) : ℝ) ≤ A.R ^ 2 + 1 := hn ▸ mod_cast Finset.mem_range.1 m
      rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (A.K_anti (by positivity) (by gcongr; simp) (top (by linarith)) z)],
      Finset.sum_range_sub' fun i : ℕ => rk (X ⊓ A.K (i * a) z), share, A.rk_K p.le hR, sub_sub_cancel, mul_div_cancel₀ _ (mul_pos p A.μ_pos).ne']
    simp only [Nat.cast_zero, zero_mul, K_zero, inf_top_eq, ← excess_eq_rank_sub_rank_inf₂]; push_cast [← hn]
    exact excess_mono₃ le_rfl (A.K_anti p.le (by linarith) (top (by linarith)) z)
  have zero : c 0 = A.probe h * A.μ' * (1 - share (r K') (r X)) := by simp [c, share, exc, K', rank_kernel_probe p hR]; field_simp; ring
  have split := Finset.sum_range_add c n (n ^ 2 + 1)
  rw [add_comm n, Finset.sum_range_add, Finset.sum_eq_zero last] at split
  replace step := Finset.sum_le_sum step; replace first := Finset.sum_le_sum first
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at step first
  rw [show ((n ^ 2 + 1 : ℕ) : ℝ) = A.R ^ 2 + 1 by simp [hn]] at step; rw [← hn, zero] at first
  have m : a * A.μ ≤ (1 + 2.1 * A.ε) * (A.probe h * A.μ') := by
    have : a * (1 - A.ε) ≤ A.probe h := by grw [← A.inv_le, ha, probe]; field_simp; rfl
    grw [A.μ_le, ← this]; field_simp; nlinarith [A.small]
  have σ := share_nonneg (A.K h z) X; have σ₁ := share_le_one (A.K h z) X
  replace total : A.R ^ 2 * (A.probe h * A.μ') * share (A.K h z) X ≤ _ := le_trans (by grw [ua, A.μ'_le, ← mul_assoc, ← eh]) total
  intro loss
  change _ ≤ share (r K') (r X) + _
  have pm := mul_pos pu pμ
  have one : 1 ≤ A.R * A.ε := (inv_le_iff_one_le_mul₀' pR).1 A.inv_le
  have poly : (A.R ^ 2 + 1) * (A.R * (1 + 2.1 * A.ε) + 2) + A.R * (A.R + 2) + (A.R - 1) * A.R + A.R ^ 2 ≤ A.R ^ 3 * (1 + 9 * A.ε) := by
    nlinarith [mul_le_mul_of_nonneg_left one (sq_nonneg A.R), mul_le_mul_of_nonneg_left (A.gap 1 3) pε.le]
  have : 0 ≤ A.R - 1 := by linarith
  refine le_of_mul_le_mul_left (a := A.R ^ 3 * (A.probe h * A.μ')) ?_ (by positivity)
  linear_combination step + first - A.R ^ 2 * split + (A.R - 1) * total + (A.R - 1) * loss + A.R * (A.R ^ 2 + 1) * m +
    A.probe h * A.μ' * (poly + A.R ^ 2 * σ₁)

theorem le_image {z} (b : Bdl X) (t : ht X ≤ A.R ^ 7 * exp (Z.pos z - A.t) * (h * A.μ)) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 20 ≤ exp P) :
    Nearly (window D 1 P) A.ε fun ω => letI r := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
      share (A.K h z) X ≤ share (r (A.K' (A.probe h) (z * A.C.frob ω))) (r X) + 9 * A.ε := by
  have pR := A.R_pos; have p := (inv_pos.2 pR).trans_le m.1; have := A.μ'_pos; have := A.μ_pos; have := A.probe_pos_of_pos p; have := A.ε_pos
  have l : 2 * h ≤ A.R := by linarith [m.2]
  have N : ((⌊A.R⌋₊ ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * A.R ^ 2 := by push_cast; grw [Nat.floor_le pR.le]; nlinarith [A.big]
  have k (i : ℕ) (m : i ≤ ⌊A.R⌋₊ ^ 2 + 1) : Bdl (A.K (i * (h / A.R ^ 2)) z) ∧ ht (A.K (i * (h / A.R ^ 2)) z) ≤ A.R ^ 7 * exp (Z.pos z - A.t) * (2 * h * A.μ) := by
    have e : i * (h / A.R ^ 2) ≤ 2 * h := by grw [m, N]; field_simp; rfl
    exact (A.ht_K (by positivity) (e.trans l) z).imp_right fun k => by grw [k, e, A.pow_le 3 7]
  have c := HasTotalLengthLeCost.sum (s := .range (⌊A.R⌋₊ ^ 2 + 1)) (H := fun _ => 5 * (A.R ^ 7 * exp (Z.pos z - A.t) * (h * A.μ))) fun i m =>
    have x := k i (Finset.mem_range.1 m).le; have y := k (i + 1) (Finset.mem_range.1 m); have e := Bdl.inf b x.1
    (cost_lengthBound_sup e y.1).le (by linarith [x.2, y.2, ht_inf_le b x.1, ht_nonneg (Bdl.inf e y.1), ht_nonneg (Bdl.sup e y.1)])
  refine (Nearly.of_meanLE (c := A.R * (A.probe h * A.μ')) (Marks.mean_thick (D := D) (h := h / A.R ^ 3) c (by positivity) (Z.pos z - A.t) 1 P)
    (fun ω => Finset.sum_nonneg fun i _ => sub_nonneg.2 ((rk_mono ((redAt _ _).sup_le ..)).trans (by simp))) (by positivity) ?_).mono_ae le_rfl
    ((A.ae_window ((A.le_pow 20).trans f)).mono fun ω o s => o.le_image z p l (by simpa [exc] using s))
  grw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, N, ← f, ← (testHeight_mem_Ico p).1, ← A.inv_le, show A.μ ≤ 2 * A.μ' by nlinarith [A.μ_le, A.small]]
  field_simp; grw [← m.1]; field_simp; linarith [A.gap 0 5]

end GaussianFoundations.SlidingFunctions.Cells.Stage
end
end

-- SlidingFunctions/Values/Reduction.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Stage
end GaussianFoundations.SlidingFunctions.Cells.Stage
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Cells GaussianFoundations.SlidingFunctions.Cells.Stage
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
open Marks (Term Light shares)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (A : Stage D Z) {I : Type*} {h u P F τ r ξ s : ℝ} {z : Z}
  {ω : PrimePlace L} {X y : L.Sub Unit}

abbrev GaussianFoundations.SlidingFunctions.Cells.Stage.Red (h : ℝ) (z : Z) (ω : PrimePlace L) : Type _ := (Loc ω.2 (D.thick h (Z.pos z - A.t) ω)).Sub Unit

abbrev GaussianFoundations.SlidingFunctions.Cells.Stage.red (h : ℝ) (z : Z) (ω : PrimePlace L) (X : L.Sub Unit) : A.Red h z ω := redAt _ _ X

structure GaussianFoundations.SlidingFunctions.Cells.Stage.Allows (h ξ P : ℝ) : Prop where
  thick : h ∈ Icc A.R⁻¹ (A.R / 2)
  low : A.R⁻¹ ≤ exp ξ
  far : A.R ^ 20 ≤ exp P

namespace GaussianFoundations.SlidingFunctions.Cells.Stage.Allows
end GaussianFoundations.SlidingFunctions.Cells.Stage.Allows
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Cells GaussianFoundations.SlidingFunctions.Cells.Stage GaussianFoundations.SlidingFunctions.Cells.Stage.Allows
variable {A} (a : A.Allows h ξ P)
include a
theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.pos : 0 < h := (inv_pos.2 A.R_pos).trans_le a.thick.1
theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.le : h ≤ A.R := by linarith [a.thick.2, A.big]
theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.far' : A.R ≤ exp P := (A.le_pow 20).trans a.far
theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.mono {ξ'} (l : ξ ≤ ξ') : A.Allows h ξ' P := ⟨a.1, a.2.trans (by gcongr), a.3⟩
theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.ae : ∀ᵐ z ∂onBand Z ξ, A.Allows h (Z.pos z) P := ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun _ m => a.mono m.1
end

structure GaussianFoundations.SlidingFunctions.Cells.Stage.Maps (h : ℝ) (z : Z) (P : ℝ) (X : L.Sub Unit) (U : ∀ ω, A.Red h z ω) : Prop where
  light : Light (A.R ^ 6 * exp (Z.pos z - A.t)) (A.K h z) X
  lies (ω : PrimePlace L) : On A.S (U ω)
  into : Nearly (window D 1 P) A.ε fun ω =>
    exc (A.red h z ω X) (U ω ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω))) ≤ A.ε * (A.probe h * A.μ')

structure GaussianFoundations.SlidingFunctions.Cells.Stage.Matches (h : ℝ) (z : Z) (P : ℝ) (X : L.Sub Unit) (U : ∀ ω, A.Red h z ω) : Prop extends A.Maps h z P X U where
  rk_le : Nearly (window D 1 P) A.ε fun ω => rk (U ω) ≤ share (A.K h z) X + 2 * A.ε

omit [Sheaves L] [Places L] in
theorem GaussianFoundations.SlidingFunctions.Cells.shares_eq (N : L.Sub Unit) (x : I → L.Sub Unit) (E : Term I) : shares N x E = share N (E.eval (x · ⊔ N)) := by
  rw [share, exc, sup_of_le_left (E.le_eval fun _ => le_sup_right), shares]

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.rk_sup_red {v : L.Place} {a} {U : (Loc v a).Sub Unit} (o : On A.S U) (k : On A.Sᶜ X) : rk (U ⊔ redAt v a X) = 1 - (1 - rk X) * (1 - rk U) := by
  have := rk_sup_add_inf U (redAt v a X); rw [rk_inf_redAt o k, Spec.rk_eq] at this; linarith

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.share_on (p : 0 < h) (l : h ≤ A.R) (o : On A.S y) : share (A.K h z) y = rk y := by
  have := A.μ_pos; rw [share, excess_eq_rank_sub_rank_inf₂, Indep.rk_inf ⟨_, o, A.on_K h z⟩, A.rk_K p.le l, sub_sub_cancel]; field_simp; ring

variable {A} {x : I → L.Sub Unit} {U : I → ∀ ω, A.Red h z ω}

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.At.twist (o : A.At ω) (p : 0 < h) (l : h ≤ A.R) (k : s ≤ h) (z) :
    exc (A.red h z ω (A.K s z)) (twistAt _ _ (D.thick s (Z.pos z - A.t) ω) ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω))) ≤ A.ε * (A.probe h * A.μ') := by
  have ph := Marks.thick_pos o.1 p (Z.pos z - A.t); have pu := A.probe_pos_of_pos p; have := A.μ'_pos; have := A.R_pos
  have p₁ := Marks.thick_pos o.1 one_pos (Z.pos z - A.t)
  have c : A.red h z ω (A.K s z) ≤ twistAt _ _ (D.thick (s - A.probe h) (Z.pos z - A.t) ω) ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω)) := by
    obtain n | n := le_or_gt (s - A.probe h) 0
    · simp [twistAt_eq_top ph ((thick_eq ..).trans_le (mul_nonpos_of_nonpos_of_nonneg n p₁.le))]
    · simpa only [pow_one, sup_comm] using (o.crosses (h := s) pu.le n (by simp) (k.trans l) z 1).le_sup_twistAt o.regular ph
  have d := (le_abs_self _).trans ((abs_rk_sub_le ..).trans (dist_twistAt_le (v := ω.2) ph (D.thick (s - A.probe h) (Z.pos z - A.t) ω) (D.thick s (Z.pos z - A.t) ω)))
  have e : D.thick (s - A.probe h) (Z.pos z - A.t) ω - D.thick s (Z.pos z - A.t) ω = -(A.probe h / h * D.thick h (Z.pos z - A.t) ω) := by
    unfold PrimeDivisors.thick; field_simp; ring
  rw [e, abs_neg, abs_of_pos (by positivity), mul_div_cancel_right₀ _ ph.ne'] at d
  replace d := d.trans (c := A.ε) (by grw [(testHeight_mem_Ico p).2, ← A.inv_le]; field_simp; exact A.one_le_R)
  refine (excess_mono₃ c le_rfl).trans ?_
  grw [excess_of_ge₂ (sup_le_sup_right (twistAt_anti (sub_nonpos.1 (e.trans_le (neg_nonpos.2 (by positivity))))) _),
    A.rk_sup_red on_twistAt (A.on_K' ..), A.rk_sup_red on_twistAt (A.on_K' ..), rank_kernel_probe p l, ← d]
  linarith

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Maps.le_rk (a : A.Allows h (Z.pos z) P) (m : ∀ i, A.Maps h z P (x i) (U i)) (E : Term I) (n : E.size ≤ A.R) :
    Nearly (window D 1 P) (3 * E.size * A.ε) fun ω => shares (A.K h z) x E ≤ rk (E.eval (U · ω)) + 12 * E.size * A.ε := by
  have p := a.pos; have pu := A.probe_pos_of_pos p; have := A.μ'_pos; have := A.μ_pos; have := A.R_pos; have := A.ε_pos; have := E.one_le_size
  have lies (E : Term I) (ω) := E.eval_mem (isLat_class (On A.S)) fun i => (m i).lies ω
  have into (E : Term I) : Nearly (window D 1 P) (E.size * A.ε) fun ω => exc (E.eval fun i => A.red h z ω (x i) ⊔ A.red h z ω (A.K h z))
      (E.eval (U · ω) ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω))) ≤ 2 * E.size * (A.ε * (A.probe h * A.μ')) := by
    induction E with
    | leaf i =>
      refine (m i).into.mono_ae (by simp) ((A.ae_window a.far').mono fun ω o k => (excess_sup_le₂ ..).trans ?_)
      have := o.twist p a.le le_rfl z
      rw [twistAt_eq_bot (Marks.thick_pos o.1 p _) le_rfl, bot_sup_eq] at this
      exact (add_le_add k ((excess_mono₃ le_rfl le_sup_right).trans this)).trans (by simp [two_mul])
    | sup s t u v =>
      refine (u.and v).mono (by simp [add_mul]) fun ω k => ?_
      simp only [Term.eval, Term.size]; grw [sup_sup_distrib_right, excess_sup_sup]; linarith
    | inf s t u v =>
      refine (u.and v).mono (by simp [add_mul]) fun ω k => ?_
      simp only [Term.eval, Term.size]; grw [inf_sup_redAt (lies s ω) (lies t ω) (A.on_K' ..), excess_inf_inf]; linarith
  have T := (Light.tracks (fun i => (m i).light) E).le (K := A.R ^ 7 * exp (Z.pos z - A.t) * (h * A.μ)) (by
    grw [A.rk_K p.le a.le, sub_sub_cancel, n]; linarith)
  have typical := Nearly.of_meanLE (c := A.ε * (A.probe h * A.μ')) (ε := A.ε) (Marks.mean_thick (D := D) T.hasTotalLengthLeCost_dist_of_tracks p (Z.pos z - A.t) 1 P) (fun _ => dist_nonneg)
    (by positivity) (by
      grw [← a.far, ← (testHeight_mem_Ico p).1, ← A.inv_le, show A.μ ≤ 2 * A.μ' by nlinarith [A.μ_le, A.small]]
      field_simp; grw [← a.thick.1, ← A.inv_le]; field_simp; linarith [A.gap 0 8])
  refine (((into E).and typical).and (le_image (z := z) T.bdl (sub_nonneg.1 T.sharp.nonneg) a.thick a.far)).mono (by nlinarith) fun ω ⟨⟨u, v⟩, w⟩ => ?_
  have e := (excess_triangle₄ _ _ _).trans (add_le_add ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le v)) u)
  replace e := (excess_triangle₄ _ _ _).trans (add_le_add e (excess_of_ge₂ le_sup_right).le)
  rw [A.rk_sup_red (lies E ω) (A.on_K' ..), Spec.rk_eq, rank_kernel_probe p a.le] at e
  grw [shares_eq, w, share, Spec.rk_eq, rank_kernel_probe p a.le, sub_sub_cancel, e]; field_simp
  linarith [mul_le_mul_of_nonneg_left E.one_le_size (show 0 ≤ A.ε * (A.probe h * A.μ') by positivity)]

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Matches.same (a : A.Allows h (Z.pos z) P) (m : ∀ i, A.Matches h z P (x i) (U i)) (E : Term I) (n : E.size ≤ A.R) :
    Nearly (window D 1 P) (6 * E.size ^ 2 * A.ε) fun ω => |shares (A.K h z) x E - rk (E.eval (U · ω))| ≤ 12 * E.size ^ 2 * A.ε := by
  have one := Maps.le_rk a fun i => (m i).toMaps; have := A.ε_pos
  suffices k : Nearly (window D 1 P) (3 * E.size ^ 2 * A.ε) fun ω => rk (E.eval (U · ω)) ≤ shares (A.K h z) x E + 12 * E.size ^ 2 * A.ε by
    have := mul_le_mul_of_nonneg_right (le_self_pow₀ E.one_le_size two_ne_zero) this.le
    exact ((one E n).and k).mono (by linarith) fun ω k => abs_le.2 ⟨by linarith, by linarith⟩
  induction E with
  | leaf i => exact (m i).rk_le.mono (by simp; linarith) fun ω k => by simp [shares_eq]; linarith
  | sup s t u v | inf s t u v =>
    have l : (s.size + t.size) * A.ε ≤ 2 * (s.size * t.size) * A.ε := by gcongr ?_ * _; nlinarith [s.one_le_size, t.one_le_size]
    have e : shares (A.K h z) x (.sup s t) + shares (A.K h z) x (.inf s t) = shares (A.K h z) x s + shares (A.K h z) x t := by
      simp only [shares, Term.eval, ← add_div, sub_add_sub_comm, rk_sup_add_inf]
    have k := (u ((le_add_of_nonneg_right t.size_pos.le).trans n)).and (v ((le_add_of_nonneg_left s.size_pos.le).trans n))
    have i := k.and (one (.inf s t) n); have j := k.and (one (.sup s t) n)
    simp only [Term.size, Term.eval] at i j ⊢
    first
    | (refine i.mono (by linarith) fun ω k => ?_; linarith [rk_sup_add_inf (s.eval (U · ω)) (t.eval (U · ω))])
    | (refine j.mono (by linarith) fun ω k => ?_; linarith [rk_sup_add_inf (s.eval (U · ω)) (t.eval (U · ω))])

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.ht_K_le (a : A.Allows h ξ P) (z) : ht (A.K h z) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (1 - rk (A.K h z)) := by
  simpa [A.rk_K a.pos.le a.le] using (A.ht_K a.pos.le a.le z).2

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.flag (a : A.Allows h ξ P) (o : On A.S y) (b : Bdl y) (t : ht y ≤ A.R * exp (Z.pos z - A.t)) : A.Matches h z P y (A.red h z · y) where
  light := (Light.of_indep ⟨_, o, A.on_K ..⟩ b (A.ht_K a.pos.le a.le z).1 t (ht_K_le a z)).mono <| by
    rw [← add_mul]; gcongr; linarith [A.gap 1 6, A.gap 3 6, A.le_pow 6, A.big]
  lies _ := on_redAt o
  into := .of_forall (fun _ => (excess_eq_zero₂.2 le_sup_left).trans_le (mul_pos A.ε_pos (mul_pos (probe_pos_of_pos a.pos) A.μ'_pos)).le) A.ε_pos.le
  rk_le := .of_forall (by simp [A.share_on a.pos a.le o, A.ε_pos.le]) A.ε_pos.le

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.average (a : A.Allows h ξ P) (z τ) : A.Matches h z P (A.Y z τ) (A.red h z · (A.Y z τ)) := a.flag (A.on_Y ..) (A.cellSubbundle ..) (A.ht_Y ..)

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.constant (a : A.Allows h ξ P) (o : On A.S y) (n : Neutral y) (z) : A.Matches h z P y (A.red h z · y) :=
  a.flag o n.1 (n.2.trans_le (mul_pos A.R_pos (exp_pos _)).le)

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Allows.twist (a : A.Allows h ξ P) (m : s ∈ Icc 0 h) (z) : A.Matches h z P (A.K s z) fun ω => twistAt _ _ (D.thick s (Z.pos z - A.t) ω) := by
  have k := A.K_anti m.1 m.2 a.le z; have t := A.ht_K m.1 (m.2.trans a.le) z; have := A.μ_pos; have := A.R_pos; have p := a.pos
  refine ⟨⟨.of_le k t.1 (by grw [t.2, A.rk_K p.le a.le, sub_sub_cancel, m.2, A.pow_le 3 6]), by simp,
    .of_ae ((A.ae_window a.far').mono fun _ o => o.twist p a.le m.2 z) A.ε_pos.le⟩, .of_ae (Marks.ae_lies.mono fun ω o => ?_) A.ε_pos.le⟩
  rw [rk_twistAt _ (thick_eq (D := D) s _ ω ▸ mul_nonneg m.1 (Marks.thick_pos o one_pos _).le) (Marks.thick_le o m.1 m.2 le_rfl), thick_eq s, thick_eq h,
    mul_div_mul_right _ _ (Marks.thick_pos o one_pos _).ne', share, excess_of_ge₂ k, A.rk_K p.le a.le, A.rk_K m.1 (m.2.trans a.le), sub_sub_cancel]
  exact le_add_of_le_of_nonneg (by field_simp; linarith) (by linarith [A.ε_pos])

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Low.mono (l : A.Low F τ X) {F'} (k : F ≤ F') : A.Low F' τ X := ⟨l.1, l.2, fun a b c => l.3 a b (k.trans c)⟩

variable (A) in
theorem GaussianFoundations.SlidingFunctions.Cells.Stage.translates {Q : Z → Prop} (f : A.R ≤ exp P) (h : ∀ ξ' ≥ ξ + P, Nearly (onBand Z ξ') (A.ε ^ 2) Q) :
    Nearly (onBand Z ξ) (2 * A.ε) fun z => Nearly (window D 1 P) A.ε fun ω => Q (z * A.C.frob ω) :=
  .translates (ε := A.ε ^ 2) (fun p : Nat.Primes => log p) A.C.measurable_frob measurable_fst A.C.pos_frob
    (Marks.ae_window fun p m => .of_forall fun _ => h _ (by simpa using m.1)) A.ε_pos (by grw [A.window_le f]; linarith)

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Low.maps (l : A.Low F τ X) (a : A.Allows h ξ P) (f : F ≤ ξ + P) : Nearly (onBand Z ξ) (2 * A.ε) fun z =>
    ∀ γ ∈ Aut.on (L := L) A.S, A.Maps h z P (γ • X) fun ω => A.red h z ω (γ • A.Y (z * A.C.frob ω) τ) := by
  have p := a.pos; have := A.R_pos; have := A.probe_pos_of_pos p
  refine (A.translates a.far' fun ξ' k => l.under (probe_le_inv p a.le) ?_ (f.trans k)).mono_ae le_rfl (a.ae.mono fun z a k γ o => ?_)
  · grw [k, exp_add, ← a.low, ← a.far, ← (testHeight_mem_Ico p).1, ← a.thick.1]; field_simp; linarith [A.gap 0 10]
  have n := (A.ht_K p.le a.le z).1
  refine ⟨.of_ht (by simpa using l.trimmed.bdl) n ?_, fun _ => on_redAt (Aut.on_smul o (A.on_Y ..)), k.imp fun ω k => ?_⟩
  · have e := l.trimmed.ht_sub_ht_inf_le_mul_exc n
    rw [← Aut.ht_smul γ (Bdl.inf l.trimmed.bdl n), Aut.smul_inf, Aut.smul_eq_self o (A.on_K ..)] at e
    grw [Aut.ht_smul γ l.trimmed.bdl, add_sub_right_comm, e, ht_K_le a, exc, rk_le_one (X ⊔ _), ← add_mul]
    gcongr; exact sub_nonneg.2 (rk_le_one _)
    have : 1 ≤ A.R * exp (Z.pos z) := (inv_le_iff_one_le_mul₀' A.R_pos).1 a.low
    rw [sub_eq_add_neg, exp_add]; field_simp; nlinarith [A.gap 0 3, A.gap 2 3, exp_pos (Z.pos z)]
  · rw [Under, rank_kernel_probe p a.le, sub_sub_cancel, ← Aut.excess_smul₄ γ, Aut.smul_sup, Aut.smul_eq_self o (A.on_K' ..), sup_comm] at k
    rw [← redAt_sup_indep ⟨_, Aut.on_smul o (A.on_Y ..), A.on_K' ..⟩]; exact (excess_redAt_le ..).trans k

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.share_smul {γ : Aut L} (o : γ ∈ Aut.on A.S) : share (A.K h z) (γ • X) = share (A.K h z) X := by
  rw [share, share, ← Aut.excess_smul₄ γ (X := X), Aut.smul_eq_self o (A.on_K ..)]

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Level.matches (l : A.Level τ r X) (a : A.Allows h ξ P) : Nearly (onBand Z ξ) (5 * A.ε) fun z => Z.pos z ∈ A.free →
    ∀ γ ∈ Aut.on (L := L) A.S, A.Matches h z P (γ • X) fun ω => A.red h z ω (γ • A.Y (z * A.C.frob ω) τ) := by
  have := A.R_pos
  have f : A.R ^ 7 ≤ exp (ξ + P) := by grw [exp_add, ← a.low, ← a.far]; field_simp; exact one_le_pow₀ A.one_le_R
  exact (((l.maps a (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans f))).and (A.translates (ξ := ξ) a.far' fun _ k => l.rk_eq (by grw [k, f]))).and
    (l.le_share ξ ⟨a.thick.1, a.le⟩)).mono (by linarith) fun z ⟨⟨u, v⟩, w⟩ m γ o =>
      ⟨u γ o, v.imp fun ω k => by rw [share_smul o, Spec.rk_eq, Aut.rk_smul]; linarith [w m, le_of_abs_le k]⟩

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.Level.share_le {Ξ} (l : A.Level τ r X) (k : A.Low F τ Ξ) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (low : A.R⁻¹ ≤ exp ξ) :
    Nearly (onBand Z ξ) (4 * A.ε) fun z => share (A.K h z) Ξ ≤ r + 13 * A.ε := by
  obtain ⟨P, f, g, e⟩ := ((tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 20)).and ((tendsto_atTop_add_const_left _ ξ tendsto_id).eventually
    ((eventually_ge_atTop F).and (tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 7))))).exists
  have a : A.Allows h ξ P := ⟨m, low, f⟩
  refine ((k.maps a g).and (A.translates (ξ := ξ) a.far' fun _ k => l.rk_eq (e.trans (exp_le_exp.2 k)))).mono_ae (by linarith) (a.ae.mono fun z a ⟨u, v⟩ => ?_)
  obtain ⟨ω, x, y⟩ := ((Maps.le_rk a (fun _ : Unit => u 1 (one_mem _)) (.leaf ()) A.one_le_R).and v).existsModel
    (by simp; linarith [(abs_le.1 (A.weight a.far')).1, A.small])
  simp [shares_eq] at x; linarith [le_of_abs_le y]

theorem GaussianFoundations.SlidingFunctions.Cells.Stage.HasLevels.grid (l : A.HasLevels) {δ : ℝ} (k : A.ε ≤ δ) (c : ℝ) :
    ∃ (τ r : ℕ → ℝ) (X : ℕ → L.Sub Unit), (∀ k : ℕ, τ k ∈ Icc (c - δ + k * δ) (c + k * δ)) ∧ ∀ k, A.Level (τ k) (r k) (X k) := by
  choose τ m r X x using fun k : ℕ => l (c - δ + k * δ)
  exact ⟨τ, r, X, fun i => ⟨(m i).1, by linarith [(m i).2]⟩, x⟩

end

theorem GaussianFoundations.SlidingFunctions.Cells.Models.nearly {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Tower D Z} {m t S}
    {η c e : ℝ} {q : Motives.Onto Z Z'} {A} (h : Models T m t η S q A) (k : Marked m) (p : 0 < c) (l : η ≤ c * e) (ξ) :
    Nearly (onBand Z ξ) e fun z => Flag.d2 (A.Y (q z)) (T.avg m t z) ≤ c :=
  .of_integral ((A.bddFlags_Y.comp q.measurePreserving.measurable).d2 (T.bddFlags_avg k (measurable_const (a := t)) measurable_id')).integrable (.of_forall (by simp)) p ((h.near ξ).trans l)

end
end

-- SlidingFunctions/Values/ReducedFlags/Packing.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
open Rules (IsOpenProfile mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {h ξ a κ τ r : ℝ} {U V : Set Z} {ω : PrimePlace L}
  {X : L.Sub Unit}

structure IsRegion (ξ : ℝ) (U : Set Z) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ Z.pos ⁻¹' Icc ξ (ξ + 0.6)

namespace IsRegion
variable (u : IsRegion ξ U)
include u
theorem union (v : IsRegion ξ V) : IsRegion ξ (U ∪ V) := ⟨u.1.union v.1, union_subset u.2 v.2⟩
theorem finite : volume U ≠ ⊤ := measure_ne_top_of_subset u.2 (by simp [Z.volume_preimage_pos])
theorem profile (p : 0 ≤ h) : IsOpenProfile (constIndicatorProfile h U) := Local.isOpenProfile_constIndicatorProfile_Icc p u.1 u.2
theorem mass_eq : mass (constIndicatorProfile h U) = volume.real U * h := integral_indicator_const _ u.1.measurableSet
end IsRegion

theorem nearly_apart (u : MeasurableSet U) (v : MeasurableSet V) (f : volume U ≠ ⊤) (p : 0 < volume.real V) (q : 0 < κ) (l : volume.real U ≤ κ ^ 2) :
    Nearly (onBand Z ξ) κ fun z => volume.real (U ∩ (· * z⁻¹) ⁻¹' V) ≤ κ * volume.real V := by
  have m : MeasurableSet {x : Z × Z | x.2 ∈ U ∧ x.2 * x.1⁻¹ ∈ V} := (measurable_snd u).inter (v.preimage (by fun_prop))
  have e : ∫⁻ z, volume (U ∩ (· * z⁻¹) ⁻¹' V) = volume V * volume U := by
    refine ((Measure.prod_apply m).symm.trans (Measure.prod_apply_symm m)).trans (.trans (lintegral_congr fun x => ?_) (lintegral_indicator_const u _))
    by_cases k : x ∈ U <;> simp [k]
    simpa [div_eq_mul_inv, preimage] using (Measure.measurePreserving_div_left volume x).measure_preimage v.nullMeasurableSet
  have g : Measurable fun z : Z => volume (U ∩ (· * z⁻¹) ⁻¹' V) := measurable_measure_prodMk_left m
  have i := integrable_toReal_of_lintegral_ne_top g.aemeasurable (e ▸ ENNReal.mul_ne_top (ENNReal.toReal_pos_iff.1 p).2.ne f)
  refine .of_integral i.restrict (.of_forall (by simp)) (by positivity) ((setIntegral_le_integral i (.of_forall (by simp))).trans ?_)
  rw [integral_toReal g.aemeasurable (.of_forall fun _ => measure_lt_top_of_subset inter_subset_left f), e, ENNReal.toReal_mul]
  change volume.real V * volume.real U ≤ _
  grw [l]; linarith

namespace Stage
variable {A : Stage D Z}

theorem At.red_union (o : A.At ω) (u : IsRegion ξ U) (v : IsRegion ξ V) (p : 0 < h) (q : 0 < a) (m : volume.real (U ∪ V) * h < A.w) :
    redAt ω.2 a (A.C.K A.w (constIndicatorProfile h (U ∪ V))) = redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U)) ⊓ redAt ω.2 a (A.C.K A.w (constIndicatorProfile h V)) := by
  have w := u.union v; have pw := A.w_pos
  rw [← w.mass_eq] at m
  have lu : constIndicatorProfile h U ≤ constIndicatorProfile h (U ∪ V) := indicator_le_indicator_of_subset subset_union_left fun _ => p.le
  have lv : constIndicatorProfile h V ≤ constIndicatorProfile h (U ∪ V) := indicator_le_indicator_of_subset subset_union_right fun _ => p.le
  have fits {φ} (k : IsOpenProfile φ) (l : φ ≤ constIndicatorProfile h (U ∪ V)) := (Rules.mass_mono k.profile (w.profile p.le).profile l).trans_lt m
  have anti {φ ψ} (j : IsOpenProfile φ) (k : IsOpenProfile ψ) (l : φ ≤ ψ) (l' : ψ ≤ constIndicatorProfile h (U ∪ V)) := (redAt ω.2 a).mono (A.C.K_anti j k (fits k l') l)
  refine eq_of_le_of_rk_le (le_inf (anti (u.profile p.le) (w.profile p.le) lu le_rfl) (anti (v.profile p.le) (w.profile p.le) lv le_rfl))
    (le_of_forall_pos_le_add fun e n => ?_)
  obtain ⟨φ, k, l, -⟩ := (u.profile p.le).exists_within (mul_pos n pw)
  have s : tsupport φ ⊆ U := fun z j => mem_of_indicator_ne_zero ((k.profile.nonneg z).trans_lt (k.3 z j)).ne'
  have v' : IsRegion ξ (V \ tsupport φ) := ⟨v.1.sdiff (isClosed_tsupport φ), sdiff_subset.trans v.2⟩
  have l₁ := k.le (u.profile p.le)
  have l₂ : constIndicatorProfile h (V \ tsupport φ) ≤ constIndicatorProfile h V := indicator_le_indicator_of_subset sdiff_subset fun _ => p.le
  have top := o.regular.sup_eq_top q <| o.sharp.apart k.isOpen (v'.profile p.le) (fits (k.isOpen.sup (v'.profile p.le)) (sup_le (l₁.trans lu) (l₂.trans lv)))
    fun i z j => indicator_of_notMem (fun c => by
      replace j := subset_tsupport φ j.ne'
      obtain rfl | i0 := eq_or_ne i 0
      · exact c.2 (by simpa)
      have x := u.2 (s j); have y := v.2 c.1
      have : log 2 ≤ log ω.1 := log_le_log two_pos (mod_cast ω.1.2.two_le)
      simp [A.C.pos_frob] at x y
      obtain d | d := le_abs.1 (mod_cast Int.one_le_abs i0 : 1 ≤ |(i : ℝ)|) <;> nlinarith [log_two_gt_d9]) _
  have r := rk_sup_add_inf (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U))) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h V)))
  have t := excess_sup_sup (redAt ω.2 a (A.C.K A.w φ)) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h (V \ tsupport φ)))) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U)))
    (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h V)))
  rw [top, excess_of_ge₂ le_top, excess_of_ge₂ (anti k.isOpen (u.profile p.le) l₁ lu), excess_of_ge₂ (anti (v'.profile p.le) (v.profile p.le) l₂ lv)] at t
  have : rk (A.C.K A.w φ) + rk (A.C.K A.w (constIndicatorProfile h (V \ tsupport φ))) ≤ rk (A.C.K A.w (constIndicatorProfile h (U ∪ V))) + e + 1 := by
    have : volume.real (U ∪ V) ≤ volume.real U + volume.real (V \ tsupport φ) :=
      (measureReal_mono (by clear * - s; grind) (u.union v').finite).trans (measureReal_union_le ..)
    rw [A.C.rk_K k.isOpen (fits k.isOpen (l₁.trans lu)), A.C.rk_K (v'.profile p.le) (fits (v'.profile p.le) (l₂.trans lv)), A.C.rk_K (w.profile p.le) m,
      w.mass_eq, v'.mass_eq]
    rw [u.mass_eq] at l; grw [this]; field_simp; linarith
  simp at r t ⊢; linarith

theorem Level.fills_half (l : A.Level τ r X) (o : A.At ω) (p : 0 < h) (hR : h ≤ A.R) (q : 0 < a) (e : A.ε ≤ κ) (wide : 6 * A.b ≤ κ * A.w)
    (thick : A.w ≤ κ ^ 2 * h) (ξ ξ') :
    Nearly (onBand Z ξ') κ fun z => Z.pos z ∈ Icc ξ (ξ + 1 / 2) → r - 3 * κ ≤ share (redAt ω.2 a (A.K h z)) (redAt ω.2 a X) := by
  have pw := A.w_pos; have pκ := A.ε_pos.trans_le e; have pm := A.mass_pos.trans_le A.mass_inner_le
  let O := {z | 0 < A.inner z}
  have region {z} (m : Z.pos z ∈ Icc ξ (ξ + 1 / 2)) : IsRegion (ξ - A.t) ((· * z⁻¹) ⁻¹' O) :=
    ⟨(A.open_inner.lsc.isOpen_preimage 0).preimage (by fun_prop), fun x k => by
      have := A.pos_mem (lt_of_lt_of_le k (A.inner_le _)); simp at this; constructor <;> linarith [m.1, m.2, A.ι_small]⟩
  have le (z) : constIndicatorProfile h ((· * z⁻¹) ⁻¹' O) ≤ Z.shift z (h • A.outer) :=
    indicator_le' (fun x k => by change _ ≤ h * _; rw [A.outer_eq k, mul_one]) fun x _ => (A.isOpen_outer p.le z).nonneg x
  have vol (z : Z) : volume.real ((· * z⁻¹) ⁻¹' O) = volume.real O := by simp [Measure.real]
  have k := region (z := Z.real ξ) (by simp)
  have upper := Rules.mass_mono (k.profile p.le).profile (A.isOpen_outer p.le _).profile (le _)
  have lower := Rules.mass_mono (A.isOpen_inner p.le (Z.real ξ)).profile (k.profile p.le).profile <|
    le_indicator (fun _ _ => mul_le_of_le_one_right p.le ((A.inner_le _).trans (A.outer_le _))) fun _ n => mul_nonpos_of_nonneg_of_nonpos p.le (not_lt.1 n)
  rw [k.mass_eq, vol, Rules.mass_shift, Rules.mass_smul, mul_comm h, mul_le_mul_iff_left₀ p] at upper lower
  by_contra bad
  have find {U} (u : IsRegion (ξ - A.t) U) (m : volume.real U * h ≤ A.w) : ∃ z, Z.pos z ∈ Icc ξ (ξ + 1 / 2) ∧
      volume.real (U ∩ (· * z⁻¹) ⁻¹' O) ≤ κ * volume.real O ∧ share (redAt ω.2 a (A.K h z)) (redAt ω.2 a X) < r - 3 * κ := by
    by_contra! n
    exact bad ((nearly_apart u.1.measurableSet (A.open_inner.lsc.isOpen_preimage 0).measurableSet u.finite (A.mass_pos.trans_le lower) pκ
      (le_of_mul_le_mul_right (m.trans thick) p)).imp fun z a b => n z b a)
  have empty : IsRegion (ξ - A.t) (∅ : Set Z) := ⟨by simp, by simp⟩
  have pack (n : ℕ) (m : n * (h * mass A.outer) < A.w) : ∃ U, IsRegion (ξ - A.t) U ∧ n * (1 - 2 * κ) * mass A.outer ≤ volume.real U ∧
      volume.real U ≤ n * mass A.outer ∧ exc (redAt ω.2 a X) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U))) ≤ n * ((r - 3 * κ) * (h * A.μ)) := by
    induction n with
    | zero => exact ⟨∅, empty, by simp, by simp, by simp [show constIndicatorProfile h (∅ : Set Z) = 0 from indicator_empty _, A.C.K_zero (w := A.w) (mod_cast pw), exc]⟩
    | succ n ih =>
      push_cast at m ⊢
      obtain ⟨U, u, x, y, t⟩ := ih (by linarith [mul_pos p pm])
      obtain ⟨z, i, j, s⟩ := find u (by grw [y]; linarith [mul_pos p pm])
      have v := region i
      have y' : volume.real (U ∪ (· * z⁻¹) ⁻¹' O) ≤ (n + 1) * mass A.outer := by grw [measureReal_union_le, vol]; linarith
      refine ⟨_, u.union v, ?_, y', ?_⟩
      · have := measureReal_union_add_inter v.1.measurableSet u.finite v.finite
        grw [upper] at j
        linarith [vol z, A.mass_le, mul_le_mul e A.mass_inner_le A.mass_pos.le pκ.le]
      · rw [share, Spec.rk_eq, A.rk_K p.le hR, sub_sub_cancel, div_lt_iff₀ (mul_pos p A.μ_pos)] at s
        grw [o.red_union u v p q (by grw [y']; linarith), excess_inf_le₂]
        have d := (redAt ω.2 a).mono (show A.K h z ≤ _ from A.C.K_anti (v.profile p.le) (A.isOpen_outer p.le z) (A.fits hR z) (le z))
        have u' := (excess_mono₃ (le_refl (redAt ω.2 a X)) d).trans_lt s
        linarith only [u', t]
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, n * (h * mass A.outer) < A.w ∧ A.w - 1 ≤ n * (h * mass A.outer) := by
    obtain ⟨n, k⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos pw (mul_pos p pm)))
    rw [Nat.ceil_eq_iff (by simp), lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at k
    exact ⟨n, k.1, by push_cast at k; linarith [A.mul_outer_le_one hR]⟩
  obtain ⟨U, u, x, y, t⟩ := pack n n₁
  obtain ⟨z, -, -, s⟩ := find empty (by simp)
  replace s := (share_nonneg ..).trans s.le
  have c := rk_le_rk_add_excess (redAt ω.2 a X) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U)))
  grw [Spec.rk_eq, Spec.rk_eq, t, A.C.rk_K (u.profile p.le) (by grw [u.mass_eq, y]; linarith), u.mass_eq, ← x] at c
  have d := l.le_rk.trans (mul_le_mul_of_nonneg_left c pw.le) |>.trans_eq (c := A.w - n * (h * mass A.outer) * (1 - r + κ)) (by unfold μ; field_simp; ring)
  nlinarith [l.mem.2, A.one_le_b, A.small]

theorem Level.fills (l : A.Level τ r X) (o : A.At ω) (p : 0 < h) (hR : h ≤ A.R) (q : 0 < a) (e : A.ε ≤ κ) (wide : 6 * A.b ≤ κ * A.w)
    (thick : A.w ≤ κ ^ 2 * h) (ξ) : Nearly (onBand Z ξ) (2 * κ) fun z => r - 3 * κ ≤ share (redAt ω.2 a (A.K h z)) (redAt ω.2 a X) :=
  have k := l.fills_half o p hR q e wide thick
  ((k ξ ξ).and (k (ξ + 1 / 2) ξ)).mono_ae (two_mul κ).ge <| ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m k =>
    (le_total (Z.pos z) (ξ + 1 / 2)).elim (fun j => k.1 ⟨m.1, j⟩) fun j => k.2 ⟨j, by linarith [m.2]⟩

end GaussianFoundations.SlidingFunctions.Cells.Stage
end
end

-- SlidingFunctions/Values/Models/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Rules (IsOpenProfile mass comass)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {C : Motives.Curve D Z} {w : ℕ}

def Translates (C : Motives.Curve D Z) : Prop := ∀ u : Z, ∃ (P : Class L) (φ : PartialRankEmbedding P L), (∀ X : L.Sub Unit, Neutral X → P X ∧ φ X = X) ∧
  ∀ (w : ℕ) ψ, IsOpenProfile ψ → mass ψ < w → P (C.K w ψ) ∧ φ (C.K w ψ) = C.K w (Z.shift u ψ)

abbrev moved (B : Background C w) (u : Z) : Background C w :=
  { B with
    ψ i := Z.shift u (B.ψ i)
    profiles := ⟨fun i => (B.profiles.1 i).shift u, fun i => C.energy_shift (B.profiles.1 i) u ▸ ENNReal.mul_ne_top (by simp) (B.profiles.2 i), B.profiles.3⟩
    wide := by simpa using B.wide }

structure Counts (B : Background C w) (κ : ℝ → ℝ) : Prop where
  low {τ} : τ ≤ -B.top → κ τ = -τ
  high {τ} : B.top ≤ τ → κ τ = 0
  eq {τ φ} : τ ∈ Ioo (-B.top) B.top → IsOpenProfile φ → B.Free φ → mass φ = w - B.top + τ → w * rk (B.sections ⊓ C.K w φ) = κ τ

def Stage.Apart (A : Stage D Z) (s : Finset Z) : Prop := ∀ z ∈ s, ∀ z' ∈ s, ∀ x, 0 < A.outer (x * z⁻¹) → 0 < A.outer (x * z'⁻¹) → z = z'

structure Probed (A : Stage D Z) (κ : ℝ → ℝ) where
  B : Background A.C.toCurve A.w
  (δ M : ℝ)
  δ_pos : 0 < δ
  δ_le : δ ≤ (A.ε / A.w) ^ 20
  inv_le : δ⁻¹ ≤ M
  le_R : M ^ 10 ≤ A.R
  counts : Counts B κ
  top_le : B.top ≤ A.b
  cost_le : B.cost ≤ M * exp (-A.t)
  on (i) : (B.mark i).In (On A.S ·)
  free {i x ξ} : 0 < B.ψ i x → ξ ∈ A.free → Z.pos x + A.t ∉ Ioo ξ (ξ + A.ι)
  bddBelow : BddBelow A.free
  doubling : volume ({z | 0 < A.outer z}⁻¹ * {z | 0 < A.outer z}) ≤ .ofReal (M * mass A.inner)
  Good : Z → Prop
  nearly {ξ} : A.R ≤ exp ξ → Nearly (onBand Z ξ) δ Good
  sees {ξ u} {s : Finset Z} : A.R ≤ exp ξ → u ∈ Ioc 0 A.R⁻¹ → s.Nonempty → A.Apart s → (∀ z ∈ s, Good z ∧ Z.pos z ∈ Icc ξ (ξ + M⁻¹)) →
    ∃ l m, B.Sees (ξ - A.t) δ (fun g : s => Z.shift g.1 (u • A.inner)) l m ∧ (∀ p ∈ l.support, |log p - ξ| ≤ M) ∧
      ∀ g, dist (average D l (exp (ξ - A.t)) (m g)) (A.Y g.1) ≤ δ

variable (T : Tower D Z)

structure Probes (m : Z → L.SubspaceFlag) (t η : ℝ) (S : Set Site) (κ : ℝ → ℝ) (q : Onto Z Z') (A : Stage D Z') : Prop where
  probed : Nonempty (Probed A κ)
  frob (ω) : A.C.frob ω = q (T.θ ω)
  t_eq : A.t = t
  subset : S ⊆ A.S
  near (ξ) : ∫ z in unitBand Z ξ, d2 (A.Y (q z)) (T.avg m t z) ≤ η

class HasPreliminaryModels : Prop where
  fine (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ S : Set Site, S.Countable → ∃ κ, ∀ t,
    ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Probes T m t ((j : ℝ) ^ a)⁻¹ S κ q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧
      A.R = j ^ K ∧ A.Tiles ∧ ∀ p : Nat.Primes, inertia p ≤ H → p ∈ A.C.good
  steady (B : ℝ) : ∀ η > 0, ∃ b : ℕ, ∃ δ > 0, ∀ w ≥ 4 * b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000), ∀ U ∈ 𝓝 (1 : Z), ∃ K > (0 : ℕ), ∀ᶠ j : ℕ in atTop,
    ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m → ∀ (t) (S : Set Site) (p : Nat.Primes), S.Countable →
    ∃ (κ : ℝ → ℝ) (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Probes T m t η S κ q A ∧ A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = j ^ K ∧
      Icc (-2) (-1) ⊆ A.free ∧ (inertia p ≤ H → (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) → p ∈ A.C.good)
  fixed {B ξ m} {x y : ℝ} : IsMarking B ξ m → (∀ ζ, -Z.pos ζ ∈ Icc x y → m ζ = 0) → ∀ η > 0, ∃ b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ S : Set Site, S.Countable → ∃ κ R, ∀ t, ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Probes T m t η S κ q A ∧ A.R = R ∧ A.b = b ∧ A.ε = ε ∧
      Icc x y ⊆ A.free

end GaussianFoundations.SlidingFunctions.Cells
end
end

-- SlidingFunctions/Values/BackgroundMarking/Cells.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Rules (IsOpenProfile mass comass)
open scoped ENNReal Pointwise
variable {Y : Flow} {Γ : Type} {σ : Y → Γ} {χ : Y → ℝ} {a ι ℓ ν ρ G E : ℝ} {γ : Γ}

def cell (σ : Y → Γ) (χ : Y → ℝ) (a ι : ℝ) (γ : Γ) : Y → ℝ := Trace.part σ γ ((Y.pos ⁻¹' Ioo a (a + ι)).indicator χ)

open Classical in
theorem cell_apply {z} : cell σ χ a ι γ z = if σ z = γ ∧ Y.pos z ∈ Ioo a (a + ι) then χ z else 0 := by
  simp only [cell, Trace.part_apply, indicator_apply, ite_and, mem_preimage]

theorem cell_pos {z} : 0 < cell σ χ a ι γ z ↔ (σ z = γ ∧ Y.pos z ∈ Ioo a (a + ι)) ∧ 0 < χ z := by rw [cell_apply]; grind

theorem IsColour.isOpenProfile_indicator_preimage_pos_Ioo (h : IsColour χ) (a b) : IsOpenProfile ((Y.pos ⁻¹' Ioo a b).indicator χ) := by
  have o := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one ((isOpen_Ioo (a := a) (b := b)).preimage Y.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
  have e : (Y.pos ⁻¹' Ioo a b).indicator χ = constIndicatorProfile 1 (Y.pos ⁻¹' Ioo a b) ⊓ χ := funext fun z => by
    by_cases m : z ∈ Y.pos ⁻¹' Ioo a b <;> simp [constIndicatorProfile, m, (h.2 z).1, (h.2 z).2]
  exact ⟨indicator_nonneg fun z _ => (h.2 z).1, e ▸ o.lsc.inf h.1.lowerSemicontinuous, ⟨1, forall_mem_range.2 fun z => e ▸ inf_le_of_right_le (h.2 z).2⟩,
    .intro (Y.isCompact_setOf_pos_mem_Icc a b) fun z n => indicator_of_notMem (fun m : z ∈ Y.pos ⁻¹' Ioo a b => n ⟨m.1.le, m.2.le⟩) _⟩

theorem IsColour.isOpen (h : IsColour χ) (c : IsLocallyConstant σ) (a ι γ) : IsOpenProfile (cell σ χ a ι γ) :=
  Trace.isOpenProfile_part c (h.isOpenProfile_indicator_preimage_pos_Ioo ..) γ

variable [Fintype Γ]

theorem IsColour.sum_mass (h : IsColour χ) (c : IsLocallyConstant σ) (a) (p : 0 ≤ ι) : ∑ γ, mass (cell σ χ a ι γ) = ι * ∫ z in unitBand Y 0, χ z := by
  classical
  simp only [mass]
  rw [← integral_finsetSum _ fun γ _ => (h.isOpen c a ι γ).profile.integrable]
  simp only [cell, Trace.part_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [integral_indicator (Y.measurable_pos measurableSet_Ioo), integral_preimage_pos_eq_mul_integral_band h.1.measurable h.2 h.3 measurableSet_Ioo]; simp [p]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Y)

structure HasSmallCellEnergy (σ : Y → Γ) (ℓ E : ℝ) (χ : Y → ℝ) : Prop extends IsColour χ where
  le (a : ℝ) {ι : ℝ} : ι ∈ Icc (ℓ ^ 2) ℓ → ∑ γ, C.energy (cell σ χ a ι γ) ≤ .ofReal (E * ι * exp a)

structure Shape (ι ν M : ℝ) where
  (outer inner : Y → ℝ)
  open_outer : IsOpenProfile outer
  open_inner : IsOpenProfile inner
  outer_le (z) : outer z ≤ 1
  inner_le (z) : inner z ≤ outer z
  outer_eq {z} : 0 < inner z → outer z = 1
  pos_mem {z} : 0 < outer z → Y.pos z ∈ Ioo 0 ι
  mass_pos : 0 < mass inner
  mass_le : mass outer ≤ (1 + ν) * mass inner
  energy_outer : C.energy outer ≤ .ofReal (M * mass inner)
  energy_inner : C.energy inner ≤ .ofReal (M * mass inner)
  doubling : volume ({z | 0 < outer z}⁻¹ * {z | 0 < outer z}) ≤ .ofReal (M * mass inner)

structure Tiling (J : Set ℝ) (U V : Set Y) (ℓ ν M : ℝ) where
  I : Type
  [fintype : Fintype I]
  ψ : I → Y → ℝ
  core : I → Set Y
  profiles : C.Profiles ψ
  le_one (i z) : ψ i z ≤ 1
  pos_near {i z} : 0 < ψ i z → ∃ ξ ∈ J, |Y.pos z - ξ| ≤ ℓ
  near {i z z'} : 0 < ψ i z → 0 < ψ i z' → z * z'⁻¹ ∈ U
  energy_le : ∑ i, (C.energy (ψ i)).toReal ≤ M
  measurable (i) : MeasurableSet (core i)
  eq_one {i z} : z ∈ core i → ψ i z = 1
  plateau {i z s} : z ∈ core i → s ∈ V → ψ i (s * z) = 1
  loss : volume (Y.pos ⁻¹' J \ ⋃ i, core i) ≤ .ofReal ν

instance fgx1469_1 : FoundationFieldType (@Tiling.fintype) := @Tiling.fintype

variable {C}

theorem HasSmallCellEnergy.sum_le (h : HasSmallCellEnergy C σ ℓ E χ) (p : 0 ≤ E) (a) (m : ι ∈ Icc (ℓ ^ 2) ℓ) :
    (∀ γ, C.energy (cell σ χ a ι γ) ≠ ∞) ∧ ∑ γ, (C.energy (cell σ χ a ι γ)).toReal ≤ E * ι * exp a := by
  have f := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top (by simp) (h.le a m))
  have := (sq_nonneg ℓ).trans m.1
  exact ⟨fun γ => f γ (by simp), ENNReal.toReal_sum f ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) (h.le a m)⟩

variable [Group Γ] {σ : Y →* Γ} {W : Set Y} (P : CellColouring (HasSmallCellEnergy C σ ℓ E) W ν G)

def CellColouring.reach : Set Y := {z | σ z = 1 ∧ Y.pos z ∈ Ioo 0 (ℓ ^ 2) ∧ ∃ s s', 0 < P.outer s ∧ 0 < P.outer s' ∧ z = s * s'⁻¹}

variable (c : IsLocallyConstant σ) (l : ℓ ∈ Ioc 0 1) (e : 0 ≤ E) (n : 0 < ν) (g : 0 < G)
include c l e n g

theorem CellColouring.exists_shape : ∃ A : Shape C (ℓ ^ 2) (2 * ν) ((4 * E + 6) * G), (∀ z, 0 < A.outer z → z ∈ P.reach) ∧
    ∃ u, ∀ z, σ z = 1 → Y.pos z ∈ Ioo 0 (ℓ ^ 2) → A.outer z = P.outer (z * u) := by
  have m : ℓ ^ 2 ∈ Icc (ℓ ^ 2) ℓ := ⟨le_rfl, by nlinarith [l.1, l.2]⟩
  have p := pow_pos l.1 2
  have co := P.smooth_outer.1; have ci := P.smooth_inner.1
  have c1 : IsColour (1 : Y → ℝ) := ⟨continuous_const, by simp, by simp⟩
  obtain ⟨fo, eo⟩ := P.smooth_outer.sum_le e 0 m
  obtain ⟨fi, ei⟩ := P.smooth_inner.sum_le e 0 m
  unfold reach; generalize ℓ ^ 2 = ι at *
  set o := cell σ P.outer 0 ι; set i := cell σ P.inner 0 ι; let b := cell σ 1 (-ι) (2 * ι)
  obtain ⟨γ, -, h⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (g := fun γ => (1 + 2 * ν) * mass (i γ))
    (f := fun γ => mass (o γ) + ν / ((2 * E + 3) * G) * ((C.energy (o γ)).toReal + (C.energy (i γ)).toReal + mass (b γ))) <| by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    grw [eo, ei, co.sum_mass c 0 p.le, ci.sum_mass c 0 p.le, c1.sum_mass c _ (by positivity), P.outer_le]
    have : ν / ((2 * E + 3) * G) * (E * ι + E * ι + 2 * ι) < ν * ι * ∫ z in unitBand Y 0, P.inner z := by grw [← P.le_inner]; field_simp; linarith
    simp [Measure.real]; linarith
  have eq {z} (k : 0 < i γ z) : o γ z = 1 := by rw [cell_pos] at k; exact cell_apply.trans (by rw [ite_eq_left k.1, P.outer_eq k.2])
  have le_one {χ} (h : IsColour χ) z : cell σ χ 0 ι γ z ≤ 1 := by rw [cell_apply]; split_ifs; exacts [(h.2 z).2, zero_le_one]
  have oo := co.isOpen c 0 ι γ; have oi := ci.isOpen c 0 ι γ; have ob := c1.isOpen c (-ι) (2 * ι) γ
  have le z : i γ z ≤ o γ z := (le_or_gt (i γ z) 0).elim (·.trans (oo.1 z)) fun k => eq k ▸ le_one ci z
  have m1 : mass (i γ) ≤ mass (o γ) := Rules.mass_mono oi.profile oo.profile le
  have m2 : 0 ≤ mass (b γ) := Rules.mass_nonneg ob.profile
  have m3 : 0 ≤ ν / ((2 * E + 3) * G) * ((C.energy (o γ)).toReal + (C.energy (i γ)).toReal + mass (b γ)) := by positivity
  have pos : 0 < mass (i γ) := by nlinarith
  have all : (C.energy (o γ)).toReal + (C.energy (i γ)).toReal + mass (b γ) ≤ (4 * E + 6) * G * mass (i γ) :=
    le_of_mul_le_mul_left (a := ν / ((2 * E + 3) * G)) (le_trans (b := 2 * ν * mass (i γ)) (by linarith) (by field_simp; linarith)) (by positivity)
  have n1 := (C.energy (o γ)).toReal_nonneg; have n2 := (C.energy (i γ)).toReal_nonneg
  obtain ⟨x, k⟩ : ∃ x, 0 < o γ x := by by_contra! k; exact (pos.trans_le m1).not_ge (integral_nonpos k)
  obtain ⟨u, u0, u1, u2⟩ : ∃ u, Y.pos u = 0 ∧ σ u = γ ∧ 0 < P.outer u := by
    rw [cell_pos] at k
    refine ⟨Y.phase x, by simp, ?_, co.phase x ▸ k.2⟩
    simpa [Y.phase_apply, k.1.1] using (c.comp_continuous Y.continuous_real).apply_eq_of_preconnectedSpace (-Y.pos x) 0
  have supp {z} (k : 0 < Y.shift u⁻¹ (o γ) z) : (σ z = 1 ∧ Y.pos z ∈ Ioo 0 ι) ∧ 0 < P.outer (z * u) := by simpa [u0, u1] using cell_pos.1 k
  refine ⟨⟨Y.shift u⁻¹ (o γ), Y.shift u⁻¹ (i γ), oo.shift _, oi.shift _, fun _ => le_one co _, fun _ => le _, eq, fun k => (supp k).1.2, by simpa,
    by simp only [Rules.mass_shift]; linarith, ?_, ?_, ?_⟩, fun z k => ⟨(supp k).1.1, (supp k).1.2, _, u, (supp k).2, u2, by simp⟩,
    u, fun z a b => cell_apply.trans (by simp [a, b.1, b.2, u0, u1])⟩
  · rw [C.energy_shift oo, ← ENNReal.ofReal_toReal (fo γ)]; simp only [Flow.exp, Y.pos_inv, u0, neg_zero, exp_zero, ENNReal.ofReal_one, one_mul, Rules.mass_shift]
    gcongr; linarith
  · rw [C.energy_shift oi, ← ENNReal.ofReal_toReal (fi γ)]; simp only [Flow.exp, Y.pos_inv, u0, neg_zero, exp_zero, ENNReal.ofReal_one, one_mul, Rules.mass_shift]
    gcongr; linarith
  · refine ((ob.shift u⁻¹).profile.integrable.measure_le_integral (.of_forall (ob.shift u⁻¹).1) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rintro _ ⟨x, a, y, b, rfl⟩
      obtain ⟨a, a1, a2⟩ := (supp a).1; obtain ⟨b, b1, b2⟩ := (supp b).1
      simp only [map_inv, inv_eq_one, Y.pos_inv] at a a1 a2
      rw [Flow.shift, cell_apply, ite_eq_left]; exacts [le_rfl, ⟨by simp [a, b, u1], by simp [u0]; constructor <;> linarith⟩]
    · change mass _ ≤ _; simp only [Rules.mass_shift]; linarith

theorem CellColouring.exists_tiling {J : Set ℝ} (r : 0 ≤ ρ) (sub : J ⊆ Icc (-ρ) ρ) :
    Nonempty (Tiling C J {z ∈ W | σ z = 1 ∧ |Y.pos z| ≤ ℓ} P.reach ℓ ((2 * ρ + 2) * (ℓ + ν)) ((2 * ρ + 2) * (G * E * exp ρ))) := by
  classical
  have p := l.1
  have m : ℓ ∈ Icc (ℓ ^ 2) ℓ := ⟨by nlinarith [l.2], le_rfl⟩
  have fl (ξ : ℝ) : ⌊ξ / ℓ⌋ * ℓ ≤ ξ ∧ ξ < ⌊ξ / ℓ⌋ * ℓ + ℓ := by
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg ξ p, Int.sub_floor_div_mul_lt ξ p]
  obtain ⟨s, card, mem⟩ : ∃ s : Finset ℤ, s.card * ℓ ≤ 2 * ρ + 2 ∧ ∀ k, k ∈ s ↔ ∃ ξ ∈ J, ⌊ξ / ℓ⌋ = k := by
    refine ⟨{k ∈ Finset.Icc ⌊-ρ / ℓ⌋ ⌊ρ / ℓ⌋ | ∃ ξ ∈ J, ⌊ξ / ℓ⌋ = k}, ?_, fun k => Finset.mem_filter.trans (and_iff_right_of_imp ?_)⟩
    · have : ((Finset.Icc ⌊-ρ / ℓ⌋ ⌊ρ / ℓ⌋).card : ℝ) = ⌊ρ / ℓ⌋ + 1 - ⌊-ρ / ℓ⌋ := mod_cast Int.card_Icc_of_le _ _ (Int.le_add_one (by gcongr; linarith))
      grw [Finset.card_filter_le, this]; linarith [fl ρ, fl (-ρ), l.2]
    · rintro ⟨ξ, m, rfl⟩; obtain ⟨_, _⟩ := sub m; exact Finset.mem_Icc.2 ⟨by gcongr, by gcongr⟩
  let ψ (i : s × Fin P.n × Γ) := cell σ (P.χ i.2.1) (i.1 * ℓ) ℓ i.2.2
  have o i : IsOpenProfile (ψ i) := (P.smooth _).isOpen c ..
  refine ⟨⟨_, ψ, fun i => {z ∈ P.core | ψ i z = 1 ∧ Y.pos z ≤ i.1 * ℓ + ℓ - ℓ ^ 2}, ⟨o, fun i => ((P.smooth _).sum_le e _ m).1 _, fun {i j z} a b => ?_⟩,
    fun i z => ?_, fun {i z} a => ?_, fun {i z z'} a b => ?_, ?_, fun i => P.measurable.inter (((o i).lsc.measurable (.singleton 1)).inter
      (Y.measurable_pos measurableSet_Iic)), fun k => k.2.1, ?_, ?_⟩⟩
  · obtain ⟨⟨a, a1, a2⟩, a3⟩ := cell_pos.1 a; obtain ⟨⟨b, b1, b2⟩, b3⟩ := cell_pos.1 b
    have x : (i.1 : ℤ) < j.1 + 1 := by rify; nlinarith
    have y : (j.1 : ℤ) < i.1 + 1 := by rify; nlinarith
    exact Prod.ext (Subtype.ext (by omega)) (Prod.ext (P.disjoint a3 b3) (a.symm.trans b))
  · simp only [ψ, cell_apply]; split_ifs; exacts [((P.smooth _).mem z).2, zero_le_one]
  · obtain ⟨ξ, m, k⟩ := (mem _).1 i.1.2
    obtain ⟨a, b⟩ := (cell_pos.1 a).1.2
    rw [← k] at a b; exact ⟨ξ, m, abs_le.2 (by constructor <;> linarith [fl ξ])⟩
  · obtain ⟨⟨a, a1, a2⟩, a3⟩ := cell_pos.1 a; obtain ⟨⟨b, b1, b2⟩, b3⟩ := cell_pos.1 b
    exact ⟨P.near a3 b3, by simp [a, b], by rw [Y.pos_mul, Y.pos_inv, abs_le]; constructor <;> linarith⟩
  · simp only [Fintype.sum_prod_type]
    calc _ ≤ ∑ _ : s, ∑ _ : Fin P.n, E * ℓ * exp ρ := by
          gcongr with k _ i
          obtain ⟨ξ, a, b⟩ := (mem _).1 k.2
          exact ((P.smooth i).sum_le e (k * ℓ) m).2.trans (by grw [← b, (fl ξ).1, (sub a).2])
      _ ≤ _ := by simp; grw [← card, P.n_le]; exact le_of_eq (by ring)
  · rintro i z _ ⟨k, one, le⟩ ⟨s1, s2, x, y, a, b, rfl⟩
    obtain ⟨j, e1, e2⟩ := P.plateau k
    obtain ⟨⟨z1, z2, -⟩, z3⟩ := cell_pos.1 (one ▸ one_pos : 0 < ψ i z)
    obtain rfl := P.disjoint z3 (e1 ▸ one_pos)
    exact cell_apply.trans ((ite_eq_left ⟨by rw [map_mul, s1, z1, one_mul], by rw [Y.pos_mul]; constructor <;> linarith [s2.1, s2.2]⟩).trans (e2 _ _ a b))
  · have one (a : ℝ) : volume (Y.pos ⁻¹' ({a} ∪ Ioo (a + ℓ - ℓ ^ 2) (a + ℓ)) ∪ P.coreᶜ ∩ Y.pos ⁻¹' Ioo a (a + ℓ)) ≤ .ofReal (ℓ ^ 2 + ℓ * ν) := by
      have := integral_preimage_pos_eq_mul_integral_band (f := P.coreᶜ.indicator 1) (measurable_one.indicator P.measurable.compl) (fun z => by rw [indicator_apply]; split_ifs <;> simp)
        (by simp [indicator_apply, P.mul_real]) (measurableSet_Ioo (a := a) (b := a + ℓ))
      rw [integral_indicator_one P.measurable.compl, integral_indicator_one P.measurable.compl, measureReal_restrict_apply P.measurable.compl] at this
      grw [measure_union_le, ENNReal.ofReal_add (by positivity) (by positivity), Y.volume_preimage_pos (by measurability), measure_union_le]
      refine add_le_add (by simp) ?_
      rw [← ofReal_measureReal (measure_ne_top_of_subset inter_subset_right (by simp [Y.volume_preimage_pos])), this]
      gcongr; exacts [by simp [p.le], P.loss]
    refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le s _).trans ((Finset.sum_le_sum fun (k : ℤ) _ => one (k * ℓ)).trans ?_))
    · rintro z ⟨j, n⟩
      refine mem_iUnion₂.2 ⟨_, (mem _).2 ⟨_, j, rfl⟩, by_contra fun h => ?_⟩
      have f := fl (Y.pos z)
      obtain ⟨k, a, b⟩ : z ∈ P.core ∧ ⌊Y.pos z / ℓ⌋ * ℓ < Y.pos z ∧ Y.pos z ≤ ⌊Y.pos z / ℓ⌋ * ℓ + ℓ - ℓ ^ 2 := by clear * - h f; grind
      obtain ⟨i, e, -⟩ := P.plateau k
      exact n (mem_iUnion.2 ⟨(⟨_, (mem _).2 ⟨_, j, rfl⟩⟩, i, σ z), k, cell_apply.trans ((ite_eq_left ⟨rfl, a, f.2⟩).trans e), b⟩)
    · rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]; grw [← card]; exact le_of_eq (by ring_nf)

end GaussianFoundations.SlidingFunctions.Cells.Build
end
end

-- SlidingFunctions/Values/BackgroundMarking/FarCells.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window weight_pos)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal

def region (ρ x y r : ℝ) : Set ℝ := Icc (-ρ - r) (ρ + r) \ Ioo (x + r) (y - r)

section
variable {ρ x y r r' ξ ξ' : ℝ}

theorem measurableSet_region : MeasurableSet (region ρ x y r) := measurableSet_Icc.diff measurableSet_Ioo
theorem region_near (h : ξ ∈ region ρ x y r) (l : |ξ' - ξ| ≤ r' - r) : ξ' ∈ region ρ x y r' := by unfold region at *; grind
theorem region_subset (l : r ≤ 0) : region ρ x y r ⊆ Icc (-ρ) ρ := fun _ h => ⟨by linarith [h.1.1], by linarith [h.1.2]⟩

theorem volume_region (l : r ≤ r') : volume (region ρ x y r' \ region ρ x y r) ≤ .ofReal (4 * (r' - r)) := by
  refine (measure_mono (t := Icc (-ρ - r') (-ρ - r) ∪ Icc (ρ + r) (ρ + r') ∪ Icc (x + r) (x + r') ∪ Icc (y - r') (y - r)) (by unfold region; grind)).trans ?_
  grw [measure_union_le, measure_union_le, measure_union_le]; simp; exact le_of_eq (by ring)

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Y : Flow} {C : Motives.Curve D Y} {w : ℕ} {ξ u : ℝ}

variable (D) in
def Weighs (G : ℝ) : Prop := ∀ ρ x y ξ, 0 ≤ ρ →
  |(weights D).real {ω | ξ - log ω.1 ∈ region ρ x y 0} - volume.real (region ρ x y 0)| ≤ G * exp (-(ξ - ρ) / 4)

variable (D) in
theorem eventually_weighs : ∀ᶠ G in atTop, Weighs D G := by
  obtain ⟨c, p, h⟩ := weights_interval D
  filter_upwards [eventually_ge_atTop (2 * c)] with G l ρ x y ξ r
  have key {S : Set ℝ} (o : S.OrdConnected) (s : S ⊆ Icc (-ρ) ρ) : |(weights D).real {ω | ξ - log ω.1 ∈ S} - volume.real S| ≤ c * exp (-(ξ - ρ) / 4) := by
    obtain rfl | n := S.eq_empty_or_nonempty
    · simp; positivity
    have a := bddBelow_Icc.mono s; have b := bddAbove_Icc.mono s
    have i := IsConnected.Ioo_csInf_csSup_subset ⟨n, o.isPreconnected⟩ a b; have j := subset_Icc_csInf_csSup a b
    have le := csInf_le_csSup n a b
    have e : volume.real S = (ξ - sInf S) - (ξ - sSup S) := by
      rw [Measure.real, le_antisymm (measure_mono j) (le_of_eq_of_le (by simp) (measure_mono i))]; simp [le]
    rw [e]
    refine (h _ _ {t | ξ - t ∈ S} (by linarith) (fun t m => i ⟨by linarith [m.2], by linarith [m.1]⟩)
      fun t m => ⟨by linarith [(j m).2], by linarith [(j m).1]⟩).trans ?_
    grw [csSup_le n fun _ m => (s m).2]
  have a := key ordConnected_Icc subset_rfl; have b := key (ordConnected_Icc.inter (ordConnected_Ioo (a := x) (b := y))) inter_subset_left
  have e := measureReal_inter_add_sdiff (μ := volume) (s := Icc (-ρ) ρ) (measurableSet_Ioo (a := x) (b := y)) (by simp)
  have f := measureReal_inter_add_sdiff (μ := weights D) (s := {ω | ξ - log ω.1 ∈ Icc (-ρ) ρ}) (measurableSet_prime fun p => ξ - log p ∈ Ioo x y)
    (weights_ne_top (b := ξ + ρ) fun _ m => by linarith [m.1])
  simp only [region, add_zero, sub_zero]
  change (weights D).real {ω | ξ - log ω.1 ∈ Icc (-ρ) ρ ∩ Ioo x y} + (weights D).real {ω | ξ - log ω.1 ∈ Icc (-ρ) ρ \ Ioo x y} = _ at f
  grw [← l]; rw [abs_le] at *; constructor <;> linarith

structure BackgroundData (C : Motives.Curve D Y) (w : ℕ) where
  (ρ x y δ M β ℓ ν E : ℝ)
  (U V : Set Y)
  tiling : Tiling C (region ρ x y (-2 * M⁻¹)) U V ℓ (δ ^ 3 / 8) E
  shape : Shape C (ℓ ^ 2) ν M
  reach (z) : 0 < shape.outer z → z ∈ V
  mark : tiling.I → L.SubspaceFlag
  isMark (i) : C.IsMark β (mark i)
  neutral (i) : (mark i).In (Neutral ·)
  m : SimpleFunc Y L.SubspaceFlag
  m_eq (z) : (∃ i, z ∈ tiling.core i ∧ m z = mark i) ∨ (∀ i, z ∉ tiling.core i) ∧ m z = 0
  δ_pos : 0 < δ
  small : δ ≤ 1 / 10000
  M_pos : 0 < M
  inv_le : M⁻¹ ≤ δ ^ 4
  ℓ_pos : 0 < ℓ
  ℓ_le : ℓ ≤ M⁻¹
  ρ_nonneg : 0 ≤ ρ
  exp_le : exp ρ ≤ M
  one_le : 1 ≤ β
  wide : β * (8 * ρ + 4) ≤ w
  cost : w * (2 * ρ * exp ρ + E) ≤ M
  good (p : Nat.Primes) : M ≤ p → p ∈ C.good
  weighs : Weighs D M

namespace BackgroundData
variable (P : BackgroundData C w)

theorem β_pos : 0 < P.β := one_pos.trans_le P.one_le
theorem le_w : 8 * P.ρ + 4 ≤ w := le_trans (le_mul_of_one_le_left (by linarith [P.ρ_nonneg]) P.one_le) P.wide
theorem β_le : 4 * P.β ≤ w := by linarith [P.wide, mul_nonneg P.β_pos.le P.ρ_nonneg]

theorem scales : 0 < P.M⁻¹ ∧ P.ℓ ^ 2 ≤ P.M⁻¹ ∧ 10000 * P.M⁻¹ ≤ P.δ ^ 3 ∧ 10000 * P.δ ^ 3 ≤ P.δ ^ 2 ∧ 10000 * P.δ ^ 2 ≤ P.δ ∧ 10000 * P.δ ≤ 1 := by
  have h (n) := mul_le_mul_of_nonneg_left P.small (pow_pos P.δ_pos n).le
  refine ⟨inv_pos.2 P.M_pos, (pow_le_of_le_one P.ℓ_pos.le ?_ two_ne_zero).trans P.ℓ_le, ?_, ?_, ?_, ?_⟩ <;> linarith [h 0, h 1, h 2, h 3, P.inv_le, P.ℓ_le]

theorem pos_mem {i z} (h : 0 < P.tiling.ψ i z) : Y.pos z ∈ region P.ρ P.x P.y (-P.M⁻¹) :=
  let ⟨_, a, b⟩ := P.tiling.pos_near h; region_near a (by linarith [P.ℓ_le])

theorem pos_of_ne {z} (h : P.m z ≠ 0) : Y.pos z ∈ region P.ρ P.x P.y (-P.M⁻¹) :=
  let ⟨_, a, _⟩ := (P.m_eq z).resolve_right (h ·.2); P.pos_mem (P.tiling.eq_one a ▸ one_pos)

theorem isMark_m (z) : C.IsMark P.β (P.m z) := by
  obtain ⟨i, -, e⟩ | ⟨-, e⟩ := P.m_eq z <;> rw [e]
  exacts [P.isMark i, ⟨lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.zero_apply, P.β_pos.le], fun t l => by simp [Flag.zero_apply, (P.β_pos.trans l).not_ge]⟩, by simp,
    (isLat_class _).zero⟩]

def bad : Set Y := Y.pos ⁻¹' region P.ρ P.x P.y P.M⁻¹ \ ⋃ i, P.tiling.core i

theorem measurableSet_bad : MeasurableSet P.bad := (Y.measurable_pos measurableSet_region).diff (.iUnion P.tiling.measurable)

theorem volume_bad : volume P.bad ≤ .ofReal (P.δ ^ 3 / 4) := by
  obtain ⟨a, -, b, -⟩ := P.scales
  refine (measure_mono (sdiff_triangle _ (Y.pos ⁻¹' region P.ρ P.x P.y (-2 * P.M⁻¹)) _)).trans ((measure_union_le ..).trans ?_)
  grw [P.tiling.loss, ← preimage_sdiff, Y.volume_preimage_pos (measurableSet_region.diff measurableSet_region), volume_region (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem real_bad : volume.real P.bad ≤ P.δ ^ 3 / 4 := ENNReal.toReal_le_of_le_ofReal (by have := P.δ_pos; positivity) P.volume_bad

theorem integrable_bad : Integrable (P.bad.indicator (1 : Y → ℝ)) :=
  (integrableOn_const (ne_top_of_le_ne_top (by simp) P.volume_bad)).integrable_indicator P.measurableSet_bad

theorem sum_mass : volume.real (region P.ρ P.x P.y 0) - ∑ i, mass (P.tiling.ψ i) ∈ Icc 0 (P.δ ^ 3 / 4) := by
  have h := P.tiling.profiles; have o := h.isOpen_sum .univ; have p := P.scales.1
  have m : MeasurableSet (Y.pos ⁻¹' region P.ρ P.x P.y 0) := Y.measurable_pos measurableSet_region
  have i : Integrable ((Y.pos ⁻¹' region P.ρ P.x P.y 0).indicator (1 : Y → ℝ)) := (integrableOn_const (measure_ne_top_of_subset
    (preimage_mono (region_subset le_rfl)) (by simp [Y.volume_preimage_pos]))).integrable_indicator m
  rw [← h.mass_sum, Measure.real, ← Y.volume_preimage_pos measurableSet_region, ← Measure.real, ← integral_indicator_one m, mass,
    ← integral_sub i o.profile.integrable]
  refine ⟨integral_nonneg fun z => sub_nonneg.2 ?_, le_trans ?_ ((integral_indicator_one P.measurableSet_bad).trans_le P.real_bad)⟩
  · obtain l | l := le_or_gt ((∑ i, P.tiling.ψ i) z) 0
    · exact l.trans (indicator_nonneg (by simp) _)
    obtain ⟨i, -, a, e⟩ := h.sum_apply l
    rw [e, indicator_of_mem (by exact region_near (P.pos_mem a) (by simpa using P.M_pos.le))]; exact P.tiling.le_one ..
  · refine integral_mono (i.sub o.profile.integrable) P.integrable_bad fun z => ?_
    have a : 0 ≤ (∑ i, P.tiling.ψ i) z := o.1 z
    have b : (0 : ℝ) ≤ P.bad.indicator 1 z := indicator_nonneg (by simp) _
    by_cases k : z ∈ Y.pos ⁻¹' region P.ρ P.x P.y 0; swap
    · simp only [indicator_of_notMem k]; linarith
    simp only [indicator_of_mem k, Pi.one_apply]
    by_cases c : z ∈ ⋃ i, P.tiling.core i
    · obtain ⟨i, c⟩ := mem_iUnion.1 c
      linarith [P.tiling.eq_one c, Finset.single_le_sum (fun i _ => (h.1 i).1) (Finset.mem_univ i) z]
    · rw [indicator_of_mem (show z ∈ P.bad from ⟨region_near k (by simpa using P.M_pos.le), c⟩), Pi.one_apply]; linarith

theorem sum_mass_le : ∑ i, mass (P.tiling.ψ i) ≤ 2 * P.ρ := by
  have := measureReal_mono (μ := volume) (region_subset (ρ := P.ρ) (x := P.x) (y := P.y) le_rfl) (by simp)
  rw [Real.volume_real_Icc_of_le (by linarith [P.ρ_nonneg])] at this; linarith [P.sum_mass.1]

abbrev base : Background C w := ⟨_, P.β, P.tiling.ψ, P.mark, 0, P.β_pos, P.tiling.profiles, P.isMark, fun i τ => ⟨(P.neutral i τ).1, (P.neutral i τ).2.le⟩,
  by nlinarith [P.wide, P.β_pos, P.sum_mass_le, P.ρ_nonneg]⟩

abbrev B (t : ℝ) : Background C w := moved P.base (Y.real (-t))

theorem top_eq (t) : (P.B t).top = P.β * ∑ i, mass (P.tiling.ψ i) := by simp [Background.top]

theorem cost_farCell_bound_le_exp_neg (t) : (P.B t).cost ≤ P.M * exp (-t) := by
  have := P.β_pos; have := P.β_le; have hw : (0 : ℝ) < w := by linarith
  have o := P.tiling.profiles.1
  grw [← P.cost, ← P.sum_mass_le, ← P.tiling.energy_le]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have c : comass (P.tiling.ψ i) ≤ mass (P.tiling.ψ i) * exp P.ρ := by
    rw [mul_comm (mass _), mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (Y.exp_pos x).le ((o i).1 x)) ((o i).profile.integrable.const_mul _) (.of_forall fun x => ?_)
    obtain k | k := ((o i).1 x).eq_or_lt
    · simp [← k]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (region_subset (by linarith [P.scales.1]) (P.pos_mem k)).2) k.le
  have := Rules.comass_nonneg (o i).profile
  simp only [Rules.comass_shift, C.energy_shift (o i), Y.exp_real, ENNReal.toReal_ofReal_mul _ _ (exp_pos _).le, mul_zero, add_zero]
  grw [← c, show 2 * P.β ≤ w by linarith]; field_simp; rw [mul_add]; gcongr; linarith

open Classical in
def load (ξ : ℝ) : Nat.Primes →₀ ℝ := (Marks.weights (2 * P.ρ + 1) (ξ - P.ρ)).filter fun p => ξ - log p ∈ region P.ρ P.x P.y 0

open Classical in
theorem load_apply (ξ p) : P.load ξ p = if ξ - log p ∈ region P.ρ P.x P.y 0 then log p / p else 0 := by
  simp only [load, Finsupp.filter_apply, Marks.weights_apply]; unfold region; grind

theorem load_nonneg (ξ p) : 0 ≤ P.load ξ p := by rw [load_apply]; split_ifs; exacts [(weight_pos p).le, le_rfl]
theorem mem_of_load {p} (h : P.load ξ p ≠ 0) : ξ - log p ∈ region P.ρ P.x P.y 0 := by_contra fun n => h ((P.load_apply ..).trans (ite_eq_right n))

theorem loads_load (ξ) : loads D (P.load ξ) = (weights D).restrict {ω | ξ - log ω.1 ∈ region P.ρ P.x P.y 0} := by
  ext S m
  rw [Measure.restrict_apply m, weights_apply, loads, Measure.finsetSum_apply, ← tsum_eq_sum (L := .unconditional _) (by simp +contextual)]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left m, load_apply]
  split_ifs with h <;> simp [h]; rfl

theorem degree_near (f : P.M ^ 10 ≤ exp ξ) : |(P.load ξ).degree - ∑ i, mass (P.tiling.ψ i)| ≤ P.δ ^ 2 := by
  have a := P.weighs P.ρ P.x P.y ξ P.ρ_nonneg; have p := P.M_pos
  have b : P.M * exp (-(ξ - P.ρ) / 4) ≤ P.M⁻¹ := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) <| by
    rw [mul_pow, ← exp_nat_mul, show (4 : ℕ) * (-(ξ - P.ρ) / 4) = P.ρ - ξ by push_cast; ring, exp_sub]
    grw [← f, P.exp_le]; field_simp; exact (one_le_exp P.ρ_nonneg).trans P.exp_le
  rw [← loads_real_univ (D := D) (P.load_nonneg ξ), loads_load, measureReal_restrict_apply_univ]
  rw [abs_le] at *; constructor <;> linarith [P.scales, P.sum_mass.1, P.sum_mass.2]

def Good (z : Y) : Prop := (weights D).real {ω | z * (C.frob ω)⁻¹ ∈ P.bad} ≤ P.δ ^ 2

theorem sees {s : Finset Y} (t) (f : P.M ^ 10 ≤ exp ξ) (hu : u ∈ Ioc 0 (P.M⁻¹ ^ 2)) (ne : s.Nonempty)
    (ap : ∀ z ∈ s, ∀ z' ∈ s, ∀ x, 0 < Y.shift (Y.real (-t)) P.shape.outer (x * z⁻¹) → 0 < Y.shift (Y.real (-t)) P.shape.outer (x * z'⁻¹) → z = z')
    (h : ∀ z ∈ s, P.Good z ∧ Y.pos z ∈ Icc ξ (ξ + P.M⁻¹)) (mk : ∀ z, IsMarks D fun ω => P.m (z * (C.frob ω)⁻¹)) :
    (P.B t).Sees (ξ - t) P.δ (fun g : s => Y.shift g.1 (u • Y.shift (Y.real (-t)) P.shape.inner)) (P.load ξ) fun g ω => P.m (g.1 * (C.frob ω)⁻¹) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := P.scales
  obtain ⟨u0, u1⟩ := hu
  have u2 : u ≤ P.δ ^ 2 := by linarith [pow_le_of_le_one s1.le (by linarith) two_ne_zero]
  have := P.β_pos; have := P.M_pos; have := P.shape.mass_pos; have βw : P.β ≤ w := by linarith [P.β_le]
  have o := P.shape.open_inner.shift (Y.real (-t))
  have out {z} (p : 0 < u * P.shape.inner z) : 0 < P.shape.outer z := (pos_of_mul_pos_right p u0.le).trans_le (P.shape.inner_le z)
  have thin z : u * P.shape.inner z ≤ P.δ ^ 2 := by grw [P.shape.inner_le, P.shape.outer_le, mul_one, u2]
  have en (g : Y) : C.energy (Y.shift g (u • Y.shift (Y.real (-t)) P.shape.inner)) ≤ .ofReal (Y.exp g * (u ^ 2 * (exp (-t) * (P.M * mass P.shape.inner)))) := by
    grw [C.energy_shift (o.smul u0.le), C.energy_const_smul o u0, C.energy_shift P.shape.open_inner, P.shape.energy_inner, Y.exp_real,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (sq_nonneg u), ← ENNReal.ofReal_mul (Y.exp_pos _).le]
  have deg := P.degree_near f
  refine ⟨P.δ_pos, ⟨⟨fun g => (o.smul u0.le).shift _, fun g => ne_top_of_le_ne_top (by simp) (en g),
    fun {g g' z} a b => Subtype.ext (ap _ g.2 _ g'.2 z (out a) (out b))⟩, by linarith, by simp; positivity, fun {g z} p => ?_, fun _ _ => thin _, ?_⟩,
    fun g => ⟨P.load_nonneg ξ, exp_pos _, mk _⟩, fun _ _ => P.isMark_m _, ?_, fun g z => ?_, fun g => ?_⟩
  · have a := P.shape.pos_mem (out p); obtain ⟨-, b, c⟩ := h _ g.2
    simp at a; constructor <;> linarith
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => (ENNReal.toReal_le_of_le_ofReal (by have := Y.exp_pos g; positivity) (en g)).trans ?_
    simp only [Rules.mass_shift, Rules.mass_smul, Flow.exp]
    grw [show Y.pos g ≤ ξ + 1 by linarith [(h _ g.2).2.2], sub_eq_add_neg, exp_add, exp_add, exp_one_lt_three.le, ← show 3 * P.M⁻¹ ≤ P.δ ^ 2 by linarith]
    field_simp at u1 ⊢; exact u1
  · rw [top_eq]; change |P.β * _ - _| ≤ _; grw [← mul_sub, abs_mul, abs_of_pos P.β_pos, deg, βw, mul_comm]
  · rw [Finset.sum_congr rfl fun p m => ((P.load_apply ξ p).trans (ite_eq_left (P.mem_of_load (Finsupp.mem_support_iff.1 m)))).symm]
    exact mul_le_mul (thin _) (show (P.load ξ).degree ≤ _ by linarith [le_of_abs_le deg, P.sum_mass_le, P.le_w, P.ρ_nonneg])
      (Finset.sum_nonneg fun _ _ => P.load_nonneg ..) (sq_nonneg _)
  obtain ⟨good, g1, g2⟩ := h _ g.2
  have m : MeasurableSet {ω | g.1 * (C.frob ω)⁻¹ ∈ P.bad} := P.measurableSet_bad.preimage (C.measurable_frob.inv.const_mul _)
  refine ⟨indicator _ 1, (integrable_const 1).indicator m, ?_, ?_⟩ <;> rw [loads_load]
  · change P.β * _ ≤ _
    grw [integral_indicator_one m, measureReal_restrict_apply m, measureReal_mono inter_subset_left (weights_ne_top (b := Y.pos g + P.ρ + P.M⁻¹) fun ω k => ?_),
      show _ ≤ _ from good, βw, mul_comm]
    have := k.1.1.1; rw [Y.pos_mul, Y.pos_inv, C.pos_frob] at this; linarith
  filter_upwards [ae_restrict_mem (measurableSet_prime fun p => ξ - log p ∈ region P.ρ P.x P.y 0)] with ω k e
  refine ⟨P.good _ ?_, ?_⟩
  · rw [← exp_log (Integers.prime_pos ω.1)]
    grw [← show ξ - P.ρ ≤ log ω.1 by linarith [k.1.2], exp_sub, ← f, P.exp_le]; field_simp; exact one_le_pow₀ ((one_le_exp P.ρ_nonneg).trans P.exp_le)
  obtain ⟨i, c, eq⟩ | ⟨c, -⟩ := P.m_eq (g * (C.frob ω)⁻¹); swap
  · suffices ω ∈ {ω | g.1 * (C.frob ω)⁻¹ ∈ P.bad} by rw [indicator_of_mem this] at e; exact e.false.elim
    refine ⟨region_near k ?_, by simpa⟩
    rw [Y.pos_mul, Y.pos_inv, C.pos_frob, abs_le]; constructor <;> linarith
  rw [indicator_of_notMem (s := {ω | g.1 * (C.frob ω)⁻¹ ∈ P.bad}) (a := ω) fun n => n.2 (mem_iUnion.2 ⟨i, c⟩)]
  refine ⟨i, (rampDist₁_le_dist ..).trans (by simp [eq]), fun z p => le_of_eq ?_⟩
  have := P.tiling.plateau c (P.reach _ (out p))
  rw [← Y.real_neg, mul_assoc, Y.real_comm, ← mul_assoc, ← mul_assoc, inv_mul_cancel_right, Y.real_neg] at this
  rw [load_apply, ite_eq_left k]; simp [Flow.shift, this]

end GaussianFoundations.SlidingFunctions.Cells.Build.BackgroundData
end
end

-- SlidingFunctions/Values/Models/Ranks.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L]

theorem corank_stack {m : L.SubspaceFlag} {k : ℝ → L.Sub Unit} {B c η : ℝ} {n : ℕ} (hc : 0 ≤ c) (p : 0 ≤ η) (e : n * η = 2 * B) (sc : m.LawSupportedIn (Icc (-B) B))
    (z : m.mean = 0) (i : ∀ s t, Indep (m s) (k t)) (hk : ∀ t ∈ Icc (-B) B, rk (k t) = 1 - c * (B - t)) :
    c * (B - η) ≤ 1 - rk ((Finset.range (n + 1)).inf fun j => m (-B + j * η) ⊔ k (-B + j * η)) := by
  have key (l : ℕ) (h : l ≤ n) : c * ((B - (-B + l * η) - η) * (1 - rk (m (-B + l * η))) + (-B + l * η) + surplus m (-B + l * η)) ≤
      1 - rk ((Finset.range (l + 1)).inf fun j => m (-B + j * η) ⊔ k (-B + j * η)) := by
    induction l with
    | zero => simp [(lawSupportedIn_Icc_iff.1 sc).1, Motives.Values.surplus_of_le (sc.mono Icc_subset_Ici_self), z]
    | succ l ih =>
      specialize ih (by omega)
      have le : -B + l * η ≤ -B + (l + 1 : ℕ) * η := by gcongr; simp
      have a : m (-B + l * η) ≤ (Finset.range (l + 1)).inf fun j => m (-B + j * η) ⊔ k (-B + j * η) :=
        Finset.le_inf fun j h => le_sup_of_le_left (by have := Finset.mem_range_succ_iff.1 h; apply m.antitone; gcongr)
      have b := excess_mono₃ a (le_refl (m (-B + (l + 1 : ℕ) * η) ⊔ k (-B + (l + 1 : ℕ) * η)))
      rw [exc, excess_eq_rank_sub_rank_inf₂, ← sup_assoc, sup_of_le_left (m.antitone le), (i ..).rk_sup, (i ..).rk_sup,
        hk _ ⟨le_add_of_nonneg_right (by positivity), by grw [h]; linarith⟩] at b
      rw [Finset.range_add_one (n := l + 1), Finset.inf_insert, inf_comm]
      have := mul_le_mul_of_nonneg_left (Motives.Values.le_surplus_sub m le) hc
      push_cast at *; linarith
  refine le_trans ?_ (key n le_rfl)
  rw [show -B + n * η = B by linarith]
  gcongr; linarith [Motives.Values.surplus_nonneg m B, mul_nonneg p (rk_nonneg (m B))]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {C : Motives.Curve D Z} {w : ℕ} (B : Background C w)

def conditions (n : ℕ) (i : B.I) : L.Sub Unit := (Finset.range (n + 1)).inf fun j =>
  B.mark i (-B.bound + j * (2 * B.bound / n)) ⊔ C.K w ((B.bound - (-B.bound + j * (2 * B.bound / n))) • B.ψ i)

theorem grid_mem {n j : ℕ} (h : j ∈ Finset.range (n + 1)) : -B.bound + j * (2 * B.bound / n) ∈ Icc (-B.bound) B.bound := by
  have := B.bound_pos
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  grw [Finset.mem_range_succ_iff.1 h, mul_div_left_comm, div_self_le_one]; linarith

theorem tendsto_conditions : Tendsto (fun n => Finset.univ.inf (conditions B n)) atTop (𝓝 B.sections) := by
  have p := B.bound_pos; have hw := B.width_pos; have o := B.profiles.1
  have P : C.Profiles fun i => (2 * B.bound) • B.ψ i := ⟨fun i => (o i).smul (by positivity),
    fun i => C.energy_const_smul (o i) (h := 2 * B.bound) (by positivity) ▸ ENNReal.mul_ne_top (by simp) (B.profiles.2 i),
    fun a b => B.profiles.3 (pos_of_mul_pos_right a (by positivity)) (pos_of_mul_pos_right b (by positivity))⟩
  have fits (s : Finset B.I) : ∑ i ∈ s, mass ((2 * B.bound) • B.ψ i) < w :=
    (Finset.sum_le_univ_sum_of_nonneg P.mass_nonneg).trans_lt (by simpa only [Rules.mass_smul, ← Finset.mul_sum, mul_assoc] using B.wide)
  have ge (n i) : C.K w ((2 * B.bound) • B.ψ i) ≤ conditions B n i := Finset.le_inf fun j h => le_sup_of_le_right <|
    C.K_anti ((o i).smul (sub_nonneg.2 (grid_mem B h).2)) (P.1 i) (B.mass_smul_lt i le_rfl) (smul_le_smul_of_nonneg_right (by linarith [(grid_mem B h).1]) (o i).1)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun n h => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 * B.top / w)))
  have sum (s : Finset B.I) : (∑ i ∈ s, mass (B.ψ i)) / w * (B.bound - 2 * B.bound / n) ≤ 1 - rk (s.inf (conditions B n)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s new ih =>
      have a : _ ≤ 1 - rk (conditions B n i) := corank_stack (k := fun t => C.K w ((B.bound - t) • B.ψ i)) (η := 2 * B.bound / n)
        (div_nonneg (Rules.mass_nonneg (o i).profile) hw.le) (by positivity) (by field_simp) (B.isMark i).1 (B.isMark i).2
        (fun s _ => (On.indep_compl (C.on_K ..) ((B.isMark i).3 s)).symm)
        fun t h => (C.K_smul (o i) (B.profiles.2 i) ⟨sub_nonneg.2 h.2, by linarith [h.1]⟩ (B.mass_lt i)).2.2
      have b := (C.K_add (w := w) (P.1 i) (P.isOpen_sum s) (fun z x y => let ⟨g, m, k, _⟩ := P.sum_apply y; new (P.3 x k ▸ m))
        (by rw [P.mass_sum]; simpa only [Finset.sum_cons] using fits (.cons i s new))).2
      rw [P.K_sum (fits s)] at b
      have c := rk_sup_add_inf (conditions B n i) (s.inf (conditions B n))
      rw [top_unique (b.ge.trans (sup_le_sup (ge n i) (Finset.inf_mono_fun fun i _ => ge n i)))] at c
      rw [Finset.sum_cons, Finset.inf_cons, add_div]; simp at c; linarith
  rw [dist_comm, GaussianFoundations.dist_of_le (b := Finset.univ.inf (conditions B n)) (Finset.le_inf fun i _ => Finset.le_inf fun j h => B.isSections.le i _ (grid_mem B h))]
  have := (div_le_iff₀' hw).2 B.isSections.le_rk
  rw [sub_div, div_self hw.ne'] at this
  unfold Background.top at *; linear_combination this + sum .univ

variable {B} in
theorem exists_counts (tr : Translates C) (B : Background C w) (n : ∀ i, (B.mark i).In (Neutral ·)) : ∃ κ, ∀ u, Counts (moved B u) κ := by
  let Q (τ φ) := IsOpenProfile φ ∧ B.Free φ ∧ mass φ = w - B.top + τ
  refine ⟨fun τ => if τ ≤ -B.top then -τ else if B.top ≤ τ then 0 else w * rk (B.sections ⊓ C.K w (Classical.epsilon (Q τ))), fun u => ?_⟩
  have e : (moved B u).top = B.top := by simp [Background.top]
  refine ⟨fun h => by simp [e ▸ h], fun h => by have := B.top_nonneg; grind, fun {τ φ} h o f m => ?_⟩
  rw [e] at h m
  have q : Q τ (Z.shift u⁻¹ φ) := ⟨o.shift _, fun i z z' a b => by
    simpa using f i (z * u) (z' * u) (by simpa [Flow.shift]) (by simpa [Flow.shift] using b), by simpa⟩
  have q' := Classical.epsilon_spec ⟨_, q⟩
  have lt {φ} (k : Q τ φ) : mass φ < w := by linarith [k.2.2, h.2]
  have le {φ φ'} (k : Q τ φ) (k' : Q τ φ') := Background.rk_free (S := B) k.1 k'.1 k.2.1 k'.2.1 (k.2.2.trans k'.2.2.symm).le (lt k')
  simp only [h.1.not_ge, h.2.not_ge, ite_false, (le q q').antisymm (le q' q)]
  obtain ⟨P, σ, c, k⟩ := tr u
  have K {l j} (i) (h : j ∈ Finset.range (l + 1)) := k w _ ((B.profiles.1 i).smul (sub_nonneg.2 (grid_mem B h).2))
    (B.mass_smul_lt i (by linarith [(grid_mem B h).1]))
  have inf {I : Type} {s : Finset I} {X Y : I → L.Sub Unit} (h : ∀ i ∈ s, P (X i) ∧ σ (X i) = Y i) : P (s.inf X) ∧ σ (s.inf X) = s.inf Y :=
    ⟨P.finsetInf fun i m => (h i m).1, (σ.map_finsetInf fun i m => (h i m).1).trans (Finset.inf_congr rfl fun i m => (h i m).2)⟩
  refine congrArg _ (tendsto_nhds_unique (tendsto_rk ((tendsto_conditions _).inf_nhds tendsto_const_nhds))
    ((tendsto_rk ((tendsto_conditions B).inf_nhds tendsto_const_nhds)).congr fun l => ?_))
  have a : _ ∧ σ (Finset.univ.inf (conditions B l)) = Finset.univ.inf (conditions (moved B u) l) := inf fun i _ => inf fun j h =>
    ⟨P.sup (c _ (n i _)).1 (K i h).1, by rw [σ.map_sup (c _ (n i _)).1 (K i h).1, (c _ (n i _)).2, (K i h).2]; rfl⟩
  have b := k w _ q.1 (lt q)
  rw [← σ.rk_eq (P.inf a.1 b.1), σ.map_inf a.1 b.1, a.2, b.2]; congr 3; ext; simp [Flow.shift]

theorem translates (T : Tower D Z) [h : HasCurves T] (q : Onto Z Z') (lie g) : Translates ((T.old.curve q lie).moved g).toCurve := fun u => by
  obtain ⟨u, rfl⟩ := q.surjective u
  let ρ := h.out.choose_spec.choose_spec.choose
  exact ⟨_, (ρ u).toPartialRankEmbedding, fun X n => ⟨ρ.constants_le n, ρ.const u n⟩, fun w ψ o m => ⟨Galois.SubField.perm_mem _ g (T.old.mem_K ..),
    ((ρ u).map_perm g (T.old.mem_K ..)).trans (congrArg (perm g ·) (T.old.act_K q lie u o m))⟩⟩

end GaussianFoundations.SlidingFunctions.Cells
end
end

