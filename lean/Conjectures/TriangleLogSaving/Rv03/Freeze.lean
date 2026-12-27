import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Control a weighted observable by resampling a set of coordinates. The weight is
untouched by this operation. This avoids any independence assumption between
field values at distinct points of a complex rectangle.
-/
noncomputable section
namespace TriangleRv03
open MeasureTheory Function Filter

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

structure Mean (μ : Measure X) (F : X → ℝ) (D : ℝ) : Prop where
  int : Integrable F μ
  le : (∫ x, F x ∂μ) ≤ D

structure SumBound (μ : Measure X) (ν : Measure Z) (F : X → Z → ℝ) (D : ℝ) : Prop where
  int : Integrable (uncurry F) (μ.prod ν)
  le : (∫ x, ∫ z, F x z ∂ν ∂μ) ≤ D

structure Fixed (μ : Measure X) (ν : Measure Z) (merge : X → X → X)
    (T : X → Z → ℝ) (D : ℝ) : Prop where
  nn : ∀ x z, 0 ≤ T x z
  meas : AEStronglyMeasurable (uncurry T) (μ.prod ν)
  same : ∀ x y z, T (merge x y) z = T x z
  avg : ∀ᵐ z ∂ν, Mean μ (fun x => T x z) D

structure Conditional (μ : Measure X) (ν : Measure Z) (merge : X → X → X)
    (R : X → Z → ℝ) (k : Z → ℝ) : Prop where
  nn : ∀ x z, 0 ≤ R x z
  meas : AEStronglyMeasurable (uncurry R) (μ.prod ν)
  avg : ∀ᵐ z ∂ν, ∀ x, Mean μ (fun y => R (merge x y) z) (k z)

variable {μ : Measure X} {ν : Measure Z}
  {T R : X → Z → ℝ} {k : Z → ℝ} {D C : ℝ} {merge : X → X → X}

lemma Mean.add {F G : X → ℝ} (h : Mean μ F D) (g : Mean μ G C) :
    Mean μ (fun x => F x + G x) (D + C) := by
  exact ⟨h.int.add g.int, by rw [integral_add h.int g.int]; exact add_le_add h.le g.le⟩

lemma Mean.enlarge {F : X → ℝ} (h : Mean μ F D) (hc : D ≤ C) : Mean μ F C :=
  ⟨h.int,h.le.trans hc⟩

lemma Conditional.add {F G : X → Z → ℝ} {l : Z → ℝ} (h : Conditional μ ν merge F k)
    (g : Conditional μ ν merge G l) :
    Conditional μ ν merge (fun x z => F x z + G x z) (fun z => k z + l z) := by
  refine ⟨fun x z => le_add_of_le_of_nonneg (h.nn x z) (g.nn x z),h.meas.add g.meas,?_⟩
  filter_upwards [h.avg,g.avg] with z hf hg
  exact fun x => (hf x).add (hg x)

variable [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

lemma Fixed.unit (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Z)
    (merge : X → X → X) :
    Fixed μ ν merge (fun _ _ => 1) 1 where
  nn _ _ := zero_le_one
  meas := aestronglyMeasurable_const
  same _ _ _ := rfl
  avg := Eventually.of_forall fun _ => ⟨integrable_const _,by simp⟩

lemma collect (hn : ∀ x z, 0 ≤ T x z) (hm : AEStronglyMeasurable (uncurry T) (μ.prod ν))
    (hk : Integrable k ν) (h : ∀ᵐ z ∂ν, Mean μ (fun x => T x z) (k z)) :
    SumBound μ ν T (∫ z, k z ∂ν) := by
  have hi : Integrable (uncurry T) (μ.prod ν) := by
    refine (integrable_prod_iff' hm).mpr ⟨h.mono fun _ hz => hz.int,
      hk.mono' hm.norm.prod_swap.integral_prod_right' ?_⟩
    filter_upwards [h] with z hz
    simp only [uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hn _ z),
      abs_of_nonneg (integral_nonneg fun x => hn x z)]
    exact hz.le
  refine ⟨hi,?_⟩
  rw [integral_integral hi]
  apply (integral_prod_symm _ hi).le.trans
  exact integral_mono_ae hi.integral_prod_right hk (h.mono fun _ hz => hz.le)

lemma SumBound.along (h : SumBound μ ν T D) :
    Mean μ (fun x => ∫ z, T x z ∂ν) D :=
  ⟨h.int.integral_prod_left,h.le⟩

lemma Fixed.sum (h : Fixed μ ν merge T D) (hd : 0 ≤ D) (hv : ν.real Set.univ ≤ 100) :
    SumBound μ ν T (100*D) := by
  have he := collect h.nn h.meas (integrable_const D) h.avg
  refine ⟨he.int,he.le.trans ?_⟩
  rw [integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hv hd

def toll (ν : Measure Z) (T : X → Z → ℝ) (x : X) (z : Z) :=
  T x z + ∫ w, T x w ∂ν

lemma Fixed.toll_bound (h : Fixed μ ν merge T D) (hd : 0 ≤ D) (hv : ν.real Set.univ ≤ 100) :
    Fixed μ ν merge (toll ν T) (101*D) := by
  have hi := (h.sum hd hv).along
  refine ⟨fun x z => le_add_of_le_of_nonneg (h.nn x z) (integral_nonneg (h.nn x)),?_,?_,?_⟩
  · exact h.meas.add hi.int.aestronglyMeasurable.comp_fst
  · intro x y z
    simp only [toll,h.same]
  filter_upwards [h.avg] with z hz
  exact (hz.add hi).enlarge (by linarith)

private lemma frozen {F W : X → ℝ}
    (hp : MeasurePreserving (uncurry merge) (μ.prod μ) μ)
    (hw : Mean μ W D) (hn : ∀ x, 0 ≤ W x) (hs : ∀ x y, W (merge x y) = W x)
    (hf : AEStronglyMeasurable F μ) (hnf : ∀ x, 0 ≤ F x)
    (hc : 0 ≤ C) (h : ∀ x, Mean μ (fun y => F (merge x y)) C) :
    Mean μ (fun x => W x * F x) (D*C) := by
  let G := fun x => W x * F x
  have hm : AEStronglyMeasurable G μ := hw.int.aestronglyMeasurable.mul hf
  have hgm := hm.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  have hg (u : X × X) : 0 ≤ G (uncurry merge u) := mul_nonneg (hn _) (hnf _)
  have hi (x : X) : Mean μ (fun y => G (merge x y)) (W x * C) := by
    simp only [G,hs]
    exact ⟨(h x).int.const_mul _,by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h x).le (hn x)⟩
  have hgi : Integrable (G ∘ uncurry merge) (μ.prod μ) := by
    refine (integrable_prod_iff hgm).mpr ⟨Eventually.of_forall (fun x => (hi x).int),
      (hw.int.mul_const C).mono' hgm.norm.integral_prod_right' ?_⟩
    refine Eventually.of_forall fun x => ?_
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hg _),
      abs_of_nonneg (integral_nonneg fun y => hg (x,y))]
    exact (hi x).le
  refine ⟨(hp.integrable_comp hm).mp hgi,?_⟩
  have hmap : (∫ x, G x ∂μ) = (∫ u, G (uncurry merge u) ∂μ.prod μ) := by
    have hp' := integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable G (Measure.map (uncurry merge) (μ.prod μ)) from
        hp.map_eq.symm ▸ hm)
    rwa [hp.map_eq] at hp'
  change (∫ x, G x ∂μ) ≤ _
  rw [hmap]
  apply (integral_prod _ hgi).le.trans
  have hsum := integral_mono_ae hgi.integral_prod_left (hw.int.mul_const C)
    (Eventually.of_forall fun x => (hi x).le)
  rw [integral_mul_const] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hw.le hc)

lemma Conditional.weighted (h : Conditional μ ν merge R k) (g : Fixed μ ν merge T D)
    (hp : MeasurePreserving (uncurry merge) (μ.prod μ) μ)
    (hd : 0 ≤ D) (hk : Mean ν k C) (hk' : ∀ z, 0 ≤ k z) :
    SumBound μ ν (fun x z => T x z * R x z) (D*C) := by
  have hs : ∀ᵐ z ∂ν, Mean μ (fun x => T x z * R x z) (D*k z) := by
    filter_upwards [h.avg,g.avg,h.meas.prodMk_right] with z hz ht hm
    exact frozen hp ht (fun x => g.nn x z) (fun x y => g.same x y z) hm (fun x => h.nn x z)
      (hk' z) hz
  have he := collect (T := fun x z => T x z * R x z)
    (fun x z => mul_nonneg (g.nn x z) (h.nn x z)) (g.meas.mul h.meas)
    (hk.int.const_mul D) hs
  refine ⟨he.int,he.le.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hk.le hd

lemma Conditional.plain (h : Conditional μ ν merge R k)
    (hp : MeasurePreserving (uncurry merge) (μ.prod μ) μ)
    (hk : Mean ν k C) (hk' : ∀ z, 0 ≤ k z) : SumBound μ ν R C := by
  simpa only [one_mul] using h.weighted (Fixed.unit μ ν merge) hp zero_le_one hk hk'

end TriangleRv03
