import Conjectures.EdgePublic.GeoSmoothToCapCount.LocalPositivity

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
def sampleMass (μ : Measure X) (f : SimpleFunc X X) (i : f.range) := μ.real (f ⁻¹' {i.val})
lemma sampleInt (f : SimpleFunc X X) (g : X → ℝ) :
    ∫ x, g (f x) ∂μ = ∑ i : f.range, sampleMass μ f i * g i.val := by
  classical
  let h (i : f.range) := (f ⁻¹' {i.val}).indicator (fun _ => g i.val)
  have hi (i : f.range) : Integrable (h i) μ :=
    (integrable_const _).indicator (f.measurableSet_fiber i.val)
  have he (x : X) : g (f x) = ∑ i : f.range, h i x := by
    rw [Finset.sum_eq_single ⟨f x, f.mem_range_self x⟩]
    · exact (Set.indicator_of_mem (show x ∈ f ⁻¹' {f x} from rfl) (fun _ => g (f x))).symm
    · intro i _ hn
      exact Set.indicator_of_notMem (show x ∉ f ⁻¹' {i.val} from fun e => hn (Subtype.ext (Eq.symm e))) _
    simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_const _ (f.measurableSet_fiber i.val)

def quadrature (μ ν : Measure X) (F : X → X → ℝ) :=
  ∫ x, ∫ y, F x y ∂ν ∂μ

lemma sampleTwice (f : SimpleFunc X X) (g : X → X → ℝ) :
    quadrature μ ν (fun x y => g (f x) (f y)) =
    ∑ i : f.range, sampleMass μ f i * (∑ j : f.range, sampleMass ν f j * g i.val j.val) := by
  rw [quadrature, sampleInt μ f (fun a => ∫ y, g a (f y) ∂ν)]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (sampleInt ν f (g i.val))
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


lemma finitePos {g : X → X → ℝ} (h : PSD (fun x y => (g x y:ℂ)))
    {U : Type} [Fintype U] (f : U → X) (w : U → ℝ) :
    0 ≤ ∑ i, w i * ∑ j, w j * g (f i) (f j) := by
  have hf := (h f).dotProduct_mulVec_nonneg (fun i => (w i:ℂ))
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, of_apply] at hf
  have hh : (0:ℂ) ≤ ((∑ i, w i * ∑ j, w j * g (f i) (f j) : ℝ):ℂ) := by
    push_cast
    simpa only [mul_comm] using hf
  exact_mod_cast hh

variable [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
def formQ (μ ν : Measure X) (g : X → X → ℝ) :=
  quadrature μ μ g - quadrature μ ν g - (quadrature ν μ g - quadrature ν ν g)

lemma formQsimple (f : SimpleFunc X X) {g : X → X → ℝ} (h : PSD (fun x y => (g x y:ℂ))) :
    0 ≤ formQ μ ν (fun x y => g (f x) (f y)) := by
  unfold formQ
  rw [sampleTwice, sampleTwice, sampleTwice, sampleTwice]
  have he := finitePos h (fun i : f.range => i.val)
    (fun i => sampleMass μ f i - sampleMass ν f i)
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub] at he
  linarith only [he]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : X → X → ℝ}

lemma quadrature_lim (hg : Continuous (Function.uncurry g)) (f : ℕ → SimpleFunc X X)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 x)) :
    Tendsto (fun n => quadrature μ ν (fun x y => g (f n x) (f n y))) atTop (𝓝 (quadrature μ ν g)) := by
  let F := fun n (p : X × X) => g (f n p.1) (f n p.2)
  obtain ⟨C,hc⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (μ.prod ν) :=
    (hg.measurable.comp (((f n).measurable.comp measurable_fst).prodMk
      ((f n).measurable.comp measurable_snd))).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂μ.prod ν, ‖F n p‖ ≤ C :=
    Eventually.of_forall fun p => hc (f n p.1, f n p.2) (Set.mem_univ _)
  have hl : ∀ᵐ p ∂μ.prod ν, Tendsto (fun n => F n p) atTop (𝓝 (Function.uncurry g p)) :=
    Eventually.of_forall fun p => hg.continuousAt.tendsto.comp ((hf p.1).prodMk_nhds (hf p.2))
  have hi : Integrable (Function.uncurry g) (μ.prod ν) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun p => hc p (Set.mem_univ _))
  have hm' := tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const _) hb hl
  have hq (n : ℕ) : ∫ p, F n p ∂μ.prod ν = quadrature μ ν (fun x y => g (f n x) (f n y)) :=
    integral_prod _ (Integrable.of_bound (hm n) C (hb n))
  simp_rw [hq,integral_prod _ hi] at hm'
  exact hm'
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : X → X → ℝ}
lemma formQ_nonneg (x₀ : X) (hg : Continuous (Function.uncurry g))
    (h : PSD (fun x y => (g x y:ℂ))) : 0 ≤ formQ μ ν g := by
  let f := SimpleFunc.approxOn (id : X → X) measurable_id Set.univ x₀ (Set.mem_univ _)
  have hf (x : X) : Tendsto (fun n => f n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ x₀) (subset_closure (Set.mem_univ _))
  have hm := (quadrature_lim μ μ hg f hf).sub (quadrature_lim μ ν hg f hf)
  have hn := (quadrature_lim ν μ hg f hf).sub (quadrature_lim ν ν hg f hf)
  exact ge_of_tendsto (hm.sub hn) (Eventually.of_forall fun n => formQsimple μ ν (f n) h)

lemma continuousWeight {B : ℝ} (hB : 0 < B) (m : ℕ) (z : S d) :
    Continuous (weight m B z) := by
  unfold weight
  exact continuous_const.div (show Continuous fun x => (B^2 + dist x z ^ 2)^m by fun_prop)
    (fun x => pow_ne_zero m (show B^2 + dist x z^2 ≠ 0 by positivity))

lemma continuousPowK (ht : 0 < t) (s : ℝ) :
    Continuous (Function.uncurry (powK (d:=d) t s)) := by
  unfold Function.uncurry powK
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))

lemma continuousLocK {B : ℝ} (hB : 0 < B) (ht : 0 < t) (m : ℕ) (s : ℝ) (z : S d) :
    Continuous (Function.uncurry (locK m s B t z)) :=
  (continuousPowK ht s).mul (((continuousWeight hB m z).comp continuous_fst).add
    ((continuousWeight hB m z).comp continuous_snd))
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : X → X → ℝ}

lemma kernelIntegrable (hg : Continuous (Function.uncurry g)) :
    Integrable (Function.uncurry g) (μ.prod ν) := by
  obtain ⟨C,hc⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun p => hc p (Set.mem_univ _))

lemma quad_symm (hg : Continuous (Function.uncurry g)) :
    quadrature μ ν (fun x y => g y x) = quadrature ν μ g :=
  (integral_integral_swap (kernelIntegrable ν μ hg)).symm

lemma quad_add {h : X → X → ℝ} (hg : Continuous (Function.uncurry g))
    (hh : Continuous (Function.uncurry h)) :
    quadrature μ ν (fun x y => g x y + h x y) = quadrature μ ν g + quadrature μ ν h := by
  have hi := kernelIntegrable μ ν hg
  have hj := kernelIntegrable μ ν hh
  exact (integral_prod _ (hi.add hj)).symm.trans ((integral_add hi hj).trans
    (congrArg₂ (· + ·) (integral_prod _ hi) (integral_prod _ hj)))

lemma form_symm (hg : Continuous (Function.uncurry g)) :
    formQ μ ν (fun x y => g x y + g y x) = 2 * formQ μ ν g := by
  have hh : Continuous (Function.uncurry (fun x y => g y x)) := hg.comp continuous_swap
  unfold formQ
  rw [quad_add μ μ hg hh, quad_add μ ν hg hh, quad_add ν μ hg hh, quad_add ν ν hg hh,
    quad_symm μ μ hg, quad_symm μ ν hg, quad_symm ν μ hg, quad_symm ν ν hg]
  ring
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


theorem localIntegral (d k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t B s : ℝ, 0 < t → C*t ≤ B → (((d+1)*2^k:ℕ):ℝ) ≤ s →
      ∀ (z : S d) (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        0 ≤ formQ μ ν (fun x y => weight (2^k) B z x * powK t s x y) := by
  obtain ⟨C,hc,h⟩ := localPSD d k
  refine ⟨C,hc,?_⟩
  intro t B s ht hb hs z μ ν _ _
  have hc' : 0 < C := by linarith
  have hp : 0 < B := (mul_pos hc' ht).trans_le hb
  let g := fun x y => weight (2^k) B z x * powK t s x y
  have hg : Continuous (Function.uncurry g) :=
    ((continuousWeight hp (2^k) z).comp continuous_fst).mul (continuousPowK ht s)
  have he : locK (2^k) s B t z = (fun x y => g x y + g y x) := by
    funext x y
    unfold g locK powK
    rw [dist_comm y x]
    ring
  have hh := formQ_nonneg μ ν z (continuousLocK hp ht (2^k) s z) (h t B s ht hb hs z)
  rw [he, form_symm μ ν hg] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num : (0:ℝ) < 2)
end CapScale
end
