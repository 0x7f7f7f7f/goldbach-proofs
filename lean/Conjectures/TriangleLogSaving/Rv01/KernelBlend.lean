import Conjectures.TriangleLogSaving.Rv01.KernelCircle

/-! Functions which accept a circle average as one of their arguments.
    Closure under differences and finite real linear combinations
    passes the estimate through the residual rule. -/
noncomputable section
namespace TriangleRv01.LogKernel
open MeasureTheory Filter Set
open scoped Classical

def packet (F : (ℂ → ℂ) → ℂ) (p : ℝ × ℝ) :=
  test (freq p) 1 * F (test 0) - F (test (freq p))

structure Blend (T : ℝ) (F : (ℂ → ℂ) → ℂ) : Prop where
  int : Integrable (packet F) (slab T)
  value : F (smooth T) = ∫ p, packet F p ∂slab T

namespace Blend
variable {T : ℝ} {F G : (ℂ → ℂ) → ℂ}

lemma sub (hf : Blend T F) (hg : Blend T G) : Blend T (fun f => F f - G f) := by
  have he : packet (fun f => F f - G f) = fun p => packet F p - packet G p := by
    funext p
    unfold packet
    ring
  constructor
  · rw [he]; exact hf.int.sub hg.int
  · rw [he,integral_sub hf.int hg.int,hf.value,hg.value]

lemma linear (s : Finset ℕ) (w : ℕ → ℝ) (L : ℕ → (ℂ → ℂ) → ℂ)
    (h : ∀ i ∈ s, Blend T (L i)) :
    Blend T (fun f => ∑ i ∈ s, w i • L i f) := by
  have he : packet (fun f => ∑ i ∈ s, w i • L i f) =
      fun p => ∑ i ∈ s, w i • packet (L i) p := by
    funext p
    unfold packet
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub,mul_smul_comm]
  have hi (i) (hi : i ∈ s) : Integrable (fun p => w i • packet (L i) p) (slab T) :=
    (h i hi).int.smul (w i)
  constructor
  · rw [he]
    exact integrable_finsetSum _ hi
  · rw [he,integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(h i hi).value,integral_smul]

lemma bound (h : Blend T F) (hT : 0 ≤ T) {D : ℝ}
    (hb : ∀ u : ℂ, ‖u‖ ≤ Real.exp T → ‖F (test u)‖ ≤ D) :
    ‖F (smooth T)‖ ≤ 4*T*D := by
  rw [h.value]
  have ht : ∀ᵐ p ∂slab T, ‖packet F p‖ ≤ 2*D := by
    filter_upwards [freq_bound T] with p hp
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_test,one_mul,two_mul]
    exact add_le_add (hb _ (by rw [norm_zero];positivity)) (hb _ hp)
  exact (norm_integral_le_of_norm_le_const ht).trans_eq (by rw [mass hT];ring)

end Blend

lemma blend_integral {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [SecondCountableTopology Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : ℝ) (U V : Ω → ℂ) (hu : Continuous U) (hv : Continuous V)
    {B : ℝ} (hb : ∀ x, ‖V x‖ ≤ B) :
    Blend T (fun f => ∫ x, f (U x) * V x ∂μ) := by
  let J := fun p x => (test (freq p) 1 - test (freq p) (U x)) * V x
  let F := fun f : ℂ → ℂ => ∫ x, f (U x) * V x ∂μ
  have hcont : Continuous (Function.uncurry J) := by
    unfold J Function.uncurry test freq
    fun_prop
  have hint : Integrable (Function.uncurry J) ((slab T).prod μ) := by
    refine (integrable_const (2*B)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖J p.1 p.2‖ ≤ 2*B
    dsimp only [J]
    rw [norm_mul]
    exact mul_le_mul (test_bound ..) (hb _) (norm_nonneg _) (by norm_num)
  have hp : (fun p => ∫ x, J p x ∂μ) = packet F := by
    funext p
    have ha (u : ℂ) : Integrable (fun x => test u (U x) * V x) μ := by
      have h0 : Continuous (fun x => test u (U x) * V x) := by unfold test;fun_prop
      refine (integrable_const B).mono' h0.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_mul,norm_test,one_mul]
      exact hb x
    have hi : Integrable V μ :=
      (integrable_const B).mono' hv.aestronglyMeasurable (Eventually.of_forall hb)
    unfold packet F J
    simp only [test_zero,one_mul,sub_mul]
    rw [integral_sub (hi.const_mul _) (ha _),integral_const_mul]
  change Blend T F
  constructor
  · rw [←hp]
    exact hint.integral_prod_left
  · rw [←hp,integral_integral_swap hint]
    exact integral_congr_ae (Eventually.of_forall fun x => (integral_mul_const _ _).symm)

end TriangleRv01.LogKernel
end
