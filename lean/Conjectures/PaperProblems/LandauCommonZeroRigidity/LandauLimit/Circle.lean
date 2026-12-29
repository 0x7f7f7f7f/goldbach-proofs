import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDImplicit.Implicit
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Collapse
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Dichotomy
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDRegular.Regular
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDShape.Shape
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDLine.LDLine

noncomputable section
namespace LandauCircle
open Polynomial Filter Topology LDReflect LandauGerm
open scoped ComplexConjugate

variable {q : ℕ} {α : ℝ} {F : ℂ → ℂ} {E : Set ℂ} {p : ℂ}

/-- The conclusion retains the specified accumulation point. The initial set
can be arbitrarily sparse and need not contain that point. -/
theorem at_accumulation (hα : α ≠ 0)
    (hf : Differentiable ℂ F) (hi : MeasureTheory.Integrable (LandauLine.density α F))
    (hne : F ≠ 0) (hacc : AccPt p (𝓟 E))
    (hz : ∀ z ∈ E, A q α F z (conj z) = 0) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ AccPt p (𝓟 (E ∩ Metric.sphere c r)) ∧
      (E ∩ Metric.sphere c r).Infinite := by
  have hn : (α:ℂ) ≠ 0 := by exact_mod_cast hα
  obtain ⟨G,K,_,_,hc,hdeg,hk,hdiv⟩ := exists_magnetic_component hn hf hne hacc hz
  have hd : ∀ z, K.leadingCoeff.eval z ≠ 0 →
      K.map (evalRingHom z) ∣ ConfluentJet.magnetic α q F z :=
    fun z hw => (dvd_mul_right _ _).trans (hdiv z hw).2.2
  have hcollapse : CollapsedScales K :=
    LandauScale.collapse (hc.positive.trans_le hdeg) hn hf hne hc.positive hd
  rcases hc.affine_or_power hcollapse with ⟨a,b,hab⟩|⟨a,b,ha,hl⟩
  · exact (hne (LandauLine.no_affine_accumulation (q := q) hk
      (fun z h => (hab z (conj z)).mp h.2) hf hi (fun z h => hz z h.1))).elim
  · have hroot : ∀ᶠ z in 𝓝[≠] (conj b), ∀ w : ℂ, (K.map (evalRingHom z)).eval w = 0 →
        (ConfluentJet.magnetic α q F z).eval w = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz'
      have hz0 : z ≠ conj b := hz'
      have he : K.leadingCoeff.eval z ≠ 0 := by
        rw [hl, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C]
        exact mul_ne_zero ha (pow_ne_zero _ (sub_ne_zero.mpr hz0))
      obtain ⟨Q, hQ⟩ := hd z he
      intro w hw
      rw [hQ, eval_mul, hw, zero_mul]
    have hb := LDRegular.fiber_coeff_bound hn hf hne hc.irreducible.ne_zero hroot
    obtain ⟨r,hr,hs⟩ := LDShape.trace_circle hc (LDShape.coeff_divisibility ha hl hb)
    have he : traceZeros E K = E ∩ Metric.sphere (conj b) r := by
      ext z
      simp only [traceZeros, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_sphere, dist_eq_norm, hs]
    exact ⟨conj b, r, hr, he ▸ hk, he ▸ hc.infinite⟩

end LandauCircle
end
