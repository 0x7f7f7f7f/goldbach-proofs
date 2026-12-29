import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Circle
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Common
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDConstraints.Tradeoff

noncomputable section
namespace LandauCircle
open Polynomial ConfluentJet Filter Topology
open scoped ComplexConjugate

/-- A cluster of joint zeros forces polynomiality in one gauge and a
dimension bound which charges every circle separately. Only one of the
functions has to be square integrable with the Gaussian weight. -/
theorem rigidity {q n : ℕ} {α : ℝ} {F : Fin n → ℂ → ℂ} {p : ℂ}
    (hn : 0 < n) (ha : 0 < α) (hl : LinearIndependent ℂ F)
    (hf : ∀ i, Differentiable ℂ (F i))
    (hi : ∃ i, MeasureTheory.Integrable (LandauLine.density α (F i)))
    (hp : AccPt p (𝓟 (common q α F))) :
    ∃ c : ℂ, ∃ R : Finset ℝ, R.Nonempty ∧ (∀ t ∈ R, 0 < t) ∧ n + R.card ≤ q+1 ∧
      (∃ T : Set ℂ, T.Finite ∧ Disjoint T (⋃ t ∈ R, Metric.sphere c t) ∧
        common q α F = (⋃ t ∈ R, Metric.sphere c t) ∪ T) ∧
      ∀ i, ∃ P : ℂ[X], P ≠ 0 ∧ ∀ z : ℂ,
        F i (c+z) = Complex.exp (α * conj c * z) * P.eval z := by
  obtain ⟨i,hi⟩ := hi
  have hα : (α:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hz : ∀ z ∈ common q α F, LandauGerm.A q α (F i) z (conj z) = 0 := by
    intro z hz
    rw [← LandauGerm.APoly_eval, LandauGerm.APoly_eq_magnetic]
    exact hz i
  obtain ⟨c,r,hr,_,hs⟩ := at_accumulation ha.ne' (hf i) hi (hl.ne_zero i) hp hz
  obtain ⟨R,hR,ht,hw,hdecomp,hg⟩ := common_circles hα hf (hl.ne_zero i) hr hs
  exact ⟨c,R,hR,ht,LDConstraints.family_tradeoff hn hα hR ht hl hf hw,hdecomp,
    fun j => hg _ (hf j) (hl.ne_zero j) (fun _ hz => hz j)⟩

end LandauCircle
end
