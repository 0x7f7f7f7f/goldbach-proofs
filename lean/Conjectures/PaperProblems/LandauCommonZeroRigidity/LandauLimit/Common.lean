import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDPoly.Poly

noncomputable section
namespace LandauCircle
open Polynomial Filter Topology ConfluentJet
open scoped ComplexConjugate

/-- The complete simultaneous zero locus of an arbitrary family. -/
def common {ι : Type*} (q : ℕ) (α : ℂ) (F : ι → ℂ → ℂ) : Set ℂ :=
  {z | ∀ i, (magnetic α q (F i) z).eval (conj z) = 0}

theorem gauge_polynomial {q : ℕ} {S : Set ℂ} {c α : ℂ} {r : ℝ}
    (hs : S.Infinite) (hc : S ⊆ Metric.sphere c r)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hn : g ≠ 0)
    (hz : ∀ z ∈ S, (magnetic α q g z).eval (conj z) = 0) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∀ z : ℂ, g (c+z) = Complex.exp (α * conj c * z) * P.eval z := by
  obtain ⟨P,hP⟩ := LDPoly.circle_polynomial hg hs hc hz
  refine ⟨P, ?_, ?_⟩
  · intro h
    apply LDPoly.centered_ne_zero hn α c
    funext z
    simp [hP z, h]
  · intro z
    rw [← hP]
    simp only [LDPoly.centered, tilt, one_mul, neg_mul, Complex.exp_neg]
    rw [mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

/-- One circular cluster controls the whole common locus and every entire
function whose state vanishes there. No integrability is needed here. -/
theorem common_circles {q : ℕ} {ι : Type*} {α c : ℂ} {r : ℝ}
    {F : ι → ℂ → ℂ} (hα : α ≠ 0) (hf : ∀ i, Differentiable ℂ (F i))
    {i₀ : ι} (hn : F i₀ ≠ 0)
    (hr : 0 < r) (hs : (common q α F ∩ Metric.sphere c r).Infinite) :
    ∃ R : Finset ℝ, R.Nonempty ∧ (∀ t ∈ R, 0 < t) ∧
      (∀ i, ∀ z ∈ ⋃ t ∈ R, Metric.sphere c t, (magnetic α q (F i) z).eval (conj z) = 0) ∧
      (∃ T : Set ℂ, T.Finite ∧ Disjoint T (⋃ t ∈ R, Metric.sphere c t) ∧
        common q α F = (⋃ t ∈ R, Metric.sphere c t) ∪ T) ∧
      ∀ g : ℂ → ℂ, Differentiable ℂ g → g ≠ 0 →
        (∀ z ∈ common q α F, (magnetic α q g z).eval (conj z) = 0) →
        ∃ P : ℂ[X], P ≠ 0 ∧ ∀ z : ℂ, g (c+z) = Complex.exp (α * conj c * z) * P.eval z := by
  obtain ⟨R,hR,_,hfull,hfin⟩ := LDPoly.circle_cover (q:=q) (E:=common q α F) hα (hf i₀) hn
    (fun _ hz => hz i₀) hr hs
  let U := ⋃ t ∈ R, Metric.sphere c t
  have hu : U ⊆ common q α F := by
    intro z hz i
    obtain ⟨t, ht, hz⟩ := Set.mem_iUnion₂.mp hz
    exact LDPoly.full_circle (hf i) (hfull t ht).1 (hfull t ht).2.1
      Set.inter_subset_right (fun _ h => h.1 i) z hz
  refine ⟨R,hR,(fun t ht => (hfull t ht).1), (fun i _ hz => hu hz i),
    ⟨common q α F \ U, hfin, Set.disjoint_sdiff_left, (Set.union_sdiff_cancel hu).symm⟩, ?_⟩
  exact fun _ hg hne hz =>
    gauge_polynomial hs Set.inter_subset_right hg hne (fun z h => hz z h.1)

end LandauCircle
end
