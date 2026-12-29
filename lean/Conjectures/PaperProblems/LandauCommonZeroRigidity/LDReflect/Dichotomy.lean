import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Reflection
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Unbounded
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Scaling

/-! Assemble after LDReflect.Reflection, LDReflect.Unbounded and
LandauLimit.Scaling through LandauScale.exists_weights. The sole
analytic input is uniqueness of the root on each relevant face. -/

noncomputable section
open Polynomial LandauScale
open scoped ComplexConjugate

namespace LDReflect

/-- At zero slope the shift may be constant. At positive slope any
affine shift is allowed. Only the face through the leading row is used. -/
def CollapsedScales (P : Poly) : Prop :=
  ∀ (m : Polynomial ℂ) (N r : ℕ), m.natDegree ≤ 1 → 0 < N →
    (0 < r ∨ m.coeff 1 = 0) →
    let J := P.comp (C m + X)
    J.natDegree = P.natDegree →
    let L := N * J.leadingCoeff.natDegree + r * J.natDegree
    Within J N r L → ∃ b : ℂ, ∀ x : ℂ, (face J N r L).eval x = 0 → x = b

variable {P G : Poly} {E : Set ℂ} {N r L i : ℕ}

private theorem face_term (hw : Within P N r L) (hN : 0 < N)
    (hi : (face P N r L).coeff i ≠ 0) :
    N * (P.coeff i).natDegree + r * i = L ∧ P.coeff i ≠ 0 := by
  rw [face_coeff hw hN] at hi
  split at hi
  · next he => exact ⟨he, leadingCoeff_ne_zero.mp hi⟩
  · exact (hi rfl).elim

theorem CollapsedScales.origin (h : CollapsedScales P) (hN : 0 < N)
    (hw : Within P N r (N * P.leadingCoeff.natDegree + r * P.natDegree)) :
    ∃ b : ℂ, ∀ x : ℂ,
      (face P N r (N * P.leadingCoeff.natDegree + r * P.natDegree)).eval x = 0 → x = b := by
  have hz := h 0 N r (by simp) hN (Or.inr (by simp))
  simp only [map_zero, zero_add, comp_X] at hz
  exact hz True.intro hw

/-- After centering, a nonconstant row produces a second positive slope.
Its face has a lower term, so the centered contradiction applies. -/
theorem CollapsedScales.hasCollapsedFaces (h : CollapsedScales P) : HasCollapsedFaces P := by
  intro m hm J hc hd hn
  obtain ⟨N, r, hN, hr, hw, k, hk, hv⟩ :=
    exists_weights (P := J) (by simpa only [hc] using hn)
  have he := (top_on_face hw hN).1
  exact ⟨_, he, h m N r hm hN (Or.inl hr) hd hw,
    ⟨k, hk.trans_eq he.symm, hv⟩, fun _ hi => (face_term hw hN hi).2⟩

namespace Component

/-- At zero slope the face consists exactly of the coefficients of z^d. -/
theorem horizontal_face (h : Component E G P) (hd : P.leadingCoeff.natDegree = P.natDegree)
    (hw : Within P 1 0 (1 * P.leadingCoeff.natDegree + 0 * P.natDegree)) :
    face P 1 0 (1 * P.leadingCoeff.natDegree + 0 * P.natDegree) =
      (Bivariate.swap P).coeff P.natDegree := by
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro k
  rw [face_coeff hw Nat.one_pos, coeff_swap]
  simp only [one_mul, zero_mul, add_zero, hd]
  split
  · next he => rw [← he, coeff_natDegree]
  · next he =>
      exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (h.coefficient_degree_le k) he)).symm

theorem affine_of_unbounded (h : Component E G P) (hcollapse : CollapsedScales P)
    (he : P.leadingCoeff.natDegree < P.natDegree) :
    ∃ a b : ℂ, ∀ z w : ℂ, P.evalEval z w = 0 ↔ w = a * z + b := by
  obtain ⟨N, r, hN, hr, hw, k, hk, hv⟩ :=
    exists_weights (P := P) ⟨P.leadingCoeff.natDegree, he.trans_eq h.reflected_corner_degree.symm⟩
  have hd := (top_on_face hw hN).1
  obtain ⟨b, hu⟩ := hcollapse.origin hN hw
  have hb := root_ne_zero_of_lower_term hu (hk.trans_eq hd.symm) hv
  have ht := fun i hi => (face_term (i := i) hw hN hi).1
  have hc := (h.critical_slope hd hu hb hN hr ht).1
  have hp := fun i hi => (h.critical_profile hd hu hb hN hr ht i hi).1.le
  exact unbounded_affine h.irreducible h.positive hc hp hcollapse.hasCollapsedFaces

/-- The unbounded case gives the entire affine graph. In the bounded
case the leading coefficient has a single zero of multiplicity d. -/
theorem affine_or_power (h : Component E G P) (hcollapse : CollapsedScales P) :
    (∃ a b : ℂ, ∀ z w : ℂ, P.evalEval z w = 0 ↔ w = a * z + b) ∨
    (∃ a b : ℂ, a ≠ 0 ∧ P.leadingCoeff = C a * (X - C (conj b)) ^ P.natDegree) := by
  have hle : P.leadingCoeff.natDegree ≤ P.natDegree := h.coefficient_degree_le P.natDegree
  rcases hle.lt_or_eq with he | he
  · exact Or.inl (h.affine_of_unbounded hcollapse he)
  have hw : Within P 1 0 (1 * P.leadingCoeff.natDegree + 0 * P.natDegree) := by
    intro k _
    simpa only [one_mul, zero_mul, add_zero, he] using h.coefficient_degree_le k
  obtain ⟨b, hu⟩ := hcollapse.origin Nat.one_pos hw
  rw [h.horizontal_face he hw] at hu
  exact Or.inr ⟨_, b, leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h.irreducible.ne_zero),
    h.bounded_denom he hu⟩

end Component
end LDReflect
