import Conjectures.LanglandsBridges.TenParameterContactChart.SectionHess
import Conjectures.LanglandsBridges.TenParameterContactChart.Warp

noncomputable section
open scoped Classical
open MvPolynomial Matrix

namespace TC.Split
variable {V J R : Type} [CommRing R] [Fintype V] [Fintype J] [DecidableEq J]
variable {wt : V → ℕ} {u : J → V} {H : MvPolynomial V R} {t : ℕ}

/-- Polynomial splitting on a graded affine space, relative to all coordinates
outside the indicated block. The chosen critical section remains accessible. -/
theorem split_chart (h2 : IsUnit (2 : R)) (hi : Function.Injective u)
    (hw : ∀ i, 0 < wt i) (hh : Hom wt H 0 t) (hu : IsUnit (hess u H).det) :
    ∃ (P F G : V → MvPolynomial V R) (M : Matrix J J R),
      SectionData wt u H P ∧ IsUnit M.det ∧ M.transpose = M ∧
      (∀ i, i ∉ Set.range u → F i = X i ∧ G i = X i) ∧
      (∀ i, Hom wt (F i) 0 (wt i)) ∧ (∀ i, Hom wt (G i) 0 (wt i)) ∧
      (∀ i, bind₁ F (G i) = X i ∧ bind₁ G (F i) = X i) ∧
      H = quad (M.map C) (fun j => F (u j)) + bind₁ P H := by
  obtain ⟨P,hP⟩ := section_exists hi hw hh hu
  obtain ⟨N,hN,he⟩ := expand hi hP hh
  obtain ⟨v,hv⟩ := h2
  let r := (↑v⁻¹ : R)
  have hr : r * 2 = 1 := by rw [← hv]; exact Units.inv_mul v
  have hru : IsUnit r := (v⁻¹).isUnit
  obtain ⟨U,hU,hlin,hq⟩ :=
    move_matrix hw hN (hess u H) (hess_symm ..) hu (hess_zero u hh)
      (hP.hessian hi hw he) r hr hP.offset_hom (hP.offset_const hw)
  have hL (i j : J) :
      (U i).coeff (Finsupp.single (u j) 1) = (1 : Matrix J J R) i j := by
    rw [hlin,hP.offset_linear hi,Matrix.one_apply]
  obtain ⟨F,G,hf,hfix,hF,hG,hfg⟩ := vertical_inverse hi hw U hU hL
  refine ⟨P,F,G,r • hess u H,hP,?_,?_,hfix,hF,hG,hfg,?_⟩
  · rw [Matrix.det_smul]
    exact (hru.pow _).mul hu
  · rw [Matrix.transpose_smul,hess_symm]
  rw [show (fun j => F (u j)) = U from funext hf,← hq,add_comm]
  exact he

end TC.Split
