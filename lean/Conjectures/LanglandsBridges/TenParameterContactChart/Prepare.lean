import Conjectures.LanglandsBridges.TenParameterContactChart.PrepareTranslate

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Prepare

-- A parameter translation kills the fourth power of x. Its coefficient
-- has weight six, and all other coefficients remain in the base ring.
theorem exists_poly (R : Type) [CommRing R] (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R))
    (wt : I → ℕ) (hw : ∀ i, 0 < wt i) (hx : wt xi = 6) (hy : wt yi = 10)
    (T : A R) (ht : Hom wt T 0 30)
    (hdrop : bind₁ (Split.drop tail) T = T)
    (hspec : bind₁ (Split.drop (Sum.inl : Fin 128 → I)) T = -(X xi)^5 + X yi^3) :
    ∃ (s : A R) (q : Fin 10 → A R), Hom wt s 0 6 ∧ (∀ i, Sum.inr i ∉ s.vars) ∧
      (∀ j, Hom wt (q j) (6*a j + 10*b j) 30) ∧
      (∀ j i, Sum.inr i ∉ (q j).vars) ∧
      T = poly (-1) 1 q (X xi+s) (X yi) := by
  have h5 : IsUnit (5 : R) := by simpa using hR 5 (by decide)
  obtain ⟨p,hp,he⟩ := extract hw hx hy ht hdrop
  obtain ⟨s,hs,rfl⟩ := shift_exists hp h5
  obtain ⟨q,hq,h⟩ := (he.translate hs).add (shift_leading hs)
  refine ⟨s,q,hs.hom,hs.no_v,fun i => (hq i).hom.adjust (deg_eq i),
    fun i => (hq i).no_v,?_⟩
  rw [strip,baseIndex,hspec] at h
  rw [poly,← h]
  ring

end TC.Prepare
