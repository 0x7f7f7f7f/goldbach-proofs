import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 800000 in

theorem Conjectures.LanglandsBridges.V215Part2PointedEtaleSection : (by
  classical
  exact
    ∀ (X Y S : AlgebraicGeometry.Scheme.{0}) (p : Quiver.Hom Y X) [AlgebraicGeometry.Etale p] [AlgebraicGeometry.IsSeparated p]
      (s t : Quiver.Hom X Y) (b : Quiver.Hom S X),
      CategoryTheory.CategoryStruct.comp s p = CategoryTheory.CategoryStruct.id X → CategoryTheory.CategoryStruct.comp t p = CategoryTheory.CategoryStruct.id X → CategoryTheory.CategoryStruct.comp b s = CategoryTheory.CategoryStruct.comp b t →
      (∀ U : Set X, IsClopen U → Set.range b ⊆ U → U = Set.univ) →
      s = t) := by
  intro X Y S p _ _ s t b hs ht hb h
  have w : s ≫ p = t ≫ p := hs.trans ht.symm
  let q : X ⟶ pullback p p := pullback.lift s t w
  have hf : q ≫ pullback.fst p p = s := pullback.lift_fst _ _ _
  have hg : q ≫ pullback.snd p p = t := pullback.lift_snd _ _ _
  have hq : (b ≫ s) ≫ pullback.diagonal p = b ≫ q := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, hf]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, hg]
      exact hb
  have hc : IsClopen (Set.range (pullback.diagonal p)) :=
    ⟨(pullback.diagonal p).isClosedEmbedding.isClosed_range,
      (pullback.diagonal p).isOpenEmbedding.isOpen_range⟩
  have hall : q ⁻¹' Set.range (pullback.diagonal p) = Set.univ := by
    apply h _ (hc.preimage q.continuous)
    rintro _ ⟨u, rfl⟩
    refine ⟨(b ≫ s) u, ?_⟩
    rw [← Scheme.Hom.comp_apply, hq, Scheme.Hom.comp_apply]
  have hr : Set.range q ⊆ Set.range (pullback.diagonal p) := by
    rintro _ ⟨x, rfl⟩
    change x ∈ q ⁻¹' Set.range (pullback.diagonal p)
    rw [hall]
    exact Set.mem_univ _
  rw [← hf, ← hg, ← IsOpenImmersion.lift_fac _ _ hr, Category.assoc,
    pullback.diagonal_fst, Category.assoc, pullback.diagonal_snd]
