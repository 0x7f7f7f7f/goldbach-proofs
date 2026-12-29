import Mathlib

open CategoryTheory CategoryTheory.Pretriangulated

theorem Conjectures.LanglandsBridges.PositiveWeightOscillatoryComparisonByKummerBoundary : (by
  classical
  exact
    ∀ (C : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Limits.HasZeroObject C]
      [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C]
      [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor C i)]
      [CategoryTheory.Pretriangulated C],
      let H := fun X Y : C => Quiver.Hom X Y
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      let S := CategoryTheory.shiftFunctor C (1 : ℤ)
      let dist := fun (X Y Z : C) (a : H X Y) (b : H Y Z) (f : H Z (S.obj X)) =>
        CategoryTheory.Pretriangulated.Triangle.mk a b f ∈
          CategoryTheory.Pretriangulated.distinguishedTriangles (C := C)
      ∀ (I : Type) [Fintype I] (o : I) (L : Type) (A F : L → C),
        (∀ z : L, ∃ (M : I → C)
        (K B G P T U : C)
        (j : ∀ i, H (M i) G) (l : ∀ i, H (M i) P)
        (x : H (M o) K) (y : H ((CategoryTheory.shiftFunctor C (-1 : ℤ)).obj (M o)) K)
        (a : H B K) (b : H K G) (e : H K P)
        (f : H (A z) B) (g : H G (S.obj (A z)))
        (h : H T B) (t : H P (S.obj T))
        (w : H U (M o)) (v : H (M o) (S.obj U)) (d : H (M o) (M o)),
        CategoryTheory.Limits.IsZero U ∧
        (∀ X : C, Function.Bijective
          (fun m : H G X => fun i => c (j i) m)) ∧
        (∀ X : C, Function.Bijective
          (fun m : H P X => fun i => c (l i) m)) ∧
        (∀ X : C, Function.Injective
          (fun m : H K X => (c x m, c y m))) ∧
        c x e = l o ∧ c y e = 0 ∧
        c x b = c d (j o) ∧ c y b = 0 ∧
        dist U (M o) (M o) w d v ∧
        dist (A z) B G f (c a b) g ∧
        dist T B P h (c a e) t ∧
        Nonempty (CategoryTheory.Iso T (F z))) →
        Nonempty (∀ z, CategoryTheory.Iso (A z) (F z))) := by
  classical
  intro C _ _ _ _ _ _ H c S dist I _ o L A F h
  suffices ∀ z, Nonempty (A z ≅ F z) from ⟨fun z => Classical.choice (this z)⟩
  intro z
  obtain ⟨M,K,B,G,P,T,U,j,l,x,y,a,b,e,f,g,f',g',w,v,d,hu,hj,hl,hk,hxe,hye,hxb,hyb,ht,ht₁,ht₂,⟨et⟩⟩ := h z
  dsimp only [dist,c,H] at *
  haveI hd : IsIso d := (Triangle.isZero₁_iff_isIso₂ _ ht).mp hu
  let α : ∀ i, M i ≅ M i := fun i =>
    if hi : i = o then by subst i; exact (asIso d).symm else Iso.refl _
  have ho : α o = (asIso d).symm := by simp [α]
  obtain ⟨p,hp⟩ := (hj P).2 (fun i => (α i).hom ≫ l i)
  obtain ⟨q,hq⟩ := (hl G).2 (fun i => (α i).inv ≫ j i)
  have jp (i : I) : j i ≫ p = (α i).hom ≫ l i := congrFun hp i
  have lq (i : I) : l i ≫ q = (α i).inv ≫ j i := congrFun hq i
  let E : G ≅ P := {
    hom := p
    inv := q
    hom_inv_id := by
      apply (hj G).1
      funext i
      change j i ≫ p ≫ q = j i ≫ 𝟙 G
      rw [← Category.assoc,jp,Category.assoc,lq,Iso.hom_inv_id_assoc,Category.comp_id]
    inv_hom_id := by
      apply (hl P).1
      funext i
      change l i ≫ q ≫ p = l i ≫ 𝟙 P
      rw [← Category.assoc,lq,Category.assoc,jp,Iso.inv_hom_id_assoc,Category.comp_id] }
  have he : b ≫ E.hom = e := by
    apply hk P
    change (x ≫ b ≫ p, y ≫ b ≫ p) = (x ≫ e, y ≫ e)
    rw [← Category.assoc,hxb,Category.assoc,jp,ho,hxe,← Category.assoc y,hyb,hye]
    simp
  let ei := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ ht₁) (rot_of_distTriang _ ht₂)
    (Iso.refl B) E (by
      change (a ≫ b) ≫ E.hom = 𝟙 B ≫ (a ≫ e)
      rw [Category.assoc,he,Category.id_comp])
  have es : S.obj (A z) ≅ S.obj T := Triangle.π₃.mapIso ei
  exact ⟨S.preimageIso es ≪≫ et⟩
