import Mathlib

open CategoryTheory

theorem Conjectures.Liuxiv.BeckChevalleyMatePasting : (∀ (A B C D E F : Type) [CategoryTheory.Category.{0} A] [CategoryTheory.Category.{0} B]
    [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
    [CategoryTheory.Category.{0} E] [CategoryTheory.Category.{0} F]
    (L : CategoryTheory.Functor A B) (M : CategoryTheory.Functor C D)
    (N : CategoryTheory.Functor E F) (R : CategoryTheory.Functor B A)
    (S T : CategoryTheory.Functor D C) (V : CategoryTheory.Functor F E)
    (a : CategoryTheory.Adjunction L R) (b : CategoryTheory.Adjunction M S)
    (c : CategoryTheory.Adjunction M T) (d : CategoryTheory.Adjunction N V)
    (G : CategoryTheory.Functor A C) (H : CategoryTheory.Functor B D)
    (I : CategoryTheory.Functor C E) (J : CategoryTheory.Functor D F)
    (α : CategoryTheory.TwoSquare G L M H) (β : CategoryTheory.TwoSquare I M N J),
    let u := CategoryTheory.mateEquiv a b α
    let v := CategoryTheory.mateEquiv c d β
    let w := CategoryTheory.mateEquiv a d (CategoryTheory.TwoSquare.hComp α β)
    let e := CategoryTheory.Adjunction.rightAdjointUniq b c
    (∀ x, w.app x = CategoryTheory.CategoryStruct.comp
      (I.map (CategoryTheory.CategoryStruct.comp (u.app x) (e.hom.app (H.obj x))))
      (v.app (H.obj x))) ∧
    (CategoryTheory.IsIso u → CategoryTheory.IsIso v → CategoryTheory.IsIso w) ∧
    (CategoryTheory.IsIso u → H.EssSurj → (CategoryTheory.IsIso w ↔ CategoryTheory.IsIso v)) ∧
    (CategoryTheory.IsIso v → I.Full → I.Faithful →
      (CategoryTheory.IsIso w ↔ CategoryTheory.IsIso u))) := by
  intro A B C D E F _ _ _ _ _ _ L M N R S T V a b c d G H I J α β u v w e
  have hw : ∀ x, w.app x = I.map (u.app x ≫ e.hom.app (H.obj x)) ≫ v.app (H.obj x) := by
    intro x
    have hid : α.whiskerRight (𝟙 M) = α := by
      ext z
      simp [TwoSquare.whiskerRight]
    have hu := mateEquiv_conjugateEquiv_vcomp a b c α (𝟙 M)
    rw [hid] at hu
    unfold w
    rw [mateEquiv_vcomp a c d α β, hu, TwoSquare.vComp_app, TwoSquare.whiskerBottom_app]
    rfl
  have comb : IsIso u → IsIso v → IsIso w := by
    intro hu hv
    apply (NatTrans.isIso_iff_isIso_app w).mpr
    intro x
    rw [hw]
    infer_instance
  refine ⟨hw, comb, ?_, ?_⟩
  · intro hu hH
    refine ⟨?_, comb hu⟩
    intro hiso
    apply (NatTrans.isIso_iff_isIso_app v).mpr
    intro y
    rw [← NatTrans.isIso_app_iff_of_iso v (H.objObjPreimageIso y)]
    have h := (NatTrans.isIso_iff_isIso_app w).mp hiso (H.objPreimage y)
    rw [hw, isIso_comp_left_iff] at h
    exact h
  · intro hv hF hI
    refine ⟨?_, fun hu => comb hu hv⟩
    intro hiso
    apply (NatTrans.isIso_iff_isIso_app u).mpr
    intro x
    have h := (NatTrans.isIso_iff_isIso_app w).mp hiso x
    rw [hw, isIso_comp_right_iff, I.map_comp, isIso_comp_right_iff] at h
    exact isIso_of_reflects_iso (u.app x) I


