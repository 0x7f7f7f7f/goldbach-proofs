import Mathlib

open CategoryTheory

theorem Conjectures.LanglandsBridges.V220Part3PerverseScalarDescent : (by
  classical
  exact
    ∀ (k A B I : Type) [Field k] [CategoryTheory.Category.{0} A]
      [CategoryTheory.Category.{0} B] [CategoryTheory.Abelian A] [CategoryTheory.Abelian B]
      [CategoryTheory.Linear k A] [CategoryTheory.Linear k B]
      (E : CategoryTheory.Equivalence A B) [CategoryTheory.Functor.Linear k E.functor]
      (F : I → B) (i₀ : I) (R : I → I → Prop)
      (μ : CategoryTheory.Functor B (ModuleCat k)) [CategoryTheory.Functor.Linear k μ],
      (∀ i, CategoryTheory.Simple (F i)) →
      (∀ Y : B, CategoryTheory.Simple Y → ∃ i, Nonempty (CategoryTheory.Iso Y (F i))) →
      (∀ i, Relation.ReflTransGen R i₀ i) →
      (∀ i j, R i j → ∃ f : Quiver.Hom (F i) (F j), f ≠ 0) →
      Module.finrank k (μ.obj (F i₀)) = 1 →
      Function.Injective (fun f : Quiver.Hom (F i₀) (F i₀) => μ.map f) →
      ∃ X : A, CategoryTheory.Simple X ∧ Module.finrank k (μ.obj (E.functor.obj X)) = 1 ∧
        ∀ Y : A, CategoryTheory.Simple Y →
          ∃ e : CategoryTheory.Iso X Y, ∀ f : Quiver.Hom X Y, ∃! c : k, f = c • e.hom) := by
  classical
  intro k A B I _ _ _ _ _ _ _ E _ F i₀ R μ _ hs hall paths edges hd inj
  have reach (i : I) : Nonempty (F i₀ ≅ F i) := by
    induction paths i with
    | refl => exact ⟨Iso.refl _⟩
    | @tail i j _ h ih =>
      obtain ⟨f, hf⟩ := edges i j h
      have := isIso_of_hom_simple hf
      exact ⟨ih.some ≪≫ asIso f⟩
  let X := E.inverse.obj (F i₀)
  let u : E.functor.obj X ≅ F i₀ := E.counitIso.app _
  have dim := (μ.mapIso u).toLinearEquiv.finrank_eq.trans hd
  refine ⟨X, simple_obj E.inverse _, dim, ?_⟩
  intro Y hY
  obtain ⟨i, ⟨v⟩⟩ := hall _ (simple_obj E.functor Y)
  let e : X ≅ Y := E.functor.preimageIso (u ≪≫ (reach i).some ≪≫ v.symm)
  refine ⟨e, ?_⟩
  intro f
  let g := u.inv ≫ E.functor.map (f ≫ e.inv) ≫ u.hom
  have eq (c : k) : f = c • e.hom ↔ (μ.map g).hom = c • LinearMap.id := by
    have h : f = c • e.hom ↔ g = c • 𝟙 (F i₀) := by
      constructor
      · intro h
        simp [g, h]
      · intro h
        have h' := congrArg (fun t => u.hom ≫ t ≫ u.inv) h
        have h'' : E.functor.map (f ≫ e.inv) = E.functor.map (c • 𝟙 X) := by
          simpa [g] using h'
        have he := E.functor.map_injective h''
        simpa using congrArg (fun t => t ≫ e.hom) he
    rw [h, ← inj.eq_iff]
    change μ.map g = μ.map (c • 𝟙 (F i₀)) ↔ _
    rw [μ.map_smul, μ.map_id]
    exact ⟨fun h => congrArg ModuleCat.Hom.hom h, fun h => ModuleCat.hom_ext h⟩
  simp_rw [eq]
  exact LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd _
