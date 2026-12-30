import Mathlib

theorem Conjectures.LanglandsBridges.V210Part13GysinStalkRetract : (by
  classical
  exact
    ∀ (k : Type) [Field k] (K : CochainComplex (ModuleCat k) ℤ),
      let D := fun j : ℤ =>
        (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℤ) j).obj (ModuleCat.of k k)
      (∀ j, ¬ K.ExactAt j →
        ∃ (i : Quiver.Hom (D j) K) (r : Quiver.Hom K (D j)),
          CategoryTheory.CategoryStruct.comp i r = CategoryTheory.CategoryStruct.id (D j)) ∧
      (∀ (C : Type 1) [CategoryTheory.Category.{0} C]
        [CategoryTheory.Limits.HasZeroMorphisms C]
        (F G : CategoryTheory.Functor (CochainComplex (ModuleCat k) ℤ) C)
        (η : CategoryTheory.NatTrans F G),
        (∀ j, η.app (D j) ≠ 0) → η.app K = 0 → K.Acyclic)) := by
  classical
  intro k _ K D
  have main : ∀ j, ¬ K.ExactAt j →
        ∃ (i : Quiver.Hom (D j) K) (r : Quiver.Hom K (D j)),
          CategoryTheory.CategoryStruct.comp i r = CategoryTheory.CategoryStruct.id (D j) := by
    intro j hj
    rw [K.exactAt_iff' (j-1) j (j+1) (by simp) (by simp), CategoryTheory.ShortComplex.moduleCat_exact_iff] at hj
    push_neg at hj
    obtain ⟨x, hx, hnx⟩ := hj
    have hx0 : (K.d j (j+1)).hom x = 0 := hx
    have hxn : x ∉ LinearMap.range (K.d (j-1) j).hom := fun ⟨y, hy⟩ => hnx y hy
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hxn
    let φ : Quiver.Hom (ModuleCat.of k k) (K.X j) := ModuleCat.ofHom (LinearMap.toSpanSingleton k (K.X j) x)
    let ψ : Quiver.Hom (K.X j) (ModuleCat.of k k) := ModuleCat.ofHom ((f x)⁻¹ • f)
    have hφ : ∀ l, (ComplexShape.up ℤ).Rel j l → CategoryTheory.CategoryStruct.comp φ (K.d j l) = 0 := by
      intro l hl
      obtain rfl : j + 1 = l := hl
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      change (K.d j (j+1)).hom (c • x) = 0
      rw [map_smul, hx0, smul_zero]
    have hψ : ∀ l, (ComplexShape.up ℤ).Rel l j → CategoryTheory.CategoryStruct.comp (K.d l j) ψ = 0 := by
      intro l hl
      have hl' : l + 1 = j := hl
      obtain rfl : l = j - 1 := by omega
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      change (f x)⁻¹ • f ((K.d (j-1) j).hom c) = 0
      rw [show f ((K.d (j-1) j).hom c) = 0 from hf2 ⟨c, rfl⟩, smul_zero]
    have hφψ : CategoryTheory.CategoryStruct.comp φ ψ = CategoryTheory.CategoryStruct.id _ := by
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      change (f x)⁻¹ • f (c • x) = c
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ hf1]
    refine ⟨HomologicalComplex.mkHomFromSingle φ hφ, HomologicalComplex.mkHomToSingle ψ hψ, ?_⟩
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomToSingle_f,
      CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc φ, hφψ, CategoryTheory.Category.id_comp,
      CategoryTheory.Iso.hom_inv_id]
    rfl
  refine ⟨main, ?_⟩
  intro C _ _ F G η hD hK j
  by_contra hj
  obtain ⟨i, r, hir⟩ := main j hj
  refine hD j ?_
  have h1 : F.map (CategoryTheory.CategoryStruct.comp i r) = CategoryTheory.CategoryStruct.id _ := by
    rw [hir, F.map_id]
  rw [← CategoryTheory.Category.id_comp (η.app (D j)), ← h1, F.map_comp, CategoryTheory.Category.assoc, η.naturality,
    hK, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
