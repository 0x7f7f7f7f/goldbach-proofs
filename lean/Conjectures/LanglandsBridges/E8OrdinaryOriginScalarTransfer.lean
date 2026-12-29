import Mathlib

open CategoryTheory

theorem Conjectures.LanglandsBridges.E8OrdinaryOriginScalarTransfer : (by
  classical
  exact
    ∀ (g : ℕ), 1 < g →
      let w := 2*g - 2
      let bound := max (30*w) (29*w+56)
      bound < 248*w ∧
      ∀ m : ℕ, bound < m →
      ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C],
        let H := fun X Y : C => Quiver.Hom X Y
        let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
          fun {X Y Z} f h => CategoryTheory.CategoryStruct.comp f h
        let idC : ∀ X : C, H X X := fun X => CategoryTheory.CategoryStruct.id X
        let exactAt := fun {A B D : C} (u : H A B) (v : H B D) =>
          ∀ (Z : C) (b : H Z B), (c b v = 0 ↔ ∃ a : H Z A, c a u = b)
        ∀ (d : ℕ) (i : ℤ) (sh : ℤ → CategoryTheory.Functor C C)
          (O Q T R : C),
          let j₀ : ℤ := 58*(m : ℤ) - 2*d - 2*((m : ℤ)+1-g) + 1
          let Tm := (sh (j₀-1)).obj T
          let Tn := (sh j₀).obj T
          ∀ (a : H Tm O) (f : H O Q) (b : H Q Tn)
            (S : CategoryTheory.Functor C C) (u : H O (S.obj O)) (v : H Q (S.obj Q)),
          idC T = 0 →
          (∀ j X Y, (sh j).map (0 : H X Y) = 0) →
          exactAt a f → exactAt f b →
          c u (S.map f) = c f v →
          (m = 248*w → Nonempty (CategoryTheory.Iso R ((sh ((m : ℤ)+i)).obj Tn))) →
          (∃ j : H Q O, c f j = idC O ∧ c j f = idC Q ∧ c v (S.map j) = c j u) ∧
          (m = 248*w → idC R = 0) ∧
          ∀ (k : Type) [Field k] [CharZero k]
            (V : C → Type) [∀ X, AddCommGroup (V X)] [∀ X, Module k (V X)]
            [∀ X, FiniteDimensional k (V X)]
            (F : ∀ X Y, H X Y →+ (V X →ₗ[k] V Y)),
            (∀ X, F X X (idC X) = LinearMap.id) →
            (∀ X Y Z l r, F X Z (c (X := X) (Y := Y) (Z := Z) l r) =
              (F Y Z r).comp (F X Y l)) →
            let A := F O (S.obj O) u
            let B := F Q (S.obj Q) v
            let h := F (S.obj O) (S.obj Q) (S.map f)
            let rankA := fun U : Submodule k (V (S.obj O)) => Module.finrank k ↥U
            let rankB := fun U : Submodule k (V (S.obj Q)) => Module.finrank k ↥U
            (LinearMap.range A).map h = LinearMap.range B ∧
              Function.Injective h ∧
              rankA (LinearMap.range A) = rankB (LinearMap.range B)) := by
  classical
  intro g hg w bound
  refine ⟨by unfold bound w; omega, ?_⟩
  intro m _ C _ _ H c idC exactAt d i sh O Q T R j₀ Tm Tn a f b S u v
    hT hzero hleft hright comm Riso
  -- Every shift sends an object with zero identity to another such object.
  have kill (j : ℤ) (X : C) (hX : 𝟙 X = 0) : 𝟙 ((sh j).obj X) = 0 := by
    rw [← (sh j).map_id, hX]
    exact hzero j X X
  have htm : 𝟙 Tm = 0 := kill _ T hT
  have htn : 𝟙 Tn = 0 := kill _ T hT
  have ha : a = 0 := by
    calc
      a = (𝟙 Tm) ≫ a := (Category.id_comp a).symm
      _ = 0 := by rw [htm, Limits.zero_comp]
  have hb : b = 0 := by
    calc
      b = b ≫ 𝟙 Tn := (Category.comp_id b).symm
      _ = 0 := by rw [htn, Limits.comp_zero]
  -- Lift the identity through f, then use the other exactness to get a two-sided inverse.
  obtain ⟨j, hj⟩ := (hright Q (𝟙 Q)).mp (by
    change (𝟙 Q) ≫ b = 0
    rw [Category.id_comp, hb])
  change j ≫ f = 𝟙 Q at hj
  have hf : f ≫ j = 𝟙 O := by
    have hz : (f ≫ j - 𝟙 O) ≫ f = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hj, Category.comp_id, Category.id_comp, sub_self]
    obtain ⟨l, hl⟩ := (hleft O (f ≫ j - 𝟙 O)).mp hz
    change l ≫ a = f ≫ j - 𝟙 O at hl
    rw [ha, Limits.comp_zero] at hl
    exact sub_eq_zero.mp hl.symm
  change u ≫ S.map f = f ≫ v at comm
  have hv : v ≫ S.map j = j ≫ u := by
    calc
      v ≫ S.map j = (j ≫ f) ≫ v ≫ S.map j := by rw [hj, Category.id_comp]
      _ = j ≫ (f ≫ v) ≫ S.map j := by simp only [Category.assoc]
      _ = j ≫ u := by
        rw [← comm, Category.assoc u, ← S.map_comp, hf, S.map_id, Category.comp_id]
  refine ⟨⟨j, hf, hj, hv⟩, ?_, ?_⟩
  · intro he
    obtain ⟨e⟩ := Riso he
    have hk := kill ((m : ℤ) + i) Tn htn
    change 𝟙 R = 0
    calc
      𝟙 R = e.hom ≫ e.inv := e.hom_inv_id.symm
      _ = e.hom ≫ 𝟙 ((sh ((m : ℤ) + i)).obj Tn) ≫ e.inv := by rw [Category.id_comp]
      _ = 0 := by rw [hk, Limits.zero_comp, Limits.comp_zero]
  · intro k _ _ V _ _ _ F Fid Fcomp A B h rankA rankB
    have compF {X Y Z : C} (l : X ⟶ Y) (r : Y ⟶ Z) :
        F X Z (l ≫ r) = (F Y Z r).comp (F X Y l) := Fcomp X Y Z l r
    have idF (X : C) : F X X (𝟙 X) = LinearMap.id := Fid X
    -- The comparison has a section on the source and a retraction on the target.
    have hl : (F (S.obj Q) (S.obj O) (S.map j)).comp h = LinearMap.id := by
      unfold h
      rw [← compF, ← S.map_comp, hf, S.map_id, idF]
    have hin : Function.Injective h := by
      have left : Function.LeftInverse (F (S.obj Q) (S.obj O) (S.map j)) h :=
        fun x => DFunLike.congr_fun hl x
      exact left.injective
    have fs : Function.Surjective (F O Q f) := by
      have he : (F O Q f).comp (F Q O j) = LinearMap.id := by rw [← compF, hj, idF]
      exact fun x => ⟨F Q O j x, DFunLike.congr_fun he x⟩
    have square : h.comp A = B.comp (F O Q f) := by
      unfold h A B
      rw [← compF, ← compF, comm]
    have hr : (LinearMap.range A).map h = LinearMap.range B := by
      rw [← LinearMap.range_comp, square,
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr fs)]
    refine ⟨hr, hin, ?_⟩
    rw [← hr]
    exact (Submodule.equivMapOfInjective h hin (LinearMap.range A)).finrank_eq
