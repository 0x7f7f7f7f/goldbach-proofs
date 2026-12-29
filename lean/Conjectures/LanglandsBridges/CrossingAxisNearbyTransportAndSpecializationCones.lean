import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Defs

open CategoryTheory CategoryTheory.Pretriangulated

set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.CrossingAxisNearbyTransportAndSpecializationCones : (by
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
      let idC := fun X : C => CategoryTheory.CategoryStruct.id X
      let S := CategoryTheory.shiftFunctor C (1 : ℤ)
      let T := fun (X Y Z : C) (f : H X Y) (g : H Y Z) (h : H Z (S.obj X)) =>
        CategoryTheory.Pretriangulated.Triangle.mk f g h
      let D := CategoryTheory.Pretriangulated.distinguishedTriangles (C := C)
      ∀ (r : ℕ) (Γ : ℕ → Type) [∀ i, Group (Γ i)]
        (A B : ℕ → C) (N : ℕ → CategoryTheory.Functor C C)
        (a : ∀ n, CategoryTheory.Iso (A (n+1)) ((N n).obj (A n)))
        (sp : ∀ n, H (B (n+1)) ((N n).obj (B n)))
        (ρ : ∀ n (g : Γ n) (X : C), H ((N n).obj X) ((N n).obj X))
        (α : ∀ n i, Γ i → H (A n) (A n))
        (k : Type) [Field k] (X : Type)
        (dim : X → C → ℕ),
        let V := fun x U => Fin (dim x U) → k
        ∀ test : ∀ x U W, H U W → V x U →ₗ[k] V x W,
          (∀ U W f, ((∀ x, Function.Bijective (test x U W f)) →
            CategoryTheory.IsIso f)) →
          (∀ n, (n < r → ∀ x, Function.Bijective (test x _ _ (sp n)))) →
          (∀ n, (n < r → ∀ (g : Γ n) (U W : C) (f : H U W),
            c ((N n).map f) (ρ n g W) = c (ρ n g U) ((N n).map f))) →
          (∀ n, (n < r → ∀ g, c (sp n) (ρ n g (B n)) = sp n)) →
          (∀ n, (n < r → ∀ g, c (α (n+1) n g) (a n).hom =
            c (a n).hom (ρ n g (A n)))) →
          (∀ n i, (n < r → i < n → ∀ g, c (α (n+1) i g) (a n).hom =
            c (a n).hom ((N n).map (α n i g)))) →
          (∀ n, (r ≤ n → A (n+1) = A n ∧ B (n+1) = B n)) →
          ∀ e : CategoryTheory.Iso (A 0) (B 0),
            ∃ u : ∀ n, CategoryTheory.Iso (A n) (B n),
              u 0 = e ∧
              (∀ n, (n < r → c (u (n+1)).hom (sp n) =
                c (a n).hom ((N n).map (u n).hom))) ∧
              (∀ n i, (n ≤ r → i < n → ∀ g, α n i g = idC (A n))) ∧
              ∀ (Y Z L : C) (f : H Y (A r)) (g : H (A r) Z)
                (h : H Z (S.obj Y)) (b : CategoryTheory.Iso L Y),
                T Y (A r) Z f g h ∈ D →
                let l := c (c b.hom f) (u r).hom
                let m := c (u r).inv g
                let p := c h (S.map b.inv)
                T L (B r) Z l m p ∈ D ∧
                Nonempty (CategoryTheory.Iso
                  (T Y (A r) Z f g h) (T L (B r) Z l m p))) := by
  classical
  intro C _ _ _ _ _ _ H c idC S T D r Γ _ A B N a sp ρ α k _ X dim V test
    detect htest natural hsp hnew hold stable e
  have spec (n : ℕ) (hn : n < r) : IsIso (sp n) := detect _ _ _ (htest n hn)
  let step (n : ℕ) (v : A n ≅ B n) : A (n+1) ≅ B (n+1) :=
    if hn : n < r then
      let _ := spec n hn
      (a n).trans (((N n).mapIso v).trans (asIso (sp n)).symm)
    else
      let eqs := stable n (le_of_not_gt hn)
      (eqToIso eqs.1).trans (v.trans (eqToIso eqs.2.symm))
  let u : ∀ n, A n ≅ B n := Nat.rec (motive := fun n => A n ≅ B n) e step
  refine ⟨u, rfl, ?_, ?_, ?_⟩
  · intro n hn
    let _ := spec n hn
    change (step n (u n)).hom ≫ sp n = (a n).hom ≫ (N n).map (u n).hom
    unfold step
    rw [dite_eq_left hn]
    change ((a n).hom ≫ (N n).map (u n).hom ≫ inv (sp n)) ≫ sp n = _
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro n
    induction n with
    | zero => intro i _ hi; omega
    | succ n ih =>
      intro i hn hi
      have hn' : n < r := hn
      by_cases eq : i = n
      · subst i
        intro g
        let _ := spec n hn'
        have hb : ρ n g (B n) = 𝟙 ((N n).obj (B n)) := by
          apply (cancel_epi (sp n)).mp
          rw [Category.comp_id]
          exact hsp n hn' g
        have ha : ρ n g (A n) = 𝟙 ((N n).obj (A n)) := by
          apply (cancel_mono ((N n).map (u n).hom)).mp
          rw [Category.id_comp]
          have he := natural n hn' g _ _ (u n).hom
          dsimp only [c] at he
          rw [hb, Category.comp_id] at he
          exact he.symm
        change α (n+1) n g = 𝟙 _
        apply (cancel_mono (a n).hom).mp
        have he := hnew n hn' g
        dsimp only [c] at he
        rw [he, ha, Category.id_comp, Category.comp_id]
      · intro g
        have hi' : i < n := by omega
        have he := hold n i hn' hi' g
        dsimp only [c] at he
        have old : α n i g = 𝟙 _ := ih i hn'.le hi' g
        change α (n+1) i g = 𝟙 _
        apply (cancel_mono (a n).hom).mp
        rw [he, old, (N n).map_id, Category.id_comp, Category.comp_id]
  · intro Y Z L f g h b hd l m p
    have iso : T Y (A r) Z f g h ≅ T L (B r) Z l m p := by
      refine Triangle.isoMk _ _ b.symm (u r) (Iso.refl Z) ?_ ?_ ?_
      · change f ≫ (u r).hom = b.inv ≫ (b.hom ≫ f) ≫ (u r).hom
        rw [Category.assoc, Iso.inv_hom_id_assoc]
      · change g ≫ 𝟙 Z = (u r).hom ≫ (u r).inv ≫ g
        rw [Category.comp_id, Iso.hom_inv_id_assoc]
      · change h ≫ S.map b.inv = 𝟙 Z ≫ h ≫ S.map b.inv
        rw [Category.id_comp]
    exact ⟨(distinguished_iff_of_iso iso).mp hd, ⟨iso⟩⟩
