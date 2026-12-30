import Mathlib

open CategoryTheory Opposite

private theorem mono_iso_aux {C : Type 1} [Category.{0} C] {X : C}
    [IsArtinianObject X] (f : X ⟶ X) [Mono f] : IsIso f := by
  let u : ℕ → (X ⟶ X) := Nat.rec (motive := fun _ => (X ⟶ X)) (𝟙 X) (fun _ g => f ≫ g)
  have hu (n : ℕ) : Mono (u n) := by
    induction n with
    | zero => exact inferInstanceAs (Mono (𝟙 X))
    | succ n ih =>
      change Mono (f ≫ u n)
      exact mono_comp' (show Mono f from inferInstance) ih
  by_contra h
  apply not_strictAnti_of_isArtinianObject (fun n => @Subobject.mk _ _ _ _ (u n) (hu n))
  apply strictAnti_nat_of_succ_lt
  intro n
  have := hu n
  have := hu (n+1)
  exact @Subobject.mk_lt_mk_of_comm C _ X X X (u (n+1)) (u n) (hu (n+1)) (hu n) f rfl h

private theorem epi_iso_aux {C : Type 1} [Category.{0} C] [Abelian C] {X : C}
    [IsNoetherianObject X] (f : X ⟶ X) [Epi f] : IsIso f := by
  have : IsArtinianObject (op X) := by
    rw [isArtinianObject_iff_not_strictAnti]
    intro g h
    let e := (Abelian.subobjectIsoSubobjectOp X).symm
    apply not_strictMono_of_isNoetherianObject (fun n => e (OrderDual.toDual (g n)))
    exact fun _ _ hij => e.strictMono (h hij)
  exact (isIso_op_iff f).mp (mono_iso_aux f.op)

theorem Conjectures.LanglandsBridges.V216Part5LocalLengthSubquotients : (by
  classical
  exact
    ∀ (C D : Type 1) [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
      [CategoryTheory.Abelian C] [CategoryTheory.Abelian D]
      (J : Type) (F : J → CategoryTheory.Functor C D)
      [∀ j, (F j).PreservesMonomorphisms] [∀ j, (F j).PreservesEpimorphisms]
      (d : CategoryTheory.NatTrans (CategoryTheory.Functor.id C) (CategoryTheory.Functor.id C))
      (X Y Z : C) (i : Quiver.Hom Y X) (p : Quiver.Hom Y Z)
      [CategoryTheory.Mono i] [CategoryTheory.Epi p],
      (∀ (A B : C) (f : Quiver.Hom A B),
        (∀ j, CategoryTheory.IsIso ((F j).map f)) → CategoryTheory.IsIso f) →
      (∀ j, CategoryTheory.IsArtinianObject ((F j).obj Y)) →
      (∀ j, CategoryTheory.IsNoetherianObject ((F j).obj Z)) →
      CategoryTheory.IsIso (d.app X) →
      CategoryTheory.IsIso (d.app Y) ∧ CategoryTheory.IsIso (d.app Z)) := by
  intro C D _ _ _ _ J F _ _ d X Y Z i p _ _ detect art noeth hX
  have hi : i ≫ d.app X = d.app Y ≫ i := d.naturality i
  have hp : p ≫ d.app Z = d.app Y ≫ p := d.naturality p
  have : Mono (d.app Y ≫ i) := by rw [← hi]; infer_instance
  have := mono_of_mono (d.app Y) i
  have hY : IsIso (d.app Y) := detect _ _ _ fun j => have := art j; mono_iso_aux (X := (F j).obj Y) ((F j).map (d.app Y))
  have : Epi (p ≫ d.app Z) := by rw [hp]; infer_instance
  have := epi_of_epi p (d.app Z)
  exact ⟨hY, detect _ _ _ fun j => have := noeth j; epi_iso_aux (X := (F j).obj Z) ((F j).map (d.app Z))⟩
