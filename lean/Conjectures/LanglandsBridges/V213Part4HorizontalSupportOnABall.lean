import Mathlib

open CategoryTheory

namespace BallSupport

/-- Projection from interval cycles onto the first endpoint induces a bijection.
A diagonal cycle lifts every class, and the third coordinate corrects any boundary. -/
private theorem interval_bijective {A B : Type} (e : A → B)
    (h : ∃ (W : Type) (_ : AddCommGroup W) (d : W →+ W)
        (p : W × W × W → A) (q : W → B),
      let Z := W × W × W
      let Df := fun z : Z => (d z.1, d z.2.1, z.2.1-z.1-d z.2.2)
      (∀ x, d (d x) = 0) ∧
      (∀ t, ∃ z, Df z = 0 ∧ p z = t) ∧
      (∀ t, ∃ x, d x = 0 ∧ q x = t) ∧
      (∀ z w, Df z = 0 → Df w = 0 → (p z = p w ↔ ∃ u, Df u = z-w)) ∧
      (∀ x y, d x = 0 → d y = 0 → (q x = q y ↔ ∃ u, d u = x-y)) ∧
      (∀ z, Df z = 0 → e (p z) = q z.1)) : Function.Bijective e := by
  obtain ⟨W,_,d,p,q,_,sp,sq,hp,hq,proj⟩ := h
  constructor
  · intro a b eq
    obtain ⟨z,hz,rfl⟩ := sp a
    obtain ⟨w,hw,rfl⟩ := sp b
    rw [proj z hz, proj w hw] at eq
    have dz : d z.1 = 0 := congrArg Prod.fst hz
    have dw : d w.1 = 0 := congrArg Prod.fst hw
    have cz : z.2.1-z.1-d z.2.2 = 0 := congrArg (fun t : W × W × W => t.2.2) hz
    have cw : w.2.1-w.1-d w.2.2 = 0 := congrArg (fun t : W × W × W => t.2.2) hw
    obtain ⟨u,hu⟩ := (hq _ _ dz dw).mp eq
    refine (hp z w hz hw).mpr ⟨(u,u+(z.2.2-w.2.2),0), ?_⟩
    refine Prod.ext hu (Prod.ext ?_ ?_)
    · change d (u+(z.2.2-w.2.2)) = z.2.1-w.2.1
      rw [map_add, map_sub, hu, ← sub_eq_zero.mp cz, ← sub_eq_zero.mp cw]
      abel
    · change u+(z.2.2-w.2.2)-u-d 0 = z.2.2-w.2.2
      rw [map_zero]
      abel
  · intro b
    obtain ⟨x,hx,rfl⟩ := sq b
    exact ⟨p (x,x,0), proj (x,x,0) (by simp [hx])⟩

/-- Lift the comparison through the fully faithful right whiskering functor. -/
private theorem lift {C D X : Type} [Category.{0} C] [Category.{0} D] [Category.{0} X]
    {F G : C ⥤ D} {Q : C ⥤ X} (J : D ⥤ X) (hj : J.FullyFaithful)
    (a : Q ⟶ F ⋙ J) (b : Q ⟶ G ⋙ J) (ia : IsIso a) (ib : IsIso b) :
    ∃! e : F ≅ G, ∀ Y, a.app Y ≫ J.map (e.hom.app Y) = b.app Y := by
  let W := (Functor.whiskeringRight C D X).obj J
  let full := hj.whiskeringRight C
  let t : W.obj F ≅ W.obj G := (asIso a).symm ≪≫ asIso b
  let e : F ≅ G := full.preimageIso (X := F) (Y := G) t
  have he : W.map e.hom = t.hom := full.map_preimage (X := F) (Y := G) t.hom
  have compare : a ≫ W.map e.hom = b := by
    rw [he]
    change a ≫ inv a ≫ b = b
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have fact (Y : C) : a.app Y ≫ J.map (e.hom.app Y) = b.app Y := congr_app compare Y
  refine ⟨e, fact, ?_⟩
  intro e' h
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply hj.map_injective
  apply (cancel_epi (a.app Y)).mp
  exact (h Y).trans (fact Y).symm

end BallSupport

theorem Conjectures.LanglandsBridges.V213Part4HorizontalSupportOnABall : (by
  classical
  exact
    ∀ (C D X I : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Category.{0} X]
      (P : CategoryTheory.Functor C D) (R : CategoryTheory.Functor D C)
      (J : CategoryTheory.Functor D X)
      (Q : CategoryTheory.Functor D X)
      (a : CategoryTheory.NatTrans Q ((R.comp P).comp J))
      (b : CategoryTheory.NatTrans Q J)
      (H : I → X → Type)
      (read : ∀ (i : I) {A B : X}, Quiver.Hom A B → H i A → H i B),
      let interval := fun {A B : Type} (e : A → B) =>
        ∃ (W : Type) (_ : AddCommGroup W) (d : W →+ W)
          (p : W × W × W → A) (q : W → B),
          let Z := W × W × W
          let Df := fun z : Z => (d z.1, d z.2.1, z.2.1-z.1-d z.2.2)
          (∀ x, d (d x) = 0) ∧
          (∀ t, ∃ z, Df z = 0 ∧ p z = t) ∧
          (∀ t, ∃ x, d x = 0 ∧ q x = t) ∧
          (∀ z w, Df z = 0 → Df w = 0 → (p z = p w ↔ ∃ u, Df u = z-w)) ∧
          (∀ x y, d x = 0 → d y = 0 → (q x = q y ↔ ∃ u, d u = x-y)) ∧
          (∀ z, Df z = 0 → e (p z) = q z.1)
      (∀ A B : D, Function.Bijective
        (fun f : Quiver.Hom A B => J.map f)) →
      (∀ {A B : X} (f : Quiver.Hom A B),
        (∀ i, Function.Bijective (read i f)) → CategoryTheory.IsIso f) →
      Nonempty (CategoryTheory.Iso (P.comp R) (CategoryTheory.Functor.id C)) →
      (∀ Y i, interval (read i (a.app Y)) ∧ interval (read i (b.app Y))) →
      (∀ Y, CategoryTheory.IsIso (a.app Y) ∧ CategoryTheory.IsIso (b.app Y)) ∧
      (∃! e : CategoryTheory.Iso (R.comp P) (CategoryTheory.Functor.id D),
        ∀ Y, CategoryTheory.CategoryStruct.comp (a.app Y) (J.map (e.hom.app Y)) =
          b.app Y) ∧
      ∃ e : CategoryTheory.Equivalence C D, e.functor = P ∧ e.inverse = R) := by
  intro C D X I _ _ _ P R J Q a b H read interval hJ detect unit test
  have both (Y : D) : IsIso (a.app Y) ∧ IsIso (b.app Y) :=
    ⟨detect _ (fun i => BallSupport.interval_bijective _ (test Y i).1),
      detect _ (fun i => BallSupport.interval_bijective _ (test Y i).2)⟩
  have ia := (NatTrans.isIso_iff_isIso_app a).mpr fun Y => (both Y).1
  have ib := (NatTrans.isIso_iff_isIso_app b).mpr fun Y => (both Y).2
  obtain ⟨hj⟩ := (Functor.FullyFaithful.nonempty_iff_map_bijective J).mpr hJ
  obtain ⟨e,comp,unique⟩ := BallSupport.lift (F := R ⋙ P) (G := 𝟭 D) J hj a b ia ib
  obtain ⟨η⟩ := unit
  exact ⟨both, ⟨e,comp,unique⟩, CategoryTheory.Equivalence.mk P R η.symm e, rfl, rfl⟩
