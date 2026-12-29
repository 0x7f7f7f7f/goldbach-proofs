import Mathlib.CategoryTheory.HomCongr

open CategoryTheory

theorem Conjectures.LanglandsBridges.MarkedCentralReturnTransport : (by
  classical
  exact
    ∀ (X Y : Type) [CategoryTheory.Category.{0} X] [CategoryTheory.Category.{0} Y]
      (P : CategoryTheory.Functor X Y) (F : X → Y)
      (u : ∀ i, CategoryTheory.Iso (P.obj i) (F i)),
      let H := fun i j : X => Quiver.Hom i j
      let K := fun i j : Y => Quiver.Hom i j
      let c : {i j l : X} → H i j → H j l → H i l :=
        fun {i j l} f g => CategoryTheory.CategoryStruct.comp f g
      let e : {i j l : Y} → K i j → K j l → K i l :=
        fun {i j l} f g => CategoryTheory.CategoryStruct.comp f g
      (∀ i j : X, Function.Bijective (fun f : H i j => P.map f)) →
      (∃! L : ∀ i j, K (F i) (F j) ≃ H i j,
        (∀ i j f, e (P.map (L i j f)) (u j).hom = e (u i).hom f) ∧
        (∀ i, L i i (CategoryTheory.CategoryStruct.id (F i)) =
          CategoryTheory.CategoryStruct.id i) ∧
        (∀ i j l (f : K (F i) (F j)) (g : K (F j) (F l)), L i l (e f g) = c (L i j f) (L j l g)) ∧
        (∀ i j (f : K (F i) (F j)) (g : K (F j) (F i)),
          ((e f g = CategoryTheory.CategoryStruct.id (F i) ∧
            e g f = CategoryTheory.CategoryStruct.id (F j)) ↔
           (c (L i j f) (L j i g) = CategoryTheory.CategoryStruct.id i ∧
            c (L j i g) (L i j f) = CategoryTheory.CategoryStruct.id j))) ∧
        ∀ (S : CategoryTheory.Functor X X) (T : CategoryTheory.Functor Y Y)
          (a : ∀ i, CategoryTheory.Iso (P.obj (S.obj i)) (T.obj (P.obj i)))
          (w : ∀ i, CategoryTheory.Iso (F (S.obj i)) (T.obj (F i))),
          ((∀ i j (f : H i j), e (P.map (S.map f)) (a j).hom =
            e (a i).hom (T.map (P.map f))) →
           (∀ i, e (u (S.obj i)).hom (w i).hom = e (a i).hom (T.map (u i).hom)) →
           ∀ i j (f : K (F i) (F j)) (g : K (F (S.obj i)) (F (S.obj j))),
             (e g (w j).hom = e (w i).hom (T.map f) ↔
               L (S.obj i) (S.obj j) g = S.map (L i j f)))) ∧
      (∀ (Z : Type) [CategoryTheory.Category.{0} Z]
        (R : CategoryTheory.Functor Y Z) (i : X)
        (B G L : Z) (b : CategoryTheory.Iso B (R.obj (P.obj i)))
        (g : CategoryTheory.Iso (R.obj (F i)) L),
        ∃ h : CategoryTheory.Iso B L,
          h.hom = CategoryTheory.CategoryStruct.comp b.hom
            (CategoryTheory.CategoryStruct.comp (R.map (u i).hom) g.hom) ∧
          ∀ v : CategoryTheory.Iso L G,
            ∃ z : CategoryTheory.Iso B G,
              z.hom = CategoryTheory.CategoryStruct.comp h.hom v.hom ∧
              ∀ (D : Type) [CategoryTheory.Category.{0} D] (W : CategoryTheory.Functor Z D),
                ∃ r : CategoryTheory.Iso (W.obj B) (W.obj G), r.hom = W.map z.hom)) := by
  classical
  intro X Y _ _ P F u H K c e hp
  dsimp only [e, c]
  constructor
  · let m (i j : X) : (i ⟶ j) ≃ (P.obj i ⟶ P.obj j) :=
      Equiv.ofBijective _ (hp i j)
    let L (i j : X) : (F i ⟶ F j) ≃ (i ⟶ j) :=
      ((u i).homCongr (u j)).symm.trans (m i j).symm
    have square (i j : X) (f : F i ⟶ F j) :
        P.map (L i j f) ≫ (u j).hom = (u i).hom ≫ f := by
      have hm : P.map (L i j f) = (u i).hom ≫ f ≫ (u j).inv :=
        (m i j).apply_symm_apply (((u i).homCongr (u j)).symm f)
      rw [hm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have test (i j : X) (f : F i ⟶ F j) (g : i ⟶ j) :
        L i j f = g ↔ P.map g ≫ (u j).hom = (u i).hom ≫ f := by
      rw [← square i j f, cancel_mono]
      exact eq_comm.trans (hp i j).1.eq_iff.symm
    have lid (i : X) : L i i (𝟙 (F i)) = 𝟙 i := by
      rw [test, P.map_id, Category.id_comp, Category.comp_id]
    have lcomp (i j l : X) (f : F i ⟶ F j) (g : F j ⟶ F l) :
        L i l (f ≫ g) = L i j f ≫ L j l g := by
      rw [test, P.map_comp, Category.assoc, square, ← Category.assoc, square,
        Category.assoc]
    refine ⟨L, ⟨square, lid, lcomp, ?_, ?_⟩, ?_⟩
    · intro i j f g
      rw [← lcomp, ← lcomp, ← lid i, ← lid j, (L i i).injective.eq_iff,
        (L j j).injective.eq_iff]
    · intro S T a w ha hw i j f g
      have chain : (P.map (S.map (L i j f)) ≫ (u (S.obj j)).hom) ≫ (w j).hom =
          (u (S.obj i)).hom ≫ (w i).hom ≫ T.map f := by
        rw [Category.assoc, hw j, ← Category.assoc, ha, Category.assoc,
          ← T.map_comp, square, T.map_comp, ← Category.assoc, ← hw i, Category.assoc]
      rw [test, ← cancel_mono (w j).hom, chain, Category.assoc (u (S.obj i)).hom,
        cancel_epi, eq_comm]
    · intro L' hL'
      funext i j
      apply Equiv.ext
      intro f
      exact ((test i j f _).mpr (hL'.1 i j f)).symm
  · intro Z _ R i B G L b g
    let h := b.trans ((R.mapIso (u i)).trans g)
    exact ⟨h, rfl, fun v => ⟨h.trans v, rfl, fun _ _ W => ⟨W.mapIso (h.trans v), rfl⟩⟩⟩
