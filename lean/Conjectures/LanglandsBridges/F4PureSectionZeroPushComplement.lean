import Mathlib

open CategoryTheory

theorem Conjectures.LanglandsBridges.F4PureSectionZeroPushComplement : (by
  classical
  exact
    ∀ (C D : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D],
      let H := fun {B : Type} [CategoryTheory.Category.{0} B] (X Y : B) =>
        Quiver.Hom X Y
      let c := fun {B : Type} [CategoryTheory.Category.{0} B] {X Y Z : B}
        (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
      let e := fun {B : Type} [CategoryTheory.Category.{0} B] (X : B) =>
        CategoryTheory.CategoryStruct.id X
      ∀ (P : CategoryTheory.Functor C D) (S : CategoryTheory.Functor D C)
        (t : ∀ X : D, CategoryTheory.Iso (P.obj (S.obj X)) X),
        (∀ X Y : C, ∀ f g : H X Y, P.map (f+g) = P.map f + P.map g) →
        (∀ X Y : D, ∀ f : H X Y,
          c (P.map (S.map f)) (t Y).hom = c (t X).hom f) →
        (∀ X Y : D, Function.Surjective
          (fun f : H X Y => (S.map f : H (S.obj X) (S.obj Y)))) →
        (∀ X : C, ∀ a : H X X, (c a a = a →
          ∃ (Z : C) (i : H Z X) (p : H X Z), c i p = e Z ∧ c p i = a)) →
        ∀ (A : C) (R B : D) (u : H A (S.obj R)) (v : H (S.obj B) A)
          (d : H R B),
          let M := P.obj A
          let r := c (P.map u) (t R).hom
          let b := c (t B).inv (P.map v)
          let f := c (c r d) b
          CategoryTheory.IsIso f →
          ∃ (s : H R M) (i : H (S.obj M) A) (p : H A (S.obj M))
            (Z : C) (j : H Z A) (q : H A Z),
            c r s = e M ∧ c i p = e (S.obj M) ∧
            c j q = e Z ∧ c i q = 0 ∧ c j p = 0 ∧
            c p i + c q j = e A ∧ P.map i = (t M).hom ∧
            P.map p = (t M).inv ∧ e (P.obj Z) = 0 ∧
            ∀ (L : Type) [CategoryTheory.Category.{0} L]
              (F : CategoryTheory.Functor D L),
              c (F.map r) (F.map s) = e (F.obj M)) := by
  classical
  intro C D hC hPC hD hPD H c e P S t hadd hnat hsurj hsplit A R B u v d M r b f hiso
  let : IsIso f := hiso
  have hf : f = r ≫ d ≫ b := Category.assoc r d b
  let s : R ⟶ M := d ≫ b ≫ inv f
  let β : M ⟶ B := inv f ≫ r ≫ d
  have hrs : r ≫ s = 𝟙 M := calc
    _ = (r ≫ d ≫ b) ≫ inv f := by simp only [s,Category.assoc]
    _ = f ≫ inv f := by rw [← hf]
    _ = 𝟙 M := by change f ≫ inv f = 𝟙 (P.obj A); simp
  have hβ : β ≫ b = 𝟙 M := calc
    _ = inv f ≫ (r ≫ d ≫ b) := by simp only [β,Category.assoc]
    _ = inv f ≫ f := by rw [← hf]
    _ = 𝟙 M := by change inv f ≫ f = 𝟙 (P.obj A); simp
  let ii : S.obj M ⟶ A := S.map β ≫ v
  let pp : A ⟶ S.obj M := u ≫ S.map s
  have hnat' (X Y : D) (a : X ⟶ Y) : P.map (S.map a) ≫ (t Y).hom = (t X).hom ≫ a := hnat X Y a
  have hb : (t B).hom ≫ b = P.map v := by
    change (t B).hom ≫ (t B).inv ≫ P.map v = P.map v
    simp
  have hii : P.map ii = (t M).hom := calc
    _ = P.map (S.map β) ≫ P.map v := P.map_comp _ _
    _ = (P.map (S.map β) ≫ (t B).hom) ≫ b := by rw [Category.assoc,hb]
    _ = ((t M).hom ≫ β) ≫ b := by rw [hnat' M B β]
    _ = (t M).hom := by rw [Category.assoc,hβ,Category.comp_id]
  have hpp' : P.map pp ≫ (t M).hom = 𝟙 M := calc
    _ = P.map u ≫ (P.map (S.map s) ≫ (t M).hom) := by simp only [pp,P.map_comp,Category.assoc]
    _ = P.map u ≫ ((t R).hom ≫ s) := by rw [hnat' R M s]
    _ = r ≫ s := (Category.assoc _ _ _).symm
    _ = _ := hrs
  have hpp : P.map pp = (t M).inv := calc
    _ = (P.map pp ≫ (t M).hom) ≫ (t M).inv := by simp
    _ = (t M).inv := by rw [hpp',Category.id_comp]
  have hip : ii ≫ pp = 𝟙 (S.obj M) := by
    obtain ⟨l,hl⟩ := hsurj M M (ii ≫ pp)
    change S.map l = ii ≫ pp at hl
    have hmap : P.map (S.map l) = 𝟙 (P.obj (S.obj M)) := by
      rw [hl,P.map_comp,hii,hpp]
      simp
    have hn := hnat' M M l
    rw [hmap,Category.id_comp] at hn
    have hl' : l = 𝟙 M := calc
      l = (t M).inv ≫ (t M).hom ≫ l := by simp
      _ = (t M).inv ≫ (t M).hom := by rw [← hn]
      _ = _ := by simp
    rw [← hl,hl',S.map_id]
  let aa : A ⟶ A := 𝟙 A - pp ≫ ii
  have hpi : (pp ≫ ii) ≫ (pp ≫ ii) = pp ≫ ii := by
    calc
      _ = pp ≫ (ii ≫ pp) ≫ ii := by simp only [Category.assoc]
      _ = _ := by rw [hip,Category.id_comp]
  have haidem : aa ≫ aa = aa := by
    dsimp only [aa]
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,hpi,sub_self,sub_zero]
  have hia : ii ≫ aa = 0 := by
    dsimp only [aa]
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,hip,Category.id_comp,sub_self]
  have hap : aa ≫ pp = 0 := by
    dsimp only [aa]
    rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,hip,Category.comp_id,sub_self]
  obtain ⟨Z,j,q,hjq,hqj⟩ := hsplit A aa haidem
  change j ≫ q = 𝟙 Z at hjq
  change q ≫ j = aa at hqj
  have hiq : ii ≫ q = 0 := calc
    _ = ii ≫ ((q ≫ j) ≫ q) := by simp [Category.assoc,hjq]
    _ = (ii ≫ aa) ≫ q := by
      rw [hqj]
      exact (Category.assoc ii aa q).symm
    _ = _ := by rw [hia]; simp
  have hjp : j ≫ pp = 0 := calc
    _ = j ≫ (q ≫ j) ≫ pp := by simp [← Category.assoc,hjq]
    _ = j ≫ (aa ≫ pp) := by rw [hqj]
    _ = _ := by rw [hap]; simp
  have hsum : pp ≫ ii + q ≫ j = 𝟙 A := by
    rw [hqj]
    dsimp only [aa]
    abel
  have hzero (X Y : C) : P.map (0 : X ⟶ Y) = 0 := by
    have hh := hadd X Y (0 : X ⟶ Y) 0
    rw [zero_add] at hh
    exact (add_left_cancel (show P.map (0 : X ⟶ Y) + 0 = P.map (0 : X ⟶ Y) + P.map 0 by simpa using hh)).symm
  let Padd (X Y : C) : (X ⟶ Y) →+ (P.obj X ⟶ P.obj Y) :=
    { toFun := fun l => P.map l, map_zero' := hzero X Y, map_add' := hadd X Y }
  have hPaa : P.map aa = 0 := by
    have hs := map_sub (Padd A A) (𝟙 A) (pp ≫ ii)
    change P.map aa = P.map (𝟙 A) - P.map (pp ≫ ii) at hs
    rw [hs,P.map_id,P.map_comp,hpp,hii]
    simp
  have hPj : P.map j ≫ P.map q = 𝟙 (P.obj Z) := by rw [← P.map_comp,hjq,P.map_id]
  have hPq : P.map q ≫ P.map j = 0 := by rw [← P.map_comp,hqj,hPaa]
  have hPZ : 𝟙 (P.obj Z) = 0 := calc
    _ = (P.map j ≫ P.map q) ≫ (P.map j ≫ P.map q) := by rw [hPj,Category.id_comp]
    _ = P.map j ≫ (P.map q ≫ P.map j) ≫ P.map q := by simp only [Category.assoc]
    _ = _ := by rw [hPq]; simp
  refine ⟨s,ii,pp,Z,j,q,hrs,hip,hjq,hiq,hjp,hsum,hii,hpp,hPZ,?_⟩
  intro L hL F
  change F.map r ≫ F.map s = 𝟙 (F.obj M)
  rw [← F.map_comp,hrs,F.map_id]
