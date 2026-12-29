import Mathlib

theorem fixCoord (k : Type) [Field k] [CharP k 3] (B : k) (l : kˣ) :
      let V := k × k
      let a : V →ₗ[k] k := LinearMap.fst k k k
      let b : V →ₗ[k] k := LinearMap.snd k k k
      let q := a + b
      let j := q.prod ((↑(l⁻¹) : k) • b)
      Function.Bijective j ∧ a.comp j = q ∧
      (∀ (R : Type) [CommRing R] [Algebra k R] (z : R),
        let L := algebraMap k R (l : k)
        let c := algebraMap k R B
        IsUnit (c * z + L - c * z) ∧
        ∀ h w : R, (IsUnit (h - c * w) →
          (w * L = z * (h - c * w) ↔
            ∃! u : R, IsUnit u ∧ h = u * (c * z + L) ∧ w = u * z))) := by
  intro V a b q j
  refine ⟨?_, rfl, ?_⟩
  · let r (y : V) : V := (y.1 - (l : k) * y.2,(l : k) * y.2)
    have hr : Function.LeftInverse r j := by
      intro x
      change (x.1 + x.2 - (l : k) * (↑(l⁻¹) * x.2), (l : k) * (↑(l⁻¹) * x.2)) = x
      simp [← mul_assoc]
    have hs : Function.RightInverse r j := by
      intro y
      change (y.1 - (l : k) * y.2 + (l : k) * y.2, (↑(l⁻¹) : k) * ((l : k) * y.2)) = y
      simp [← mul_assoc]
    exact ⟨hr.injective,hs.surjective⟩
  · intro R _ _ z L c
    let N : R := algebraMap k R (↑(l⁻¹) : k)
    have hL : IsUnit L := l.isUnit.map (algebraMap k R)
    have hN : IsUnit N := (l⁻¹).isUnit.map (algebraMap k R)
    have hLN : L * N = 1 := by
      unfold L N
      rw [← map_mul,Units.mul_inv,map_one]
    refine ⟨by rw [add_sub_cancel_left]; exact hL,?_⟩
    intro h w hh
    constructor
    · intro e
      let t := (h - c * w) * N
      have hw : w = t * z := by
        calc
          _ = w * (L * N) := by rw [hLN,mul_one]
          _ = _ := by rw [← mul_assoc,e]; unfold t; ring
      have ht : t * L = h - c * w := by
        unfold t
        rw [mul_assoc,mul_comm N L,hLN,mul_one]
      refine ⟨t,⟨hh.mul hN,?_,hw⟩,?_⟩
      · linear_combination -ht + c * hw
      · rintro u ⟨_,hu,hwu⟩
        calc
          _ = u * (L * N) := by rw [hLN,mul_one]
          _ = t := by unfold t; rw [hu,hwu]; ring
    · rintro ⟨u,⟨_,hu,hw⟩,_⟩
      rw [hu,hw]
      ring

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem moveTri {C : Type} [Category.{0} C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ i : ℤ, (shiftFunctor C i).Additive]
    [Pretriangulated C] (R : Triangle C) (hr : R ∈ distTriang C)
    {X Y Z : C} (a : X ≅ R.obj₁) (b : Y ≅ R.obj₂) (d : Z ≅ R.obj₃) :
    ∃ (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ (shiftFunctor C (1:ℤ)).obj X),
      Triangle.mk u v w ∈ distTriang C ∧ Nonempty (Triangle.mk u v w ≅ R) := by
  let c := (shiftFunctor C (1:ℤ)).mapIso a
  let u := a.hom ≫ R.mor₁ ≫ b.inv
  let v := b.hom ≫ R.mor₂ ≫ d.inv
  let w := d.hom ≫ R.mor₃ ≫ c.inv
  have e : Triangle.mk u v w ≅ R := Triangle.isoMk _ _ a b d
    (by simp [u]) (by simp [v]) (by
      change (d.hom ≫ R.mor₃ ≫ c.inv) ≫ c.hom = d.hom ≫ R.mor₃
      simp)
  exact ⟨u, v, w, (distinguished_iff_of_iso e).mpr hr, ⟨e⟩⟩

theorem Conjectures.LanglandsBridges.FixedInputLocalizationOnTheFinitePolePlane : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 3] (B : k) (l : kˣ),
      let V := k × k
      let a : V →ₗ[k] k := LinearMap.fst k k k
      let b : V →ₗ[k] k := LinearMap.snd k k k
      let q := a + b
      let j := q.prod ((↑(l⁻¹) : k) • b)
      Function.Bijective j ∧ a.comp j = q ∧
      (∀ (R : Type) [CommRing R] [Algebra k R] (z : R),
        let L := algebraMap k R (l : k)
        let c := algebraMap k R B
        IsUnit (c * z + L - c * z) ∧
        ∀ h w : R, (IsUnit (h - c * w) →
          (w * L = z * (h - c * w) ↔
            ∃! u : R, IsUnit u ∧ h = u * (c * z + L) ∧ w = u * z))) ∧
      ∀ (C D A : Type)
        [CategoryTheory.Category.{0} C] [CategoryTheory.Limits.HasZeroObject C]
        [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C]
        [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor C i)]
        [CategoryTheory.Pretriangulated C]
        [CategoryTheory.Category.{0} D] [CategoryTheory.Limits.HasZeroObject D]
        [CategoryTheory.HasShift D ℤ] [CategoryTheory.Preadditive D]
        [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor D i)]
        [CategoryTheory.Pretriangulated D]
        [CategoryTheory.Category.{0} A]
        (P : CategoryTheory.Functor D C)
        [CategoryTheory.Functor.CommShift P ℤ] [CategoryTheory.Functor.IsTriangulated P]
        (ext : CategoryTheory.Functor A D) (res : CategoryTheory.Functor D A)
        (atB : CategoryTheory.Functor D C) (inc : CategoryTheory.Functor C D)
        (pull : (V →ₗ[k] V) → CategoryTheory.Functor A A)
        (push : (V →ₗ[k] k) → CategoryTheory.Functor A C)
        (tw : ℤ → CategoryTheory.Functor C C),
        let O := fun M : D => ext.obj (res.obj M)
        let Z := fun M : D => inc.obj (atB.obj M)
        (∀ M : D, ∃ (f : Quiver.Hom (O M) M) (g : Quiver.Hom M (Z M))
          (d : Quiver.Hom (Z M) ((CategoryTheory.shiftFunctor D (1 : ℤ)).obj (O M))),
          CategoryTheory.Pretriangulated.Triangle.mk f g d ∈
            CategoryTheory.Pretriangulated.distinguishedTriangles (C := D)) →
        (∀ X : C, Nonempty (CategoryTheory.Iso (P.obj (inc.obj X)) X)) →
        (∀ X : A, Nonempty (CategoryTheory.Iso (P.obj (ext.obj X)) ((push a).obj X))) →
        (∀ (u : V →ₗ[k] V) (v : V →ₗ[k] k) (X : A), (Function.Bijective u →
          Nonempty (CategoryTheory.Iso ((push (v.comp u)).obj ((pull u).obj X))
            ((push v).obj X)))) →
        ∀ (M : D) (K : A) (T H : C),
          let T₁ := (CategoryTheory.shiftFunctor C (32 : ℤ)).obj ((tw (-1)).obj T)
          let T₂ := (tw (-17)).obj T
          ∀ (i : Quiver.Hom T₁ H) (j₂ : Quiver.Hom T₂ H),
            (∀ U : C, Function.Bijective (fun z : Quiver.Hom U T₁ × Quiver.Hom U T₂ =>
              CategoryTheory.CategoryStruct.comp z.1 i +
              CategoryTheory.CategoryStruct.comp z.2 j₂)) →
            Nonempty (CategoryTheory.Iso K ((pull j).obj (res.obj M))) →
            Nonempty (CategoryTheory.Iso (P.obj M) H) →
            let Q := (push q).obj K
            ∀ (f : Quiver.Hom (O M) M) (g : Quiver.Hom M (Z M))
              (d : Quiver.Hom (Z M) ((CategoryTheory.shiftFunctor D (1 : ℤ)).obj (O M))),
              (CategoryTheory.Pretriangulated.Triangle.mk f g d ∈
                CategoryTheory.Pretriangulated.distinguishedTriangles (C := D) →
              ∃ (u : Quiver.Hom Q H) (v : Quiver.Hom H (atB.obj M))
                (w : Quiver.Hom (atB.obj M) ((CategoryTheory.shiftFunctor C (1 : ℤ)).obj Q)),
                CategoryTheory.Pretriangulated.Triangle.mk u v w ∈
                  CategoryTheory.Pretriangulated.distinguishedTriangles (C := C) ∧
                Nonempty (CategoryTheory.Iso
                  (CategoryTheory.Pretriangulated.Triangle.mk u v w)
                  (P.mapTriangle.obj (CategoryTheory.Pretriangulated.Triangle.mk f g d))))) := by
  intro k _ _ B l V a b q j
  obtain ⟨hj,hq,hR⟩ := fixCoord k B l
  refine ⟨hj,hq,hR,?_⟩
  intro C D A _ _ _ _ _ _ _ _ _ _ _ _ _ P _ _ ext res atB inc pull push tw O Z
  intro hdist hinc hext hpull M K T H T₁ T₂ i j₂ bij
  rintro ⟨eK⟩ ⟨eH⟩
  intro Q f g d hfd
  obtain ⟨e1⟩ := hpull j a (res.obj M) hj
  have hq' : a.comp j = q := hq
  rw [hq'] at e1
  obtain ⟨e2⟩ := hext (res.obj M)
  obtain ⟨e3⟩ := hinc (atB.obj M)
  have eQ : Q ≅ P.obj (O M) := (push q).mapIso eK ≪≫ e1 ≪≫ e2.symm
  exact moveTri (P.mapTriangle.obj (Triangle.mk f g d))
    (P.map_distinguished _ hfd) eQ eH.symm e3.symm

