import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.NatTrans

open CategoryTheory

theorem Conjectures.LanglandsBridges.ClosedSupportCoefficientRecovery : (by
  classical
  exact
    ∀ (R S T P : Type) [CommRing R] [CommRing S] [CommRing T] [CommRing P]
      [Algebra R S] [Algebra R T] [Algebra R P]
      (i : S →ₐ[R] T) (p : P →ₐ[R] S)
      (e : T →ₐ[R] R) (s : S →ₐ[R] R) (y : P →ₐ[R] R),
      let g := i.comp p
      Function.Surjective i → e.comp i = s → s.comp p = y →
      ∀ (V J A D : Type) [Fintype J] [Fintype A] [Fintype D]
        (v : V → T) (d : J → T) (c : A → J → R) (q : D → J → R)
        (U : J → D → R) (N : J → A → R)
        (F : V → P) (G : A → P) (b : D → P),
        Algebra.adjoin R (Set.range v ∪ Set.range d) = ⊤ →
        (∀ j l, (∑ a, N j a * c a l) + (∑ r, U j r * q r l) =
          if j = l then 1 else 0) →
        (∀ a, g (G a) = ∑ j, c a j • d j) →
        (∀ r, g (b r) = ∑ j, q r j • d j) →
        (∀ l, g (F l) = v l) →
        let square := ∀ (K : Type) [CommRing K] [Algebra R K] (u : T →ₐ[R] K),
          ((∀ z : P, u (g z) = algebraMap R K (y z)) ↔
            (∀ z : T, u z = algebraMap R K (e z)))
        ∀ (C B H Z : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} B]
          [CategoryTheory.Category.{0} H] [CategoryTheory.Category.{0} Z]
          (j : CategoryTheory.Functor B C) (r : CategoryTheory.Functor C B)
          (L M : CategoryTheory.Functor C H) (a : CategoryTheory.NatTrans L M)
          (U₁ U₂ : CategoryTheory.Functor B H) (b₀ : CategoryTheory.NatTrans U₁ U₂)
          (w : CategoryTheory.Functor H B)
          (zeroS : CategoryTheory.Functor C Z) (zeroP : CategoryTheory.Functor H Z)
          (zeroT : CategoryTheory.Functor B Z)
          (u : ∀ X, Quiver.Hom X (j.obj (r.obj X)))
          (t₁ : ∀ Y, CategoryTheory.Iso (L.obj (j.obj Y)) (U₁.obj Y))
          (t₂ : ∀ Y, CategoryTheory.Iso (M.obj (j.obj Y)) (U₂.obj Y)),
          let comp := fun {X Y W : H} (l : Quiver.Hom X Y) (h : Quiver.Hom Y W) =>
            CategoryTheory.CategoryStruct.comp l h
          (∀ Y, comp (a.app (j.obj Y)) (t₂ Y).hom =
            comp (t₁ Y).hom (b₀.app Y)) →
          (Function.Surjective g → ∀ Y, CategoryTheory.IsIso (b₀.app Y) ∧
            Nonempty (CategoryTheory.Iso (w.obj (U₂.obj Y)) Y)) →
          (∀ Y, Nonempty (CategoryTheory.Iso (zeroS.obj (j.obj Y)) (zeroT.obj Y))) →
          (Function.Surjective g → square → ∀ Y,
            Nonempty (CategoryTheory.Iso (zeroP.obj (U₁.obj Y)) (zeroT.obj Y))) →
          ∀ (stalk : ∀ (K : Type) [Field K], (S →+* K) → C → ℤ → Type) (E : C),
            let inside := fun (K : Type) [Field K] (x : S →+* K) =>
              ∃ z : T →+* K, z.comp i.toRingHom = x
            (∀ X, (∀ (K : Type) [Field K] [IsAlgClosed K] (x : S →+* K),
              ¬ inside K x → ∀ n, Subsingleton (stalk K x X n)) →
                CategoryTheory.IsIso (u X)) →
            (∀ (K : Type) [Field K] [IsAlgClosed K] (x : S →+* K) (n : ℤ),
              ¬ Subsingleton (stalk K x E n) → inside K x) →
            Function.Surjective g ∧ square ∧
            (∃ h : CategoryTheory.Iso (L.obj E) (M.obj E), h.hom = a.app E) ∧
            Nonempty (CategoryTheory.Iso E (j.obj (w.obj (L.obj E)))) ∧
            Nonempty (CategoryTheory.Iso (zeroP.obj (L.obj E)) (zeroS.obj E))) := by
  classical
  intro R S T P _ _ _ _ _ _ _ i p e s y g _ he hs
    V J A D _ _ _ v d c q U N F G b hgen hmat hG hb hF square
  have hd (j : J) : d j ∈ g.range := by
    refine ⟨(∑ a, N j a • G a) + (∑ r, U j r • b r), ?_⟩
    change g ((∑ a, N j a • G a) + (∑ r, U j r • b r)) = d j
    simp only [map_add, map_sum, map_smul, hG, hb, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset A)),
        Finset.sum_comm (s := (Finset.univ : Finset D)),
        ← Finset.sum_add_distrib]
    simp only [← Finset.sum_smul, ← add_smul, hmat]
    simp [ite_smul]
  have hg : Function.Surjective g := by
    apply (AlgHom.range_eq_top g).mp
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    rintro _ (⟨l,rfl⟩|⟨j,rfl⟩)
    · exact ⟨F l,hF l⟩
    · exact hd j
  have hy (z : P) : e (g z) = y z := by
    change (e.comp i) (p z) = _
    rw [he]
    exact DFunLike.congr_fun hs z
  have sq : square := by
    intro K _ _ u
    constructor
    · intro hu z
      obtain ⟨x,rfl⟩ := hg z
      rw [hu,hy]
    · intro hu z
      rw [hu,hy]
  intro C B H Z _ _ _ _ j r L M a U₁ U₂ b₀ w zeroS zeroP zeroT u t₁ t₂
    comp ha hbw hzeroS hzeroP stalk E inside hst hE
  have hu : IsIso (u E) := by
    apply hst
    intro K _ _ x hx n
    by_contra h
    exact hx (hE K x n h)
  obtain ⟨hb₀, ⟨hw⟩⟩ := hbw hg (r.obj E)
  obtain ⟨hzs⟩ := hzeroS (r.obj E)
  obtain ⟨hzp⟩ := hzeroP hg sq (r.obj E)
  let I₁ := L.mapIso (asIso (u E)) ≪≫ t₁ (r.obj E)
  let I₂ := M.mapIso (asIso (u E)) ≪≫ t₂ (r.obj E)
  let I₃ := I₁ ≪≫ asIso (b₀.app (r.obj E))
  have hh : I₃.hom = a.app E ≫ I₂.hom := by
    change (L.map (u E) ≫ (t₁ (r.obj E)).hom) ≫ b₀.app (r.obj E) =
      a.app E ≫ M.map (u E) ≫ (t₂ (r.obj E)).hom
    unfold comp at ha
    rw [Category.assoc, ← ha, ← Category.assoc, a.naturality, Category.assoc]
  refine ⟨hg,sq,⟨I₃ ≪≫ I₂.symm,?_⟩,?_,?_⟩
  · change I₃.hom ≫ I₂.inv = _
    rw [hh,Category.assoc,I₂.hom_inv_id,Category.comp_id]
  · exact ⟨asIso (u E) ≪≫ j.mapIso (hw.symm ≪≫ w.mapIso I₃.symm)⟩
  · exact ⟨zeroP.mapIso I₁ ≪≫ hzp ≪≫ hzs.symm ≪≫ (zeroS.mapIso (asIso (u E))).symm⟩
