import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private lemma shrinkFiber {Z P X Y D : Scheme.{0}} (q : Z ⟶ P) [UniversallyClosed q]
    (p : Y ⟶ X) [Etale p] (A B : Z ⟶ Y) (e : A ≫ p = B ≫ p) (c : D ⟶ P)
    (h : ∀ (T : Scheme.{0}) (x : T ⟶ Z) (y : T ⟶ D),
      x ≫ q = y ≫ c → x ≫ A = x ≫ B) :
    ∃ (O : P.Opens) (w : D ⟶ O), w ≫ O.ι = c ∧
      ∀ (T : Scheme.{0}) (x : T ⟶ Z) (y : T ⟶ O),
        x ≫ q = y ≫ O.ι → x ≫ A = x ≫ B := by
  let d := pullback.lift A B e
  let L := d ⁻¹ᵁ (pullback.diagonal p).opensRange
  let O : P.Opens := ⟨(q '' (L : Set Z)ᶜ)ᶜ, (q.isClosedMap _ L.2.isClosed_compl).isOpen_compl⟩
  have rng : Set.range c ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩ ⟨z, hz, he⟩
    obtain ⟨s, hs, _⟩ := Scheme.Pullback.exists_preimage_pullback z t he
    have eq := h _ (pullback.fst q c) (pullback.snd q c) pullback.condition
    have eq' : pullback.fst q c ≫ d = (pullback.fst q c ≫ A) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · simp [d]
      · simpa [d] using eq.symm
    apply hz
    change d z ∈ Set.range (pullback.diagonal p)
    refine ⟨(pullback.fst q c ≫ A) s, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← eq', Scheme.Hom.comp_apply, hs]
  refine ⟨O, IsOpenImmersion.lift _ _ rng, IsOpenImmersion.lift_fac _ _ rng, ?_⟩
  intro T x y hy
  have hx : Set.range (x ≫ d) ⊆ Set.range (pullback.diagonal p) := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Hom.comp_apply]
    change x t ∈ L
    by_contra hn
    have hy' : O.ι (y t) ∈ O := (y t).property
    exact hy' ⟨x t, hn, by rw [← Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply]⟩
  have hf := IsOpenImmersion.lift_fac _ _ hx
  calc
    x ≫ A = (x ≫ d) ≫ pullback.fst p p := by simp [d]
    _ = (x ≫ d) ≫ pullback.snd p p := by rw [← hf, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
    _ = x ≫ B := by simp [d]

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V215Part2ProperFiberGermEquality : (by
  classical
  exact
    ∀ (S X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom (X) (S)) [AlgebraicGeometry.IsProper f]
      (p : Quiver.Hom (Y) (X)) [AlgebraicGeometry.Etale p]
      (K : Type) [Field K] [IsSepClosed K] (s : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) (S))
      (U V : AlgebraicGeometry.Scheme.{0}) (g : Quiver.Hom (U) (S)) (h : Quiver.Hom (V) (S)) [AlgebraicGeometry.Etale g] [AlgebraicGeometry.Etale h]
      (u : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) (U)) (v : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) (V))
      (hu : CategoryTheory.CategoryStruct.comp u g = s) (hv : CategoryTheory.CategoryStruct.comp v h = s)
      (a : Quiver.Hom (CategoryTheory.Limits.pullback f g) (Y)) (b : Quiver.Hom (CategoryTheory.Limits.pullback f h) (Y)),
      CategoryTheory.CategoryStruct.comp a p = CategoryTheory.Limits.pullback.fst f g → CategoryTheory.CategoryStruct.comp b p = CategoryTheory.Limits.pullback.fst f h →
      CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst f s) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.snd f s) u)
        (by rw [CategoryTheory.Category.assoc, hu, CategoryTheory.Limits.pullback.condition])) a =
      CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst f s) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.snd f s) v)
        (by rw [CategoryTheory.Category.assoc, hv, CategoryTheory.Limits.pullback.condition])) b →
      ∃ (W : AlgebraicGeometry.Scheme.{0}) (j : Quiver.Hom (W) (CategoryTheory.Limits.pullback g h)) (_ : AlgebraicGeometry.IsOpenImmersion j)
        (w : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) (W)),
        CategoryTheory.CategoryStruct.comp w j = CategoryTheory.Limits.pullback.lift u v (hu.trans hv.symm) ∧
        ∀ (T : AlgebraicGeometry.Scheme.{0}) (x : Quiver.Hom (T) (X)) (r : Quiver.Hom (T) (W))
          (e : CategoryTheory.CategoryStruct.comp x f = CategoryTheory.CategoryStruct.comp r (CategoryTheory.CategoryStruct.comp j (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.fst g h) g))),
          CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.lift x (CategoryTheory.CategoryStruct.comp r (CategoryTheory.CategoryStruct.comp j (CategoryTheory.Limits.pullback.fst g h))) (by simpa using e)) a =
          CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.lift x (CategoryTheory.CategoryStruct.comp r (CategoryTheory.CategoryStruct.comp j (CategoryTheory.Limits.pullback.snd g h)))
            (by simpa [← CategoryTheory.Limits.pullback.condition] using e)) b) := by
  classical
  intro S X Y f hf p hp K hK hSep s U V g h hg hh u v hu hv a b ha hb hab
  let l := pullback.fst g h
  let r := pullback.snd g h
  let k := l ≫ g
  let i := pullback.fst f k
  let q := pullback.snd f k
  let c := pullback.lift u v (hu.trans hv.symm)
  have hrs : k = r ≫ h := pullback.condition
  have hcs : c ≫ k = s := by simp [c, k, l, hu]
  have hi : i ≫ f = q ≫ k := pullback.condition
  let m := pullback.lift i (q ≫ l) (by rw [hi, Category.assoc] : i ≫ f = (q ≫ l) ≫ g)
  let n := pullback.lift i (q ≫ r) (by rw [hi, Category.assoc]; exact congrArg (fun j : pullback g h ⟶ S => q ≫ j) hrs : i ≫ f = (q ≫ r) ≫ h)
  have ep : (m ≫ a) ≫ p = (n ≫ b) ≫ p := by simp [ha, hb, m, n]
  have he : ∀ (T : Scheme.{0}) (x : T ⟶ pullback f k) (y : T ⟶ _),
      x ≫ q = y ≫ c → x ≫ m ≫ a = x ≫ n ≫ b := by
    intro T x y heq
    let z := pullback.lift (x ≫ i) y (by rw [Category.assoc, hi, ← Category.assoc, heq,
      Category.assoc, hcs] : (x ≫ i) ≫ f = y ≫ s)
    have zm : x ≫ m = z ≫ pullback.lift (pullback.fst f s) (pullback.snd f s ≫ u)
        (by rw [Category.assoc, hu, pullback.condition]) := by
      apply pullback.hom_ext
      · simp [z, m]
      · rw [Category.assoc, Category.assoc z, pullback.lift_snd, pullback.lift_snd,
          ← Category.assoc x q, heq, ← Category.assoc z (pullback.snd f s)]
        simp [z, l, c]
    have zn : x ≫ n = z ≫ pullback.lift (pullback.fst f s) (pullback.snd f s ≫ v)
        (by rw [Category.assoc, hv, pullback.condition]) := by
      apply pullback.hom_ext
      · simp [z, n]
      · rw [Category.assoc, Category.assoc z, pullback.lift_snd, pullback.lift_snd,
          ← Category.assoc x q, heq, ← Category.assoc z (pullback.snd f s)]
        simp [z, r, c]
    rw [← Category.assoc, zm, Category.assoc, hab, ← Category.assoc, ← zn, Category.assoc]
  obtain ⟨O, w, hw, ho⟩ := shrinkFiber q p (m ≫ a) (n ≫ b) ep c he
  refine ⟨O, O.ι, inferInstance, w, hw, ?_⟩
  intro T x t e
  let z := pullback.lift x (t ≫ O.ι) (by rw [Category.assoc]; exact e : x ≫ f = (t ≫ O.ι) ≫ k)
  have hz := ho T z t (pullback.lift_snd ..)
  have zm : z ≫ m = pullback.lift x (t ≫ O.ι ≫ l) (by simpa [l] using e : x ≫ f = (t ≫ O.ι ≫ l) ≫ g) := by
    apply pullback.hom_ext
    · simp [z, m, i]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc z q]
      simp [z, q]
  have zn : z ≫ n = pullback.lift x (t ≫ O.ι ≫ r) (by simpa [r, ← pullback.condition] using e : x ≫ f = (t ≫ O.ι ≫ r) ≫ h) := by
    apply pullback.hom_ext
    · simp [z, n, i]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc z q]
      simp [z, q]
  rw [← Category.assoc, zm, ← Category.assoc z n, zn] at hz
  exact hz
