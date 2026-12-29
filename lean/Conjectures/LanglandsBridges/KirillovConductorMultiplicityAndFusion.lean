import Mathlib

open CategoryTheory

theorem Conjectures.LanglandsBridges.KirillovConductorMultiplicityAndFusion : (by
  classical
  exact
    ∀ (k C D I J : Type) [Field k] [CharZero k]
      [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Linear k C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D]
      [CategoryTheory.Linear k D]
      (G : CategoryTheory.Functor C D)
      [CategoryTheory.Functor.Additive G] [CategoryTheory.Functor.Linear k G]
      (S : I → C) (U : I → D) (e : ∀ i, CategoryTheory.Iso (U i) (G.obj (S i)))
      (X : J → C) (W R : J → D)
      (fusion : ∀ j, CategoryTheory.Iso (G.obj (X j)) (R j))
      (n : J → ℕ) (a : ∀ j, Fin (n j) → I),
      let H : C → C → Type := fun A B => Quiver.Hom A B
      let M : D → D → Type := fun A B => Quiver.Hom A B
      let c : {A B L : C} → H A B → H B L → H A L :=
        fun {A B L} f g => CategoryTheory.CategoryStruct.comp f g
      let d : {A B L : D} → M A B → M B L → M A L :=
        fun {A B L} f g => CategoryTheory.CategoryStruct.comp f g
      let idC := fun A : C => CategoryTheory.CategoryStruct.id A
      let idD := fun A : D => CategoryTheory.CategoryStruct.id A
      ∀ (i : ∀ j t, H (S (a j t)) (X j))
        (p : ∀ j t, H (X j) (S (a j t)))
        (b : ∀ j t, M (U (a j t)) (W j))
        (q : ∀ j t, M (W j) (U (a j t)))
        (blk : ∀ u v, H (S u) (S v) → M (U u) (U v)),
        (∀ u v, (u ≠ v → ∀ f : H (S u) (S v), f = (0 : H (S u) (S v)) ∧ blk u v f = 0)) →
        (∀ u (f : H (S u) (S u)), ∃ z : k, f = z • idC (S u) ∧ blk u u f = z • idD (U u)) →
        (∀ j, (∑ t, c (p j t) (i j t)) = idC (X j) ∧
          (∑ t, d (q j t) (b j t)) = idD (W j)) →
        (∀ j t, c (i j t) (p j t) = idC (S (a j t)) ∧
          d (b j t) (q j t) = idD (U (a j t))) →
        (∀ j t u, (t ≠ u → c (i j t) (p j u) = 0 ∧ d (b j t) (q j u) = 0)) →
        let lift := fun (j l : J) (f : H (X j) (X l)) =>
          ∑ t, ∑ u, d (q j t)
            (d (blk (a j t) (a l u) (c (i j t) (c f (p l u)))) (b l u))
        (∀ j, lift j j (idC (X j)) = idD (W j)) ∧
        (∀ j l h (f : H (X j) (X l)) (g : H (X l) (X h)), lift j h (c f g) = d (lift j l f) (lift l h g)) ∧
        ∃! η : ∀ j, CategoryTheory.Iso (W j) (R j),
          (∀ j t, d (b j t) (η j).hom =
            d (e (a j t)).hom (d (G.map (i j t)) (fusion j).hom)) ∧
          ∀ j l (f : H (X j) (X l)) (r : M (R j) (R l)),
            (d (G.map f) (fusion l).hom = d (fusion j).hom r →
              d (lift j l f) (η l).hom = d (η j).hom r)) := by
  classical
  intro k C D I J _ _ _ _ _ _ _ _ G _ _ S U e X W R fusion n a
    H M c d idC idD i p b q blk hoff hdiag hsum hsame hdiff lift
  dsimp only [H, M, c, d, idC, idD] at *
  have hblk (u v : I) (f : S u ⟶ S v) :
      blk u v f ≫ (e v).hom = (e u).hom ≫ G.map f := by
    by_cases huv : u = v
    · subst v
      obtain ⟨z, hf, hb⟩ := hdiag u f
      rw [hb, hf, G.map_smul, G.map_id, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Category.comp_id]
    · obtain ⟨hf, hb⟩ := hoff u v huv f
      rw [hb, hf, G.map_zero]
      simp
  have hsumG (j : J) :
      (∑ t, G.map (p j t) ≫ G.map (i j t)) = 𝟙 (G.obj (X j)) := by
    have hh := congrArg (fun f : X j ⟶ X j => G.map f) (hsum j).1
    simpa only [G.map_sum, G.map_comp, G.map_id] using hh
  let φ (j : J) : W j ⟶ G.obj (X j) :=
    ∑ t, q j t ≫ (e (a j t)).hom ≫ G.map (i j t)
  let ψ (j : J) : G.obj (X j) ⟶ W j :=
    ∑ t, G.map (p j t) ≫ (e (a j t)).inv ≫ b j t
  have hφ (j : J) (t : Fin (n j)) :
      b j t ≫ φ j = (e (a j t)).hom ≫ G.map (i j t) := by
    unfold φ
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rw [← Category.assoc, (hsame j t).2, Category.id_comp]
    · intro u _ hne
      rw [← Category.assoc, (hdiff j t u hne.symm).2]
      simp
  have hψ (j : J) (t : Fin (n j)) :
      G.map (i j t) ≫ ψ j = (e (a j t)).inv ≫ b j t := by
    unfold ψ
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rw [← Category.assoc, ← G.map_comp, (hsame j t).1, G.map_id, Category.id_comp]
    · intro u _ hne
      rw [← Category.assoc, ← G.map_comp, (hdiff j t u hne.symm).1, G.map_zero]
      simp
  have hφψ (j : J) : φ j ≫ ψ j = 𝟙 (W j) := by
    unfold φ
    simpa only [Preadditive.sum_comp, Category.assoc, hψ, Iso.hom_inv_id_assoc]
      using (hsum j).2
  have hψφ (j : J) : ψ j ≫ φ j = 𝟙 (G.obj (X j)) := by
    unfold ψ
    simpa only [Preadditive.sum_comp, Category.assoc, hφ, Iso.inv_hom_id_assoc]
      using hsumG j
  let A (j : J) : W j ≅ G.obj (X j) := ⟨φ j, ψ j, hφψ j, hψφ j⟩
  have he (j l : J) (f : X j ⟶ X l) : lift j l f ≫ φ l = φ j ≫ G.map f := by
    have ht (t : Fin (n j)) (u : Fin (n l)) :
        blk (a j t) (a l u) (i j t ≫ f ≫ p l u) ≫ b l u ≫ φ l =
          (e (a j t)).hom ≫ G.map (i j t) ≫ G.map f ≫ G.map (p l u) ≫ G.map (i l u) := by
      rw [hφ, ← Category.assoc, hblk, G.map_comp, G.map_comp]
      simp only [Category.assoc]
    change (∑ t, ∑ u, q j t ≫ blk (a j t) (a l u) (i j t ≫ f ≫ p l u) ≫ b l u) ≫ φ l =
        (∑ t, q j t ≫ (e (a j t)).hom ≫ G.map (i j t)) ≫ G.map f
    simp only [Preadditive.sum_comp, Category.assoc, ht]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
      ← Preadditive.comp_sum, hsumG, Category.comp_id]
  have cancel (j : J) {Z : D} (f g : Z ⟶ W j) (h : f ≫ φ j = g ≫ φ j) : f = g := by
    simpa only [Category.assoc, hφψ, Category.comp_id] using
      congrArg (fun z : Z ⟶ G.obj (X j) => z ≫ ψ j) h
  refine ⟨?_, ?_, ?_⟩
  · intro j
    apply cancel j
    rw [he, G.map_id, Category.comp_id, Category.id_comp]
  · intro j l h f g
    apply cancel h
    rw [he, G.map_comp, Category.assoc, he, ← Category.assoc (lift j l f), he, Category.assoc]
  · let η (j : J) : W j ≅ R j := A j ≪≫ fusion j
    have hη (j : J) (t : Fin (n j)) :
        b j t ≫ (η j).hom = (e (a j t)).hom ≫ G.map (i j t) ≫ (fusion j).hom := by
      change b j t ≫ φ j ≫ (fusion j).hom = _
      rw [← Category.assoc, hφ, Category.assoc]
    refine ⟨η, ⟨hη, ?_⟩, ?_⟩
    · intro j l f r hr
      change lift j l f ≫ φ l ≫ (fusion l).hom = (φ j ≫ (fusion j).hom) ≫ r
      rw [← Category.assoc, he, Category.assoc, hr, Category.assoc]
    · intro θ hθ
      funext j
      apply Iso.ext
      have hx (t : Fin (n j)) : b j t ≫ (θ j).hom = b j t ≫ (η j).hom :=
        (hθ.1 j t).trans (hη j t).symm
      calc
        (θ j).hom = (∑ t, q j t ≫ b j t) ≫ (θ j).hom := by rw [(hsum j).2, Category.id_comp]
        _ = (∑ t, q j t ≫ b j t) ≫ (η j).hom := by
          simp only [Preadditive.sum_comp, Category.assoc, hx]
        _ = (η j).hom := by rw [(hsum j).2, Category.id_comp]
