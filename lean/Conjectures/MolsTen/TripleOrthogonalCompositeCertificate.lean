import Mathlib

theorem Conjectures.MolsTen.TripleOrthogonalCompositeCertificate : ∀ (A B C : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Bijective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) ∧ Function.Bijective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) ∧ Function.Bijective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) ∧ Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2, C p.1 p.2)) ∧ (Finset.univ.image fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2, C p.1 p.2)).card = 100 ∧ (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = B p.1 p.2).card = 10 ∧ (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = C p.1 p.2).card = 10 ∧ (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = C p.1 p.2).card = 10 ∧ (∀ f : Fin 10 → Fin 10, Function.Bijective f → (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = f (A p.1 p.2)).card = 10) ∧ (∀ f g : Fin 10 → Fin 10, Function.Bijective f → Function.Bijective g → (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = f (A p.1 p.2) ∧ B p.1 p.2 = g (A p.1 p.2)).card = (Finset.univ.filter fun s : Fin 10 => f s = g s).card) ∧ Fintype.card (Fin 10 × Fin 10) = 100 := by
  intro A B C _ _ _ _ _ _ hAB hAC hBC
  have hpair : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      Function.Bijective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) :=
    fun X Y h => (Fintype.bijective_iff_injective_and_card _).mpr ⟨h, by simp⟩
  have hdiag : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 = Y p.1 p.2).card = 10 := by
    intro X Y h
    have hbij := hpair X Y h
    choose c hc using fun s : Fin 10 => hbij.surjective (s, s)
    have hcX : ∀ s : Fin 10, X (c s).1 (c s).2 = s := fun s => congrArg Prod.fst (hc s)
    have hcY : ∀ s : Fin 10, Y (c s).1 (c s).2 = s := fun s => congrArg Prod.snd (hc s)
    have hcard : Fintype.card {p : Fin 10 × Fin 10 // X p.1 p.2 = Y p.1 p.2} = 10 := by
      have e : {p : Fin 10 × Fin 10 // X p.1 p.2 = Y p.1 p.2} ≃ Fin 10 := by
        refine ⟨fun p => X p.1.1 p.1.2, fun s => ⟨c s, by rw [hcX s, hcY s]⟩, ?_, ?_⟩
        · rintro ⟨p, hp⟩
          apply Subtype.ext
          apply h
          show (X (c (X p.1 p.2)).1 (c (X p.1 p.2)).2, Y (c (X p.1 p.2)).1 (c (X p.1 p.2)).2) =
            (X p.1 p.2, Y p.1 p.2)
          rw [hcX, hcY, hp]
        · intro s
          exact hcX s
      exact (Fintype.card_congr e).trans (Fintype.card_fin 10)
    rw [← Fintype.card_subtype]
    exact hcard
  have hbijAB := hpair A B hAB
  choose c hc using fun t : Fin 10 × Fin 10 => hbijAB.surjective t
  have hcA : ∀ t : Fin 10 × Fin 10, A (c t).1 (c t).2 = t.1 := fun t => congrArg Prod.fst (hc t)
  have hcB : ∀ t : Fin 10 × Fin 10, B (c t).1 (c t).2 = t.2 := fun t => congrArg Prod.snd (hc t)
  have hgraph : ∀ f : Fin 10 → Fin 10, Function.Bijective f →
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = f (A p.1 p.2)).card = 10 := by
    intro f _
    have hcard : Fintype.card {p : Fin 10 × Fin 10 // B p.1 p.2 = f (A p.1 p.2)} = 10 := by
      have e : {p : Fin 10 × Fin 10 // B p.1 p.2 = f (A p.1 p.2)} ≃ Fin 10 := by
        refine ⟨fun p => A p.1.1 p.1.2,
          fun s => ⟨c (s, f s), by rw [hcB (s, f s), hcA (s, f s)]⟩, ?_, ?_⟩
        · rintro ⟨p, hp⟩
          apply Subtype.ext
          apply hAB
          show (A (c (A p.1 p.2, f (A p.1 p.2))).1 (c (A p.1 p.2, f (A p.1 p.2))).2,
              B (c (A p.1 p.2, f (A p.1 p.2))).1 (c (A p.1 p.2, f (A p.1 p.2))).2) =
            (A p.1 p.2, B p.1 p.2)
          rw [hcA, hcB, hp]
        · intro s
          exact hcA (s, f s)
      exact (Fintype.card_congr e).trans (Fintype.card_fin 10)
    rw [← Fintype.card_subtype]
    exact hcard
  have hgraph2 : ∀ f g : Fin 10 → Fin 10, Function.Bijective f → Function.Bijective g →
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        B p.1 p.2 = f (A p.1 p.2) ∧ B p.1 p.2 = g (A p.1 p.2)).card =
      (Finset.univ.filter fun s : Fin 10 => f s = g s).card := by
    intro f g _ _
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    apply Fintype.card_congr
    refine ⟨fun p => ⟨A p.1.1 p.1.2, by rw [← p.2.1, p.2.2]⟩,
      fun s => ⟨c (s.1, f s.1), by rw [hcB, hcA]; exact ⟨rfl, by rw [s.2]⟩⟩, ?_, ?_⟩
    · rintro ⟨p, hp⟩
      apply Subtype.ext
      apply hAB
      show (A (c (A p.1 p.2, f (A p.1 p.2))).1 (c (A p.1 p.2, f (A p.1 p.2))).2,
          B (c (A p.1 p.2, f (A p.1 p.2))).1 (c (A p.1 p.2, f (A p.1 p.2))).2) =
        (A p.1 p.2, B p.1 p.2)
      rw [hcA, hcB, hp.1]
    · rintro ⟨s, hs⟩
      apply Subtype.ext
      exact hcA (s, f s)
  have htriple : Function.Injective
      (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2, C p.1 p.2)) := by
    intro p q h
    apply hAB
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t : Fin 10 × Fin 10 × Fin 10 => t.2.1) h
    exact Prod.ext h1 h2
  refine ⟨hbijAB, hpair A C hAC, hpair B C hBC, htriple, ?_,
    hdiag A B hAB, hdiag A C hAC, hdiag B C hBC, hgraph, hgraph2, by simp⟩
  rw [Finset.card_image_of_injective _ htriple, Finset.card_univ]
  simp
