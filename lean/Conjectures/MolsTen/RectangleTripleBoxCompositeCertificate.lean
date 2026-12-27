import Mathlib

theorem Conjectures.MolsTen.RectangleTripleBoxCompositeCertificate : ∀ (A B C : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → (∀ S T : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T).card = S.card * T.card) ∧ (∀ S T : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ T).card = S.card * T.card) ∧ (∀ S T : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ T).card = S.card * T.card) ∧ (∀ S T U : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card ≤ S.card * T.card ∧ (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card ≤ S.card * U.card ∧ (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card ≤ T.card * U.card) ∧ (∀ S : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S).card = 10 * S.card) ∧ (∀ S : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S).card = 10 * S.card) ∧ (∀ S : Finset (Fin 10), (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 ∈ S).card = 10 * S.card) := by
  intro A B C _ _ _ _ _ _ hAB hAC hBC
  have hrect : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S T : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T).card =
        S.card * T.card := by
    intro X Y h S T
    have hbij : Function.Bijective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h, by simp⟩
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (X p.1 p.2, Y p.1 p.2))
    · intro p hp
      obtain ⟨-, hpS, hpT⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨hpS, hpT⟩
    · intro p _ q _ hpq
      exact h hpq
    · intro t ht
      obtain ⟨htS, htT⟩ := Finset.mem_product.mp ht
      obtain ⟨p, hp⟩ := hbij.surjective t
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩, hp⟩
      · have h1 : X p.1 p.2 = t.1 := congrArg Prod.fst hp
        rw [h1]; exact htS
      · have h2 : Y p.1 p.2 = t.2 := congrArg Prod.snd hp
        rw [h2]; exact htT
  have hfiber : ∀ X Y : Fin 10 → Fin 10 → Fin 10,
      Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S : Finset (Fin 10),
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S).card = 10 * S.card := by
    intro X Y h S
    have h1 := hrect X Y h S Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, and_true] at h1
    rw [h1, mul_comm]
  refine ⟨hrect A B hAB, hrect A C hAC, hrect B C hBC, ?_,
    hfiber A B hAB, hfiber B A (fun p q hpq => hAB (Prod.ext (congrArg Prod.snd hpq)
      (congrArg Prod.fst hpq))), hfiber C A (fun p q hpq => hAC (Prod.ext
      (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)))⟩
  intro S T U
  have hsub1 : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U) ⊆
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T) := by
    intro p hp
    obtain ⟨hpu, hpS, hpT, -⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpu, hpS, hpT⟩
  have hsub2 : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U) ⊆
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ U) := by
    intro p hp
    obtain ⟨hpu, hpS, -, hpU⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpu, hpS, hpU⟩
  have hsub3 : (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U) ⊆
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U) := by
    intro p hp
    obtain ⟨hpu, -, hpT, hpU⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpu, hpT, hpU⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrect A B hAB S T]; exact Finset.card_le_card hsub1
  · rw [← hrect A C hAC S U]; exact Finset.card_le_card hsub2
  · rw [← hrect B C hBC T U]; exact Finset.card_le_card hsub3
