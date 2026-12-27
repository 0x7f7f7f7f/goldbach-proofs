import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayPairCertificate : ∀ (n : ℕ) (A B : Fin n → Fin n → Fin n), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) → Function.Bijective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) ∧ (∀ a b : Fin n, ∃! p : Fin n × Fin n, A p.1 p.2 = a ∧ B p.1 p.2 = b) ∧ (Finset.univ.image fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) = Finset.univ ∧ (Finset.univ.image fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)).card = n * n := by
  intro n A B _ _ _ _ hinj
  have hbij : Function.Bijective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  refine ⟨hbij, ?_, ?_, ?_⟩
  · intro a b
    obtain ⟨p, hp, huniq⟩ := hbij.existsUnique (a, b)
    refine ⟨p, ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, ?_⟩
    intro q hq
    exact huniq q (Prod.ext hq.1 hq.2)
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => hbij.surjective x⟩
  · rw [Finset.card_image_of_injOn hinj.injOn]
    simp
