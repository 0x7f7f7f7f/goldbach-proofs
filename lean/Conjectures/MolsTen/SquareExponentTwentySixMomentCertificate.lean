import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.MolsTen.SquareExponentTwentySixMomentCertificate : (∀ A B : Fin 10 → Fin 10 → Fin 10, Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, (∀ k ∈ ({4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225, 256, 289, 324, 361, 400, 441, 484, 529, 576, 625, 676, 729} : Finset ℕ), ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ k = 10 * S.card ^ k ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ k = 10 * T.card ^ k) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) := by
  classical
  intro A B ab
  have pair (a b : Fin 10 → Fin 10 → Fin 10) (z : Function.Injective (fun p : Fin 10 × Fin 10 => (a p.1 p.2,b p.1 p.2))) (S T : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => a p.1 p.2 ∈ S ∧ b p.1 p.2 ∈ T).card = S.card*T.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (a p.1 p.2,b p.1 p.2))
    · intro p u;exact Finset.mem_product.mpr (Finset.mem_filter.mp u).2
    · intro p _ q _ e;exact z e
    · intro q v
      obtain ⟨p,rfl⟩ := (Finite.injective_iff_bijective.mp z).2 q
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_product.mp v⟩,rfl⟩
  intro S T
  have u (a : Fin 10) : (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card = S.card := by simpa [and_comm] using pair A B ab S {a}
  have v (b : Fin 10) : (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card = T.card := by simpa using pair A B ab {b} T
  simp [u,v,pair A B ab S T]
  simpa [and_comm,mul_comm] using pair A B ab S T
