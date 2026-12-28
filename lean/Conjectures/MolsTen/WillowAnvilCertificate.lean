import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.MolsTen.WillowAnvilCertificate : (∀ A B C : Fin 10 → Fin 10 → Fin 10, ((((∀ i, Function.Surjective (A i)) ∧ (∀ j, Function.Injective fun i => A i j)) ∧ ((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Surjective fun i => B i j))) ∧ ((∀ i, Function.Bijective (C i)) ∧ (∀ j, Function.Injective fun i => C i j))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → ∀ S T U V : Finset _, (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 20 = 10 * S.card ^ 20 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 20 = 10 * T.card ^ 20) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 21 = 10 * S.card ^ 21 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 21 = 10 * T.card ^ 21)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 22 = 10 * S.card ^ 22 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 22 = 10 * T.card ^ 22) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 24 = 10 * S.card ^ 24 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 24 = 10 * T.card ^ 24)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 25 = 10 * S.card ^ 25 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 25 = 10 * T.card ^ 25))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 20 = 10 * U.card ^ 20 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 20 = 10 * V.card ^ 20) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 21 = 10 * U.card ^ 21 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 21 = 10 * V.card ^ 21)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 22 = 10 * U.card ^ 22 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 22 = 10 * V.card ^ 22) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 24 = 10 * U.card ^ 24 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 24 = 10 * V.card ^ 24)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 25 = 10 * U.card ^ 25 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 25 = 10 * V.card ^ 25))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card)))))) := by
  classical
  intro A B C _ ab bc
  have pair (a b : Fin 10 → Fin 10 → Fin 10) (z : Function.Injective (fun p : Fin 10 × Fin 10 => (a p.1 p.2,b p.1 p.2))) (S T : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => a p.1 p.2 ∈ S ∧ b p.1 p.2 ∈ T).card = S.card*T.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (a p.1 p.2,b p.1 p.2))
    · intro p u;exact Finset.mem_product.mpr (Finset.mem_filter.mp u).2
    · intro p _ q _ e;exact z e
    · intro q v
      obtain ⟨p,rfl⟩ := (Finite.injective_iff_bijective.mp z).2 q
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_product.mp v⟩,rfl⟩
  intro S T U V
  constructor
  · have u (a : Fin 10) : (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card = S.card := by simpa [and_comm] using pair A B ab S {a}
    have v (b : Fin 10) : (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card = T.card := by simpa using pair A B ab {b} T
    refine ⟨by simp [u,v],⟨pair A B ab S T,?_⟩,?_,?_⟩
    · simpa [and_comm,mul_comm] using pair A B ab S T
    · simpa [Finset.card_compl] using pair A B ab Sᶜ Tᶜ
    · simpa [Finset.card_compl,and_comm,mul_comm] using pair A B ab Sᶜ Tᶜ
  · have u (a : Fin 10) : (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card = U.card := by simpa [and_comm] using pair B C bc U {a}
    have v (b : Fin 10) : (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card = V.card := by simpa using pair B C bc {b} V
    refine ⟨by simp [u,v],⟨pair B C bc U V,?_⟩,?_,?_⟩
    · simpa [and_comm,mul_comm] using pair B C bc U V
    · simpa [Finset.card_compl] using pair B C bc Uᶜ Vᶜ
    · simpa [Finset.card_compl,and_comm,mul_comm] using pair B C bc Uᶜ Vᶜ
