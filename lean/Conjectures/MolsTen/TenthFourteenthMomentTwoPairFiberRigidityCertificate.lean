import Mathlib

set_option maxHeartbeats 2400000 in
theorem Conjectures.MolsTen.TenthFourteenthMomentTwoPairFiberRigidityCertificate : (∀ (A B C D : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → (∀ i, Function.Bijective (D i)) → (∀ j, Function.Bijective fun i => D i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S ∨ C p.1 p.2 ∈ T ∨ D p.1 p.2 ∈ U).card + (S.card * T.card + S.card * U.card + T.card * U.card) = 10 * (S.card + T.card + U.card) + (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ T ∧ D p.1 p.2 ∈ U).card) ∧ (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∉ S ∧ C p.1 p.2 ∉ T ∧ D p.1 p.2 ∉ U).card + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ T ∧ D p.1 p.2 ∈ U).card + 10 * (S.card + T.card + U.card) = 100 + (S.card * T.card + S.card * U.card + T.card * U.card)) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 10) = 10 * T.card ^ 10 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 14) = 10 * T.card ^ 14 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 10) = 10 * S.card ^ 10 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 14) = 10 * S.card ^ 14) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 10) = 10 * T.card ^ 10 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 14) = 10 * T.card ^ 14 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 10) = 10 * S.card ^ 10 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 14) = 10 * S.card ^ 14)) := by
  classical
  intro A B C D ha _ hb _ hc _ hd _ ab ac ad bc bd cd
  have pair (a b : Fin 10 → Fin 10 → Fin 10) (z : Function.Injective (fun p : Fin 10 × Fin 10 => (a p.1 p.2,b p.1 p.2))) (S T : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => a p.1 p.2 ∈ S ∧ b p.1 p.2 ∈ T).card = S.card*T.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (a p.1 p.2,b p.1 p.2))
    · intro p u;exact Finset.mem_product.mpr (Finset.mem_filter.mp u).2
    · intro p _ q _ e;exact z e
    · intro q v
      obtain ⟨p,rfl⟩ := (Finite.injective_iff_bijective.mp z).2 q
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_product.mp v⟩,rfl⟩
  have single (a : Fin 10 → Fin 10 → Fin 10) (z : ∀ i,Function.Bijective (a i)) (S : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => a p.1 p.2 ∈ S).card = 10*S.card := by
    rw [Finset.card_filter,Fintype.sum_prod_type]
    have u (i) : (∑ j, if a i j ∈ S then 1 else 0 : ℕ) = S.card := by
      refine (Equiv.sum_comp (Equiv.ofBijective _ (z i)) (fun j => if j ∈ S then (1:ℕ) else 0)).trans ?_
      simp
    simp [u]
  have total : 100 = ∑ _ : Fin 10 × Fin 10, (1:ℕ) := by simp
  refine ⟨?_,?_,?_,?_⟩
  · intro S T U
    simp only [Nat.mul_add]
    rw [← single B hb S,← single C hc T,← single D hd U,← pair B C bc S T,← pair B D bd S U,← pair C D cd T U]
    simp only [Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases t0 : B p.1 p.2 ∈ S <;> by_cases t1 : C p.1 p.2 ∈ T <;> by_cases t2 : D p.1 p.2 ∈ U <;> simp [*]
  · intro S T U
    simp only [Nat.mul_add]
    rw [← single A ha S,← single C hc T,← single D hd U,← pair A C ac S T,← pair A D ad S U,← pair C D cd T U,total]
    simp only [Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases t0 : A p.1 p.2 ∈ S <;> by_cases t1 : C p.1 p.2 ∈ T <;> by_cases t2 : D p.1 p.2 ∈ U <;> simp [*]
  · intro S T
    have u (a : Fin 10) : (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card = T.card := by simpa using pair A D ad {a} T
    have v (b : Fin 10) : (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card = S.card := by simpa [and_comm] using pair A D ad S {b}
    simp [u,v]
  · intro S T
    have u (a : Fin 10) : (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card = T.card := by simpa using pair B C bc {a} T
    have v (b : Fin 10) : (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card = S.card := by simpa [and_comm] using pair B C bc S {b}
    simp [u,v]
