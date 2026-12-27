import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonSquareSqueezeCertificate : ((∀ K : Finset (ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) → K.card ≤ 3) ∧ (∃ K : Finset (ZMod 7), K.card = 3 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) ∧ (∃ K : Finset (ZMod 7 × ZMod 7), K.card = 10 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) ∧ (∀ K : Finset (ZMod 7 × ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) → K.card ≤ 12) ∧ 3 * 3 < 10 ∧ 4 * 12 ≤ 49 ∧ 2 * 3 ≤ 7 ∧ 10 ≤ 12) := by
  have base (K : Finset (ZMod 7)) (h : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) : K.card ≤ 3 := by
    let T := K.image (fun i => i+1)
    have e : T.card = K.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
    have d : Disjoint K T := by
      apply Finset.disjoint_left.mpr
      intro x a b
      obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp b
      exact h i u _ a (by simp;decide) (Or.inl rfl)
    have c := Finset.card_le_univ (K ∪ T)
    rw [Finset.card_union_of_disjoint d,e,ZMod.card] at c
    omega
  refine ⟨base,⟨{0,2,4},by decide,by decide +kernel⟩,⟨{(0,0),(0,2),(1,4),(2,0),(2,2),(3,4),(4,1),(4,6),(5,3),(6,5)},by decide +kernel,by decide +kernel⟩,?_,by decide,by decide,by decide,by decide⟩
  intro K h
  let T : Finset (ZMod 7 × ZMod 7) := {(0,0),(0,1),(1,0),(1,1)}
  have r (i j : ZMod 7) (u : i ∈ ({0,1} : Finset (ZMod 7))) (v : j ∈ ({0,1} : Finset (ZMod 7))) (x y : ZMod 7) (e : x+i = y+j) : y=x ∨ y=x+1 ∨ x=y+1 := by
    simp at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp_all only [add_zero,add_left_inj] <;> grind
  have b : ∀ a ∈ T, a.1 ∈ ({0,1} : Finset (ZMod 7)) ∧ a.2 ∈ ({0,1} : Finset (ZMod 7)) := by unfold T;decide +kernel
  have e : Set.InjOn (fun p : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7) => p.1+p.2) (↑(K ×ˢ T)) := by
    rintro ⟨a,i⟩ u ⟨c,j⟩ v z
    obtain ⟨a1,i1⟩ := Finset.mem_product.mp u
    obtain ⟨c1,j1⟩ := Finset.mem_product.mp v
    change a+i=c+j at z
    have y : a=c := by
      by_contra n
      exact h _ a1 _ c1 n ⟨r _ _ (b i i1).1 (b j j1).1 _ _ (congrArg Prod.fst z),r _ _ (b i i1).2 (b j j1).2 _ _ (congrArg Prod.snd z)⟩
    subst c
    exact Prod.ext rfl (add_left_cancel z)
  have x := Finset.card_le_univ ((K ×ˢ T).image fun p => p.1+p.2)
  rw [Finset.card_image_iff.mpr e,Finset.card_product,show T.card = 4 by unfold T;decide,Fintype.card_prod,ZMod.card] at x
  omega
