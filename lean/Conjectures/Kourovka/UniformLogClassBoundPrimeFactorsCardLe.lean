import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundPrimeFactorsCardLe : (∀ (G : Type) [Group G] [Fintype G], (Nat.card G).primeFactors.card + 1 ≤ Nat.card (ConjClasses G)) := by
  classical
  intro G _ _
  let f : ConjClasses G → ℕ := fun c => orderOf c.out
  have a (g : G) : orderOf g ∈ Finset.univ.image f := by
    refine Finset.mem_image.mpr ⟨ConjClasses.mk g,Finset.mem_univ _,?_⟩
    have h : ConjClasses.mk (Quotient.out (ConjClasses.mk g)) = ConjClasses.mk g := Quotient.out_eq _
    obtain ⟨u,hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
    exact SemiconjBy.orderOf_eq _ hu
  have z : 1 ∉ (Nat.card G).primeFactors := by simp [Nat.not_prime_one]
  rw [← Finset.card_insert_of_notMem z,Nat.card_eq_fintype_card (α := ConjClasses G),← Finset.card_univ]
  apply le_trans _ (Finset.card_image_le (f := f))
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl|h
  · simpa using a 1
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
  letI : Fact p.Prime := ⟨pr⟩
  obtain ⟨g,e⟩ := exists_prime_orderOf_dvd_card' p d
  exact e ▸ a g
