import Mathlib

theorem Conjectures.LanglandsBridges.DanusForestResidueTriangular : (by
  classical
  exact
    ∀ (n r : ℕ) (j l : Fin r → Fin n) (p q : Fin r → Fin n)
      (A : Matrix (Fin r) (Fin r) ℤ),
      StrictMono j → StrictMono l → (∀ i, p i < j i) → (∀ i, q i < l i) →
      (∀ a b, A a b ≠ 0 → j a ≤ l b) →
      (∀ a b, A a b ≠ 0 → j a = l b → p a = q b) →
      (∀ a b, A a b ≠ 0 → j a < l b → ∃ c, j c = l b) →
      A.det ≠ 0 → j = l ∧ p = q) := by
  classical
  intro n r j l p q A hj hl _ _ hab he ht hd
  have hs : Set.range l ⊆ Set.range j := by
    rintro _ ⟨b,rfl⟩
    have hne : ∃ a, A a b ≠ 0 := by
      by_contra! h
      exact hd (Matrix.det_eq_zero_of_column_eq_zero b h)
    obtain ⟨a,h⟩ := hne
    rcases (hab a b h).eq_or_lt with ha|ha
    · exact ⟨a,ha⟩
    · exact ht a b h ha
  have h : l = j := (hl.range_inj_of_wellFoundedLT hj).mp (by
    apply Set.eq_of_subset_of_ncard_le hs _ (Set.finite_range _)
    rw [Set.ncard_range_of_injective hl.injective, Set.ncard_range_of_injective hj.injective])
  subst l
  have hu : A.IsUpperTriangular := by
    intro i b h
    by_contra hn
    exact (hj h).not_ge (hab i b hn)
  rw [Matrix.det_of_isUpperTriangular hu] at hd
  refine ⟨rfl,funext fun i => he i i ?_ rfl⟩
  intro H
  exact hd (Finset.prod_eq_zero (Finset.mem_univ i) H)
