import Mathlib

theorem Conjectures.LanglandsBridges.DanusCompensatedHyperplaneTrait : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [Infinite k] [Fintype I] [AddCommGroup V] [Module k V]
      (s : (I → k) →ₗ[k] V) (h : V) (j : I),
      (∃ x, s x = h ∧ x j = 0) →
      (∀ i, i ≠ j → ∃ x, s x = h ∧ x j = 0 ∧ x i ≠ 0) →
      (∃ v, s v = 0 ∧ v j = 1) →
      ∃ x v, s x = h ∧ x j = 0 ∧ (∀ i, i ≠ j → x i ≠ 0) ∧
        (∀ t : k, s (x + t • v) = h ∧ (x + t • v) j = t) ∧
        Set.Finite {t : k | ∃ i, i ≠ j ∧ (x + t • v) i = 0}) := by
  intro k I V _ _ _ _ _ s h j hx0 hcoord hv
  classical
  have key : ∀ S : Finset I, ∃ x, s x = h ∧ x j = 0 ∧
      ∀ i ∈ S, i ≠ j → x i ≠ 0 := by
    intro S
    induction S using Finset.induction with
    | empty =>
      obtain ⟨x, hsx, hxj⟩ := hx0
      exact ⟨x, hsx, hxj, by simp⟩
    | insert a S ha ih =>
      obtain ⟨x, hsx, hxj, hS⟩ := ih
      by_cases haj : a = j
      · subst haj
        refine ⟨x, hsx, hxj, fun i hi hij => hS i ?_ hij⟩
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact absurd rfl hij
        · exact hiS
      · obtain ⟨y, hsy, hyj, hya⟩ := hcoord a haj
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
          (Finset.image (fun i => -x i / (y i - x i)) (insert a S))
        refine ⟨x + t • (y - x), by simp [hsx, hsy], by simp [hxj, hyj], ?_⟩
        intro i hi hij hzero
        have hne : x i ≠ 0 ∨ y i ≠ 0 := by
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact Or.inr hya
          · exact Or.inl (hS i hiS hij)
        have heq : x i + t * (y i - x i) = 0 := hzero
        by_cases hd : y i - x i = 0
        · have hyi : y i = x i := sub_eq_zero.mp hd
          simp [hd] at heq
          rcases hne with hne' | hne'
          · exact hne' heq
          · exact hne' (hyi.trans heq)
        · apply ht
          apply Finset.mem_image.mpr
          refine ⟨i, hi, ?_⟩
          rw [div_eq_iff hd]
          have hmul : t * (y i - x i) = -x i := by
            linear_combination heq
          exact hmul.symm
  obtain ⟨x, hsx, hxj, hx⟩ := key Finset.univ
  obtain ⟨v, hsv, hvj⟩ := hv
  refine ⟨x, v, hsx, hxj, fun i hij => hx i (Finset.mem_univ i) hij, ?_, ?_⟩
  · intro t
    exact ⟨by simp [hsx, hsv], by simp [hxj, hvj]⟩
  · apply Set.Finite.subset
      (Finset.finite_toSet (Finset.image (fun i => -x i / v i) Finset.univ))
    rintro t ⟨i, hij, hi0⟩
    apply Finset.mem_coe.mpr
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hxi : x i ≠ 0 := hx i (Finset.mem_univ i) hij
    have heq : x i + t * v i = 0 := hi0
    by_cases hvi : v i = 0
    · simp [hvi] at heq
      exact absurd heq hxi
    · rw [div_eq_iff hvi]
      linear_combination -heq
