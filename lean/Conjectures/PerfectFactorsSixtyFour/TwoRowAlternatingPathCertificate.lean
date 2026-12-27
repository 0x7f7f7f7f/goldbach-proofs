import Mathlib

theorem Conjectures.PerfectFactorsSixtyFour.TwoRowAlternatingPathCertificate : ∀ (N : ℕ) (m : Fin (N - 1) → Fin N → Fin N), (∀ i x, m i (m i x) = x ∧ m i x ≠ x) → (∀ x y, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → j = i) → 2 * (∑ i, (Finset.univ.filter fun x => x < m i x).card) = (N - 1) * N ∧ ∀ i j, i ≠ j → ((∀ c : Fin N → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y) ↔ ∀ x y, Relation.ReflTransGen (fun u v => v = m i u ∨ v = m j u) x y) := by
  intro N m hm hedge
  have hrow : ∀ i, 2 * (Finset.univ.filter fun x => x < m i x).card = N := by
    intro i
    have hS : (∑ x, if x < m i x then (1 : ℕ) else 0)
        = (Finset.univ.filter fun x => x < m i x).card := Finset.sum_boole _ _
    have hswap : (∑ x, if m i x < x then (1 : ℕ) else 0)
        = ∑ x, if x < m i x then (1 : ℕ) else 0 := by
      apply Fintype.sum_equiv
        (Function.Involutive.toPerm (m i) (fun x => (hm i x).1))
      intro x
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, (hm i x).1]
    have hsum : (∑ x, if x < m i x then (1 : ℕ) else 0)
        + (∑ x, if x < m i x then (1 : ℕ) else 0) = N := by
      nth_rewrite 2 [← hswap]
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ x : Fin N, (if x < m i x then (1 : ℕ) else 0)
          + (if m i x < x then (1 : ℕ) else 0) = 1 := by
        intro x
        rcases lt_trichotomy x (m i x) with h | h | h
        · simp [h, not_lt.mpr (le_of_lt h)]
        · exact absurd h.symm (hm i x).2
        · simp [h, not_lt.mpr (le_of_lt h)]
      rw [Finset.sum_congr rfl (fun x _ => h1 x)]
      simp
    omega
  refine ⟨?_, ?_⟩
  · calc 2 * (∑ i, (Finset.univ.filter fun x => x < m i x).card)
        = ∑ i, 2 * (Finset.univ.filter fun x => x < m i x).card :=
          Finset.mul_sum _ _ _
      _ = ∑ _i : Fin (N - 1), N := Finset.sum_congr rfl (fun i _ => hrow i)
      _ = (N - 1) * N := by simp
  · intro i j _hij
    constructor
    · intro hcol x y
      classical
      have hinv : ∀ (k : Fin (N - 1)) (z : Fin N),
          decide (Relation.ReflTransGen (fun u v => v = m i u ∨ v = m j u) x (m k z))
            = decide (Relation.ReflTransGen (fun u v => v = m i u ∨ v = m j u) x z)
          ∨ k ≠ i ∧ k ≠ j := by
        intro k z
        by_cases hk : k = i ∨ k = j
        · left
          rw [decide_eq_decide]
          constructor
          · intro h
            apply Relation.ReflTransGen.tail h
            rcases hk with rfl | rfl
            · exact Or.inl (hm k z).1.symm
            · exact Or.inr (hm k z).1.symm
          · intro h
            apply Relation.ReflTransGen.tail h
            rcases hk with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
        · right
          push_neg at hk
          exact hk
      have hi : ∀ z, decide (Relation.ReflTransGen
            (fun u v => v = m i u ∨ v = m j u) x (m i z))
          = decide (Relation.ReflTransGen (fun u v => v = m i u ∨ v = m j u) x z) := by
        intro z
        rcases hinv i z with h | h
        · exact h
        · exact absurd rfl h.1
      have hj : ∀ z, decide (Relation.ReflTransGen
            (fun u v => v = m i u ∨ v = m j u) x (m j z))
          = decide (Relation.ReflTransGen (fun u v => v = m i u ∨ v = m j u) x z) := by
        intro z
        rcases hinv j z with h | h
        · exact h
        · exact absurd rfl h.2
      have hxy := hcol (fun z => decide (Relation.ReflTransGen
        (fun u v => v = m i u ∨ v = m j u) x z)) hi hj x y
      simp only [Relation.ReflTransGen.refl, decide_true] at hxy
      exact of_decide_eq_true hxy.symm
    · intro hreach c hi hj x y
      have hxy := hreach x y
      induction hxy with
      | refl => rfl
      | tail _ hstep ih =>
          rcases hstep with rfl | rfl
          · rw [hi, ih]
          · rw [hj, ih]
