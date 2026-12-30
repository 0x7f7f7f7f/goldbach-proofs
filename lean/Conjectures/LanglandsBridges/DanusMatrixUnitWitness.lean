import Mathlib

theorem Conjectures.LanglandsBridges.DanusMatrixUnitWitness : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I]
      (d : ℕ) (e : Fin d ↪ I × I) (o : I), 0 < d →
      let E := fun i j => Matrix.single i j (1 : k)
      let term := fun σ : Equiv.Perm (Fin d) =>
        ((List.finRange d).map (fun i =>
          E o (e i).1 * E (e (σ i)).1 (e (σ i)).2 * E (e i).2 o)).prod
      (∀ σ, term σ = if σ = 1 then E o o else 0) ∧
      (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) • term σ) = E o o) := by
  classical
  intro k I _ _ _ d e o hd E term
  have hp (m : ℕ) : (E o o)^(m+1) = E o o := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      simp [E]
  have ht (σ : Equiv.Perm (Fin d)) : term σ = if σ = 1 then E o o else 0 := by
    by_cases h : σ = 1
    · rw [if_pos h]
      dsimp only [term]
      rw [List.prod_eq_pow_length _ (E o o)]
      · rw [List.length_map, List.length_finRange, ← Nat.sub_add_cancel hd]
        exact hp _
      · intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        simp [h, E]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! hf
        exact h (Equiv.ext hf)
      have hz : E o (e i).1 * E (e (σ i)).1 (e (σ i)).2 * E (e i).2 o = 0 := by
        have hne : ¬ ((e (σ i)).1 = (e i).1 ∧ (e (σ i)).2 = (e i).2) :=
          fun he => hi (e.injective (Prod.ext he.1 he.2))
        dsimp only [E]
        rw [Matrix.single_mul_mul_single, Matrix.single_apply_of_ne _ _ _ _ _ hne]
        simp
      obtain ⟨a, b, hab⟩ := List.mem_iff_append.mp (List.mem_finRange i)
      dsimp only [term]
      rw [hab, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hz,
        zero_mul, mul_zero]
  refine ⟨ht, ?_⟩
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp [ht]
  · intro σ h
    simp [ht, h]
