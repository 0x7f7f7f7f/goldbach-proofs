import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

theorem Conjectures.Liuxiv.BlockTorusNormalizer : (∀ (K I B : Type) [Field K] [Infinite K] [Fintype I] [DecidableEq I]
  (b : I → B), Function.Surjective b →
  ∀ g : Matrix.GeneralLinearGroup I K,
    let d := fun t : B → Kˣ => Matrix.diagonal (fun i => (t (b i)).val)
    (∀ t, ∃ s, g.val * d t = d s * g.val) ↔
      ∃ σ : Equiv.Perm B, ∀ i j, g.val i j ≠ 0 → b i = σ (b j)) := by
  classical
  intro K I B _ _ _ _ b hb g d
  constructor
  · intro h
    have hrow (i : I) : ∃ j, g.val i j ≠ 0 := by
      by_contra! hn
      have hh := congrArg (fun M : Matrix I I K => M i i) g.val_inv
      simp [Matrix.mul_apply, hn] at hh
    have hcol (j : I) : ∃ i, g.val i j ≠ 0 := by
      by_contra! hn
      have hh := congrArg (fun M : Matrix I I K => M j j) g.inv_val
      simp [Matrix.mul_apply, hn] at hh
    choose a ha using fun x => hb x
    choose q hq using hrow
    let F := fun x => b (q (a x))
    have hf (i j : I) (hij : g.val i j ≠ 0) : F (b i) = b j := by
      by_contra hne
      obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      let t := fun x : B => if x = b j then Units.mk0 u hu.1 else 1
      obtain ⟨s,hs⟩ := h t
      have he (l r : I) (hl : g.val l r ≠ 0) : (t (b r)).val = (s (b l)).val := by
        have ht := congrArg (fun M : Matrix I I K => M l r) hs
        dsimp only [d] at ht
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (g.val l r)] at ht
        exact mul_left_cancel₀ hl ht
      have hm := he (a (b i)) _ (hq _)
      rw [ha] at hm
      have hx : (t (b j)).val = (t (F (b i))).val := (he i j hij).trans hm.symm
      exact hu.2 (by simpa [t, hne] using hx)
    have hs : Function.Surjective F := by
      intro x
      obtain ⟨j,rfl⟩ := hb x
      obtain ⟨i,hi⟩ := hcol j
      exact ⟨b i, hf i j hi⟩
    let _ : Finite B := Finite.of_surjective _ hb
    let e := Equiv.ofBijective F ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
    exact ⟨e.symm, fun i j hij => e.eq_symm_apply.mpr (hf i j hij)⟩
  · rintro ⟨σ,hσ⟩ t
    refine ⟨fun x => t (σ.symm x), ?_⟩
    ext i j
    dsimp only [d]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : g.val i j = 0
    · rw [h, zero_mul, mul_zero]
    · rw [hσ i j h, σ.symm_apply_apply, mul_comm]
