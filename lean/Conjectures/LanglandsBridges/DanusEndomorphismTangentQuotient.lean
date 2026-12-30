import Mathlib

theorem Conjectures.LanglandsBridges.DanusEndomorphismTangentQuotient : (by
  classical
  exact
    ∀ (k : Type) [Field k],
      let V := Matrix (Fin 2) (Fin 2) k
      let L := LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
      let q := fun A : V => A 1
      ∃ e : L ≃ₗ[k] (k × (Fin 2 → k)),
        (∀ A, e A = (A.val 0 1, q A.val)) ∧
        ∀ a, (e.symm (a,0)).val = !![0,a;0,0]) := by
  classical
  intro k _ V L q
  let inv : (k × (Fin 2 → k)) → L := fun p =>
    ⟨!![-p.2 1, p.1; p.2 0, p.2 1], by
      change Matrix.trace !![-p.2 1, p.1; p.2 0, p.2 1] = (0 : k)
      simp [Matrix.trace, Fin.sum_univ_two]⟩
  let e : L ≃ₗ[k] (k × (Fin 2 → k)) :=
    { toFun := fun A => (A.val 0 1, A.val 1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      invFun := inv
      left_inv := by
        intro A
        have h : Matrix.trace A.val = 0 := A.property
        have hz : A.val 0 0 + A.val 1 1 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using h
        apply Subtype.ext
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j
        · exact (eq_neg_of_add_eq_zero_left hz).symm
        · rfl
        · rfl
        · rfl
      right_inv := by
        intro p
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> rfl }
  refine ⟨e, fun A => rfl, ?_⟩
  intro a
  change !![-(0 : k), a; 0, 0] = _
  rw [neg_zero]
