import Mathlib

theorem Conjectures.LanglandsBridges.V210Part4RegularFunctionalTriangularity : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n : ℕ)
      (φ : Matrix (Fin n) (Fin n) k →ₗ[k] k)
      (g : (Matrix (Fin n) (Fin n) k)ˣ),
      let upper := fun A : Matrix (Fin n) (Fin n) k => ∀ i j, j < i → A i j = 0
      (∀ A, upper A → φ A = 0) →
      (∀ i j : Fin n, i.val = j.val + 1 → φ (Matrix.single i j 1) ≠ 0) →
      (∀ A, upper A → φ (g.val * A * g.inv) = 0) →
      upper g.val) := by
  classical
  intro k _ n φ g upper hφ hreg hg
  intro i j
  induction j using WellFoundedLT.induction generalizing i with
  | ind j ih =>
    intro hji
    by_contra hn
    let T := Finset.univ.filter (fun r => g.val r j ≠ 0)
    have hi : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    let a := T.max' ⟨i,hi⟩
    have ia : i ≤ a := Finset.le_max' _ _ hi
    have ha : g.val a j ≠ 0 := (Finset.mem_filter.mp (T.max'_mem ⟨i,hi⟩)).2
    let p : Fin n := ⟨a.val-1,by omega⟩
    have ap : a.val = p.val + 1 := by dsimp [p];omega
    have hp : upper (Matrix.single j p 1 * g.val) := by
      intro b c hc
      by_cases hb : b = j
      · subst b
        simp [Matrix.mul_apply,Matrix.single_apply,ih c hc p (by omega)]
      · simp [Matrix.mul_apply,Matrix.single_apply,Ne.symm hb]
    have z := hg _ hp
    rw [mul_assoc, mul_assoc, g.val_inv, mul_one] at z
    have h : upper (g.val * Matrix.single j p 1 - g.val a j • Matrix.single a p 1) := by
      intro b c hc
      by_cases he : c = p
      · subst c
        by_cases hba : b = a
        · subst b; simp [Matrix.mul_apply, Matrix.single_apply]
        have hz : g.val b j = 0 := by
          by_contra hh
          have le : b ≤ a := Finset.le_max' T b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
          omega
        simp [Matrix.mul_apply,Matrix.single_apply,hz,Ne.symm hba]
      · simp [Matrix.mul_apply,Matrix.single_apply,Ne.symm he]
    have h0 := hφ _ h
    rw [map_sub,z,map_smul,smul_eq_mul,zero_sub,neg_eq_zero] at h0
    exact mul_ne_zero ha (hreg _ _ ap) h0
