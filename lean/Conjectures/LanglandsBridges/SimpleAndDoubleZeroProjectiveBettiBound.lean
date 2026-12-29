import Mathlib

theorem Conjectures.LanglandsBridges.SimpleAndDoubleZeroProjectiveBettiBound : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E]
      (B H A N P₁ P P₂ : Type)
      [AddCommGroup B] [Module E B] [FiniteDimensional E B]
      [AddCommGroup H] [Module E H] [FiniteDimensional E H]
      [AddCommGroup A] [Module E A] [FiniteDimensional E A]
      [AddCommGroup N] [Module E N] [FiniteDimensional E N]
      [AddCommGroup P₁] [Module E P₁] [FiniteDimensional E P₁]
      [AddCommGroup P] [Module E P] [FiniteDimensional E P]
      [AddCommGroup P₂] [Module E P₂] [FiniteDimensional E P₂],
      let cycle := fun {X Y Z : Type} [AddCommGroup X] [Module E X]
        [AddCommGroup Y] [Module E Y] [AddCommGroup Z] [Module E Z]
        (f : X →ₗ[E] Y) (g : Y →ₗ[E] Z) (h : Z →ₗ[E] X) =>
        LinearMap.range f = LinearMap.ker g ∧
        LinearMap.range g = LinearMap.ker h ∧
        LinearMap.range h = LinearMap.ker f
      ∀ (i : B × B →ₗ[E] A) (j : A →ₗ[E] H × H)
        (boundary : H × H →ₗ[E] B × B) (loc : A →ₗ[E] N)
        (r : N →ₗ[E] P) (γ : P →ₗ[E] P) (u : P →ₗ[E] N)
        (f : P₁ →ₗ[E] P) (g : P →ₗ[E] P₂) (δ : P₂ →ₗ[E] P₁),
        cycle i j boundary → Function.Bijective loc →
        cycle r γ u → cycle f g δ →
        let b := Module.finrank E B
        let h := Module.finrank E H
        let z := Module.finrank E P₂ + Module.finrank E P₁
        let loss := Module.finrank E ↥(LinearMap.range γ) +
          2 * Module.finrank E ↥(LinearMap.range δ)
        (|(h : ℤ) - (b : ℤ)| ≤ (z : ℤ)) ∧
        (h ≤ z + b ∧ b ≤ z + h) ∧
        (h = 133 * b → 132 * b ≤ z) ∧
        (max h b + loss ≤ z + min h b)) := by
  intro E _ _ B H A N P₁ P P₂
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro cycle i j boundary loc r γ u f g δ c₁ hl c₂ c₃
  obtain ⟨hij,hjb,hbi⟩ := c₁
  obtain ⟨hrγ,hγu,hur⟩ := c₂
  obtain ⟨hfg,hgδ,hδf⟩ := c₃
  have hloc := (LinearEquiv.ofBijective loc hl).finrank_eq
  have hi := i.finrank_range_add_finrank_ker
  have hj := j.finrank_range_add_finrank_ker
  have hb := boundary.finrank_range_add_finrank_ker
  have hr := r.finrank_range_add_finrank_ker
  have hγ := γ.finrank_range_add_finrank_ker
  have hu := u.finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  have hδ := δ.finrank_range_add_finrank_ker
  rw [← hbi, Module.finrank_prod] at hi
  rw [← hij] at hj
  rw [← hjb, Module.finrank_prod] at hb
  rw [← hur] at hr
  rw [← hrγ] at hγ
  rw [← hγu] at hu
  rw [← hδf] at hf
  rw [← hfg] at hg
  rw [← hgδ] at hδ
  dsimp only
  rw [abs_le]
  omega
