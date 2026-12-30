import Mathlib

theorem Conjectures.LanglandsBridges.V2DenseConstituentDeterminant : (by
  classical
  exact
    ∀ (k Γ J I : Type) [Field k] [Group Γ] [Group J] (σ : Γ →* J)
      (x : J → I → k) (n m : ℕ) (A : J →* Matrix (Fin n) (Fin n) k)
      (t : Γ →* Matrix (Fin m) (Fin m) k)
      (p : Matrix (Fin m) (Fin n) k) (i : Matrix (Fin n) (Fin m) k)
      (H : Subgroup J) [H.Normal] [H.FiniteIndex],
      (∀ f : MvPolynomial I k, (∀ g, MvPolynomial.eval (x (σ g)) f = 0) →
        ∀ a, MvPolynomial.eval (x a) f = 0) →
      (∀ u v, ∃ f : MvPolynomial I k, ∀ a, A a u v = MvPolynomial.eval (x a) f) →
      (∀ g, p * A (σ g) * i = t g) →
      H ≤ Subgroup.closure {c | ∃ a ∈ H, ∃ b ∈ H, c = a*b*a⁻¹*b⁻¹} →
      (∃ T : J →* Matrix (Fin m) (Fin m) k, (∀ a, T a = p * A a * i) ∧ T.comp σ = t) ∧
      ∀ g, (t g).det ^ H.index = 1) := by
  classical
  intro k Γ J I _ _ _ σ x n m A t p i H _ _ hd hA hp hH
  choose f hf using hA
  have key : ∀ (M : Matrix (Fin m) (Fin n) k) (N : Matrix (Fin n) (Fin m) k),
      (∀ g, M * A (σ g) * N = 0) → ∀ a, M * A a * N = 0 := by
    intro M N h a
    let M' : Matrix (Fin m) (Fin n) (MvPolynomial I k) := fun u v => MvPolynomial.C (M u v)
    let N' : Matrix (Fin n) (Fin m) (MvPolynomial I k) := fun u v => MvPolynomial.C (N u v)
    let f' : Matrix (Fin n) (Fin n) (MvPolynomial I k) := f
    let F : Matrix (Fin m) (Fin m) (MvPolynomial I k) := M' * f' * N'
    have hF : ∀ a u v, MvPolynomial.eval (x a) (F u v) = (M * A a * N) u v := by
      intro a u v
      have h1 : F.map (MvPolynomial.eval (x a)) = M * A a * N := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 1
        · congr 1
          · exact Matrix.ext fun u v => MvPolynomial.eval_C _
          · exact Matrix.ext fun u v => (hf u v a).symm
        · exact Matrix.ext fun u v => MvPolynomial.eval_C _
      exact congrFun (congrFun h1 u) v
    refine Matrix.ext fun u v => ?_
    rw [← hF]
    refine hd (F u v) (fun g => ?_) a
    rw [hF, h g]
    rfl
  have h1 : ∀ a g, p * A (a * σ g) * i = p * A a * i * t g := by
    intro a g
    have e : ∀ a, p * A a * (A (σ g) * i - i * t g) = p * A (a * σ g) * i - p * A a * i * t g := by
      intro a
      rw [Matrix.mul_sub, map_mul]
      simp only [Matrix.mul_assoc]
    have h := key p (A (σ g) * i - i * t g) (fun h => by
      rw [e, ← map_mul, hp, hp, map_mul, sub_self]) a
    rw [e] at h
    exact sub_eq_zero.1 h
  have h2 : ∀ a b, p * A (a * b) * i = p * A a * i * (p * A b * i) := by
    intro a b
    have e : ∀ b, (p * A a - p * A a * i * p) * A b * i = p * A (a * b) * i - p * A a * i * (p * A b * i) := by
      intro b
      rw [Matrix.sub_mul, Matrix.sub_mul, map_mul]
      simp only [Matrix.mul_assoc]
    have h := key (p * A a - p * A a * i * p) i (fun g => by
      rw [e, h1, hp, sub_self]) b
    rw [e] at h
    exact sub_eq_zero.1 h
  let T : J →* Matrix (Fin m) (Fin m) k :=
    { toFun := fun a => p * A a * i
      map_one' := by rw [← map_one σ, hp, map_one]
      map_mul' := h2 }
  have hT : ∀ g, T (σ g) = t g := hp
  refine ⟨⟨T, fun _ => rfl, MonoidHom.ext hT⟩, fun g => ?_⟩
  let D : J →* k := Matrix.detMonoidHom.comp T
  have hker : H ≤ D.ker := by
    refine hH.trans ((Subgroup.closure_le _).2 ?_)
    rintro _ ⟨a, _, b, _, rfl⟩
    change D _ = 1
    have ha : D a * D a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hb : D b * D b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [map_mul, map_mul, map_mul]
    linear_combination (D b * D b⁻¹) * ha + hb
  have h := hker (H.pow_index_mem (σ g))
  rw [MonoidHom.mem_ker, map_pow] at h
  rw [← hT]
  exact h
