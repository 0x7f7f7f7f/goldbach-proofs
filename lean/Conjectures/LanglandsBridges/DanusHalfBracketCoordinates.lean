import Mathlib

theorem Conjectures.LanglandsBridges.DanusHalfBracketCoordinates : (by
  classical
  exact
    ∀ (k V Z : Type) [Field k] [CharP k 3] [AddCommGroup V] [Module k V]
      [AddCommGroup Z] [Module k Z] (b : V →ₗ[k] V →ₗ[k] Z),
      let m := fun x y : V × Z => (x.1+y.1, x.2+y.2+b x.1 y.1)
      let h := fun x y : V × Z =>
        (x.1+y.1, x.2+y.2+(2 : k)⁻¹ • (b x.1 y.1 - b y.1 x.1))
      ∃ e : (V × Z) ≃ (V × Z),
        (∀ x, e x = (x.1, x.2-(2 : k)⁻¹ • b x.1 x.1)) ∧
        (∀ x y, e (m x y) = h (e x) (e y)) ∧ (∀ x, h x (-x) = 0)) := by
  intro k V Z _ _ _ _ _ _ b m h
  have h2 : (2 : k) ≠ 0 := by
    intro hzero
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp hzero
    norm_num at hdvd
  let c : k := (2 : k)⁻¹
  have h2c : (2 : k) * c = 1 := by
    dsimp only [c]
    exact mul_inv_cancel₀ h2
  let e : (V × Z) ≃ (V × Z) :=
    { toFun := fun x => (x.1, x.2 - c • b x.1 x.1)
      invFun := fun y => (y.1, y.2 + c • b y.1 y.1)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x y
    have hdiag : b (x.1 + y.1) (x.1 + y.1)
        = b x.1 x.1 + b x.1 y.1 + b y.1 x.1 + b y.1 y.1 := by
      simp [map_add]
      abel
    have hPP : c • b x.1 y.1 + c • b x.1 y.1 = b x.1 y.1 := by
      calc c • b x.1 y.1 + c • b x.1 y.1
          = (2 : k) • (c • b x.1 y.1) := by rw [two_smul]
        _ = ((2 : k) * c) • b x.1 y.1 := by rw [smul_smul]
        _ = b x.1 y.1 := by rw [h2c, one_smul]
    have hmain :
        x.2 + y.2 + b x.1 y.1 - c • b (x.1 + y.1) (x.1 + y.1)
          = (x.2 - c • b x.1 x.1) + (y.2 - c • b y.1 y.1)
            + c • (b x.1 y.1 - b y.1 x.1) := by
      rw [hdiag, smul_sub]
      simp only [smul_add]
      set B := c • b x.1 y.1 with hB
      have hBB : b x.1 y.1 = B + B := hPP.symm
      rw [hBB]
      abel
    apply Prod.ext
    · rfl
    · simpa only [e, Equiv.coe_fn_mk, m, h] using hmain
  · intro x
    simp only [h]
    apply Prod.ext
    · simp
    · simp [map_neg]
