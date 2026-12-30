import Mathlib

theorem Conjectures.LanglandsBridges.DanusMultiplierAffineChart : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I] (M : Matrix I I k) (o : I),
      M.det ≠ 0 →
      let U := fun B : Matrix I I k => {v : I → k // v o = 1 ∧ (B.vecMul v) o ≠ 0}
      ∃ e : U M ≃ U M⁻¹,
        ∀ v i, (e v).val i = M.vecMul v.val i / M.vecMul v.val o) := by
  intro k I _ _ _ M o hM U
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have key : ∀ (A B : Matrix I I k), A * B = 1 → ∀ v : I → k, v o = 1 → A.vecMul v o ≠ 0 →
      ((fun i => A.vecMul v i / A.vecMul v o) o = 1 ∧ B.vecMul (fun i => A.vecMul v i / A.vecMul v o) o ≠ 0) ∧
      ∀ i, B.vecMul (fun i => A.vecMul v i / A.vecMul v o) i / B.vecMul (fun i => A.vecMul v i / A.vecMul v o) o = v i := by
    intro A B hAB v hv hA
    have h1 : ∀ i, B.vecMul (fun i => A.vecMul v i / A.vecMul v o) i = (A.vecMul v o)⁻¹ * v i := by
      intro i
      have h2 : (fun i => A.vecMul v i / A.vecMul v o) = (A.vecMul v o)⁻¹ • A.vecMul v := by
        funext i
        rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [h2, Matrix.smul_vecMul, Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul]
    refine ⟨⟨div_self hA, ?_⟩, fun i => ?_⟩
    · rw [h1, hv, mul_one]
      exact inv_ne_zero hA
    · rw [h1, h1, hv, mul_one, mul_div_cancel_left₀ _ (inv_ne_zero hA)]
  have e1 := Matrix.mul_nonsing_inv M hu
  have e2 := Matrix.nonsing_inv_mul M hu
  exact ⟨{ toFun := fun v => ⟨_, (key M M⁻¹ e1 v.val v.2.1 v.2.2).1⟩
           invFun := fun v => ⟨_, (key M⁻¹ M e2 v.val v.2.1 v.2.2).1⟩
           left_inv := fun v => Subtype.ext (funext (key M M⁻¹ e1 v.val v.2.1 v.2.2).2)
           right_inv := fun v => Subtype.ext (funext (key M⁻¹ M e2 v.val v.2.1 v.2.2).2) }, fun v i => rfl⟩
