import Mathlib

theorem Conjectures.LanglandsBridges.DanusProjectorUnitRecovery : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      (P : Matrix I I k) (G : Type) [Group G] (ρ : G →* (Matrix I I k)ˣ),
      P ≠ 0 → P*P = P → (∀ g, Commute P (ρ g).val) →
      ∃ f : Matrix I I k →ₗ[k] k,
        f P = 1 ∧ (∀ X, f (P*X*P) = f X) ∧
        (∀ g X, f ((ρ g).val * X * (ρ g)⁻¹.val) = f X)) := by
  intro k I _ _ _ _ P G _ ρ h0 hp hc
  have hid : IsIdempotentElem (Matrix.toLin' P) := by
    change (Matrix.toLin' P).comp (Matrix.toLin' P) = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, hp]
  have ht : P.trace ≠ 0 := by
    intro h
    rw [← Matrix.trace_toLin'_eq] at h
    have hz := LinearMap.IsIdempotentElem.trace_eq_zero_iff hid |>.mp h
    exact h0 (Matrix.toLin'.injective (hz.trans (map_zero Matrix.toLin').symm))
  let f : Matrix I I k →ₗ[k] k :=
    { toFun := fun X => P.trace⁻¹ * Matrix.trace (P * X)
      map_add' := by
        intro X Y
        rw [mul_add, Matrix.trace_add, mul_add]
      map_smul' := by
        intro a X
        simp only [RingHom.id_apply, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
        rw [mul_left_comm] }
  refine ⟨f, ?_, ?_, ?_⟩
  · change P.trace⁻¹ * Matrix.trace (P * P) = 1
    rw [hp, inv_mul_cancel₀ ht]
  · intro X
    change P.trace⁻¹ * Matrix.trace (P * (P*X*P)) = P.trace⁻¹ * Matrix.trace (P * X)
    rw [← mul_assoc, ← mul_assoc, hp, Matrix.trace_mul_cycle, hp]
  · intro g X
    change P.trace⁻¹ * Matrix.trace (P * ((ρ g).val * X * (ρ g)⁻¹.val)) =
      P.trace⁻¹ * Matrix.trace (P * X)
    rw [← mul_assoc, ← mul_assoc, (hc g).eq, mul_assoc (ρ g).val P X,
      Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
