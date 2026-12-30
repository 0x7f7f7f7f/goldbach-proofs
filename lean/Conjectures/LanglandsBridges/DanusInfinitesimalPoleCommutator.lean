import Mathlib

theorem Conjectures.LanglandsBridges.DanusInfinitesimalPoleCommutator : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I]
      (a b : R) (X Y : Matrix I I R), a^2 = 0 → b^2 = 0 →
      let U := fun (s : R) (Z : Matrix I I R) => 1 + s • Z
      U a X * U b Y * U (-a) X * U (-b) Y = U (a*b) (X*Y - Y*X) ∧
        (Commute (U a X) (U b Y) ↔ ((a*b) • (X*Y - Y*X) = 0)) ∧
        (∀ Z, U a X * U a Z = U a (X+Z))) := by
  intro R I _ _ _ a b X Y ha hb U
  have hPP : ∀ Z M : Matrix I I R, (a • Z) * M * (a • X) = 0 := by
    intro Z M
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ha, zero_smul]
  have hQQ : ∀ Z M : Matrix I I R, (b • Z) * M * (b • Y) = 0 := by
    intro Z M
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hb, zero_smul]
  have hpq : (a*b) • (X*Y - Y*X) = (a • X) * (b • Y) - (b • Y) * (a • X) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm b a]
  refine ⟨?_, ?_, ?_⟩
  · change (1 + a • X) * (1 + b • Y) * (1 + (-a) • X) * (1 + (-b) • Y) = 1 + (a*b) • (X*Y - Y*X)
    rw [hpq, neg_smul, neg_smul]
    have h1 := hPP X 1
    have h2 := hQQ Y 1
    have h3 := hPP X (b • Y)
    have h4 := hQQ Y (a • X)
    rw [mul_one] at h1 h2
    generalize a • X = P at *
    generalize b • Y = Q at *
    have e : (1 + P) * (1 + Q) * (1 + -P) * (1 + -Q) = 1 + (P*Q - Q*P) - P*P - Q*Q + (P*P)*Q + Q*P*Q
        - P*Q*P - P*(Q*Q) + (P*Q*P)*Q := by noncomm_ring
    rw [e, h1, h2, h3, h4]
    simp
  · change (1 + a • X) * (1 + b • Y) = (1 + b • Y) * (1 + a • X) ↔ _
    rw [hpq]
    generalize a • X = P
    generalize b • Y = Q
    have e : (1 + P) * (1 + Q) - (1 + Q) * (1 + P) = P*Q - Q*P := by noncomm_ring
    rw [← e, sub_eq_zero]
  · intro Z
    change (1 + a • X) * (1 + a • Z) = 1 + a • (X + Z)
    have h1 : (a • X) * (a • Z) = 0 := by rw [smul_mul_smul_comm, ← sq, ha, zero_smul]
    rw [add_mul, mul_add, mul_add, h1, one_mul, one_mul, mul_one, smul_add, add_zero]
    abel
