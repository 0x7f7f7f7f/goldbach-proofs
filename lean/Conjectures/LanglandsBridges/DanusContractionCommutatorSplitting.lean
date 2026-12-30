import Mathlib

theorem Conjectures.LanglandsBridges.DanusContractionCommutatorSplitting : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n m r : ℕ)
      (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin r) (Fin m) ℚ)
      (p h : ℕ), h < p →
      B.transpose * B - A * A.transpose =
        ((h : ℚ) - p) • (1 : Matrix (Fin m) (Fin m) ℚ) →
      (∃ D : Matrix (Fin m) (Fin n) ℚ, D * A.transpose = 1) ∧
      Function.Injective ((A.transpose.map (algebraMap ℚ k)).mulVec)) := by
  intro k _ _ n m r A B p h hp he
  have hc : 0 < (p : ℚ) - h := sub_pos.mpr (by exact_mod_cast hp)
  have hd : (A * A.transpose).PosDef := by
    have eq : A * A.transpose = ((p : ℚ) - h) • (1 : Matrix (Fin m) (Fin m) ℚ) + B.transpose * B := by
      rw [← neg_sub (h : ℚ) p, neg_smul, ← he]
      abel
    rw [eq]
    apply (Matrix.PosDef.one.smul hc).add_posSemidef
    simpa using Matrix.posSemidef_conjTranspose_mul_self B
  let D := (A * A.transpose)⁻¹ * A
  have hD : D * A.transpose = 1 := by
    unfold D
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hd.isUnit.map Matrix.detMonoidHom)]
  refine ⟨⟨D,hD⟩, ?_⟩
  have hm := congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M.map (algebraMap ℚ k)) hD
  simp only [Matrix.map_mul] at hm
  have ho : (1 : Matrix (Fin m) (Fin m) ℚ).map (algebraMap ℚ k) = 1 := by ext i j; simp [Matrix.one_apply, apply_ite]
  rw [ho] at hm
  intro x y hxy
  have hh := congrArg (D.map (algebraMap ℚ k)).mulVec hxy
  simpa only [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec] using hh
