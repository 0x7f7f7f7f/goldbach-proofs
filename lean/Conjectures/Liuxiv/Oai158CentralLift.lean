import Mathlib

theorem Conjectures.Liuxiv.Oai158CentralLift : (∀ (K : Type) [Field K] (r n : ℕ) (U : Matrix (Fin r) (Fin n) ℤ), let u := U.map (Int.castRingHom K); u.rank = r → Submodule.span K {x : Fin n → K | ∃ z : Fin n → ℤ, U.mulVec z = 0 ∧ x = fun i => (z i : K)} = LinearMap.ker u.mulVecLin) := by
  intro K _ r n U u hr
  classical
  let f := Int.castRingHom K
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    change (U.map f).mulVec (f ∘ z) i = 0
    rw [← f.map_mulVec, hz]
    exact map_zero f
  obtain ⟨ι, a, ha, span, ind⟩ := exists_linearIndependent' K u.col
  let _ : Fintype ι := Fintype.ofInjective a ha
  have hc : Fintype.card ι = r := by
    rw [← finrank_span_eq_card ind, span, ← Matrix.rank_eq_finrank_span_cols, hr]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let P := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix (Equiv.refl _) (a ∘ e)
  let D := U * P
  have hd : f D.det ≠ 0 := by
    rw [f.map_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
    dsimp only [D, P]
    rw [Matrix.mul_submatrix_one]
    exact ind.comp e e.injective
  let L := P * D.adjugate
  let Q := D.det • (1 : Matrix (Fin n) (Fin n) ℤ) - L * U
  have hz : U * Q = 0 := by
    have hL : U * L = D.det • (1 : Matrix (Fin r) (Fin r) ℤ) := by
      unfold L
      rw [← Matrix.mul_assoc]
      exact Matrix.mul_adjugate D
    unfold Q
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hL,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hm : (Q.map f) = f D.det • (1 : Matrix (Fin n) (Fin n) K) - (L.map f) * u := by
    unfold Q
    rw [Matrix.map_sub f (map_sub f), Matrix.map_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hx' : x ∈ LinearMap.range (Q.map f).mulVecLin := by
    refine ⟨(f D.det)⁻¹ • x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hm, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero, inv_smul_smul₀ hd]
  rw [Matrix.range_mulVecLin] at hx'
  refine Submodule.span_mono ?_ hx'
  rintro _ ⟨i, rfl⟩
  refine ⟨Q.col i, ?_, rfl⟩
  rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
