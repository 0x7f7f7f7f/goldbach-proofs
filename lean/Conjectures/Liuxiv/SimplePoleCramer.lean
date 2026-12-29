import Mathlib

theorem Conjectures.Liuxiv.SimplePoleCramer : (∀ (K I : Type) [Field K] [Fintype I] [DecidableEq I]
  (M : Matrix I I (Polynomial K)) (v : I → Polynomial K) (d : Polynomial K),
  M.det = Polynomial.X * d → d.eval 0 ≠ 0 →
  let A := M.map (Polynomial.eval 0)
  let r := fun i => (M.adjugate.mulVec v i).eval 0 / d.eval 0
  A.mulVec r = 0 ∧
    (r = 0 ↔ ∃ b : I → K, A.mulVec b = fun i => (v i).eval 0)) := by
  intro K I _ _ _ M v d hdet hd0 A r
  have hev : ∀ (N : Matrix I I (Polynomial K)) (u : I → Polynomial K) (i : I),
      (N.mulVec u i).eval 0 = (N.map (Polynomial.eval 0)).mulVec (fun j => (u j).eval 0) i := by
    intro N u i
    have h := RingHom.map_mulVec (Polynomial.evalRingHom (0 : K)) N u i
    rw [Polynomial.coe_evalRingHom] at h
    exact h
  have hMadj : M.mulVec (M.adjugate.mulVec v) = (Polynomial.X * d) • v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · funext i
    have h1 : r = (d.eval 0)⁻¹ • fun j => (M.adjugate.mulVec v j).eval 0 := by
      funext j
      simp only [r, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    have h2 : A.mulVec (fun j => (M.adjugate.mulVec v j).eval 0) i = 0 := by
      rw [show A = M.map (Polynomial.eval 0) from rfl, ← hev, hMadj]
      simp
    rw [h1, Matrix.mulVec_smul, Pi.smul_apply, h2]
    simp
  · constructor
    · intro hr
      have hw0 : ∀ i, (M.adjugate.mulVec v i).eval 0 = 0 := by
        intro i
        have h := congrFun hr i
        simp only [r, Pi.zero_apply, div_eq_zero_iff] at h
        exact h.resolve_right hd0
      have hdvd : ∀ i, Polynomial.X ∣ M.adjugate.mulVec v i := by
        intro i
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        exact hw0 i
      choose w' hw' using hdvd
      have hw : M.adjugate.mulVec v = (Polynomial.X : Polynomial K) • w' := by
        funext i
        rw [hw' i, Pi.smul_apply, smul_eq_mul]
      have h3 : M.mulVec w' = d • v := by
        have h4 := hMadj
        rw [hw, Matrix.mulVec_smul, mul_smul] at h4
        funext i
        have h5 := congrFun h4 i
        simp only [Pi.smul_apply, smul_eq_mul] at h5
        exact mul_left_cancel₀ Polynomial.X_ne_zero h5
      refine ⟨(d.eval 0)⁻¹ • fun j => (w' j).eval 0, ?_⟩
      funext i
      rw [Matrix.mulVec_smul, Pi.smul_apply]
      have h6 : A.mulVec (fun j => (w' j).eval 0) i = d.eval 0 * (v i).eval 0 := by
        rw [show A = M.map (Polynomial.eval 0) from rfl, ← hev, h3]
        simp
      rw [h6, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    · rintro ⟨b, hb⟩
      have h7 : M.adjugate.map (Polynomial.eval 0) * A = 0 := by
        show M.adjugate.map (Polynomial.eval 0) * M.map (Polynomial.eval 0) = 0
        rw [← Polynomial.coe_evalRingHom, ← Matrix.map_mul, Matrix.adjugate_mul, hdet]
        ext j l
        simp
      have h8 : (M.adjugate.map (Polynomial.eval 0)).mulVec (A.mulVec b) = 0 := by
        rw [Matrix.mulVec_mulVec, h7, Matrix.zero_mulVec]
      rw [hb] at h8
      funext i
      simp only [r, Pi.zero_apply]
      rw [hev, h8]
      simp
