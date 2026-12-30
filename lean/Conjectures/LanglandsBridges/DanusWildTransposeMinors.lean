import Mathlib

theorem Conjectures.LanglandsBridges.DanusWildTransposeMinors : (by
  classical
  exact
    ∀ (R I J : Type) [CommRing R] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : Matrix J I R)
      (P : Matrix I I R) (Q : Matrix J J R),
      IsUnit P → IsUnit Q →
      let minors := fun {M N : Type} (B : Matrix M N R) (r : ℕ) =>
        Ideal.span {x : R | ∃ (f : Fin r → M) (g : Fin r → N), x = (B.submatrix f g).det}
      ∀ r, minors (P * A.transpose * Q) r = minors A r) := by
  intro R I J _ _ _ _ _ A P Q hP hQ
  have hmul : ∀ (M N K : Type) [Fintype N] (B : Matrix M N R) (C : Matrix N K R) (r : ℕ),
      Ideal.span {x : R | ∃ (f : Fin r → M) (g : Fin r → K), x = ((B*C).submatrix f g).det} ≤
      Ideal.span {x : R | ∃ (f : Fin r → N) (g : Fin r → K), x = (C.submatrix f g).det} := by
    intro M N K _ B C r
    rw [Ideal.span_le]
    rintro _ ⟨f, g, rfl⟩
    have h : ((B*C).submatrix f g).det =
        ∑ p : Fin r → N, (∏ i, B (f i) (p i)) * (C.submatrix p g).det := by
      have e : (B*C).submatrix f g = fun i => ∑ l, B (f i) l • (fun j => C l (g j)) := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [e]
      change (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R).toMultilinearMap
        (fun i => ∑ l, B (f i) l • (fun j => C l (g j))) = _
      rw [MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MultilinearMap.map_smul_univ, smul_eq_mul]
      rfl
    rw [SetLike.mem_coe, h]
    exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, g, rfl⟩)
  have htr : ∀ (M N : Type) (B : Matrix M N R) (r : ℕ),
      Ideal.span {x : R | ∃ (f : Fin r → N) (g : Fin r → M), x = (B.transpose.submatrix f g).det} =
      Ideal.span {x : R | ∃ (f : Fin r → M) (g : Fin r → N), x = (B.submatrix f g).det} := by
    intro M N B r
    congr 1
    ext x
    constructor
    · rintro ⟨f, g, rfl⟩
      exact ⟨g, f, Matrix.det_transpose (B.submatrix g f)⟩
    · rintro ⟨f, g, rfl⟩
      exact ⟨g, f, (Matrix.det_transpose (B.submatrix f g)).symm⟩
  have hmulr : ∀ (M N K : Type) [Fintype N] (B : Matrix M N R) (C : Matrix N K R) (r : ℕ),
      Ideal.span {x : R | ∃ (f : Fin r → M) (g : Fin r → K), x = ((B*C).submatrix f g).det} ≤
      Ideal.span {x : R | ∃ (f : Fin r → M) (g : Fin r → N), x = (B.submatrix f g).det} := by
    intro M N K _ B C r
    rw [← htr M K (B*C) r, ← htr M N B r, Matrix.transpose_mul]
    exact hmul K N M C.transpose B.transpose r
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hQ
  intro minors r
  have h1 : Ideal.span {x : R | ∃ (f : Fin r → I) (g : Fin r → J),
      x = (((u : Matrix I I R) * A.transpose * (v : Matrix J J R)).submatrix f g).det} =
      Ideal.span {x : R | ∃ (f : Fin r → J) (g : Fin r → I), x = (A.submatrix f g).det} := by
    apply le_antisymm
    · refine (hmulr I J J _ _ r).trans ((hmul I I J _ _ r).trans ?_)
      exact (htr J I A r).le
    · rw [← htr J I A r]
      have e : A.transpose = ((u⁻¹ : (Matrix I I R)ˣ) : Matrix I I R) *
          ((u : Matrix I I R) * A.transpose * (v : Matrix J J R)) * ((v⁻¹ : (Matrix J J R)ˣ) : Matrix J J R) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
          Units.mul_inv, Matrix.mul_one]
      conv_lhs => rw [e]
      exact (hmulr I J J _ _ r).trans (hmul I I J _ _ r)
  exact h1
