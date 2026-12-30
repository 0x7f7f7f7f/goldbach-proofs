import Mathlib

theorem Conjectures.LanglandsBridges.V28Part3OddParabolicLift : (by
  classical
  exact
    ∀ (R I J : Type) [CommRing R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (σ : R ≃+* R) (t : R) (H : Matrix J J R) (A : Matrix I J R),
      Function.Involutive σ → t + σ t = 1 → IsUnit H → (H.map σ).transpose = H →
      let F : Matrix (I ⊕ (J ⊕ I)) (I ⊕ (J ⊕ I)) R :=
        Matrix.fromBlocks 0 (Matrix.fromCols 0 (1 : Matrix I I R))
          (Matrix.fromRows 0 (1 : Matrix I I R)) (Matrix.fromBlocks H 0 0 0)
      let U := fun (B : Matrix J I R) (C : Matrix I I R) =>
        Matrix.fromBlocks (1 : Matrix I I R) (Matrix.fromCols A C)
          (0 : Matrix (J ⊕ I) I R)
          (Matrix.fromBlocks (1 : Matrix J J R) B 0 (1 : Matrix I I R))
      ∃ B : Matrix J I R, ∃ C : Matrix I I R, IsUnit (U B C) ∧
        ((U B C).map σ).transpose * F * U B C = F ∧
        ∀ B' C', Iff (((U B' C').map σ).transpose * F * U B' C' = F)
          (B' = B ∧ ((C'-C).map σ).transpose = -(C'-C))) := by
  classical
  intro R I J _ _ _ _ _ σ t H A hσ ht hH hHs F U
  have st_mul : ∀ {a b c : Type} [Fintype b] (X : Matrix a b R) (Y : Matrix b c R),
      ((X * Y).map σ).transpose = (Y.map σ).transpose * (X.map σ).transpose := by
    intro a b c _ X Y
    rw [Matrix.map_mul, Matrix.transpose_mul]
  have st_st : ∀ {a b : Type} (X : Matrix a b R), (((X.map σ).transpose).map σ).transpose = X := by
    intro a b X; ext i j; exact hσ (X i j)
  have st_neg : ∀ {a b : Type} (X : Matrix a b R), ((-X).map σ).transpose = -(X.map σ).transpose := by
    intro a b X; ext i j; exact map_neg σ (X j i)
  have st_sub : ∀ {a b : Type} (X Y : Matrix a b R), ((X - Y).map σ).transpose = (X.map σ).transpose - (Y.map σ).transpose := by
    intro a b X Y; ext i j; exact map_sub σ (X j i) (Y j i)
  have st_one : ∀ {a : Type} [DecidableEq a], ((1 : Matrix a a R).map σ).transpose = 1 := by
    intro a _
    rw [Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one]
  have hUs : ∀ B C, ((U B C).map σ).transpose = Matrix.fromBlocks (1 : Matrix I I R) (0 : Matrix I (J ⊕ I) R)
      (Matrix.fromRows (A.map σ).transpose (C.map σ).transpose)
      (Matrix.fromBlocks (1 : Matrix J J R) 0 (B.map σ).transpose (1 : Matrix I I R)) := by
    intro B C
    ext (i | i | i) (j | j | j) <;> simp [U, Matrix.one_apply, eq_comm, apply_ite σ]
  have hFU : ∀ B C, F * U B C = Matrix.fromBlocks (0 : Matrix I I R) (Matrix.fromCols 0 (1 : Matrix I I R))
      (Matrix.fromRows 0 (1 : Matrix I I R)) (Matrix.fromBlocks H (H * B) A C) := by
    intro B C
    ext (i | i | i) (j | j | j) <;> simp [F, U, Matrix.mul_apply, Matrix.one_apply]
  have hP : ∀ B C, ((U B C).map σ).transpose * F * U B C
      = Matrix.fromBlocks (0 : Matrix I I R) (Matrix.fromCols 0 (1 : Matrix I I R))
        (Matrix.fromRows 0 (1 : Matrix I I R))
        (Matrix.fromBlocks H ((A.map σ).transpose + H * B) ((B.map σ).transpose * H + A)
          ((C.map σ).transpose + ((B.map σ).transpose * (H * B) + C))) := by
    intro B C
    rw [Matrix.mul_assoc, hFU, hUs, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp [Matrix.fromBlocks_mul_fromRows]
    · ext (i | i) (j | j) <;> simp [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply]
  obtain ⟨Hi, h1, h2⟩ : ∃ Hi : Matrix J J R, H * Hi = 1 ∧ Hi * H = 1 := by
    obtain ⟨u, rfl⟩ := hH
    exact ⟨(u⁻¹).val, u.mul_inv, u.inv_mul⟩
  have hiff : ∀ B C, (((U B C).map σ).transpose * F * U B C = F) ↔
      ((A.map σ).transpose + H * B = 0 ∧ (C.map σ).transpose + ((B.map σ).transpose * (H * B) + C) = 0) := by
    intro B C
    rw [hP]
    constructor
    · intro h
      have h3 := (Matrix.fromBlocks_inj.mp h).2.2.2
      have h4 := Matrix.fromBlocks_inj.mp h3
      exact ⟨h4.2.1, h4.2.2.2⟩
    · rintro ⟨h3, h4⟩
      have h5 : (B.map σ).transpose * H + A = 0 := by
        have h6 : H * B = -(A.map σ).transpose := eq_neg_of_add_eq_zero_right h3
        have h7 := congrArg (fun X : Matrix J I R => (X.map σ).transpose) h6
        simp only [st_mul, st_neg, st_st, hHs] at h7
        rw [h7, neg_add_cancel]
      rw [h3, h4, h5]
  have hU1 : ∀ B C, IsUnit (U B C) := by
    intro B C
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [U, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact isUnit_one
  let B : Matrix J I R := -(Hi * (A.map σ).transpose)
  have hB : (A.map σ).transpose + H * B = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.one_mul, add_neg_cancel]
  let S : Matrix I I R := (B.map σ).transpose * (H * B)
  have hS : (S.map σ).transpose = S := by
    simp only [S, st_mul, st_st, hHs, Matrix.mul_assoc]
  have hC : (((-(t • S)).map σ).transpose) + (S + -(t • S)) = 0 := by
    have h3 : ((t • S).map σ).transpose = σ t • S := by
      conv_rhs => rw [← hS]
      ext i j; exact map_mul σ t (S j i)
    rw [st_neg, h3]
    have h4 : S = t • S + σ t • S := by rw [← add_smul, ht, one_smul]
    nth_rewrite 2 [h4]
    abel
  refine ⟨B, -(t • S), hU1 _ _, (hiff _ _).mpr ⟨hB, hC⟩, fun B' C' => ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : B' = B := by
      have h6 : H * B' = H * B := by
        rw [eq_neg_of_add_eq_zero_right h3, eq_neg_of_add_eq_zero_right hB]
      calc B' = Hi * (H * B') := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
        _ = B := by rw [h6, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    refine ⟨h5, ?_⟩
    rw [h5] at h4
    rw [st_sub]
    have h6 := h4.trans hC.symm
    have h7 : (C'.map σ).transpose - ((-(t • S)).map σ).transpose + (C' - -(t • S)) =
      ((C'.map σ).transpose + (S + C')) - (((-(t • S)).map σ).transpose + (S + -(t • S))) := by abel
    refine eq_neg_of_add_eq_zero_left ?_
    rw [h7]
    exact sub_eq_zero.mpr h6
  · rintro ⟨rfl, h4⟩
    refine ⟨hB, ?_⟩
    rw [st_sub] at h4
    have h7 : (C'.map σ).transpose + (S + C') = ((C'.map σ).transpose - ((-(t • S)).map σ).transpose + (C' - -(t • S))) + (((-(t • S)).map σ).transpose + (S + -(t • S))) := by abel
    change (C'.map σ).transpose + (S + C') = 0
    rw [h7, hC, h4, neg_add_cancel, zero_add]
