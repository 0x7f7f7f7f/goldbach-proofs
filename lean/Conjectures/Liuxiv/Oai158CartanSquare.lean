import Mathlib

theorem Conjectures.Liuxiv.Oai158CartanSquare : (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r n : ℕ) (U : Matrix (Fin r) (Fin n) ℤ) (V : Matrix (Fin n) (Fin r) ℤ) (H : Matrix (Fin n) (Fin n) K) (c : Fin r → K), let u := U.map (Int.castRingHom K); let v := V.map (Int.castRingHom K); (∀ i, c i ≠ 0) → v.transpose * H = Matrix.diagonal c * u → (∀ x : Fin n → K, u.mulVec x = 0 → (∀ y : Fin n → K, u.mulVec y = 0 → dotProduct x (H.mulVec y) = 0) → x = 0) → (p : ℤ) ∣ (U * V).det → (p : ℤ) ^ 2 ∣ (U * V).det) := by
  classical
  intro p _ K _ _ r n U V H c u v hc he hn hd
  let A := U * V
  let φ := Int.castRingHom K
  have key (x : Fin r → K) (y : Fin n → K) :
      dotProduct (v.mulVec x) (H.mulVec y) =
      dotProduct x ((Matrix.diagonal c).mulVec (u.mulVec y)) := by
    rw [dotProduct_comm,← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      he, Matrix.mulVec_mulVec]
  have van (x : Fin r → K) (hx : (u*v).mulVec x = 0) : v.mulVec x = 0 := by
    refine hn _ (by rw [Matrix.mulVec_mulVec]; exact hx) ?_
    intro y hy
    rw [key,hy,Matrix.mulVec_zero,dotProduct_zero]
  have hdK : (A.det : K) = 0 := (CharP.intCast_eq_zero_iff K p _).mpr hd
  have hdet : (u*v).det = 0 := by
    change (U.map φ * V.map φ).det = _
    rw [← Matrix.map_mul]
    exact (φ.map_det A).symm.trans hdK
  have hdiv (i : Fin n) (j : Fin r) : (p : ℤ) ∣ (V * A.adjugate) i j := by
    apply (CharP.intCast_eq_zero_iff K p _).mp
    let x := (A.adjugate.map φ).col j
    have hx : (u*v).mulVec x = 0 := by
      funext l
      change (U.map φ * V.map φ * A.adjugate.map φ) l j = 0
      rw [← Matrix.map_mul,← Matrix.map_mul]
      change ((A * A.adjugate).map φ) l j = 0
      rw [Matrix.mul_adjugate,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
      change (A.det : K) * _ = 0
      rw [hdK,zero_mul]
    exact (φ.map_matrix_mul V A.adjugate i j).trans (congrFun (van x hx) i)
  choose t ht using hdiv
  let T : Matrix (Fin n) (Fin r) ℤ := Matrix.of t
  have hT : V * A.adjugate = (p : ℤ) • T := by
    ext i j
    exact ht i j
  obtain ⟨d,hd'⟩ := hd
  have hu : U * T = d • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    have h : (p : ℤ) • (U * T) = (p : ℤ) • (d • (1 : Matrix (Fin r) (Fin r) ℤ)) := by
      rw [← Matrix.mul_smul, ← hT, ← Matrix.mul_assoc, Matrix.mul_adjugate, hd',mul_smul]
    ext i j
    exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      (congrArg (fun B => B i j) h)
  have huK : u * T.map φ = (d : K) • (1 : Matrix (Fin r) (Fin r) K) := by
    change U.map φ * T.map φ = _
    rw [← Matrix.map_mul,hu]
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
    simp [Matrix.one_apply,φ]
  suffices h : (d : K) = 0 by
    obtain ⟨b,hb⟩ := (CharP.intCast_eq_zero_iff K p d).mp h
    rw [hd',hb,pow_two,← mul_assoc]
    exact dvd_mul_right _ _
  by_contra hne
  have hz (x : Fin r → K) (hx : (u*v).mulVec x = 0) : x = 0 := by
    funext i
    have h := key x ((T.map φ).mulVec (Pi.single i 1))
    rw [van x hx,zero_dotProduct,Matrix.mulVec_mulVec _ u (T.map φ),huK,Matrix.smul_mulVec,
      Matrix.one_mulVec,Matrix.mulVec_smul, Matrix.diagonal_mulVec_single,
      dotProduct_smul,dotProduct_single] at h
    simpa [hne,hc i] using h.symm
  have hi : Function.Injective (u*v).mulVec := by
    intro x y h
    exact sub_eq_zero.mp (hz (x-y) (by rw [Matrix.mulVec_sub,h,sub_self]))
  exact ((u*v).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero hdet
