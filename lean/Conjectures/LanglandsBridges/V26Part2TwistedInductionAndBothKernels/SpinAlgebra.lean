import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinFrame

/-!
Two nilpotent matrices U and V with UV + VU = 1/d provide an
intertwiner with columns z, Vz for any z killed by U. The commutator
identity supplies the third generator without dividing by two.
-/

namespace TJ.Spin

variable {k : Type} [Field k] {d : k} {u v w : Vec k}

theorem ad_square (hd : d ≠ 0) (x : Vec k) :
    ad d x * ad d x = (Q d x / d) • (1 : M2 k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad, Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem ad_polar (hd : d ≠ 0) (x y : Vec k) :
    ad d x * ad d y + ad d y * ad d x = (polar d x y / d) • (1 : M2 k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad, polar] <;>
    field_simp <;> ring

theorem Frame.ad_third (h : Frame d u v w) (hd : d ≠ 0) :
    ad d w = d • (ad d u * ad d v - ad d v * ad d u) := by
  obtain ⟨h₀, h₁, h₂⟩ := h.third_col hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad, h₀, h₁, h₂] <;>
    field_simp <;> ring

theorem ad_basis_third (hd : d ≠ 0) :
    ad d (Pi.single 2 1) = d •
      (ad d (Pi.single 0 1) * ad d (Pi.single 1 1) -
       ad d (Pi.single 1 1) * ad d (Pi.single 0 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad] <;> field_simp

theorem ad_expand (d : k) (x : Vec k) :
    ad d x = x 0 • ad d (Pi.single 0 1) + x 1 • ad d (Pi.single 1 1) +
      x 2 • ad d (Pi.single 2 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, div_eq_mul_inv]

theorem ad_image (d : k) (X : M3 k) (x : Vec k) :
    ad d (X.mulVec x) = x 0 • ad d (X.col 0) + x 1 • ad d (X.col 1) +
      x 2 • ad d (X.col 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad, Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_mul_inv] <;> ring

theorem rel_of_two (hd : d ≠ 0) (X : M3 k) (h : Frame d (X.col 0) (X.col 1) (X.col 2))
    (D : M2 k) (he : D * ad d (Pi.single 0 1) = ad d (X.col 0) * D)
    (hf : D * ad d (Pi.single 1 1) = ad d (X.col 1) * D) : Rel d X D := by
  have ho : D * ad d (Pi.single 2 1) = ad d (X.col 2) * D := by
    rw [ad_basis_third hd, h.ad_third hd, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, hf,
      Matrix.mul_assoc, Matrix.mul_assoc, hf, he, Matrix.mul_assoc, Matrix.mul_assoc]
  intro x
  rw [ad_expand d x, ad_image d X x]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, he, hf, ho]

def liftMatrix (V : M2 k) (z : Fin 2 → k) : M2 k :=
  Matrix.of fun i j => ![z i, V.mulVec z i] j

private theorem liftMatrix_left (U V : M2 k) (z : Fin 2 → k) (i : Fin 2) :
    (U * liftMatrix V z) i 0 = U.mulVec z i := rfl

private theorem liftMatrix_right (U V : M2 k) (z : Fin 2 → k) (i : Fin 2) :
    (U * liftMatrix V z) i 1 = U.mulVec (V.mulVec z) i := rfl

theorem liftMatrix_rel (hd : d ≠ 0) (X : M3 k) (h : Frame d (X.col 0) (X.col 1) (X.col 2))
    (z : Fin 2 → k) (hz : (ad d (X.col 0)).mulVec z = 0) :
    Rel d X (liftMatrix (ad d (X.col 1)) z) := by
  let U := ad d (X.col 0)
  let V := ad d (X.col 1)
  have hs : U * V + V * U = (1 / d) • (1 : M2 k) := by
    rw [ad_polar hd, h.pair]
  have hq : V * V = 0 := by
    rw [ad_square hd, h.second, zero_div, zero_smul]
  have huv : U.mulVec (V.mulVec z) = (1 / d) • z := by
    have hh := congrArg (fun M : M2 k => M.mulVec z) hs
    change (U * V + V * U).mulVec z = ((1 / d) • (1 : M2 k)).mulVec z at hh
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show U.mulVec z = 0 from hz, Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hh
    exact hh
  have hvv : V.mulVec (V.mulVec z) = 0 := by
    rw [Matrix.mulVec_mulVec, hq, Matrix.zero_mulVec]
  apply rel_of_two hd X h
  · change liftMatrix V z * ad d (Pi.single 0 1) = U * liftMatrix V z
    ext i j
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · rw [liftMatrix_left, show U.mulVec z = 0 from hz]
      simp [ad, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [liftMatrix_right, huv]
      simp [ad, liftMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · change liftMatrix V z * ad d (Pi.single 1 1) = V * liftMatrix V z
    ext i j
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · rw [liftMatrix_left]
      simp [ad, liftMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [liftMatrix_right, hvv]
      simp [ad, Matrix.mul_apply, Fin.sum_univ_two]

end TJ.Spin
