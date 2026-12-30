import Mathlib

theorem Conjectures.LanglandsBridges.V25Part10SymplecticBlockDeterminant : (by
  classical
  exact
    ∀ (k G I : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G]
      [Fintype I] [DecidableEq I] (r : G →* (Matrix I I k)ˣ)
      (B : Matrix I I k) (χ : G →* kˣ),
      B.transpose = -B → IsUnit B →
      (∀ g, (r g).val.transpose * B * (r g).val = (χ g).val • B) →
      Even (Fintype.card I) ∧ (∀ g, (r g).val.det = (χ g).val ^ (Fintype.card I / 2)) ∧
        ∀ d : ℕ, (∀ g, χ g ^ d = 1) → ∀ g, (r g).val.det ^ d = 1) := by
  classical
  intro k G I _ _ _ _ _ _ r B χ ht hb h
  have he : Even (Fintype.card I) := by
    have hh := congrArg Matrix.det ht
    rw [Matrix.det_transpose,Matrix.det_neg] at hh
    apply (neg_one_pow_eq_one_iff_even (show (-1:k) ≠ 1 by norm_num)).mp
    apply ((Matrix.isUnit_iff_isUnit_det _).mp hb).mul_right_cancel
    rw [one_mul,← hh]
  have hd (A : Matrix I I k) (ha : A.transpose * B * A = B) : A.det = 1 := by
    let P := Matrix.fromBlocks (1 : Matrix I I k) 1 B (-B)
    let D := Matrix.fromBlocks A (0 : Matrix I I k) 0 (1 : Matrix I I k)
    let J := Matrix.J I k
    have hp : IsUnit P := by
      rw [Matrix.isUnit_iff_isUnit_det]
      unfold P
      rw [Matrix.det_fromBlocks_one₁₁,mul_one,show -B - B = (-2:k) • B by
        rw [neg_smul,two_smul]; abel, Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (by norm_num : (-2:k) ≠ 0)).pow _ |>.mul
        ((Matrix.isUnit_iff_isUnit_det _).mp hb)
    have heq : D.transpose * (P.transpose * J * P) * D = P.transpose * J * P := by
      simp [D,P,J,Matrix.J,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply, ht,
        mul_add,add_mul,ha]
    let M := P * D * P⁻¹
    have hm : M.transpose ∈ Matrix.symplecticGroup I k := by
      rw [SymplecticGroup.mem_iff, Matrix.transpose_transpose]
      change M.transpose * J * M = J
      calc
        _ = (P⁻¹).transpose * (D.transpose * (P.transpose * J * P) * D) * P⁻¹ := by
          simp only [M, Matrix.transpose_mul,mul_assoc]
        _ = (P * P⁻¹).transpose * J * (P * P⁻¹) := by
          rw [heq, Matrix.transpose_mul]
          simp only [mul_assoc]
        _ = J := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp)]; simp
    have e := SymplecticGroup.det_eq_one hm
    rw [Matrix.det_transpose, show M = P * D * P⁻¹ from rfl, Matrix.det_conj hp] at e
    simpa [D,Matrix.det_fromBlocks_zero₂₁] using e
  have hdet (g : G) : (r g).val.det = (χ g).val ^ (Fintype.card I / 2) := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (χ g).val (by decide : 0 < 2)
    have hn : a ≠ 0 := fun e => (χ g).ne_zero (by rw [← ha,e]; simp)
    have hh : (a⁻¹ • (r g).val).det = 1 := by
      apply hd
      rw [Matrix.transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,h,
        smul_smul,smul_smul,← ha]
      field_simp
      exact one_smul _ _
    rw [Matrix.det_smul, inv_pow] at hh
    rw [← ha,← pow_mul,Nat.mul_div_cancel' (even_iff_two_dvd.mp he)]
    exact (inv_mul_eq_one₀ (pow_ne_zero _ hn)).mp hh |>.symm
  refine ⟨he,hdet,?_⟩
  intro d hχ g
  rw [hdet,← pow_mul,Nat.mul_comm,pow_mul,← Units.val_pow_eq_pow_val,hχ]
  simp

