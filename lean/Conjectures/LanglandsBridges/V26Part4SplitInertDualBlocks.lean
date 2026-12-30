import Mathlib

theorem Conjectures.LanglandsBridges.V26Part4SplitInertDualBlocks : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      (z : I → kˣ) (b a : kˣ),
      let c := b.val ^ 2
      let H : Matrix (Fin 2) (Fin 2) k := !![0,1;1,0]
      let D := fun x : kˣ => (!![x.val,0;0,c/x.val] : Matrix (Fin 2) (Fin 2) k)
      let B := Matrix.fromBlocks (Matrix.fromBlocks 0 (1 : Matrix I I k) 1 0) 0 0 H
      let L := Matrix.fromBlocks (Matrix.diagonal fun i => (z i).val) 0 0
        (Matrix.diagonal fun i => c / (z i).val)
      let M := fun T : Matrix (Fin 2) (Fin 2) k => Matrix.fromBlocks L 0 0 T
      let f := fun x : k => Polynomial.X - Polynomial.C x
      let P := ∏ i, (f (z i).val * f (c/(z i).val))
      (M (D a)).transpose * B * M (D a) = c • B ∧
      (M (D a)).charpoly = P * (f a.val * f (c/a.val)) ∧
      (M (H * D a * H)).charpoly = (M (D a)).charpoly ∧
      (M (b.val • H)).transpose * B * M (b.val • H) = c • B ∧
      (M (b.val • H)).charpoly = P * (f b.val * f (-b.val)) ∧
      (M (b.val • H)).det = -(c ^ (Fintype.card I + 1))) := by
  classical
  intro k I _ _ _ _ z b a c H D B L M f P
  have hc : c ≠ 0 := pow_ne_zero _ b.ne_zero
  have hz : ∀ i, (z i).val ≠ 0 := fun i => (z i).ne_zero
  have ha : a.val ≠ 0 := a.ne_zero
  have hM : ∀ T : Matrix (Fin 2) (Fin 2) k, T.transpose * H * T = c • H → (M T).transpose * B * M T = c • B := by
    intro T hT
    have e1 : (Matrix.diagonal fun i => c / (z i).val) * (Matrix.diagonal fun i => (z i).val) = c • (1 : Matrix I I k) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
      congr 1
      funext i
      exact div_mul_cancel₀ _ (hz i)
    have e2 : (Matrix.diagonal fun i => (z i).val) * (Matrix.diagonal fun i => c / (z i).val) = c • (1 : Matrix I I k) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
      congr 1
      funext i
      exact mul_div_cancel₀ _ (hz i)
    have hL : L.transpose * (Matrix.fromBlocks 0 (1 : Matrix I I k) 1 0) * L = c • Matrix.fromBlocks 0 (1 : Matrix I I k) 1 0 := by
      change (Matrix.fromBlocks _ _ _ _).transpose * _ * Matrix.fromBlocks _ _ _ _ = _
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
      simp only [Matrix.diagonal_transpose, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, mul_one, zero_add, add_zero, smul_zero, e1, e2]
    change (Matrix.fromBlocks L 0 0 T).transpose * Matrix.fromBlocks _ 0 0 H * Matrix.fromBlocks L 0 0 T = c • Matrix.fromBlocks _ 0 0 H
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero, hL, hT]
  have hcp : ∀ T : Matrix (Fin 2) (Fin 2) k, (M T).charpoly = P * T.charpoly := by
    intro T
    change (Matrix.fromBlocks L 0 0 T).charpoly = _
    rw [Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    change (Matrix.fromBlocks _ _ _ _).charpoly = _
    rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, ← Finset.prod_mul_distrib]
  have hDcp : (D a).charpoly = f a.val * f (c / a.val) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [D, f, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, sub_zero, map_add, map_mul]
    ring
  have hHD : (H * D a * H).charpoly = (D a).charpoly := by
    have hHH : H * H = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, hHH, one_mul]
  have hHt : H.transpose = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hbH : (b.val • H).charpoly = f b.val * f (-b.val) := by
    have e : b.val • H = !![0, b.val; b.val, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    rw [e, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [f, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, zero_sub, map_neg, map_mul, map_zero, zero_mul, add_zero]
    ring
  have hbd : (b.val • H).det = -c := by
    have e : b.val • H = !![0, b.val; b.val, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    rw [e, Matrix.det_fin_two_of]
    change _ = -(b.val ^ 2)
    ring
  have h1 : (D a).transpose * H * D a = c • H := by
    have e : ∀ (x y : k), x ≠ 0 → (!![x,0;0,y/x] : Matrix (Fin 2) (Fin 2) k).transpose * !![0,1;1,0] * !![x,0;0,y/x] = y • !![0,1;1,0] := by
      intro x y hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    exact e a.val c ha
  have hHH : H * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have h2 : (b.val • H).transpose * H * (b.val • H) = c • H := by
    rw [Matrix.transpose_smul, hHt, smul_mul_assoc, hHH, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    exact (pow_two _).symm
  have hdL : L.det = c ^ Fintype.card I := by
    change (Matrix.fromBlocks _ _ _ _).det = _
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun i _ => mul_div_cancel₀ c (hz i), Finset.prod_const, Finset.card_univ]
  refine ⟨hM _ h1, ?_, ?_, hM _ h2, ?_, ?_⟩
  · rw [hcp, hDcp]
  · rw [hcp, hcp, hHD]
  · rw [hcp, hbH]
  · change (Matrix.fromBlocks L 0 0 (b.val • H)).det = _
    rw [Matrix.det_fromBlocks_zero₁₂, hdL, hbd, pow_succ, mul_neg]
