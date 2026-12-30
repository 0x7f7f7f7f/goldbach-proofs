import Mathlib

theorem Conjectures.LanglandsBridges.V222Part11OrbitReturnDeterminant : (by
  classical
  exact
    ∀ (m : ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (A : Fin (m+1) → Matrix I I ℂ),
      let P := (List.ofFn A).prod
      let F := Matrix.of fun i j : Fin (m+1) × I =>
        if j.1 = finRotate (m+1) i.1 then A i.1 i.2 j.2 else 0
      (∀ i, IsUnit (A i)) →
      (∀ z : ℂ, P.charpoly.eval z = 0 → 1 < ‖z‖) →
      (1-F).det = (1-P).det ∧ (1-F).det ≠ 0 ∧ IsUnit F ∧ (1-F⁻¹).det ≠ 0) := by
  classical
  intro m I _ _ A P F ha hp
  let B (i j : Fin (m+1)) : Matrix I I ℂ :=
    if i ≤ j then (((List.ofFn A).take j.val).drop i.val).prod else 0
  have diag (i : Fin (m+1)) : B i i = 1 := by
    simp [B, List.drop_eq_nil_of_le]
  have step (i j : Fin (m+1)) (h : i ≤ j) (hj : j ≠ Fin.last m) :
      B i (finRotate (m+1) j) = B i j * A j := by
    have ht := coe_finRotate_of_ne_last hj
    have h1 : i ≤ finRotate (m+1) j := by omega
    have hl : i.val ≤ ((List.ofFn A).take j.val).length := by
      simp only [List.length_take, List.length_ofFn]
      omega
    unfold B
    rw [ite_eq_left h1, ite_eq_left h, ht, List.take_add_one, List.drop_append_of_le_length hl, List.prod_append]
    rw [List.getElem?_eq_getElem (show j.val < (List.ofFn A).length by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
    simp
  have last : B 0 (Fin.last m) * A (Fin.last m) = P := by
    simp only [B, Fin.zero_le, ite_true, Fin.val_zero, List.drop_zero, Fin.val_last]
    have he := List.prod_take_succ (List.ofFn A) m (by simp)
    rw [List.getElem_ofFn, List.take_of_length_le (by rw [List.length_ofFn])] at he
    exact he.symm
  let W := Matrix.of fun i j : Fin (m+1) × I => B i.1 j.1 i.2 j.2
  have tri (M : Matrix (Fin (m+1) × I) (Fin (m+1) × I) ℂ)
      (h : M.BlockTriangular Prod.fst) :
      M.det = ∏ i : Fin (m+1), (Matrix.of fun u v : I => M (i,u) (i,v)).det := by
    rw [h.det_fintype]
    apply Finset.prod_congr rfl
    intro i _
    let e : I ≃ {p : Fin (m+1) × I // p.1 = i} :=
      ⟨fun u => ⟨(i,u),rfl⟩,fun p => p.val.2,fun u => rfl, by rintro ⟨⟨j,v⟩,rfl⟩;rfl⟩
    exact (Matrix.det_submatrix_equiv_self e (M.toSquareBlock Prod.fst i)).symm
  have dw : W.det = 1 := by
    have hw : W.BlockTriangular Prod.fst := by
      intro i j h
      simp [W,B,not_le.mpr h]
    rw [tri W hw]
    apply Finset.prod_eq_one
    intro i _
    simp only [W,Matrix.of_apply,diag]
    exact Matrix.det_one
  let D := W * (1 - F)
  have entry (i j : Fin (m+1)) (u v : I) :
      D (i,u) (finRotate (m+1) j,v) =
      B i (finRotate (m+1) j) u v - (B i j * A j) u v := by
    unfold D
    rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [W,F,Matrix.mul_apply]
    · intro l _ hl
      simp [F, Ne.symm hl]
    · simp
  have hd (i j : Fin (m+1)) (u v : I) (h : i ≤ j) (hj : j ≠ 0) :
      D (i,u) (j,v) = if i = j then (1 : Matrix I I ℂ) u v else 0 := by
    obtain ⟨l,rfl⟩ := (finRotate (m+1)).surjective j
    have hl : l ≠ Fin.last m := by rintro rfl; exact hj finRotate_last
    have he := coe_finRotate_of_ne_last hl
    rw [entry]
    split
    · next hi =>
      subst i
      rw [diag, show B (finRotate (m+1) l) l = 0 from ite_eq_right (by omega), zero_mul]
      simp
    · next hi =>
      rw [step i l (by omega) hl, sub_self]
  have htri : D.transpose.BlockTriangular Prod.fst := by
    rintro ⟨j,v⟩ ⟨i,u⟩ h
    change i < j at h
    rw [Matrix.transpose_apply, hd i j u v h.le (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) h)), ite_eq_right h.ne]
  have hdet : (1 - F).det = (1-P).det := by
    have he : D.det = (1-F).det := by rw [show D = W * (1-F) from rfl, Matrix.det_mul, dw, one_mul]
    rw [← he, ← Matrix.det_transpose, tri _ htri, Finset.prod_eq_single 0]
    · rw [← Matrix.det_transpose (1-P)]
      congr 1
      ext u v
      change D (0,v) (0,u) = (1-P) v u
      have h := entry 0 (Fin.last m) v u
      rw [finRotate_last, diag, last] at h
      exact h
    · intro i _ hi
      have heq : (Matrix.of fun u v : I => D.transpose (i,u) (i,v)) = 1 := by
        ext u v
        simp [hd i i v u le_rfl hi, Matrix.one_apply,eq_comm]
      rw [heq, Matrix.det_one]
    · simp
  have inv : IsUnit F := by
    have ev (x : Fin (m+1) × I → ℂ) (i : Fin (m+1)) (u : I) :
        F.mulVec x (i,u) = (A i).mulVec (fun v => x (finRotate (m+1) i,v)) u := by
      simp [Matrix.mulVec,dotProduct,F,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel]
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    funext p
    obtain ⟨j,v⟩ := p
    obtain ⟨i,rfl⟩ := (finRotate (m+1)).surjective j
    exact congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr (ha i)) (show
      (A i).mulVec (fun v => x (finRotate (m+1) i,v)) =
      (A i).mulVec (fun v => y (finRotate (m+1) i,v)) from
      funext fun u => by rw [← ev, ← ev, h])) v
  have nz : (1-F).det ≠ 0 := by
    rw [hdet]
    intro he
    have h := hp 1 (by simpa [Matrix.eval_charpoly] using he)
    simp at h
  refine ⟨hdet,nz,inv,?_⟩
  intro h
  apply nz
  have he : 1-F = (-F) * (1-F⁻¹) := by
    rw [neg_mul, mul_sub, mul_one, Matrix.mul_nonsing_inv _ (F.isUnit_iff_isUnit_det.mp inv), neg_sub]
  rw [he,Matrix.det_mul,h,mul_zero]


