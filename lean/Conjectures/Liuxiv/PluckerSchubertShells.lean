import Mathlib

theorem Conjectures.Liuxiv.PluckerSchubertShells : (∀ (K : Type) [Field K] [Fintype K] (k m : ℕ) (d : Fin k → ℕ), k ≤ m →
  let q := Fintype.card K
  let D := ∑ i, d i
  let shell := fun A : Matrix (Fin k) (Fin m) (Polynomial K) =>
    (∀ i j, (A i j).natDegree ≤ d i) ∧
    ∃ f : Fin k ↪ Fin m,
      ((A.submatrix id f).det).coeff D ≠ 0
  Nat.card {A // shell A} =
    q ^ (m * D) * ∏ i ∈ Finset.range k, (q ^ m - q ^ i) ∧
  ∀ A, shell A →
    let M := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (Polynomial K)) A
    (∀ f : Fin k ↪ (Fin k ⊕ Fin m), (M.submatrix id f).det.natDegree ≤ D) ∧
    ∃ f : Fin k ↪ (Fin k ⊕ Fin m), (M.submatrix id f).det.natDegree = D) := by
  classical
  intro K _ _ k m d km q D shell
  let lead (A : Matrix (Fin k) (Fin m) (Polynomial K)) :=
    Matrix.of fun i j => (A i j).coeff (d i)
  have pm (f : Fin k → Polynomial K) (b : ∀ i, (f i).natDegree ≤ d i) (s : Finset (Fin k)) :
      (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
        (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s a ih =>
      rw [Finset.prod_insert a,Finset.sum_insert a,Finset.prod_insert a]
      exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add (b i) ih.1),
        (Polynomial.coeff_mul_add_eq_of_natDegree_le (b i) ih.1).trans (congrArg (_ * ·) ih.2)⟩
  have det (M : Matrix (Fin k) (Fin k) (Polynomial K)) (h : ∀ i j, (M i j).natDegree ≤ d i) :
      M.det.natDegree ≤ D ∧ M.det.coeff D = (Matrix.of fun i j => (M i j).coeff (d i)).det := by
    rw [← Matrix.det_transpose M,Matrix.det_apply]
    constructor
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro σ _
      exact (Polynomial.natDegree_smul_le _ _).trans (pm (fun i => M i (σ i)) (fun i => h i _) _).1
    · rw [Polynomial.finsetSum_coeff,← Matrix.det_transpose,Matrix.det_apply]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Units.smul_def,AddMonoidAlgebra.coeff_smul_apply,Matrix.transpose_apply,Matrix.of_apply]
      exact congrArg ((Equiv.Perm.sign σ).val • ·) (pm (fun i => M i (σ i)) (fun i => h i _) _).2
  have minor (M : Matrix (Fin k) (Fin m) K) : LinearIndependent K M.row ↔
      ∃ f : Fin k ↪ Fin m, (M.submatrix id f).det ≠ 0 := by
    constructor
    · intro h
      obtain ⟨ι,a,ia,sp,li⟩ := exists_linearIndependent' K M.col
      letI := li.finite
      letI := Fintype.ofFinite ι
      have r := h.rank_matrix (M := M)
      rw [M.rank_eq_finrank_span_cols,← sp,finrank_span_eq_card li] at r
      let e : Fin k ≃ ι := Fintype.equivOfCardEq r.symm
      let f : Fin k ↪ Fin m := ⟨a ∘ e,ia.comp e.injective⟩
      refine ⟨f,?_⟩
      have lin : LinearIndependent K (M.submatrix id f).col := li.comp e e.injective
      exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_col_iff_isUnit.mp lin)).ne_zero
    · rintro ⟨f,b⟩
      have h := Matrix.linearIndependent_rows_of_det_ne_zero b
      have r : M.rank = Fintype.card (Fin k) := le_antisymm M.rank_le_card_height
        ((h.rank_matrix (M := M.submatrix id f)).symm.le.trans (M.rank_submatrix_le id f))
      rw [M.rank_eq_finrank_span_row] at r
      exact linearIndependent_iff_card_eq_finrank_span.mpr r.symm
  have iff (A : Matrix (Fin k) (Fin m) (Polynomial K)) (h : ∀ i j, (A i j).natDegree ≤ d i) :
      shell A ↔ LinearIndependent K (lead A).row := by
    rw [minor]
    have e (f : Fin k ↪ Fin m) :
        (A.submatrix id f).det.coeff D = ((lead A).submatrix id f).det :=
      (det _ (fun i j => h i (f j))).2
    constructor
    · rintro ⟨_,f,z⟩
      exact ⟨f,by rw [← e];exact z⟩
    · rintro ⟨f,z⟩
      exact ⟨h,f,by rw [e];exact z⟩
  constructor
  · let Low := ∀ i : Fin k, Fin (d i) → Fin m → K
    let High := {s : Fin k → Fin m → K // LinearIndependent K s}
    let F : {A // shell A} → Low × High := fun A =>
      (fun i n j => (A.val i j).coeff n.val,⟨(lead A.val).row,(iff _ A.property.1).mp A.property⟩)
    have bij : Function.Bijective F := by
      constructor
      · intro A B e
        apply Subtype.ext
        ext i j n
        rcases lt_trichotomy n (d i) with h|h|h
        · exact congrFun (congrFun (congrFun (congrArg Prod.fst e) i) ⟨n,h⟩) j
        · subst n
          exact congrFun (congrFun (congrArg (fun a : Low × High => a.2.val) e) i) j
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((A.property.1 i j).trans_lt h),
            Polynomial.coeff_eq_zero_of_natDegree_lt ((B.property.1 i j).trans_lt h)]
      · rintro ⟨l,u⟩
        let b := fun (i : Fin k) (j : Fin m) (n : ℕ) => if h : n < d i then l i ⟨n,h⟩ j else u.val i j
        let A : Matrix (Fin k) (Fin m) (Polynomial K) := Matrix.of fun i j =>
          ∑ n ∈ Finset.range (d i+1), Polynomial.monomial n (b i j n)
        have coeff (i j n) : (A i j).coeff n = if n < d i + 1 then b i j n else 0 := by
          simp [A,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
        have bound (i j) : (A i j).natDegree ≤ d i := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro n h
          rw [coeff,ite_eq_right (by omega)]
        have eq : (lead A).row = u.val := by
          funext i j
          change (A i j).coeff (d i) = _
          simp [coeff,b]
        refine ⟨⟨A,(iff A bound).mpr (by rw [eq];exact u.property)⟩,Prod.ext ?_ (Subtype.ext eq)⟩
        funext i n j
        change (A i j).coeff n.val = _
        simp [coeff,b,n.isLt,Nat.lt_succ_of_lt n.isLt]
    have dim : Module.finrank K (Fin m → K) = m := by simp
    have high : Nat.card High = ∏ i ∈ Finset.range k, (q^m-q^i) := by
      have e := card_linearIndependent (K := K) (V := Fin m → K) (k := k) (by rw [dim];exact km)
      rw [dim] at e
      exact e.trans (Fin.prod_univ_eq_prod_range (fun i : ℕ => q^m - q^i) k)
    have low : Nat.card Low = q^(m*D) := by
      simp only [Low,Nat.card_eq_fintype_card,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,
        Finset.prod_const,Finset.card_univ,← pow_mul,Finset.prod_pow_eq_pow_sum,← Finset.mul_sum]
      <;> rfl
    rw [Nat.card_congr (Equiv.ofBijective F bij),Nat.card_prod,high,low]
  · rintro A ⟨bound,f,h⟩ M
    have upper (g : Fin k ↪ Fin k ⊕ Fin m) : (M.submatrix id g).det.natDegree ≤ D := by
      refine (det (M.submatrix id g) ?_).1
      intro i j
      change (M i (g j)).natDegree ≤ d i
      cases g j with
      | inl a => simp [M,Matrix.one_apply]; split <;> simp
      | inr a => exact bound i a
    refine ⟨upper,?_⟩
    let g : Fin k ↪ Fin k ⊕ Fin m := ⟨fun i => Sum.inr (f i),fun _ _ e => f.injective (Sum.inr.inj e)⟩
    refine ⟨g,le_antisymm (upper g) ?_⟩
    exact le_of_not_gt fun l => h (Polynomial.coeff_eq_zero_of_natDegree_lt l)
