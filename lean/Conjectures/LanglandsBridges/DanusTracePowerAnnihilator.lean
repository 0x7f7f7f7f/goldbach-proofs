import Mathlib

open Polynomial in
set_option maxHeartbeats 2200000 in
theorem Conjectures.LanglandsBridges.DanusTracePowerAnnihilator : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      (A B : Matrix I I k),
      (∀ n : ℕ, 1 ≤ n → n ≤ Fintype.card I → (A^n).trace = (B^n).trace) →
      A.charpoly = B.charpoly ∧ Polynomial.aeval A B.charpoly = 0 ∧
        Polynomial.aeval B A.charpoly = 0) := by
  classical
  intro k I _ _ _ _ A B hyp
  let P (M : Matrix I I k) := (1 : Matrix I I (Polynomial k)) - (X : Polynomial k) • M.map C
  let W (M : Matrix I I k) (m : ℕ) := (M^m).map (C : k →+* Polynomial k)
  let T (M : Matrix I I k) (m : ℕ) :=
    ∑ i, ((P M).updateRow i (W M m i)).det
  have expand (M : Matrix I I (Polynomial k)) :
      M.det = ∑ σ : Equiv.Perm I, (↑(↑(Equiv.Perm.sign σ) : ℤ) : Polynomial k) *
        ∏ i, M i (σ i) := by
    rw [← Matrix.det_transpose,Matrix.det_apply']
    rfl
  have der (M : Matrix I I k) : derivative M.charpolyRev = -T M 1 := by
    change derivative (P M).det = _
    rw [expand, map_sum]
    unfold T
    simp_rw [expand]
    rw [Finset.sum_comm (s := Finset.univ (α := I)), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [derivative_mul,derivative_intCast,zero_mul,zero_add,derivative_prod_finset,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hh : derivative (P M i (σ i)) = -W M 1 i (σ i) := by
      simp [P,W,Matrix.one_apply,apply_ite]
    rw [hh,← Finset.prod_erase_mul _ _ hi,Matrix.updateRow_self]
    have pp : (∏ j ∈ Finset.univ.erase i,
        ((P M).updateRow i (W M 1 i)) j (σ j)) =
        ∏ j ∈ Finset.univ.erase i, P M j (σ j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Matrix.updateRow_ne (Finset.mem_erase.mp hj).1]
    rw [pp,mul_neg,mul_neg]
  have step (M : Matrix I I k) (m : ℕ) :
      T M m + (-X : Polynomial k) * T M (m+1) = C (M^m).trace * M.charpolyRev := by
    have aux (i : I) :
        W M m i + (-X : Polynomial k) • W M (m+1) i = ∑ j, W M m i j • P M j := by
      have eq : W M m * P M = W M m + (-X : Polynomial k) • W M (m+1) := by
        have hm : W M (m+1) = W M m * M.map C := by
          unfold W
          rw [pow_succ]
          exact (C : k →+* Polynomial k).mapMatrix.map_mul (M^m) M
        rw [hm]
        unfold P
        rw [mul_sub,mul_one,mul_smul_comm,neg_smul,sub_eq_add_neg]
      funext j
      simpa [Matrix.mul_apply, Finset.sum_apply] using
        congrArg (fun z : Matrix I I (Polynomial k) => z i j) eq.symm
    unfold T
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    simp only [Matrix.trace,Matrix.diag_apply,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.det_updateRow_smul,← Matrix.det_updateRow_add,aux,Matrix.det_updateRow_sum]
    rfl
  have coeff (n : ℕ) (hn : n ≤ Fintype.card I) :
      A.charpolyRev.coeff n = B.charpolyRev.coeff n ∧
      ∀ m : ℕ, 1 ≤ m → m+n ≤ Fintype.card I → (T A m).coeff n = (T B m).coeff n := by
    induction n with
    | zero =>
      have h0 (M : Matrix I I k) : M.charpolyRev.coeff 0 = 1 := by
        rw [coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
      refine ⟨by rw [h0,h0],?_⟩
      intro m hm hu
      have h (M : Matrix I I k) := congrArg (fun p : Polynomial k => p.coeff 0) (step M m)
      simp only [coeff_add,neg_mul,coeff_neg,coeff_X_mul_zero,neg_zero,add_zero,coeff_C_mul,
          h0,mul_one] at h
      rw [h A,h B,hyp m hm hu]
    | succ n ih =>
      obtain ⟨_,hT⟩ := ih (by omega)
      have d (M : Matrix I I k) :
          M.charpolyRev.coeff (n+1) * ((n:k)+1) = -(T M 1).coeff n := by
        rw [← coeff_derivative,der,coeff_neg]
      have eq : A.charpolyRev.coeff (n+1) = B.charpolyRev.coeff (n+1) := by
        apply mul_right_cancel₀ (show (n:k)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
        rw [d,d,hT 1 le_rfl (by omega)]
      refine ⟨eq,?_⟩
      intro m hm hu
      have h (M : Matrix I I k) := congrArg (fun p : Polynomial k => p.coeff (n+1)) (step M m)
      simp only [coeff_add,neg_mul,coeff_neg,coeff_X_mul,coeff_C_mul] at h
      have ha := h A
      rw [eq,hT (m+1) (by omega) (by omega),hyp m hm (by omega)] at ha
      exact add_right_cancel (ha.trans (h B).symm)
  have same : A.charpoly = B.charpoly := by
    ext n
    by_cases h : n ≤ Fintype.card I
    · have he := (coeff (Fintype.card I - n) (by omega)).1
      rw [← Matrix.reverse_charpoly,← Matrix.reverse_charpoly,coeff_reverse,coeff_reverse,
          Matrix.charpoly_natDegree_eq_dim,Matrix.charpoly_natDegree_eq_dim,
          revAt_le (Nat.sub_le _ _),Nat.sub_sub_self h] at he
      exact he
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim];omega),
          coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim];omega)]
  exact ⟨same,by rw [← same,Matrix.aeval_self_charpoly],by rw [same,Matrix.aeval_self_charpoly]⟩
