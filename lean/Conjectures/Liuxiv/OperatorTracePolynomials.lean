import Mathlib

private noncomputable def traceRule : ℕ → MvPolynomial ℕ ℤ
  | 0 => 0
  | r+1 =>
    (-1 : MvPolynomial ℕ ℤ) ^ r * ((r + 1 : ℕ) : MvPolynomial ℕ ℤ) * MvPolynomial.X (r + 1) +
      ∑ i ∈ Finset.range r, (-1 : MvPolynomial ℕ ℤ) ^ i * MvPolynomial.X (i + 1) * traceRule (r - i)
termination_by n => n
decreasing_by omega

open Polynomial in
set_option maxHeartbeats 3800000 in
theorem Conjectures.Liuxiv.OperatorTracePolynomials : (∃ P : ℕ → MvPolynomial ℕ ℤ, P 0 = 0 ∧
  (∀ r : ℕ, P (r + 1) =
    (-1 : MvPolynomial ℕ ℤ) ^ r * ((r + 1 : ℕ) : MvPolynomial ℕ ℤ) * MvPolynomial.X (r + 1) +
      ∑ i ∈ Finset.range r, (-1 : MvPolynomial ℕ ℤ) ^ i * MvPolynomial.X (i + 1) * P (r - i)) ∧
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) K) (r : ℕ), 0 < r →
    let e := fun i : ℕ =>
      if i ≤ n then (-1 : K) ^ i * A.charpoly.coeff (n - i) else 0
    MvPolynomial.eval₂ (Int.castRingHom K) e (P r) = Matrix.trace (A ^ r)) := by
  classical
  refine ⟨traceRule,by rw [traceRule],fun r => by rw [traceRule],?_⟩
  intro k _ _ _ n A r hr e
  let I := Fin n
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
  have tc (j m : ℕ) : (T A m).coeff j = (A^(m+j)).trace +
      ∑ i ∈ Finset.range j, A.charpolyRev.coeff (i+1) * (A^(m+j-(i+1))).trace := by
    induction j generalizing m with
    | zero =>
      have h := congrArg (fun p : Polynomial k => p.coeff 0) (step A m)
      have h0 : A.charpolyRev.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
      simpa only [coeff_add,neg_mul,coeff_neg,coeff_X_mul_zero,neg_zero,add_zero,coeff_C_mul,
        h0,mul_one,Finset.range_zero,Finset.sum_empty] using h
    | succ j ih =>
      have h := congrArg (fun p : Polynomial k => p.coeff (j+1)) (step A m)
      simp only [coeff_add,neg_mul,coeff_neg,coeff_X_mul,coeff_C_mul] at h
      rw [ih (m+1),show m+1+j=m+(j+1) by omega] at h
      rw [Finset.sum_range_succ,show m+j.succ-(j+1) = m by omega]
      linear_combination h
  have sign (i : ℕ) : (-1 : k)^i * e (i+1) = -A.charpolyRev.coeff (i+1) := by
    rw [← Matrix.reverse_charpoly,coeff_reverse,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
    unfold e
    split_ifs with h
    · rw [revAt_le h,← mul_assoc,← pow_add,show i+(i+1) = 2*i+1 by omega,pow_succ,pow_mul]
      simp
    · rw [revAt_eq_self_of_lt (lt_of_not_ge h),coeff_eq_zero_of_natDegree_lt (by
        rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin];omega)]
      simp
  let F := MvPolynomial.eval₂Hom (Int.castRingHom k) e
  have fx (i : ℕ) : F (MvPolynomial.X i) = e i := MvPolynomial.eval₂Hom_X' _ _ _
  change F (traceRule r) = _
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    obtain _ | r := r
    · omega
    rw [traceRule,map_add,map_mul,map_mul,map_pow,map_neg,map_one,map_natCast,fx,map_sum]
    have hs : (∑ i ∈ Finset.range r, F ((-1 : MvPolynomial ℕ ℤ)^i *
        MvPolynomial.X (i+1) * traceRule (r-i))) =
        -(∑ i ∈ Finset.range r, A.charpolyRev.coeff (i+1) * (A^(1+r-(i+1))).trace) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [map_mul,map_mul,map_pow,map_neg,map_one,fx,sign,ih _ (by omega) (by omega),
          show 1+r-(i+1)=r-i by omega,neg_mul]
    rw [hs,mul_right_comm,sign,Nat.cast_add,Nat.cast_one]
    have h : A.charpolyRev.coeff (r+1) * ((r:k)+1) = -(T A 1).coeff r := by
      rw [← coeff_derivative,der,coeff_neg]
    rw [tc,show 1+r=r+1 by omega] at h
    simp only [show 1+r=r+1 by omega]
    linear_combination -h
