import Mathlib

open Polynomial

theorem btdJacobi {K : Type} [Field K] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (Polynomial K))
    (h : ∀ i j, derivative (N i j) = M i j) :
    derivative N.det = (N.adjugate * M).trace := by
  have heq : (N.adjugate * M).trace = ∑ j, (N.updateCol j (fun i => M i j)).det := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [heq]
  simp only [Matrix.det_apply', map_sum, derivative_intCast_mul, derivative_prod_finset, h,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro σ _
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ (fun i => N.updateCol j (fun r => M r j) (σ i) i)
    (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]

set_option maxHeartbeats 400000 in
theorem btdRec {K : Type} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    (k.succ : K) * A.charpolyRev.coeff k.succ +
      (∑ i ∈ Finset.range k.succ, (A ^ (i+1)).trace * A.charpolyRev.coeff (k.succ - (i+1))) = 0 := by
  let M : Matrix (Fin m) (Fin m) (Polynomial K) := C.mapMatrix A
  let N := 1 - (X : Polynomial K) • M
  let T := fun n : ℕ => (N.adjugate * M^n).trace
  have hd : derivative N.det = -T 1 := by
    have h : ∀ i j, derivative (N i j) = (-M) i j := by
      intro i j
      by_cases hij : i = j <;> simp [M, N, Matrix.one_apply, hij, RingHom.mapMatrix_apply]
    rw [btdJacobi _ _ h, Matrix.mul_neg, Matrix.trace_neg]
    simp [T]
  have ht (n : ℕ) : T n = X * T (n + 1) + C (A^n).trace * N.det := by
    have hpow : (M^n).trace = C (A^n).trace := by
      change ((C.mapMatrix A)^n).trace = _
      rw [← map_pow]
      exact (AddMonoidHom.map_trace C (A^n)).symm
    have hmul := Matrix.adjugate_mul N
    change N.adjugate * (1 - (X : Polynomial K) • M) = N.det • (1 : Matrix (Fin m) (Fin m) (Polynomial K)) at hmul
    rw [mul_sub, mul_one, Matrix.mul_smul] at hmul
    have h2 := congrArg (fun P => Matrix.trace (P * M^n)) hmul
    rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, Matrix.mul_assoc, ← pow_succ',
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hpow] at h2
    rw [mul_comm N.det] at h2
    exact (sub_eq_iff_eq_add'.mp h2)
  have tc (r n : ℕ) : (T n).coeff r =
      ∑ i ∈ Finset.range (r+1), (A^(i+n)).trace * N.det.coeff (r-i) := by
    induction r generalizing n with
    | zero =>
      rw [ht n, coeff_add, coeff_X_mul_zero, coeff_C_mul]
      simp
    | succ r ih =>
      rw [ht n, coeff_add, coeff_X_mul, coeff_C_mul, Finset.sum_range_succ', ih]
      simp only [Nat.zero_add, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [show i + 1 + n = i + (n + 1) by omega]
  have h := congrArg (fun P : Polynomial K => P.coeff k) hd
  rw [coeff_derivative, coeff_neg, tc] at h
  change (k.succ : K) * N.det.coeff k.succ +
    (∑ i ∈ Finset.range k.succ, (A ^ (i+1)).trace * N.det.coeff (k.succ - (i+1))) = 0
  simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_succ, mul_comm (_ + 1 : K)]
  exact eq_neg_iff_add_eq_zero.mp h

theorem Conjectures.LanglandsBridges.BoundedTraceDeterminant : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (m N : ℕ)
      (A : Matrix (Fin m) (Fin m) K) (B : ℕ → K),
      m ≤ N → A.det ≠ 0 →
      (∀ k : ℕ, 1 ≤ k → k ≤ N → B k = (A ^ k).trace) →
      let D : Polynomial K :=
        ((1 : Matrix (Fin m) (Fin m) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • A.map (fun a => Polynomial.C a)).det
      D.natDegree = m ∧ D.eval 1 = (1 - A).det ∧
        ∀ P : Polynomial K,
          ((P.natDegree ≤ N ∧ P.coeff 0 = 1 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ N →
              (k : K) * P.coeff k +
                (∑ i ∈ Finset.range k, B (i + 1) * P.coeff (k - (i + 1))) = 0) ↔
          P = D)) := by
  classical
  intro K _ _ m N A B hm ha hB D
  have he : D = A.charpolyRev := rfl
  have hd : D.natDegree = m := by
    have h0 : A.charpoly.coeff 0 ≠ 0 := by
      intro hz
      exact ha (by rw [A.det_eq_sign_charpoly_coeff, hz, mul_zero])
    have ht : A.charpoly.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr h0)
    rw [he, ← Matrix.reverse_charpoly, reverse_natDegree, ht, Nat.sub_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc : D.coeff 0 = 1 := by rw [he, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (k : K) * D.coeff k +
        (∑ i ∈ Finset.range k, B (i + 1) * D.coeff (k - (i + 1))) = 0 := by
    intro k h1 h2
    obtain _ | k := k
    · omega
    rw [he]
    refine Eq.trans ?_ (btdRec A k)
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hl := Finset.mem_range.mp hi
    rw [hB (i+1) (by omega) (by omega)]
  refine ⟨hd, ?_, ?_⟩
  · rw [he, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, RingHom.mapMatrix_apply]
  intro P
  constructor
  · rintro ⟨hdeg, hc0, hr⟩
    ext k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h0 : k = 0
      · rw [h0, hc0, hc]
      by_cases hk : k ≤ N
      · have hn : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hs : (∑ i ∈ Finset.range k, B (i + 1) * P.coeff (k - (i + 1))) =
            ∑ i ∈ Finset.range k, B (i + 1) * D.coeff (k - (i + 1)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [ih _ (show k - (i+1) < k by omega)]
        have hp := hr k (by omega) hk
        rw [hs] at hp
        exact mul_left_cancel₀ hn (add_right_cancel (hp.trans (hrec k (by omega) hk).symm))
      rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < k by omega),
        coeff_eq_zero_of_natDegree_lt (show D.natDegree < k by omega)]
  · rintro rfl
    exact ⟨hd.le.trans hm, hc, hrec⟩

