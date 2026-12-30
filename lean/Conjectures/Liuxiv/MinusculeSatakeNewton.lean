import Mathlib

theorem Conjectures.Liuxiv.MinusculeSatakeNewton : (∀ (R : Type) [CommRing R] (n : ℕ) (s : R) (x : Fin n → R),
  let e := fun k : ℕ =>
    ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ U, x i
  let a := fun k : ℕ =>
    (-1 : R)^k * s^(k*(k-1)) * (s^(k*(n-k)) * e k)
  let p := fun r : ℕ => ∑ i, (s^(n-1) * x i)^r
  let f : Polynomial R :=
    ∑ k ∈ Finset.range (n+1), Polynomial.C (a k) * Polynomial.X^(n-k)
  f = (∏ i, (Polynomial.X - Polynomial.C (s^(n-1)*x i))) ∧
  (∀ k ≤ n, f.coeff (n-k) = a k) ∧
  ∀ u : ℕ → R, (u 0 = (n : R) ∧
    ∀ r : ℕ, 0 < r →
      u r + (∑ k ∈ Finset.Ico 1 r, a k * u (r-k)) + (r : R) * a r = 0) ↔ u = p) := by
  classical
  intro R _ n s x e a p f
  let y := fun i => s^(n-1) * x i
  let E := fun k => (Finset.univ.val.map y).esymm k
  have ha (k : ℕ) : a k = (-1 : R)^k * E k := by
    unfold E a e
    rw [Finset.esymm_map_val]
    by_cases hk : k ≤ n
    · simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      have he : k*(k-1) + k*(n-k) = (n-1)*k := by
        by_cases h0 : k = 0
        · simp [h0]
        rw [← Nat.mul_add, show k-1+(n-k) = n-1 by omega, Nat.mul_comm]
      simp only [y, Finset.prod_mul_distrib, Finset.prod_const,
        (Finset.mem_powersetCard.mp hU).2, ← pow_mul, ← he, pow_add, mul_assoc]
    · rw [Finset.powersetCard_eq_empty.mpr (by simpa using lt_of_not_ge hk)]
      simp
  refine ⟨?_, ?_, ?_⟩
  · have h := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map y)
    rw [Multiset.map_map, Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin] at h
    change f = (Finset.univ.val.map ((fun t => Polynomial.X - Polynomial.C t) ∘ y)).prod
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha]
    simp [E, mul_assoc]
  · intro k hk
    unfold f
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
    · simp
    · intro j hj hne
      rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega)]
  · have hp (r : ℕ) (hr : 0 < r) :
        p r + (∑ k ∈ Finset.Ico 1 r, a k * p (r-k)) + (r : R) * a r = 0 := by
      have h := congrArg (MvPolynomial.aeval y)
        (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R r hr)
      have hps (k) : MvPolynomial.aeval y (MvPolynomial.psum (Fin n) R k) = p k := by
        simp [MvPolynomial.psum, p, y, map_sum]
      simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hps,
        MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
      have hs : (∑ k ∈ Finset.Ico 1 r, a k * p (r-k)) =
          ∑ z ∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun z => z.1 ∈ Set.Ioo 0 r),
            (-1 : R)^z.1 * E z.1 * p z.2 := by
        refine Finset.sum_bij (fun i _ => (i,r-i)) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
          omega
        · intro i _ j _ he
          exact congrArg Prod.fst he
        · rintro ⟨i,j⟩ hij
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at hij
          exact ⟨i, Finset.mem_Ico.mpr (by omega), Prod.ext rfl (show r-i=j by omega)⟩
        · intro i _
          rw [ha]
      rw [h,hs,ha, pow_succ]
      unfold E
      ring
    intro u
    constructor
    · rintro ⟨hu,hs⟩
      funext r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hr : r = 0
        · subst r
          simp [hu,p]
        have hsum : (∑ k ∈ Finset.Ico 1 r, a k * u (r-k)) =
            ∑ k ∈ Finset.Ico 1 r, a k * p (r-k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ih (r-k) (by have := Finset.mem_Ico.mp hk; omega)]
        have h := hs r (by omega)
        rw [hsum] at h
        exact add_right_cancel (add_right_cancel (h.trans (hp r (by omega)).symm))
    · rintro rfl
      exact ⟨by simp [p],hp⟩

