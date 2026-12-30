import Mathlib

theorem Conjectures.LanglandsBridges.V212Part7RationalRegularFlag : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ)
      (N : Matrix (Fin n) (Fin n) k)
      (g : (Matrix (Fin n) (Fin n) K)ˣ),
      let A := g.inv * N.map (algebraMap k K) * g.val
      (∀ i j, j ≤ i → A i j = 0) →
      (∀ i j : Fin n, j.val = i.val + 1 → A i j ≠ 0) →
      ∃ h : (Matrix (Fin n) (Fin n) k)ˣ,
        (∀ i j : Fin n, (h.inv * N * h.val) i j =
          if j.val = i.val + 1 then 1 else 0) ∧
        ∀ i j : Fin n, j < i →
          (g.inv * h.val.map (algebraMap k K)) i j = 0) := by
  classical
  intro k K _ _ _ n N g A hA hA1
  cases n with
  | zero => exact ⟨1, fun i => i.elim0, fun i => i.elim0⟩
  | succ m =>
  have P : ∀ p : ℕ, (∀ i j : Fin (m+1), j.val < i.val + p → (A ^ p) i j = 0) ∧
      (∀ i j : Fin (m+1), j.val = i.val + p → (A ^ p) i j ≠ 0) := by
    intro p
    induction p with
    | zero =>
      constructor
      · intro i j h
        rw [pow_zero, Matrix.one_apply_ne (by intro e; subst e; omega)]
      · intro i j h
        rw [pow_zero, show i = j from Fin.ext (by omega), Matrix.one_apply_eq]
        exact one_ne_zero
    | succ p ih =>
      constructor
      · intro i j h
        rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l ≤ i
        · rw [hA i l hl, zero_mul]
        · rw [ih.1 l j (by have : i.val < l.val := not_le.1 hl
                           omega), mul_zero]
      · intro i j h
        have hj := j.isLt
        rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (⟨i.val+1, by omega⟩ : Fin (m+1))]
        · exact mul_ne_zero (hA1 _ _ rfl) (ih.2 _ _ (by dsimp only; omega))
        · intro l _ hl
          by_cases hl' : l ≤ i
          · rw [hA i l hl', zero_mul]
          · rw [ih.1 l j (by have : i.val < l.val := not_le.1 hl'
                             have : l.val ≠ i.val + 1 := fun e => hl (Fin.ext e)
                             omega), mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
  have AG : ∀ p : ℕ, A ^ p * g.inv = g.inv * (N ^ p).map (algebraMap k K) := by
    intro p
    induction p with
    | zero => rw [pow_zero, pow_zero, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
    | succ p ih =>
      rw [pow_succ', mul_assoc, ih, pow_succ', Matrix.map_mul]
      change g.inv * _ * g.val * (g.inv * _) = _
      rw [mul_assoc (g.inv * _), ← mul_assoc g.val, g.val_inv, one_mul, mul_assoc]
  have Nz : N ^ (m+1) = 0 := by
    have h0 : A ^ (m+1) = 0 := Matrix.ext fun i j => (P (m+1)).1 i j (by have := j.isLt; omega)
    have h1 := AG (m+1)
    rw [h0, zero_mul] at h1
    have h2 : (N ^ (m+1)).map (algebraMap k K) = 0 := by
      rw [← one_mul ((N ^ (m+1)).map _), ← g.val_inv, mul_assoc, ← h1, mul_zero]
    refine Matrix.ext fun i j => (algebraMap k K).injective ?_
    rw [Matrix.zero_apply, map_zero]
    exact congrFun (congrFun h2 i) j
  obtain ⟨c, hc⟩ : ∃ c, g.inv (Fin.last m) c ≠ 0 := by
    by_contra hh
    have h := congrFun (congrFun g.inv_val (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero] at h
    · exact zero_ne_one h
    · intro l _
      rw [not_not.1 (not_exists.1 hh l), zero_mul]
  let h0 : Matrix (Fin (m+1)) (Fin (m+1)) k := Matrix.of fun i j => (N ^ (m - j.val)) i c
  let J : Matrix (Fin (m+1)) (Fin (m+1)) k := Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0
  have hB : ∀ i j, (g.inv * h0.map (algebraMap k K)) i j = ∑ l, (A ^ (m - j.val)) i l * g.inv l c := by
    intro i j
    have := congrFun (congrFun (AG (m - j.val)) i) c
    rw [Matrix.mul_apply] at this
    rw [this]
    rfl
  have up : ∀ i j : Fin (m+1), j < i → (g.inv * h0.map (algebraMap k K)) i j = 0 := by
    intro i j hij
    rw [hB]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [(P _).1 i l (by have := l.isLt; have := j.isLt; have : j.val < i.val := hij; omega), zero_mul]
  have dg : ∀ i, (g.inv * h0.map (algebraMap k K)) i i ≠ 0 := by
    intro i
    have hi := i.isLt
    rw [hB, Finset.sum_eq_single (Fin.last m)]
    · exact mul_ne_zero ((P _).2 _ _ (by rw [Fin.val_last]; omega)) hc
    · intro l _ hl
      have : l.val ≠ m := fun e => hl (Fin.ext e)
      rw [(P _).1 i l (by have := l.isLt; omega), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hdet : h0.det ≠ 0 := by
    intro h
    have hd : (g.inv * h0.map (algebraMap k K)).det ≠ 0 := by
      rw [Matrix.det_of_upperTriangular (fun i j hij => up i j hij)]
      exact Finset.prod_ne_zero_iff.2 fun i _ => dg i
    apply hd
    have e : (h0.map (algebraMap k K)).det = algebraMap k K h0.det := ((algebraMap k K).map_det h0).symm
    rw [Matrix.det_mul, e, h, map_zero, mul_zero]
  have hNJ : N * h0 = h0 * J := by
    refine Matrix.ext fun i j => ?_
    have e1 : (N * h0) i j = (N ^ (m - j.val + 1)) i c := by
      rw [pow_succ']
      rfl
    rw [e1, Matrix.mul_apply]
    have hj := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0, Nat.sub_zero, Nz, Matrix.zero_apply, Finset.sum_eq_zero]
      intro l _
      change _ * (if j.val = l.val + 1 then (1:k) else 0) = 0
      rw [if_neg (by omega), mul_zero]
    · rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (m+1))]
      · change _ = (N ^ (m - (j.val - 1))) i c * (if j.val = j.val - 1 + 1 then (1:k) else 0)
        rw [if_pos (by omega), mul_one, show m - (j.val - 1) = m - j.val + 1 by omega]
      · intro l _ hl
        change _ * (if j.val = l.val + 1 then (1:k) else 0) = 0
        rw [if_neg (fun e => hl (Fin.ext (by dsimp only; omega))), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨h, hh⟩ := (Matrix.isUnit_iff_isUnit_det h0).2 (isUnit_iff_ne_zero.2 hdet)
  refine ⟨h, fun i j => ?_, fun i j hij => ?_⟩
  · rw [mul_assoc, hh, hNJ, ← hh, ← mul_assoc, h.inv_val, one_mul]
    rfl
  · rw [hh]
    exact up i j hij
