import Mathlib

theorem Conjectures.LanglandsBridges.V29Part9UnitaryWhittakerCocharacter : (by
  classical
  exact
    ∀ (E : Type) [Field E] (σ : E ≃+* E) (n : ℕ)
      (a : Eˣ) (U : Matrix (Fin n) (Fin n) E),
      Function.Involutive σ → σ a.val = a.val →
      let J := Matrix.of fun i j : Fin n =>
        if i.val + j.val + 1 = n then (-1 : E)^i.val else 0
      (∀ i j, j < i → U i j = 0) → (∀ i, U i i = 1) →
      (U.map σ).transpose * J * U = J →
      let D := Matrix.diagonal fun i : Fin n => a.val ^ ((n : ℤ)-1-2*(i.val : ℤ))
      let S := ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then U i j else 0
      (∀ i j : Fin n, i.val + 1 = j.val → U j.rev i.rev = σ (U i j)) ∧
        σ S = S ∧ U.det = 1 ∧ D.det = 1 ∧
        (D.map σ).transpose * J * D = J ∧
        ∀ i j : Fin n, i.val + 1 = j.val →
          (D * U * D⁻¹) i j = a.val^2 * U i j) := by
  classical
  intro E _ σ n a U _hσ hσa J hU_tri hU_diag hU_unit D S
  have h1 : ∀ i j : Fin n, i.val + 1 = j.val → U j.rev i.rev = σ (U i j) := by
    intro i j hij
    have hent := congrFun (congrFun hU_unit j) i.rev
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, J] at hent
    have hJ0 : (if j.val + i.rev.val + 1 = n then (-1 : E) ^ j.val else 0) = 0 := by
      rw [if_neg]; simp only [Fin.val_rev]; omega
    rw [hJ0] at hent
    have hij_ne : i ≠ j := by intro h; subst h; omega
    have hterm : ∀ r : Fin n,
        (∑ s : Fin n, σ (U s j) * (if s.val + r.val + 1 = n then (-1 : E) ^ s.val else 0)) *
          U r i.rev =
        if r = j.rev then (-1 : E) ^ j.val * U j.rev i.rev
        else if r = i.rev then (-1 : E) ^ i.val * σ (U i j)
        else 0 := by
      intro r
      have hsr : ∑ s : Fin n, σ (U s j) * (if s.val + r.val + 1 = n then (-1 : E) ^ s.val else 0) =
          σ (U r.rev j) * (-1 : E) ^ r.rev.val := by
        rw [Finset.sum_eq_single r.rev]
        · rw [if_pos (by simp [Fin.val_rev]; omega)]
        · intro s _ hs
          rw [if_neg (by intro heq; apply hs; ext; simp [Fin.val_rev]; omega), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsr]
      by_cases hr1 : r = j.rev
      · subst hr1
        simp [Fin.rev_rev, hU_diag, mul_comm]
      · rw [if_neg hr1]
        by_cases hr2 : r = i.rev
        · subst hr2
          simp [Fin.rev_rev, hU_diag, mul_comm]
        · rw [if_neg hr2]
          by_cases hgt : i.rev < r
          · rw [hU_tri r i.rev hgt, mul_zero]
          · have hjlt : j < r.rev := by
              rw [Fin.lt_def, Fin.val_rev]
              have hr_ne_j : r.val ≠ j.rev.val := fun h => hr1 (Fin.ext h)
              have hr_ne_i : r.val ≠ i.rev.val := fun h => hr2 (Fin.ext h)
              have hr_le : r.val ≤ i.rev.val := by
                have := not_lt.mp hgt
                exact this
              simp only [Fin.val_rev] at hr_ne_j hr_ne_i hr_le ⊢
              omega
            rw [hU_tri r.rev j hjlt, map_zero, zero_mul, zero_mul]
    simp_rw [hterm] at hent
    have hrev_ne : j.rev ≠ i.rev := fun h => hij_ne (by simpa using congrArg Fin.rev h.symm)
    rw [Finset.sum_eq_add j.rev i.rev hrev_ne] at hent
    · simp only [↓reduceIte, hrev_ne.symm] at hent
      have hpow : (-1 : E) ^ j.val = -(-1 : E) ^ i.val := by
        rw [← hij, pow_succ]; ring
      rw [hpow] at hent
      have hmul : (-1 : E) ^ i.val * (σ (U i j) - U j.rev i.rev) = 0 := by
        linear_combination hent
      have hne : (-1 : E) ^ i.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hsub : σ (U i j) - U j.rev i.rev = 0 := (mul_eq_zero.mp hmul).resolve_left hne
      exact (sub_eq_zero.mp hsub).symm
    · intro r _ hr
      rw [if_neg hr.1, if_neg hr.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : σ S = S := by
    simp only [S, map_sum]
    have heq : ∀ i j : Fin n,
        σ (if i.val + 1 = j.val then U i j else 0) =
        if j.rev.val + 1 = i.rev.val then U j.rev i.rev else 0 := by
      intro i j
      by_cases hij : i.val + 1 = j.val
      · have hij' : j.rev.val + 1 = i.rev.val := by simp [Fin.val_rev]; omega
        rw [if_pos hij, if_pos hij', h1 i j hij]
      · have hij' : ¬ (j.rev.val + 1 = i.rev.val) := by simp [Fin.val_rev]; omega
        rw [if_neg hij, if_neg hij', map_zero]
    simp_rw [heq]
    rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, (if j.rev.val + 1 = i.rev.val then U j.rev i.rev else 0)
        = ∑ j : Fin n, ∑ i : Fin n, (if j.rev.val + 1 = i.val then U j.rev i else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Equiv.sum_comp Fin.revPerm (fun i => if j.rev.val + 1 = i.val then U j.rev i else 0)
      _ = ∑ j : Fin n, ∑ i : Fin n, (if j.val + 1 = i.val then U j i else 0) := by
          exact Equiv.sum_comp Fin.revPerm (fun j => ∑ i : Fin n, if j.val + 1 = i.val then U j i else 0)
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · have hbt : U.BlockTriangular id := fun i j h => hU_tri i j h
    rw [Matrix.det_of_upperTriangular hbt]
    exact Finset.prod_eq_one fun i _ => hU_diag i
  · show (Matrix.diagonal fun i : Fin n => a.val ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ))).det = 1
    rw [Matrix.det_diagonal]
    have hprod : ∀ s : Finset (Fin n),
        ∏ i ∈ s, a.val ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ)) =
        a.val ^ ∑ i ∈ s, ((n : ℤ) - 1 - 2 * (i.val : ℤ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        simp [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ a.ne_zero]
    rw [hprod]
    have hsum0 : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ))) = 0 := by
      have hrev : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ))) =
          ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.rev.val : ℤ)) :=
        (Equiv.sum_comp Fin.revPerm _).symm
      have hneg : ∀ i : Fin n,
          ((n : ℤ) - 1 - 2 * (i.rev.val : ℤ)) = -((n : ℤ) - 1 - 2 * (i.val : ℤ)) := by
        intro i; simp [Fin.val_rev]; omega
      simp_rw [hneg] at hrev
      rw [Finset.sum_neg_distrib] at hrev
      omega
    rw [hsum0, zpow_zero]
  · ext i j
    have hDmap : D.map σ = D := by
      ext r s
      simp only [Matrix.map_apply, D, Matrix.diagonal_apply]
      split_ifs with hrs
      · rw [map_zpow₀, hσa]
      · exact map_zero σ
    rw [hDmap, Matrix.diagonal_transpose]
    simp only [Matrix.mul_apply, D, Matrix.diagonal_apply, Matrix.of_apply, J]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        by_cases hij : i.val + j.val + 1 = n
        · rw [if_pos hij]
          have hpow : a.val ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ)) *
              a.val ^ ((n : ℤ) - 1 - 2 * (j.val : ℤ)) = 1 := by
            rw [← zpow_add₀ a.ne_zero]
            have : ((n : ℤ) - 1 - 2 * (i.val : ℤ)) + ((n : ℤ) - 1 - 2 * (j.val : ℤ)) = 0 := by omega
            rw [this, zpow_zero]
          linear_combination (-1 : E) ^ i.val * hpow
        · rw [if_neg hij]; ring
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i j hij
    have hDinv : D⁻¹ = Matrix.diagonal fun k : Fin n =>
        (a.val ^ ((n : ℤ) - 1 - 2 * (k.val : ℤ)))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      simp only [D, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (α := E) (n := Fin n) using 1
      congr 1; funext k
      exact mul_inv_cancel₀ (zpow_ne_zero _ a.ne_zero)
    rw [hDinv]
    simp only [Matrix.mul_apply, D, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hpow : a.val ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ)) *
            (a.val ^ ((n : ℤ) - 1 - 2 * (j.val : ℤ)))⁻¹ = a.val ^ 2 := by
          rw [← zpow_neg, ← zpow_add₀ a.ne_zero]
          have : ((n : ℤ) - 1 - 2 * (i.val : ℤ)) + -((n : ℤ) - 1 - 2 * (j.val : ℤ)) = 2 := by omega
          rw [this]; norm_cast
        linear_combination U i j * hpow
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
