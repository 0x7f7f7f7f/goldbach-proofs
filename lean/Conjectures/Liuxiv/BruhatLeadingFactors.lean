import Mathlib

open scoped Matrix

section Helpers

variable {k : Type} [Field k] {n : ℕ}

private def IsLower (L : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j, i < j → L i j = 0

private def IsUnitUpper (U : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j, j ≤ i → U i j = if i = j then 1 else 0

private lemma isLower_mul {A B : Matrix (Fin n) (Fin n) k} (hA : IsLower A) (hB : IsLower B) :
    IsLower (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : i < t
  · rw [hA i t h, zero_mul]
  · rw [hB t j (lt_of_le_of_lt (not_lt.mp h) hij), mul_zero]

private lemma isUnitUpper_mul {A B : Matrix (Fin n) (Fin n) k}
    (hA : IsUnitUpper A) (hB : IsUnitUpper B) : IsUnitUpper (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [Finset.sum_eq_single i]
    · simp [hA i i le_rfl, hB i i le_rfl]
    · intro t _ hti
      rcases lt_or_gt_of_ne hti with h | h
      · simp [hA i t h.le, hti.symm]
      · simp [hB t i h.le, hti]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ite_false]
    apply Finset.sum_eq_zero
    intro t _
    by_cases hti : t ≤ i
    · have h := hA i t hti
      by_cases hit : i = t
      · subst hit
        have hb := hB i j hji
        simp [hij] at hb
        rw [hb, mul_zero]
      · simp [hit] at h
        rw [h, zero_mul]
    · have hb := hB t j (le_trans hji (le_of_not_ge hti))
      have htj : t ≠ j := ne_of_gt (lt_of_le_of_lt hji (lt_of_not_ge hti))
      simp [htj] at hb
      rw [hb, mul_zero]

private lemma eq_one_of_isLower_isUnitUpper {A : Matrix (Fin n) (Fin n) k}
    (hL : IsLower A) (hU : IsUnitUpper A) : A = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hL i j hij, ne_of_lt hij]
  · subst hij; simp [hU i i le_rfl]
  · have h := hU i j hij.le
    simp [ne_of_gt hij] at h ⊢
    exact h

private lemma det_of_isLower {L : Matrix (Fin n) (Fin n) k} (hL : IsLower L) :
    L.det = ∏ i : Fin n, L i i := by
  exact Matrix.det_of_isLowerTriangular L (fun i j hij => hL i j hij)

private lemma det_of_isUnitUpper {U : Matrix (Fin n) (Fin n) k} (hU : IsUnitUpper U) :
    U.det = 1 := by
  have htri : U.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt (show j < i from hij)
    have h : U i j = if i = j then 1 else 0 := hU i j (le_of_lt (show j < i from hij))
    rw [h]
    simp [hne]
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro i _
  have h : U i i = if i = i then 1 else 0 := hU i i le_rfl
  rw [h]
  simp

private lemma isUnitUpper_inv {U : Matrix (Fin n) (Fin n) k} (hU : IsUnitUpper U) :
    IsUnitUpper U⁻¹ := by
  have hdet : IsUnit U.det := by rw [det_of_isUnitUpper hU]; exact isUnit_one
  have hmul : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hdet
  intro i j hji
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    have hEntry := congr_fun (congr_fun hmul i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
    have hterm : ∑ t : Fin n, U⁻¹ i t * U t j = U⁻¹ i j := by
      rw [Finset.sum_eq_single j]
      · simp [hU j j le_rfl]
      · intro t _ htj
        rcases lt_or_gt_of_ne htj with hlt | hgt
        · have ht_val : t.val < m := hj ▸ hlt
          have ht_le : t ≤ i := le_trans hlt.le hji
          have hi_ne_t : i ≠ t := ne_of_gt (lt_of_lt_of_le hlt hji)
          have hinv := ih t.val ht_val t ht_le rfl
          simp [hi_ne_t] at hinv
          rw [hinv, zero_mul]
        · have hu := hU t j hgt.le
          simp [ne_of_gt hgt] at hu
          rw [hu, mul_zero]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hterm] at hEntry
    exact hEntry

private lemma minor_mul_of_lower_unitUpper {L U : Matrix (Fin n) (Fin n) k}
    (hL : IsLower L) (hU : IsUnitUpper U) {r : ℕ} (hr : r ≤ n) :
    ((L * U).submatrix (Fin.castLE hr) (Fin.castLE hr)).det =
      ∏ i : Fin r, L (Fin.castLE hr i) (Fin.castLE hr i) := by
  have hsub : (L * U).submatrix (Fin.castLE hr) (Fin.castLE hr) =
      (L.submatrix (Fin.castLE hr) (Fin.castLE hr)) *
      (U.submatrix (Fin.castLE hr) (Fin.castLE hr)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    symm
    apply Finset.sum_bij_ne_zero (fun t _ _ => Fin.castLE hr t)
    · intro t _ _; exact Finset.mem_univ _
    · intro t₁ _ _ t₂ _ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro t _ ht
      by_cases h : t.val < r
      · refine ⟨⟨t.val, h⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
        have heq : Fin.castLE hr ⟨t.val, h⟩ = t := by ext; rfl
        simpa [heq] using ht
      · exfalso
        have hlt : Fin.castLE hr i < t := by
          change i.val < t.val
          exact lt_of_lt_of_le i.isLt (Nat.le_of_not_lt h)
        exact ht (by rw [hL _ _ hlt, zero_mul])
    · intro t _ _; rfl
  rw [hsub, Matrix.det_mul]
  have hLsub : IsLower (L.submatrix (Fin.castLE hr) (Fin.castLE hr)) := by
    intro i j hij; exact hL _ _ hij
  have hUsub : IsUnitUpper (U.submatrix (Fin.castLE hr) (Fin.castLE hr)) := by
    intro i j hji
    have := hU (Fin.castLE hr i) (Fin.castLE hr j) hji
    simpa [Fin.castLE_inj] using this
  rw [det_of_isLower hLsub, det_of_isUnitUpper hUsub, mul_one]
  rfl

private lemma det_schur_step {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) k)
    (ha : A 0 0 ≠ 0) {r : ℕ} (hr : r ≤ m) :
    let S : Matrix (Fin m) (Fin m) k :=
      fun i j => A i.succ j.succ - (A 0 0)⁻¹ * A i.succ 0 * A 0 j.succ
    (A.submatrix (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE (Nat.succ_le_succ hr))).det =
      A 0 0 * (S.submatrix (Fin.castLE hr) (Fin.castLE hr)).det := by
  intro S
  set M := A.submatrix (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE (Nat.succ_le_succ hr))
  set E : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    fun i j =>
      if i = j then 1
      else if j = 0 then -(A 0 0)⁻¹ * M i 0
      else 0
  have hE_lower : IsLower E := by
    intro i j hij
    have h1 : i ≠ j := ne_of_lt hij
    have h2 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [E, h1, h2]
  have hE_det : E.det = 1 := by
    rw [det_of_isLower hE_lower]
    apply Finset.prod_eq_one
    intro i _
    simp [E]
  have hEM_00 : (E * M) 0 0 = A 0 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [E, M]
    · intro t _ ht; simp [E, ht.symm, ht]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hEM_succ0 : ∀ i : Fin r, (E * M) i.succ 0 = 0 := by
    intro i
    rw [Matrix.mul_apply]
    have hsum : ∑ t : Fin (r + 1), E i.succ t * M t 0 =
        E i.succ 0 * M 0 0 + E i.succ i.succ * M i.succ 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      refine congr_arg (E i.succ 0 * M 0 0 + ·) ?_
      refine Finset.sum_eq_single i.succ ?_ ?_
      · intro t ht hti
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        simp [E, hti.symm, ht0]
      · intro hi
        exact absurd (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩) hi
    rw [hsum]
    have hM00 : M 0 0 = A 0 0 := rfl
    simp only [E, Fin.succ_ne_zero i, ite_false, ite_true, one_mul, hM00]
    field_simp [ha]
    ring
  have hEM_sub : ∀ i j : Fin r, (E * M) i.succ j.succ = S (Fin.castLE hr i) (Fin.castLE hr j) := by
    intro i j
    rw [Matrix.mul_apply]
    have hsum : ∑ t : Fin (r + 1), E i.succ t * M t j.succ =
        E i.succ 0 * M 0 j.succ + E i.succ i.succ * M i.succ j.succ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      refine congr_arg (E i.succ 0 * M 0 j.succ + ·) ?_
      refine Finset.sum_eq_single i.succ ?_ ?_
      · intro t ht hti
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        simp [E, hti.symm, ht0]
      · intro hi
        exact absurd (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩) hi
    rw [hsum]
    simp only [E, Fin.succ_ne_zero i, ite_false, ite_true, one_mul, S, M, Matrix.submatrix_apply]
    have h0 : Fin.castLE (Nat.succ_le_succ hr) 0 = 0 := rfl
    have hi : Fin.castLE (Nat.succ_le_succ hr) i.succ = (Fin.castLE hr i).succ := rfl
    have hj : Fin.castLE (Nat.succ_le_succ hr) j.succ = (Fin.castLE hr j).succ := rfl
    rw [h0, hi, hj]
    ring
  have hdet_eq : M.det = (E * M).det := by
    rw [Matrix.det_mul, hE_det, one_mul]
  rw [hdet_eq, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, hEM_00]
    congr 1
    congr 1
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_zero, hEM_sub]
  · intro i _ hi
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp [hEM_succ0 i']
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma lu_exists_unique : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) k),
    (∀ (r : ℕ) (h : r ≤ m), (A.submatrix (Fin.castLE h) (Fin.castLE h)).det ≠ 0) →
    ∃! P : Matrix (Fin m) (Fin m) k × Matrix (Fin m) (Fin m) k,
      IsLower P.1 ∧ IsUnitUpper P.2 ∧ A = P.1 * P.2
  | 0, A, _ => by
    refine ⟨(1, 1), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
    · rintro ⟨L, U⟩ _
      ext i <;> exact Fin.elim0 i
  | m + 1, A, hmin => by
    set a := A 0 0
    have ha : a ≠ 0 := by
      have h1 := hmin 1 (Nat.succ_le_succ (Nat.zero_le m))
      simpa [Matrix.det_fin_one, a] using h1
    set b : Fin m → k := fun j => A 0 j.succ
    set c : Fin m → k := fun i => A i.succ 0
    set D : Matrix (Fin m) (Fin m) k := fun i j => A i.succ j.succ
    set S : Matrix (Fin m) (Fin m) k := fun i j => D i j - a⁻¹ * c i * b j
    have hSmin : ∀ (r : ℕ) (h : r ≤ m), (S.submatrix (Fin.castLE h) (Fin.castLE h)).det ≠ 0 := by
      intro r hr
      have hdet := det_schur_step A ha hr
      have hne := hmin (r + 1) (Nat.succ_le_succ hr)
      intro hz
      apply hne
      rw [hdet, hz, mul_zero]
    obtain ⟨⟨L', U'⟩, ⟨hL', hU', hS⟩, huniq'⟩ := lu_exists_unique m S hSmin
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) k :=
      fun i j => Fin.cases (Fin.cases a (fun _ => 0) j)
        (fun i' => Fin.cases (c i') (fun j' => L' i' j') j) i
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) k :=
      fun i j => Fin.cases (Fin.cases 1 (fun j' => a⁻¹ * b j') j)
        (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hL : IsLower L := by
      intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; simp at hij
      · intro j' _; simp [L]
      · intro i' hij; exact absurd hij (Fin.not_lt_zero _)
      · intro j' i' hij; simp only [L, Fin.cases_succ]
        exact hL' i' j' (Fin.succ_lt_succ_iff.mp hij)
    have hU : IsUnitUpper U := by
      intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro _; simp [U]
      · intro j' hji; exfalso; exact not_le_of_gt (Fin.succ_pos j') hji
      · intro i' _; simp [U, Fin.succ_ne_zero]
      · intro j' i' hji; simp only [U, Fin.cases_succ, Fin.succ_inj]
        exact hU' i' j' (Fin.succ_le_succ_iff.mp hji)
    have hLU : A = L * U := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [L, U, a]
      · intro j'
        simp only [L, U, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, b]
        field_simp [ha]
      · intro i'
        simp [L, U, c]
      · intro j' i'
        have hS' := congr_fun (congr_fun hS i') j'
        simp only [L, U, Fin.cases_zero, Fin.cases_succ]
        rw [← Matrix.mul_apply, ← hS']
        simp only [S, D]
        ring
    refine ⟨(L, U), ⟨hL, hU, hLU⟩, ?_⟩
    rintro ⟨L₂, U₂⟩ ⟨hL₂, hU₂, hLU₂⟩
    dsimp only at hL₂ hU₂ hLU₂
    have hL₂_00 : L₂ 0 0 = a := by
      have h := congr_fun (congr_fun hLU₂ 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
      have hu0 : U₂ 0 0 = 1 := by simpa using hU₂ 0 0 le_rfl
      have hrest : ∑ t : Fin m, L₂ 0 t.succ * U₂ t.succ 0 = 0 := by
        apply Finset.sum_eq_zero; intro t _
        rw [hL₂ 0 t.succ (Fin.succ_pos t), zero_mul]
      rw [hrest, add_zero, hu0, mul_one] at h
      exact h.symm
    have hU₂_0s : ∀ j' : Fin m, U₂ 0 j'.succ = a⁻¹ * b j' := by
      intro j'
      have h := congr_fun (congr_fun hLU₂ 0) j'.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
      have hrest : ∑ t : Fin m, L₂ 0 t.succ * U₂ t.succ j'.succ = 0 := by
        apply Finset.sum_eq_zero; intro t _
        rw [hL₂ 0 t.succ (Fin.succ_pos t), zero_mul]
      rw [hrest, add_zero, hL₂_00] at h
      field_simp [ha]
      simpa [b, mul_comm] using h.symm
    have hL₂_s0 : ∀ i' : Fin m, L₂ i'.succ 0 = c i' := by
      intro i'
      have h := congr_fun (congr_fun hLU₂ i'.succ) 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
      have hu0 : U₂ 0 0 = 1 := by simpa using hU₂ 0 0 le_rfl
      have hrest : ∑ t : Fin m, L₂ i'.succ t.succ * U₂ t.succ 0 = 0 := by
        apply Finset.sum_eq_zero; intro t _
        have hut : U₂ t.succ 0 = 0 := by
          have := hU₂ t.succ 0 (Fin.zero_le _)
          simp [Fin.succ_ne_zero] at this
          exact this
        rw [hut, mul_zero]
      rw [hrest, add_zero, hu0, mul_one] at h
      exact h.symm
    let L₂' : Matrix (Fin m) (Fin m) k := fun i j => L₂ i.succ j.succ
    let U₂' : Matrix (Fin m) (Fin m) k := fun i j => U₂ i.succ j.succ
    have hL₂' : IsLower L₂' := fun i j hij => hL₂ i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have hU₂' : IsUnitUpper U₂' := fun i j hji => by
      have := hU₂ i.succ j.succ (Fin.succ_le_succ_iff.mpr hji)
      simpa [Fin.succ_inj] using this
    have hS₂ : S = L₂' * U₂' := by
      ext i' j'
      have h := congr_fun (congr_fun hLU₂ i'.succ) j'.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hL₂_s0 i', hU₂_0s j'] at h
      rw [Matrix.mul_apply]
      simp only [S, D, L₂', U₂']
      have : A i'.succ j'.succ = c i' * (a⁻¹ * b j') + ∑ t : Fin m, L₂ i'.succ t.succ * U₂ t.succ j'.succ := h
      rw [this]
      ring
    have heq' : (L₂', U₂') = (L', U') := huniq' (L₂', U₂') ⟨hL₂', hU₂', hS₂⟩
    have hLeq' : L₂' = L' := congr_arg Prod.fst heq'
    have hUeq' : U₂' = U' := congr_arg Prod.snd heq'
    apply Prod.ext
    · ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [L, hL₂_00]
      · intro j'; simp [L, hL₂ 0 j'.succ (Fin.succ_pos j')]
      · intro i'; simp [L, hL₂_s0 i']
      · intro j' i'; simp [L, ← hLeq', L₂']
    · ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · have := hU₂ 0 0 le_rfl; simp [U] at this ⊢; exact this
      · intro j'; simp [U, hU₂_0s j']
      · intro i'
        have := hU₂ i'.succ 0 (Fin.zero_le _)
        simp [Fin.succ_ne_zero] at this
        simp [U, this]
      · intro j' i'; simp [U, ← hUeq', U₂']

private lemma preserve_J_of_anti_diag {J L U : Matrix (Fin n) (Fin n) k}
    (hJdet : J.det ≠ 0) (hJanti : ∀ i j : Fin n, i.val + j.val + 1 ≠ n → J i j = 0)
    (hL : IsLower L) (hU : IsUnitUpper U) (_hLdet : L.det ≠ 0)
    (hA : (L * U).transpose * J * (L * U) = J) :
    L.transpose * J * L = J ∧ U.transpose * J * U = J := by
  have hrev_eq : ∀ i j : Fin n, i.val + j.val + 1 = n ↔ j = i.rev := by
    intro i j
    constructor
    · intro h; ext; simp [Fin.val_rev]; omega
    · intro h; subst h; simp [Fin.val_rev]; omega
  have hJ_zero : ∀ i j : Fin n, j ≠ i.rev → J i j = 0 := by
    intro i j hne
    exact hJanti i j (fun h => hne ((hrev_eq i j).mp h))
  have hJ_ne : ∀ i : Fin n, J i i.rev ≠ 0 := by
    intro i hz
    apply hJdet
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    by_cases h : j = i.rev
    · subst h; exact hz
    · exact hJ_zero i j h
  let K : Matrix (Fin n) (Fin n) k := fun i j => if j = i.rev then (J j i)⁻¹ else 0
  have hKJ : K * J = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.rev]
    · simp only [K, ite_true]
      by_cases h : i = j
      · subst h
        have hne : J i.rev i ≠ 0 := by simpa [Fin.rev_rev] using hJ_ne i.rev
        simp [inv_mul_cancel₀ hne]
      · have hj : j ≠ i.rev.rev := by simpa using Ne.symm h
        simp [hJ_zero i.rev j hj, h]
    · intro t _ ht; simp [K, ht]
    · intro h; exact absurd (Finset.mem_univ i.rev) h
  have hJK : J * K = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.rev]
    · simp only [K]
      by_cases h : i = j
      · subst h
        simp [Fin.rev_rev, mul_inv_cancel₀ (hJ_ne i)]
      · have hne' : i.rev ≠ j.rev := fun heq => h (by simpa using congr_arg Fin.rev heq)
        simp [h, Ne.symm h]
    · intro t _ ht; rw [hJ_zero i t ht, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i.rev) h
  have hconj : ∀ (X : Matrix (Fin n) (Fin n) k) (i j : Fin n),
      (K * X * J) i j = (J i.rev i)⁻¹ * X i.rev j.rev * J j.rev j := by
    intro X i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
      · simp [K]
      · intro t _ ht; simp [K, ht]
      · intro h; exact absurd (Finset.mem_univ i.rev) h
    · intro t _ ht
      have hne : j ≠ t.rev := fun h => ht (by simpa [Fin.rev_rev] using congr_arg Fin.rev h.symm)
      rw [hJ_zero t j hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j.rev) h
  have hUdet : IsUnit U.det := by rw [det_of_isUnitUpper hU]; exact isUnit_one
  have hUinv_mul : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hUdet
  have hU_mul_inv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hUdet
  have hUtinv_mul : U⁻¹.transpose * U.transpose = 1 := by
    rw [← Matrix.transpose_mul, hU_mul_inv, Matrix.transpose_one]
  have hKLJ_L : (K * L.transpose * J) * L = (K * U⁻¹.transpose * J) * U⁻¹ := by
    have h1 : U.transpose * (L.transpose * J * L) * U = J := by
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hA
    have h2 : L.transpose * J * L * U = U⁻¹.transpose * J := by
      calc L.transpose * J * L * U
          = U⁻¹.transpose * (U.transpose * (L.transpose * J * L) * U) := by
              simp [← Matrix.mul_assoc, hUtinv_mul]
        _ = U⁻¹.transpose * J := by rw [h1]
    have h3 : L.transpose * J * L = U⁻¹.transpose * J * U⁻¹ := by
      calc L.transpose * J * L
          = L.transpose * J * L * U * U⁻¹ := by simp [Matrix.mul_assoc, hU_mul_inv]
        _ = U⁻¹.transpose * J * U⁻¹ := by rw [h2]
    calc (K * L.transpose * J) * L
        = K * (L.transpose * J * L) := by simp [Matrix.mul_assoc]
      _ = K * (U⁻¹.transpose * J * U⁻¹) := by rw [h3]
      _ = (K * U⁻¹.transpose * J) * U⁻¹ := by simp [Matrix.mul_assoc]
  have hKLJ_lower : IsLower (K * L.transpose * J) := by
    intro i j hij
    rw [hconj, Matrix.transpose_apply]
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    rw [hL j.rev i.rev hrev]
    simp
  have hUinv_uu : IsUnitUpper U⁻¹ := isUnitUpper_inv hU
  have hKUtJ_uu : IsUnitUpper (K * U⁻¹.transpose * J) := by
    intro i j hji
    rw [hconj, Matrix.transpose_apply]
    have hrev : i.rev ≤ j.rev := Fin.rev_le_rev.mpr hji
    rw [hUinv_uu j.rev i.rev hrev]
    by_cases h : i = j
    · subst h
      have hne : J i.rev i ≠ 0 := by simpa [Fin.rev_rev] using hJ_ne i.rev
      simp [inv_mul_cancel₀ hne]
    · have hne : j.rev ≠ i.rev := fun heq => h (by simpa using congr_arg Fin.rev heq.symm)
      simp [hne, h]
  have hLHS_lower : IsLower ((K * L.transpose * J) * L) := isLower_mul hKLJ_lower hL
  have hRHS_uu : IsUnitUpper ((K * U⁻¹.transpose * J) * U⁻¹) := isUnitUpper_mul hKUtJ_uu hUinv_uu
  have hLHS_one : (K * L.transpose * J) * L = 1 :=
    eq_one_of_isLower_isUnitUpper hLHS_lower (hKLJ_L.symm ▸ hRHS_uu)
  have hRHS_one : (K * U⁻¹.transpose * J) * U⁻¹ = 1 := hKLJ_L.symm.trans hLHS_one
  constructor
  · calc L.transpose * J * L
        = (J * K) * (L.transpose * J * L) := by rw [hJK, one_mul]
      _ = J * ((K * L.transpose * J) * L) := by simp [Matrix.mul_assoc]
      _ = J * 1 := by rw [hLHS_one]
      _ = J := mul_one J
  · have hUinv_J : U⁻¹.transpose * J * U⁻¹ = J := by
      calc U⁻¹.transpose * J * U⁻¹
          = (J * K) * (U⁻¹.transpose * J * U⁻¹) := by rw [hJK, one_mul]
        _ = J * ((K * U⁻¹.transpose * J) * U⁻¹) := by simp [Matrix.mul_assoc]
        _ = J * 1 := by rw [hRHS_one]
        _ = J := mul_one J
    have hmul_t : U.transpose * U⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, hUinv_mul, Matrix.transpose_one]
    calc U.transpose * J * U
        = U.transpose * (U⁻¹.transpose * J * U⁻¹) * U := by rw [hUinv_J]
      _ = (U.transpose * U⁻¹.transpose) * J * (U⁻¹ * U) := by simp [Matrix.mul_assoc]
      _ = 1 * J * 1 := by rw [hmul_t, hUinv_mul]
      _ = J := by simp

end Helpers

theorem Conjectures.Liuxiv.BruhatLeadingFactors : (∀ (k : Type) [Field k] (n : ℕ),
    let I := Fin n
    let M := Matrix I I k
    ∀ (J : M) (special : Bool),
    (J = 0 ∨ (J.det ≠ 0 ∧ ∀ i j : I, i.val + j.val + 1 ≠ n → J i j = 0)) →
    let groupTest := fun A : M =>
      A.det ≠ 0 ∧ A.transpose * J * A = J ∧ (special = true → A.det = 1)
    let minor := fun (A : M) (r : ℕ) (h : r ≤ n) =>
      (A.submatrix (Fin.castLE h) (Fin.castLE h)).det
    ∀ A : M, groupTest A →
    ((∀ (r : ℕ) (h : r ≤ n), minor A r h ≠ 0) ↔
      ∃! P : M × M, groupTest P.1 ∧ groupTest P.2 ∧
        (∀ i j, i < j → P.1 i j = 0) ∧
        (∀ i j, j ≤ i → P.2 i j = if i = j then 1 else 0) ∧ A = P.1 * P.2)) := by
  intro k _ n I M J special hJ groupTest minor A hA
  constructor
  · intro hmin
    obtain ⟨⟨L, U⟩, ⟨hL, hU, hLU⟩, huniq⟩ := lu_exists_unique n A hmin
    have hUdet : U.det = 1 := det_of_isUnitUpper hU
    have hLdet : L.det ≠ 0 := by
      have hdet : A.det = L.det * U.det := by rw [hLU, Matrix.det_mul]
      rw [hUdet, mul_one] at hdet
      exact hdet ▸ hA.1
    have hLdet_eq : L.det = A.det := by
      have hdet : A.det = L.det * U.det := by rw [hLU, Matrix.det_mul]
      rw [hUdet, mul_one] at hdet
      exact hdet.symm
    have hpreserve : L.transpose * J * L = J ∧ U.transpose * J * U = J := by
      rcases hJ with rfl | ⟨hJdet, hJanti⟩
      · simp
      · exact preserve_J_of_anti_diag hJdet hJanti hL hU hLdet (hLU ▸ hA.2.1)
    have hG1 : groupTest L := ⟨hLdet, hpreserve.1, fun hs => hLdet_eq ▸ hA.2.2 hs⟩
    have hG2 : groupTest U := ⟨by rw [hUdet]; exact one_ne_zero, hpreserve.2, fun _ => hUdet⟩
    refine ⟨(L, U), ⟨hG1, hG2, hL, hU, hLU⟩, ?_⟩
    rintro ⟨L₂, U₂⟩ ⟨_, _, hL₂, hU₂, hLU₂⟩
    exact huniq (L₂, U₂) ⟨hL₂, hU₂, hLU₂⟩
  · rintro ⟨⟨L, U⟩, ⟨hG1, _, hL, hU, hLU⟩, _⟩ r hr
    dsimp only [minor]
    rw [hLU, minor_mul_of_lower_unitUpper hL hU hr]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hLdet : L.det ≠ 0 := hG1.1
    rw [det_of_isLower hL] at hLdet
    exact (Finset.prod_ne_zero_iff.mp hLdet) (Fin.castLE hr i) (Finset.mem_univ _)
