import Mathlib

theorem Conjectures.Liuxiv.UnitaryGramFlag : (∀ (R : Type) [CommRing R] (s : R ≃+* R) (t : R) (J : Ideal R),
  Function.Involutive s → t + s t = 1 → (∀ x ∈ J, s x ∈ J) →
  ∀ n : ℕ,
  let adj := fun M : Matrix (Fin n) (Fin n) R =>
    Matrix.of fun i j : Fin n => s (M j.rev i.rev)
  let flag := fun M : Matrix (Fin n) (Fin n) R =>
    (∀ i, M i i = 1) ∧ (∀ i j, j < i → M i j = 0) ∧
    ∀ i j, i < j → M i j ∈ J
  ∀ H, flag H → adj H = H →
    ∃! U, flag U ∧ U * adj U = H ∧
      (∀ i j, i < j → j.rev < i → U i j = 0) ∧
      (∀ i, i < i.rev → U i i.rev = t * (U i i.rev + s (U i i.rev)))) := by
  intro R _ s t J hs ht hJ n adj flag H hH hHadj
  let mid (f : Matrix (Fin n) (Fin n) R) (i j : Fin n) : R :=
    ∑ k ∈ Finset.Ioo i j, f i k * s (f j.rev k.rev)
  let rhs (f : Matrix (Fin n) (Fin n) R) (i j : Fin n) : R :=
    H i j - mid f i j
  let step (f : Matrix (Fin n) (Fin n) R) (i j : Fin n) : R :=
    if i = j then 1
    else if j < i then 0
    else if j.rev < i then 0
    else if i < j.rev then rhs f i j
    else t * rhs f i j
  let u : ℕ → Matrix (Fin n) (Fin n) R := Nat.rec
    (Matrix.of fun i j => if i = j then 1 else 0)
    (fun d ud => Matrix.of fun i j =>
      if j.val - i.val ≤ d then ud i j
      else step ud i j)
  have hu_zero : ∀ i j : Fin n, u 0 i j = if i = j then 1 else 0 := fun _ _ => rfl
  have hu_succ : ∀ d (i j : Fin n), u (d + 1) i j =
      if j.val - i.val ≤ d then u d i j else step (u d) i j := fun _ _ _ => rfl
  have hu_agree : ∀ {d d'} (i j : Fin n), j.val - i.val ≤ d → d ≤ d' → u d' i j = u d i j := by
    intro d d' i j h1 h2
    induction h2 with
    | refl => rfl
    | @step m hm ih =>
      rw [hu_succ, ite_eq_left (le_trans h1 hm)]
      exact ih
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => u (j.val - i.val) i j
  have hU_of_le : ∀ {d} (i j : Fin n), j.val - i.val ≤ d → u d i j = U i j := by
    intro d i j h
    exact hu_agree i j le_rfl h
  have hU_eq : ∀ i j : Fin n, U i j = step U i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      change u (i.val - i.val) i i = step U i i
      rw [Nat.sub_self, hu_zero]
      simp [step]
    · by_cases hlt : j < i
      · have h0 : j.val - i.val = 0 := by omega
        change u (j.val - i.val) i j = step U i j
        rw [h0, hu_zero]
        simp [step, hij, hlt]
      · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) hij
        have hd_pos : 0 < j.val - i.val := by omega
        set d := j.val - i.val - 1 with hd_def
        have hd1 : j.val - i.val = d + 1 := by omega
        have hstep : U i j = step (u d) i j := by
          change u (j.val - i.val) i j = step (u d) i j
          rw [hd1, hu_succ, ite_eq_right (by omega)]
        rw [hstep]
        have hmid_eq : mid (u d) i j = mid U i j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_Ioo] at hk
          have h1 : k.val - i.val ≤ d := by omega
          have h2 : k.rev.val - j.rev.val ≤ d := by
            simp only [Fin.val_rev]
            omega
          rw [hU_of_le i k h1, hU_of_le j.rev k.rev h2]
        simp only [step, rhs, hmid_eq]
  have hU_diag : ∀ i, U i i = 1 := fun i => by rw [hU_eq]; simp [step]
  have hU_low : ∀ i j, j < i → U i j = 0 := fun i j h => by
    rw [hU_eq]; simp [step, ne_of_gt h, h]
  have hU_below : ∀ i j, i < j → j.rev < i → U i j = 0 := fun i j h1 h2 => by
    rw [hU_eq]; simp [step, ne_of_lt h1, not_lt.mpr h1.le, h2]
  have hU_mem : ∀ i j, i < j → U i j ∈ J := by
    suffices ∀ d (i j : Fin n), j.val - i.val = d → i < j → U i j ∈ J by
      intro i j hij; exact this _ i j rfl hij
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd hij
      have hrhs_mem : rhs U i j ∈ J := by
        apply J.sub_mem (hH.2.2 i j hij)
        apply J.sum_mem
        intro k hk
        rw [Finset.mem_Ioo] at hk
        exact J.mul_mem_right _ (ih (k.val - i.val) (by omega) i k rfl hk.1)
      rw [hU_eq]
      simp only [step, if_neg (ne_of_lt hij), if_neg (not_lt.mpr hij.le)]
      split_ifs
      · exact J.zero_mem
      · exact hrhs_mem
      · exact J.mul_mem_left t hrhs_mem
  have hU_flag : flag U := ⟨hU_diag, hU_low, hU_mem⟩
  have hH_sym : ∀ i j, s (H j.rev i.rev) = H i j := by
    intro i j
    have := congr_fun (congr_fun hHadj i) j
    simpa [adj] using this
  have hmid_sym : ∀ (f : Matrix (Fin n) (Fin n) R) i j, s (mid f j.rev i.rev) = mid f i j := by
    intro f i j
    simp only [mid, map_sum, map_mul, hs _, Fin.rev_rev]
    refine Finset.sum_bij (fun k _ => k.rev) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioo] at hk ⊢
      exact ⟨by simpa using Fin.rev_lt_rev.mpr hk.2, by simpa using Fin.rev_lt_rev.mpr hk.1⟩
    · intro k₁ _ k₂ _ h; exact Fin.rev_injective h
    · intro k hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      rw [Finset.mem_Ioo] at hk ⊢
      exact ⟨Fin.rev_lt_rev.mpr hk.2, Fin.rev_lt_rev.mpr hk.1⟩
    · intro k _; simp [mul_comm]
  have hrhs_sym : ∀ (f : Matrix (Fin n) (Fin n) R) i j, s (rhs f j.rev i.rev) = rhs f i j := by
    intro f i j
    simp only [rhs, map_sub, hH_sym, hmid_sym]
  have hmul_eq : ∀ V : Matrix (Fin n) (Fin n) R, flag V → ∀ i j : Fin n,
      (V * adj V) i j =
        if i = j then 1
        else if j < i then 0
        else V i j + s (V j.rev i.rev) + mid V i j := by
    intro V hV i j
    simp only [Matrix.mul_apply, adj, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      rw [Finset.sum_eq_single i]
      · simp [hV.1]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · simp [hV.2.1 i k hlt]
        · simp [hV.2.1 i.rev k.rev (Fin.rev_lt_rev.mpr hgt)]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [if_neg hij]
      by_cases hlt : j < i
      · rw [if_pos hlt]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hki : k < i
        · simp [hV.2.1 i k hki]
        · have hjk : j < k := lt_of_lt_of_le hlt (not_lt.mp hki)
          simp [hV.2.1 j.rev k.rev (Fin.rev_lt_rev.mpr hjk)]
      · rw [if_neg hlt]
        have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) hij
        have hsub : ∑ k : Fin n, V i k * s (V j.rev k.rev) =
            ∑ k ∈ Finset.Icc i j, V i k * s (V j.rev k.rev) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
          rcases hk with hki | hjk
          · simp [hV.2.1 i k hki]
          · simp [hV.2.1 j.rev k.rev (Fin.rev_lt_rev.mpr hjk)]
        rw [hsub]
        have hsplit : Finset.Icc i j = insert i (insert j (Finset.Ioo i j)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hki : k = i
            · exact Or.inl hki
            · by_cases hkj : k = j
              · exact Or.inr (Or.inl hkj)
              · exact Or.inr (Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm hki), lt_of_le_of_ne h2 hkj⟩)
          · rintro (rfl | rfl | ⟨h1, h2⟩)
            · exact ⟨le_rfl, hgt.le⟩
            · exact ⟨hgt.le, le_rfl⟩
            · exact ⟨h1.le, h2.le⟩
        rw [hsplit]
        rw [Finset.sum_insert (by simp [hij, Finset.mem_Ioo])]
        rw [Finset.sum_insert (by simp [Finset.mem_Ioo])]
        simp only [hV.1, one_mul, map_one, mul_one, mid]
        ring
  have hU_mul : U * adj U = H := by
    ext i j
    rw [hmul_eq U hU_flag i j]
    by_cases hij : i = j
    · subst hij; simp [hH.1]
    · rw [if_neg hij]
      by_cases hlt : j < i
      · rw [if_pos hlt]; exact (hH.2.1 i j hlt).symm
      · rw [if_neg hlt]
        have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) hij
        suffices U i j + s (U j.rev i.rev) = rhs U i j by
          simp only [rhs] at this; linear_combination this
        by_cases hbel : j.rev < i
        · have h1 : U i j = 0 := hU_below i j hgt hbel
          have h2 : i.rev < j := by simpa using Fin.rev_lt_rev.mpr hbel
          have h3 : U j.rev i.rev = rhs U j.rev i.rev := by
            rw [hU_eq]
            have hjr : j.rev < i.rev := Fin.rev_lt_rev.mpr hgt
            have hnotbel : ¬ i < j.rev := not_lt.mpr hbel.le
            simp [step, ne_of_lt hjr, not_lt.mpr hjr.le, hnotbel, hbel]
          rw [h1, h3, zero_add, hrhs_sym]
        · by_cases habv : i < j.rev
          · have h1 : U i j = rhs U i j := by
              rw [hU_eq]; simp [step, hij, hlt, hbel, habv]
            have hjr : j.rev < i.rev := Fin.rev_lt_rev.mpr hgt
            have h2 : U j.rev i.rev = 0 := hU_below j.rev i.rev hjr (by simpa using habv)
            rw [h1, h2, map_zero, add_zero]
          · have heq : i = j.rev := le_antisymm (not_lt.mp hbel) (not_lt.mp habv)
            have hj_eq : j = i.rev := by rw [heq, Fin.rev_rev]
            subst hj_eq
            have h1 : U i i.rev = t * rhs U i i.rev := by
              rw [hU_eq]
              simp only [step, ite_eq_right hij, ite_eq_right hlt, ite_eq_right hbel, ite_eq_right habv]
            rw [Fin.rev_rev, h1, map_mul]
            have hs_rhs : s (rhs U i i.rev) = rhs U i i.rev := by
              simpa [Fin.rev_rev] using hrhs_sym U i i.rev
            rw [hs_rhs]
            calc t * rhs U i i.rev + s t * rhs U i i.rev
                = (t + s t) * rhs U i i.rev := by ring
              _ = rhs U i i.rev := by rw [ht, one_mul]
  have hU_gauge : ∀ i, i < i.rev → U i i.rev = t * (U i i.rev + s (U i i.rev)) := by
    intro i hi
    have hmul := congr_fun (congr_fun hU_mul i) i.rev
    rw [hmul_eq U hU_flag i i.rev, if_neg (ne_of_lt hi), if_neg (not_lt.mpr hi.le)] at hmul
    have heq_rhs : U i i.rev + s (U i i.rev) = rhs U i i.rev := by
      simp only [rhs, Fin.rev_rev] at hmul ⊢
      linear_combination hmul
    rw [heq_rhs, hU_eq]
    simp [step, ne_of_lt hi, not_lt.mpr hi.le]
  refine ⟨U, ⟨hU_flag, hU_mul, hU_below, hU_gauge⟩, ?_⟩
  rintro V ⟨hV_flag, hV_mul, hV_below, hV_gauge⟩
  ext i j
  suffices ∀ d (i j : Fin n), j.val - i.val = d → V i j = U i j from this _ i j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd
    by_cases hij : i = j
    · subst hij; rw [hV_flag.1, hU_flag.1]
    · by_cases hlt : j < i
      · rw [hV_flag.2.1 i j hlt, hU_flag.2.1 i j hlt]
      · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) hij
        have hmid_eq : mid V i j = mid U i j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_Ioo] at hk
          rw [ih (k.val - i.val) (by omega) i k rfl,
              ih (k.rev.val - j.rev.val) (by simp only [Fin.val_rev]; omega) j.rev k.rev rfl]
        have hrhs_eq : rhs V i j = rhs U i j := by simp only [rhs, hmid_eq]
        have heq_of_mul : ∀ W : Matrix (Fin n) (Fin n) R, flag W → W * adj W = H →
            W i j + s (W j.rev i.rev) = rhs W i j := by
          intro W hWf hWm
          have := congr_fun (congr_fun hWm i) j
          rw [hmul_eq W hWf i j, if_neg hij, if_neg hlt] at this
          simp only [rhs]; linear_combination this
        by_cases hbel : j.rev < i
        · rw [hV_below i j hgt hbel, hU_below i j hgt hbel]
        · by_cases habv : i < j.rev
          · have hjr : j.rev < i.rev := Fin.rev_lt_rev.mpr hgt
            have hV0 : V j.rev i.rev = 0 := hV_below j.rev i.rev hjr (by simpa using habv)
            have hU0 : U j.rev i.rev = 0 := hU_below j.rev i.rev hjr (by simpa using habv)
            have h1 := heq_of_mul V hV_flag hV_mul
            have h2 := heq_of_mul U hU_flag hU_mul
            rw [hV0, map_zero, add_zero] at h1
            rw [hU0, map_zero, add_zero] at h2
            rw [h1, h2, hrhs_eq]
          · have heq : i = j.rev := le_antisymm (not_lt.mp hbel) (not_lt.mp habv)
            have hj_eq : j = i.rev := by rw [heq, Fin.rev_rev]
            subst hj_eq
            have h1 := heq_of_mul V hV_flag hV_mul
            have h2 := heq_of_mul U hU_flag hU_mul
            rw [Fin.rev_rev] at h1 h2
            rw [hV_gauge i hgt, hU_gauge i hgt, h1, h2, hrhs_eq]
