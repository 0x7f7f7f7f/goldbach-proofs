import Mathlib

theorem Conjectures.LanglandsBridges.PureSubsetGrowth : (by
  classical
  exact
    ∀ (ι : Type) (n : ι → ℕ) (B : ∀ i : ι, Finset (Fin (n i)) → ℝ)
      (a w : ℝ), 0 ≤ w → w < a →
      (∀ k : ℕ, ∃ i : ι, k ≤ n i) →
      (∀ (i : ι) (D : Finset (Fin (n i))), 0 ≤ B i D) →
      (∀ k : ℕ, ∃ C : ℝ, ∀ (i : ι) (D : Finset (Fin (n i))), D.card = k → B i D ≤ C) →
      (∀ i : ι, a ^ (n i) ≤
        ∑ D ∈ (Finset.univ : Finset (Fin (n i))).powerset,
          w ^ (n i - D.card) * B i D) →
      ∀ q : ℝ, 0 < q → q + w < a →
        ∀ (M : ℝ) (k : ℕ), ∃ (i : ι) (D : Finset (Fin (n i))),
          k ≤ D.card ∧ M * q ^ D.card < B i D) := by
  classical
  intro ι n B a w hw hwa hn hB hc hl q hq hqa M k
  by_contra! h
  have small (r : ℕ) : ∃ C : ℝ, ∀ (i : ι) (D : Finset (Fin (n i))), D.card < r → B i D ≤ C * q ^ D.card := by
    induction r with
    | zero => exact ⟨0, fun i D hd => False.elim (Nat.not_lt_zero _ hd)⟩
    | succ r ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨A, hA⟩ := hc r
      refine ⟨max C (A / q ^ r), ?_⟩
      intro i D hd
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with he | he
      · exact (hC i D he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [he]
        exact (hA i D he).trans ((div_le_iff₀ (pow_pos hq r)).mp (le_max_right _ _))
  obtain ⟨C, hC⟩ := small k
  let L := max C M
  have hb (i : ι) (D : Finset (Fin (n i))) : B i D ≤ L * q ^ D.card := by
    rcases lt_or_ge D.card k with hd | hd
    · exact (hC i D hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (h i D hd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hwq : 0 < q + w := by positivity
  have ha : 1 < a / (q + w) := (one_lt_div hwq).mpr hqa
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt L ha
  obtain ⟨i, hi⟩ := hn r
  have he := hr.trans_le (pow_le_pow_right₀ ha.le hi)
  rw [div_pow, lt_div_iff₀ (pow_pos hwq _)] at he
  refine (not_lt_of_ge ((hl i).trans ?_)) he
  have hs := Finset.prod_add (fun _ : Fin (n i) => q) (fun _ => w) Finset.univ
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hs
  rw [hs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hd
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hd),
    Finset.card_univ, Fintype.card_fin, ← mul_assoc, mul_comm (L * _)]
  exact mul_le_mul_of_nonneg_left (hb i D) (by positivity)
