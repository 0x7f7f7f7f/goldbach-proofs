import Mathlib

theorem Conjectures.LanglandsBridges.PureFlagProjectionSubsetGrowth : (by
  classical
  exact
    ∀ (E H : Type) [Field E] [CharZero E] [AddCommGroup H] [Module E H]
      [FiniteDimensional E H] [Nontrivial H]
      (n : ℕ → ℕ) (Y : ℕ → Type)
      [∀ i, AddCommGroup (Y i)] [∀ i, Module E (Y i)]
      [∀ i, FiniteDimensional E (Y i)] (b : ℕ → ℕ)
      (S : ℕ → Type) [∀ j, Fintype (S j)]
      (tag : ∀ i, (D : Finset (Fin (n i))) → S D.card)
      (coh : ∀ j, S j → (Fin j → Bool) → ℤ →₀ ℕ),
      let B := fun (i : ℕ) (D : Finset (Fin (n i))) =>
        ∑ a : Fin D.card → Bool, (coh D.card (tag i D) a).sum fun _ h => h
      let levels := fun j : ℕ =>
        {m : ℕ | ∃ (i : ℕ) (D : Finset (Fin (n i))), D.card = j ∧ m = B i D}
      let top := fun j => sSup (levels j)
      (∀ N : ℕ, ∃ i, N ≤ n i) →
      (∀ i, Nonempty (Y i ≃ₗ[E] ((Fin (n i) → Fin 248) → H))) →
      (∀ i, Module.finrank E (Y i) ≤ b i) →
      (∀ i, b i ≤ ∑ D : Finset (Fin (n i)), 5^(n i-D.card) * B i D) →
      (∀ j : ℕ, (levels j).Finite ∧ top j ∈ levels j) ∧
      (∀ (x : ℝ), 0 ≤ x → x < 243 →
        ∀ N : ℕ, ∃ (i : ℕ) (D : Finset (Fin (n i))),
          N < D.card ∧ x ^ D.card < (B i D : ℝ)) ∧
      (∀ (x : ℝ), 0 ≤ x → x < 243 →
        ∀ N : ℕ, ∃ j : ℕ, N < j ∧ x ^ j < (top j : ℝ))) := by
  classical
  intro E H _ _ _ _ _ _ n Y _ _ _ b S _ tag coh B levels top hn hy hY hb
  have hlev (j : ℕ) : (levels j).Finite ∧ top j ∈ levels j := by
    let U (v : S j) := ∑ a : Fin j → Bool, (coh j v a).sum fun _ h => h
    have hf : (levels j).Finite := by
      apply (Set.finite_range U).subset
      rintro m ⟨i,D,hD,rfl⟩
      subst j
      exact ⟨tag i D,rfl⟩
    obtain ⟨i,hi⟩ := hn j
    obtain ⟨D,_,hd⟩ := Finset.exists_subset_card_eq
      (show j ≤ (Finset.univ : Finset (Fin (n i))).card by simpa using hi)
    have hne : (levels j).Nonempty := ⟨B i D,i,D,hd,rfl⟩
    exact ⟨hf, hne.csSup_mem hf⟩
  have hu (i : ℕ) (D : Finset (Fin (n i))) : (B i D : ℝ) ≤ (top D.card : ℝ) := by
    exact_mod_cast (show B i D ≤ top D.card from
      le_csSup (hlev D.card).1.bddAbove ⟨i,D,rfl,rfl⟩)
  have hs (x : ℝ) (hx : 0 ≤ x) (hx' : x < 243) (N : ℕ) :
      ∃ (i : ℕ) (D : Finset (Fin (n i))), N < D.card ∧ x ^ D.card < (B i D : ℝ) := by
    by_contra! hbad
    let q := (x+243)/2
    have hq : 1 ≤ q := by dsimp [q]; linarith
    have hxq : x ≤ q := by dsimp [q]; linarith
    obtain ⟨C,hC⟩ := (Set.finite_range (fun j : Fin (N+1) => (top j.val : ℝ))).bddAbove
    let L := max C 1
    have hL : 1 ≤ L := le_max_right _ _
    have hbnd (i : ℕ) (D : Finset (Fin (n i))) : (B i D : ℝ) ≤ L * q ^ D.card := by
      by_cases hd : N < D.card
      · exact (hbad i D hd).trans ((pow_le_pow_left₀ hx hxq _).trans
          (le_mul_of_one_le_left (pow_nonneg (by linarith : 0 ≤ q) _) hL))
      refine (hu i D).trans (le_trans ?_ (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hq)))
      exact le_trans (hC ⟨⟨D.card,by omega⟩,rfl⟩) (le_max_left _ _)
    have hp : 0 < q + 5 := by linarith
    have hr : 1 < 248 / (q+5) := (one_lt_div hp).mpr (by dsimp [q]; linarith)
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt L hr
    obtain ⟨i,hi⟩ := hn m
    have hh := hm.trans_le (pow_le_pow_right₀ hr.le hi)
    rw [div_pow, lt_div_iff₀ (pow_pos hp _)] at hh
    have hdim : 248 ^ n i ≤ b i := by
      apply le_trans _ (hY i)
      obtain ⟨e⟩ := hy i
      rw [e.finrank_eq, Module.finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    have hsum : (248:ℝ)^n i ≤ ∑ D : Finset (Fin (n i)), (5:ℝ)^(n i-D.card)*(B i D:ℝ) := by
      exact_mod_cast (hdim.trans (hb i))
    apply (not_le_of_gt hh)
    apply hsum.trans
    have he := Fintype.prod_add (fun _ : Fin (n i) => q) (fun _ => (5:ℝ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_compl] at he
    rw [he, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro D _
    exact (mul_le_mul_of_nonneg_left (hbnd i D) (by positivity)).trans_eq (by ring)
  refine ⟨hlev, hs, ?_⟩
  intro x hx hx' N
  obtain ⟨i,D,hd,he⟩ := hs x hx hx' N
  exact ⟨D.card,hd,he.trans_le (hu i D)⟩
