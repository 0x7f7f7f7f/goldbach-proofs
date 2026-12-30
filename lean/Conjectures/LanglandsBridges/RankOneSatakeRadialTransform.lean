import Mathlib

theorem Conjectures.LanglandsBridges.RankOneSatakeRadialTransform : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R]
      (ϖ : R) (T : ℕ → Finset R) (Q : ℂ), IsDiscreteValuationRing R → Irreducible ϖ →
      (∀ r : ℕ, ∀ x : R, ∃! u : R, u ∈ T r ∧ ϖ ^ r ∣ x - u) →
      let q : ℂ := ((T 1).card : ℂ)
      Q ≠ 0 → Q^2 = q →
      let H := fun (n : ℕ) (z : ℂˣ) =>
        ∑ r ∈ Finset.range (n+1), ∑ _u ∈ (T r).filter (fun u => r = 0 ∨ r = n ∨ IsUnit u),
          Q ^ (n-r) * (Q ^ r)⁻¹ * (z.val ^ r) * ((z⁻¹).val ^ (n-r))
      (∀ z : ℂˣ, H 0 z = 1 ∧ H 1 z = Q * (z.val + (z⁻¹).val) ∧
        H 1 z ^ 2 = H 2 z + (q+1) ∧
        ∀ n : ℕ, 2 ≤ n → H 1 z * H n z = H (n+1) z + q * H (n-1) z) ∧
      (∀ m : ℤ, ∃ F : Finset ℕ, ∃ c : ℕ → ℂ, ∀ z : ℂˣ,
        z.val ^ m + (z⁻¹).val ^ m = ∑ j ∈ F, c j * H j z)) := by
  classical
  intro R _ _ ϖ T Q hD hϖ hT q hQ hq H
  have hp0 : ϖ ≠ 0 := hϖ.ne_zero
  have hnu : ∀ u : R, ¬ IsUnit u ↔ ϖ ∣ u := by
    intro u
    rw [← Ideal.mem_span_singleton, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    rfl
  choose ρ h1 h2 using hT
  have hu : ∀ r a b, a ∈ T r → b ∈ T r → ϖ ^ r ∣ a - b → a = b := fun r a b ha hb h =>
    (h2 r a a ⟨ha, by rw [sub_self]; exact dvd_zero _⟩).trans (h2 r a b ⟨hb, h⟩).symm
  have hs : ∀ r x y, ρ r x = ρ r y → ϖ ^ r ∣ x - y := by
    intro r x y h
    have e := dvd_sub (h1 r x).2 (h1 r y).2
    rw [h] at e
    convert e using 1
    ring
  have c0 : (T 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨ρ 0 0, Finset.ext fun x => ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      exact hu 0 _ _ hx (h1 0 0).1 (by rw [pow_zero]; exact one_dvd _)
    · rintro rfl
      exact (h1 0 0).1
  have cs : ∀ r, (T (r+1)).card = (T 1).card * (T r).card := by
    intro r
    rw [← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => ρ (r+1) (p.1 + ϖ * p.2)) (fun p _ => (h1 _ _).1) ?_ ?_
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
      rw [Finset.mem_product] at hp hp'
      obtain ⟨c, hc⟩ := hs _ _ _ h
      dsimp only at hc hp hp'
      have ha : a = a' := hu 1 _ _ hp.1 hp'.1 ⟨ϖ ^ r * c - (b - b'), by linear_combination hc⟩
      subst ha
      have hb : b = b' := hu r _ _ hp.2 hp'.2 ⟨c, mul_left_cancel₀ hp0 (by linear_combination hc)⟩
      rw [hb]
    · intro u hu'
      obtain ⟨c, hc⟩ := (h1 1 u).2
      obtain ⟨d, hd⟩ := (h1 r c).2
      refine ⟨(ρ 1 u, ρ r c), Finset.mem_product.2 ⟨(h1 _ _).1, (h1 _ _).1⟩, ?_⟩
      exact (h2 (r+1) _ u ⟨hu', ⟨-d, by dsimp only; linear_combination -hc - ϖ * hd⟩⟩).symm
  have cn : ∀ r, ((T (r+1)).filter (fun u => ¬ IsUnit u)).card = (T r).card := by
    intro r
    symm
    refine Finset.card_bij (fun v _ => ρ (r+1) (ϖ * v)) ?_ ?_ ?_
    · intro v _
      refine Finset.mem_filter.2 ⟨(h1 _ _).1, (hnu _).2 ?_⟩
      obtain ⟨c, hc⟩ := (h1 (r+1) (ϖ * v)).2
      exact ⟨v - ϖ ^ r * c, by linear_combination -hc⟩
    · intro a ha b hb h
      obtain ⟨c, hc⟩ := hs _ _ _ h
      exact hu r _ _ ha hb ⟨c, mul_left_cancel₀ hp0 (by linear_combination hc)⟩
    · intro u hu'
      obtain ⟨hm, hn⟩ := Finset.mem_filter.1 hu'
      obtain ⟨c, hc⟩ := (hnu u).1 hn
      obtain ⟨d, hd⟩ := (h1 r c).2
      exact ⟨ρ r c, (h1 _ _).1, (h2 (r+1) _ u ⟨hm, ⟨-d, by linear_combination -hc - ϖ * hd⟩⟩).symm⟩
  have cq : ∀ r, ((T r).card : ℂ) = Q ^ (2 * r) := by
    intro r
    induction r with
    | zero => rw [c0]; simp
    | succ r ih =>
      rw [cs, Nat.cast_mul, ih, show ((T 1).card : ℂ) = Q ^ 2 from hq.symm]
      ring
  have cu : ∀ r, (((T (r+1)).filter (fun u => IsUnit u)).card : ℂ) = Q ^ (2 * (r+1)) - Q ^ (2 * r) := by
    intro r
    have e := Finset.card_filter_add_card_filter_not (s := T (r+1)) (fun u => IsUnit u)
    rw [cn] at e
    have e' := congrArg (Nat.cast : ℕ → ℂ) e
    rw [Nat.cast_add, cq, cq] at e'
    linear_combination e'
  let S := fun (n : ℕ) (z : ℂˣ) => ∑ r ∈ Finset.range (n+1), z.val ^ r * (z⁻¹).val ^ (n-r)
  have hz : ∀ z : ℂˣ, z.val * (z⁻¹).val = 1 := fun z => z.mul_inv
  have S0 : ∀ z, S 0 z = 1 := by intro z; simp [S]
  have Sr : ∀ n z, S (n+1) z = S n z * (z⁻¹).val + z.val ^ (n+1) := by
    intro n z
    change ∑ r ∈ Finset.range (n+1+1), _ = _
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)), pow_succ, mul_assoc]
  have Sl : ∀ n z, S (n+1) z = z.val * S n z + (z⁻¹).val ^ (n+1) := by
    intro n z
    induction n with
    | zero => rw [Sr, S0]; ring
    | succ n ih =>
      rw [Sr (n+1)]
      linear_combination (z⁻¹).val * ih - z.val * Sr n z
  have S1 : ∀ z, S 1 z = z.val + (z⁻¹).val := by
    intro z
    rw [Sr, S0]; ring
  have SS : ∀ n z, S 1 z * S (n+1) z = S (n+2) z + S n z := by
    intro n z
    rw [S1]
    linear_combination -(Sl (n+1) z) + (z⁻¹).val * Sl n z + S n z * hz z
  have H0 : ∀ z, H 0 z = 1 := by
    intro z
    simp [H, c0]
  have H1 : ∀ z, H 1 z = Q * (z.val + (z⁻¹).val) := by
    intro z
    have h := cq 1
    simp only [H, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [true_or, or_true, Finset.filter_true, c0, h]
    field_simp
    simp
    ring
  have H2 : ∀ n z, H (n+2) z = Q ^ (n+2) * S (n+2) z - Q ^ n * S n z := by
    intro n z
    have a0 : ∑ _u ∈ (T 0).filter (fun u => 0 = 0 ∨ 0 = n+2 ∨ IsUnit u),
          Q ^ (n+2-0) * (Q ^ 0)⁻¹ * (z.val ^ 0) * ((z⁻¹).val ^ (n+2-0)) = Q ^ (n+2) * (z.val ^ 0 * (z⁻¹).val ^ (n+2-0)) := by
      rw [Finset.sum_const, Finset.filter_true_of_mem (fun _ _ => Or.inl rfl), c0]
      simp
    have a1 : ∑ _u ∈ (T (n+2)).filter (fun u => n+2 = 0 ∨ n+2 = n+2 ∨ IsUnit u),
          Q ^ (n+2-(n+2)) * (Q ^ (n+2))⁻¹ * (z.val ^ (n+2)) * ((z⁻¹).val ^ (n+2-(n+2))) = Q ^ (n+2) * (z.val ^ (n+2) * (z⁻¹).val ^ (n+2-(n+2))) := by
      rw [Finset.sum_const, Finset.filter_true_of_mem (fun _ _ => Or.inr (Or.inl rfl)), nsmul_eq_mul, cq, Nat.sub_self]
      field_simp
      ring
    have am : ∀ i ∈ Finset.range (n+1), ∑ _u ∈ (T (i+1)).filter (fun u => i+1 = 0 ∨ i+1 = n+2 ∨ IsUnit u),
          Q ^ (n+2-(i+1)) * (Q ^ (i+1))⁻¹ * (z.val ^ (i+1)) * ((z⁻¹).val ^ (n+2-(i+1)))
          = Q ^ (n+2) * (z.val ^ (i+1) * (z⁻¹).val ^ (n+2-(i+1))) - Q ^ n * (z.val ^ i * (z⁻¹).val ^ (n-i)) := by
      intro i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      have hf : (T (i+1)).filter (fun u => i+1 = 0 ∨ i+1 = i+k+2 ∨ IsUnit u) = (T (i+1)).filter (fun u => IsUnit u) := by
        refine Finset.filter_congr fun u _ => ?_
        constructor
        · rintro (h | h | h)
          · omega
          · omega
          · exact h
        · exact fun h => Or.inr (Or.inr h)
      rw [hf, Finset.sum_const, nsmul_eq_mul, cu, show i+k+2-(i+1) = k+1 by omega, show i+k-i = k by omega]
      have hq1 : (Q ^ (2*(i+1)) - Q ^ (2*i)) * (Q ^ (k+1) * (Q ^ (i+1))⁻¹) = Q ^ (i+k+2) - Q ^ (i+k) := by
        field_simp
        ring
      linear_combination (z.val ^ (i+1) * (z⁻¹).val ^ (k+1)) * hq1 - Q ^ (i+k) * z.val ^ i * (z⁻¹).val ^ k * hz z
    change ∑ r ∈ Finset.range (n+2+1), _ = Q ^ (n+2) * ∑ r ∈ Finset.range (n+2+1), _ - Q ^ n * ∑ r ∈ Finset.range (n+1), _
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl am, a0, a1,
      Finset.sum_range_succ (fun r => z.val ^ r * (z⁻¹).val ^ (n+2-r)), Finset.sum_range_succ' (fun r => z.val ^ r * (z⁻¹).val ^ (n+2-r)),
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have H1' : ∀ z, H 1 z = Q * S 1 z := fun z => (H1 z).trans (by rw [S1])
  refine ⟨fun z => ⟨H0 z, H1 z, ?_, ?_⟩, ?_⟩
  · rw [H1', H2, S0, ← hq]
    have := SS 0 z
    rw [S0] at this
    linear_combination Q ^ 2 * this
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [H1', H2, show m+2+1 = (m+1)+2 from rfl, H2, show m+2-1 = m+1 from rfl, ← hq]
    have e1 := SS (m+1) z
    cases m with
    | zero =>
      rw [H1', S0]
      linear_combination Q ^ 3 * e1
    | succ k =>
      rw [H2]
      have e2 := SS k z
      linear_combination Q ^ (k+4) * e1 - Q ^ (k+2) * e2
  · let V := Submodule.span ℂ (Set.range H)
    have hV : ∀ n, H n ∈ V := fun n => Submodule.subset_span ⟨n, rfl⟩
    have sV : ∀ n, S n ∈ V ∧ S (n+1) ∈ V := by
      intro n
      induction n with
      | zero =>
        constructor
        · rw [show S 0 = H 0 from funext fun z => (S0 z).trans (H0 z).symm]
          exact hV 0
        · rw [show S (0+1) = Q⁻¹ • H 1 from funext fun z => by
            rw [Pi.smul_apply, H1', smul_eq_mul, inv_mul_cancel_left₀ hQ]]
          exact V.smul_mem _ (hV 1)
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show S (n+1+1) = (Q ^ (n+2))⁻¹ • (H (n+2) + Q ^ n • S n) from funext fun z => by
          rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, H2, smul_eq_mul, smul_eq_mul, sub_add_cancel,
            inv_mul_cancel_left₀ (pow_ne_zero _ hQ)]]
        exact V.smul_mem _ (V.add_mem (hV _) (V.smul_mem _ ih.1))
    have pV : ∀ n : ℕ, (fun z : ℂˣ => z.val ^ n + (z⁻¹).val ^ n) ∈ V := by
      intro n
      match n with
      | 0 =>
        convert V.smul_mem (2:ℂ) (sV 0).1 using 1
        funext z
        rw [Pi.smul_apply, S0, smul_eq_mul, pow_zero, pow_zero]
        norm_num
      | 1 =>
        convert (sV 0).2 using 1
        funext z
        rw [S1, pow_one, pow_one]
      | (n+2) =>
        convert V.sub_mem (sV (n+1)).2 (sV n).1 using 1
        funext z
        rw [Pi.sub_apply]
        linear_combination -(Sr (n+1) z) - (z⁻¹).val * Sl n z - S n z * hz z
    intro m
    have hm : (fun z : ℂˣ => z.val ^ m + (z⁻¹).val ^ m) ∈ V := by
      obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
      · simpa only [zpow_natCast] using pV n
      · convert pV n using 1
        funext z
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Units.val_inv_eq_inv_val, inv_pow, inv_inv, add_comm]
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hm
    refine ⟨c.support, c, fun z => ?_⟩
    have := congrFun hc z
    rw [← this, Finsupp.sum, Finset.sum_apply]
    rfl
