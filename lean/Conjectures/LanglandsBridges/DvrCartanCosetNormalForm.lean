import Mathlib

theorem Conjectures.LanglandsBridges.DvrCartanCosetNormalForm : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R]
      (ϖ : R) (T : ℕ → Finset R), IsDiscreteValuationRing R → Irreducible ϖ →
      (∀ r : ℕ, ∀ x : R, ∃! u : R, u ∈ T r ∧ ϖ ^ r ∣ x - u) →
      ∀ (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R),
        let D : Matrix (Fin 2) (Fin 2) R := !![ϖ ^ n, 0; 0, 1]
        let B := fun r : ℕ => fun u : R =>
          (!![ϖ ^ r, u; 0, ϖ ^ (n-r)] : Matrix (Fin 2) (Fin 2) R)
        Iff (∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ, M = P.val * D * Q.val)
          (∃! z : ℕ × R, z.1 ≤ n ∧ z.2 ∈ T z.1 ∧
            (z.1 = 0 ∨ z.1 = n ∨ IsUnit z.2) ∧
            ∃ Q : (Matrix (Fin 2) (Fin 2) R)ˣ, M = B z.1 z.2 * Q.val)) := by
  classical
  intro R _ _ ϖ T hR hϖ hT n M D B
  have mk : ∀ A : Matrix (Fin 2) (Fin 2) R, IsUnit A.det → ∃ U : (Matrix (Fin 2) (Fin 2) R)ˣ, U.val = A :=
    fun A h => ⟨Matrix.nonsingInvUnit A h, rfl⟩
  have eq4 : ∀ a b c d a' b' c' d' : R, a = a' → b = b' → c = c' → d = d' →
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) = !![a', b'; c', d'] := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  have hp0 : ∀ m : ℕ, ϖ ^ m ≠ 0 := fun m => pow_ne_zero m hϖ.ne_zero
  have hpm : ∀ m : ℕ, m ≠ 0 → ϖ ^ m ∈ IsLocalRing.maximalIdeal R := fun m hm =>
    Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit) m (Nat.pos_of_ne_zero hm)
  have hnu : ∀ x : R, ¬ IsUnit x → x ∈ IsLocalRing.maximalIdeal R := fun x h => (IsLocalRing.mem_maximalIdeal _).mpr h
  have hun : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R → ¬ IsUnit x := fun x h => (IsLocalRing.mem_maximalIdeal _).mp h
  constructor
  · rintro ⟨P, Q, rfl⟩
    -- a representative without the restriction to `T`
    have h1 : ∃ r u, r ≤ n ∧ (r = 0 ∨ r = n ∨ IsUnit u) ∧ ∃ G : (Matrix (Fin 2) (Fin 2) R)ˣ, P.val * D = B r u * G.val := by
      have hPd : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
      have hPe := Matrix.eta_fin_two P.val
      generalize P.val 0 0 = p1 at hPe
      generalize P.val 0 1 = p2 at hPe
      generalize P.val 1 0 = p3 at hPe
      generalize P.val 1 1 = p4 at hPe
      rw [hPe, Matrix.det_fin_two_of] at hPd
      by_cases hd : ϖ ^ n ∣ p4
      · obtain ⟨e, he⟩ := hd
        obtain ⟨G, hG⟩ := mk !![p1 * ϖ ^ n, p2; p3, e] (by
          rw [Matrix.det_fin_two_of]
          have : p1 * ϖ ^ n * e - p2 * p3 = p1 * p4 - p2 * p3 := by rw [he]; ring
          rw [this]; exact hPd)
        refine ⟨0, 0, Nat.zero_le n, Or.inl rfl, G, ?_⟩
        rw [hG, hPe]
        change !![p1, p2; p3, p4] * !![ϖ ^ n, 0; 0, 1] = !![ϖ ^ 0, 0; 0, ϖ ^ (n-0)] * _
        rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Nat.sub_zero]
        apply eq4
        · ring
        · ring
        · ring
        · rw [he]; ring
      · have h4 : p4 ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
        obtain ⟨s, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h4 hϖ
        have hs : s < n := by
          by_contra h
          exact hd (hw ▸ Dvd.dvd.mul_left (pow_dvd_pow ϖ (not_lt.mp h)) _)
        have hsn : ϖ ^ s * ϖ ^ (n-s) = ϖ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hs.le]
        have hwi : (w : R) * ((w⁻¹ : Rˣ) : R) = 1 := w.mul_inv
        generalize hvv : ((w⁻¹ : Rˣ) : R) = v at hwi
        obtain ⟨G, hG⟩ := mk !![p1 * ϖ ^ s - p2 * v * p3, 0; p3 * ϖ ^ (n-s), (w : R)] (by
          rw [Matrix.det_fin_two_of]
          have : (p1 * ϖ ^ s - p2 * v * p3) * w - 0 * (p3 * ϖ ^ (n-s)) = p1 * p4 - p2 * p3 := by
            rw [hw]; linear_combination (-(p2 * p3)) * hwi
          rw [this]; exact hPd)
        refine ⟨n-s, p2 * v, Nat.sub_le n s, ?_, G, ?_⟩
        · rcases Nat.eq_zero_or_pos s with h0 | h0
          · right; left; rw [h0, Nat.sub_zero]
          · right; right
            have h2 : IsUnit p2 := by
              by_contra h
              refine hun _ ?_ hPd
              refine Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ (hnu _ h))
              rw [hw]; exact Ideal.mul_mem_left _ _ (hpm s h0.ne')
            rw [← hvv]; exact h2.mul (w⁻¹).isUnit
        · rw [hG, hPe]
          change !![p1, p2; p3, p4] * !![ϖ ^ n, 0; 0, 1] = !![ϖ ^ (n-s), p2 * v; 0, ϖ ^ (n-(n-s))] * _
          rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Nat.sub_sub_self hs.le]
          apply eq4
          · rw [← hsn]; ring
          · linear_combination (-p2) * hwi
          · rw [← hsn]; ring
          · rw [hw]; ring
    obtain ⟨r, u, hr, hc, G, hG⟩ := h1
    obtain ⟨u', ⟨hu', k, hk⟩, -⟩ := hT r u
    obtain ⟨K, hK⟩ := mk !![1, k; 0, 1] (by rw [Matrix.det_fin_two_of]; simp)
    have hBK : B r u = B r u' * K.val := by
      rw [hK]
      change !![ϖ ^ r, u; 0, ϖ ^ (n-r)] = !![ϖ ^ r, u'; 0, ϖ ^ (n-r)] * !![1, k; 0, 1]
      rw [Matrix.mul_fin_two]
      apply eq4
      · ring
      · linear_combination hk
      · ring
      · ring
    refine ⟨(r, u'), ⟨hr, hu', ?_, K * G * Q, ?_⟩, ?_⟩
    · by_cases h0 : r = 0
      · exact Or.inl h0
      · rcases hc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right
          by_contra hn
          have : u = u' + ϖ ^ r * k := by linear_combination hk
          refine hun u ?_ h
          rw [this]
          exact Ideal.add_mem _ (hnu _ hn) (Ideal.mul_mem_right _ _ (hpm r h0))
    · change P.val * D * Q.val = B r u' * (K.val * G.val * Q.val)
      rw [hG, hBK]; simp only [Matrix.mul_assoc]
    · rintro ⟨r', v⟩ ⟨hr', hv, -, Q', hQ'⟩
      change r' ≤ n at hr'
      change v ∈ T r' at hv
      change P.val * D * Q.val = B r' v * Q'.val at hQ'
      have hE : B r' v = B r u' * (K * G * Q * Q'⁻¹).val := by
        have h2 : B r' v = P.val * D * Q.val * (Q'⁻¹).val := by
          rw [hQ', Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        rw [h2, hG, hBK]
        change _ = B r u' * (K.val * G.val * Q.val * (Q'⁻¹).val)
        simp only [Matrix.mul_assoc]
      generalize K * G * Q * Q'⁻¹ = Y at hE
      have hYd : IsUnit Y.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Y.isUnit
      have hYe := Matrix.eta_fin_two Y.val
      generalize Y.val 0 0 = a at hYe
      generalize Y.val 0 1 = b at hYe
      generalize Y.val 1 0 = c at hYe
      generalize Y.val 1 1 = e at hYe
      rw [hYe, Matrix.det_fin_two_of] at hYd
      rw [hYe] at hE
      change !![ϖ ^ r', v; 0, ϖ ^ (n-r')] = !![ϖ ^ r, u'; 0, ϖ ^ (n-r)] * !![a, b; c, e] at hE
      rw [Matrix.mul_fin_two] at hE
      have e01 : v = ϖ ^ r * b + u' * e := congrFun (congrFun hE 0) 1
      have e10 : 0 = 0 * a + ϖ ^ (n-r) * c := congrFun (congrFun hE 1) 0
      have e11 : ϖ ^ (n-r') = 0 * b + ϖ ^ (n-r) * e := congrFun (congrFun hE 1) 1
      have hc0 : c = 0 := by
        have : ϖ ^ (n-r) * c = 0 := by linear_combination -e10
        exact (mul_eq_zero.mp this).resolve_left (hp0 _)
      have heu : IsUnit e := by
        rw [hc0, mul_zero, sub_zero] at hYd
        exact isUnit_of_mul_isUnit_right hYd
      have e11' : ϖ ^ (n-r') = ϖ ^ (n-r) * e := by linear_combination e11
      have l1 : n - r ≤ n - r' := (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp ⟨e, e11'⟩
      have l2 : n - r' ≤ n - r := by
        obtain ⟨e', he'⟩ := heu.exists_right_inv
        exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp ⟨e', by rw [e11', mul_assoc, he', mul_one]⟩
      have hrr : r' = r := by omega
      subst hrr
      have he1 : e = 1 := mul_left_cancel₀ (hp0 (n-r')) (by rw [← e11', mul_one])
      have : v = u' := by
        obtain ⟨z, -, hz⟩ := hT r' v
        rw [hz v ⟨hv, by rw [sub_self]; exact dvd_zero _⟩, hz u' ⟨hu', b, by rw [e01, he1]; ring⟩]
      rw [this]
  · rintro ⟨⟨r, u⟩, ⟨hr, -, hc, Q, hQ⟩, -⟩
    change r ≤ n at hr
    change r = 0 ∨ r = n ∨ IsUnit u at hc
    change M = B r u * Q.val at hQ
    suffices h : ∃ P Q' : (Matrix (Fin 2) (Fin 2) R)ˣ, B r u = P.val * D * Q'.val by
      obtain ⟨P, Q', h⟩ := h
      exact ⟨P, Q' * Q, by rw [hQ, h, Units.val_mul, Matrix.mul_assoc]⟩
    rcases hc with rfl | rfl | hu
    · obtain ⟨P, hP⟩ := mk !![0, 1; 1, 0] (by rw [Matrix.det_fin_two_of]; simp)
      obtain ⟨Q', hQ'⟩ := mk !![0, 1; 1, u] (by rw [Matrix.det_fin_two_of]; simp)
      refine ⟨P, Q', ?_⟩
      rw [hP, hQ']
      change !![ϖ ^ 0, u; 0, ϖ ^ (n-0)] = !![0, 1; 1, 0] * !![ϖ ^ n, 0; 0, 1] * !![0, 1; 1, u]
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Nat.sub_zero]
      apply eq4 <;> ring
    · obtain ⟨P, hP⟩ := mk !![1, u; 0, 1] (by rw [Matrix.det_fin_two_of]; simp)
      refine ⟨P, 1, ?_⟩
      rw [hP, Units.val_one, Matrix.mul_one]
      change !![ϖ ^ r, u; 0, ϖ ^ (r-r)] = !![1, u; 0, 1] * !![ϖ ^ r, 0; 0, 1]
      rw [Matrix.mul_fin_two, Nat.sub_self]
      apply eq4 <;> ring
    · obtain ⟨v, hv⟩ := hu.exists_right_inv
      obtain ⟨P, hP⟩ := mk !![0, u; -v, ϖ ^ (n-r)] (by
        rw [Matrix.det_fin_two_of]
        have : 0 * ϖ ^ (n-r) - u * -v = 1 := by linear_combination hv
        rw [this]; exact isUnit_one)
      obtain ⟨Q', hQ'⟩ := mk !![1, 0; v * ϖ ^ r, 1] (by rw [Matrix.det_fin_two_of]; simp)
      have hsn : ϖ ^ r * ϖ ^ (n-r) = ϖ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hr]
      refine ⟨P, Q', ?_⟩
      rw [hP, hQ']
      change !![ϖ ^ r, u; 0, ϖ ^ (n-r)] = !![0, u; -v, ϖ ^ (n-r)] * !![ϖ ^ n, 0; 0, 1] * !![1, 0; v * ϖ ^ r, 1]
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two, ← hsn]
      apply eq4
      · linear_combination (-(ϖ ^ r)) * hv
      · ring
      · ring
      · ring
