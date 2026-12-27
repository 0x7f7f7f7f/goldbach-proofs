import Mathlib

open Polynomial

private def wgt (j : ℕ) : ZMod 5 := if j % 7 = 0 then 4 else 1

private def Lfun (p : Polynomial ℤ) : ZMod 5 :=
  p.sum fun j c => (c : ZMod 5) * wgt j

private lemma LfunPlus (p q : Polynomial ℤ) : Lfun (p + q) = Lfun p + Lfun q := by
  unfold Lfun
  rw [Polynomial.sum_add_index]
  · intro i; simp
  · intro i a b; push_cast; ring

private lemma LfunZero : Lfun 0 = 0 := by
  unfold Lfun; simp

private def Lhom : Polynomial ℤ →+ ZMod 5 where
  toFun := Lfun
  map_zero' := LfunZero
  map_add' := LfunPlus

private lemma L_monomial (k : ℕ) (c : ℤ) :
    Lhom (monomial k c) = (c : ZMod 5) * wgt k := by
  show Lfun (monomial k c) = _
  unfold Lfun
  rw [Polynomial.sum_monomial_index]
  simp

private lemma L_C_mul_X_pow (k : ℕ) (c : ℤ) :
    Lhom (C c * X ^ k) = (c : ZMod 5) * wgt k := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact L_monomial k c

private lemma L_X_pow (k : ℕ) : Lhom (X ^ k : Polynomial ℤ) = wgt k := by
  have h := L_C_mul_X_pow k 1
  simpa using h

private lemma wgtShiftSeven (j : ℕ) : wgt (j + 7) = wgt j := by
  unfold wgt
  rw [show (j + 7) % 7 = j % 7 from by omega]

private lemma L_C_mul (c : ℤ) (p : Polynomial ℤ) :
    Lhom (C c * p) = (c : ZMod 5) * Lhom p := by
  have hp := Polynomial.as_sum_range_C_mul_X_pow p
  calc Lhom (C c * p)
      = ∑ i ∈ Finset.range (p.natDegree + 1),
          (c : ZMod 5) * ((p.coeff i : ZMod 5) * wgt i) := by
        conv_lhs => rw [hp, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hterm : C c * (C (p.coeff i) * X ^ i) = C (c * p.coeff i) * X ^ i := by
          rw [← mul_assoc, ← C_mul]
        rw [hterm, L_C_mul_X_pow]
        push_cast
        ring
    _ = (c : ZMod 5) * Lhom p := by
        rw [← Finset.mul_sum]
        congr 1
        conv_rhs => rw [hp, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [L_C_mul_X_pow]

private lemma L_X_pow_seven_mul (p : Polynomial ℤ) :
    Lhom (X ^ 7 * p) = Lhom p := by
  have hp := Polynomial.as_sum_range_C_mul_X_pow p
  calc Lhom (X ^ 7 * p)
      = ∑ i ∈ Finset.range (p.natDegree + 1),
          (p.coeff i : ZMod 5) * wgt (i + 7) := by
        conv_lhs => rw [hp, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hterm : X ^ 7 * (C (p.coeff i) * X ^ i)
            = C (p.coeff i) * X ^ (i + 7) := by ring
        rw [hterm, L_C_mul_X_pow]
    _ = Lhom p := by
        conv_rhs => rw [hp, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [L_C_mul_X_pow, wgtShiftSeven]

private lemma L_X_pow_seven_mul_iter (m : ℕ) (p : Polynomial ℤ) :
    Lhom (X ^ (7 * m) * p) = Lhom p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hterm : X ^ (7 * (m + 1)) * p = X ^ 7 * (X ^ (7 * m) * p) := by
      rw [show 7 * (m + 1) = 7 * m + 7 from by ring, pow_add]
      ring
    rw [hterm, L_X_pow_seven_mul, ih]

private noncomputable def Phi35 : Polynomial ℤ :=
  1 - X + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19 - X ^ 23 + X ^ 24

private lemma L_X_pow_mul_Phi35_of_lt (k : ℕ) (hk : k < 7) :
    Lhom (X ^ k * Phi35) = 0 := by
  interval_cases k
  · have hexp : X ^ 0 * Phi35 = X ^ 0 - X ^ 1 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19 - X ^ 23 + X ^ 24 := by
      unfold Phi35; ring
    rw [hexp]
    simp only [map_add, map_sub, L_X_pow]
    unfold wgt
    decide
  · have hexp : X ^ 1 * Phi35 = X ^ 1 - X ^ 2 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 11 - X ^ 12 + X ^ 13 - X ^ 14 + X ^ 15 - X ^ 17 + X ^ 18 - X ^ 19 + X ^ 20 - X ^ 24 + X ^ 25 := by
      unfold Phi35; ring
    rw [hexp]
    simp only [map_add, map_sub, L_X_pow]
    unfold wgt
    decide
  · have hexp : X ^ 2 * Phi35 = X ^ 2 - X ^ 3 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 10 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 15 + X ^ 16 - X ^ 18 + X ^ 19 - X ^ 20 + X ^ 21 - X ^ 25 + X ^ 26 := by
      unfold Phi35; ring
    rw [hexp]
    simp only [map_add, map_sub, L_X_pow]
    unfold wgt
    decide
  · have hexp : X ^ 3 * Phi35 = X ^ 3 - X ^ 4 + X ^ 8 - X ^ 9 + X ^ 10 - X ^ 11 + X ^ 13 - X ^ 14 + X ^ 15 - X ^ 16 + X ^ 17 - X ^ 19 + X ^ 20 - X ^ 21 + X ^ 22 - X ^ 26 + X ^ 27 := by
      unfold Phi35; ring
    rw [hexp]
    simp only [map_add, map_sub, L_X_pow]
    unfold wgt
    decide
  · have hexp : X ^ 4 * Phi35 = X ^ 4 - X ^ 5 + X ^ 9 - X ^ 10 + X ^ 11 - X ^ 12 + X ^ 14 - X ^ 15 + X ^ 16 - X ^ 17 + X ^ 18 - X ^ 20 + X ^ 21 - X ^ 22 + X ^ 23 - X ^ 27 + X ^ 28 := by
      unfold Phi35; ring
    rw [hexp]
    simp only [map_add, map_sub, L_X_pow]
    unfold wgt
    decide
  · have hexp : X ^ 5 * Phi35 = X ^ 5 - X ^ 6 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 15 - X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19 - X ^ 21 + X ^ 22 - X ^ 23 + X ^ 24 - X ^ 28 + X ^ 29 := by
      unfold Phi35; ring
    rw [hexp]
    simp only [map_add, map_sub, L_X_pow]
    unfold wgt
    decide
  · have hexp : X ^ 6 * Phi35 = X ^ 6 - X ^ 7 + X ^ 11 - X ^ 12 + X ^ 13 - X ^ 14 + X ^ 16 - X ^ 17 + X ^ 18 - X ^ 19 + X ^ 20 - X ^ 22 + X ^ 23 - X ^ 24 + X ^ 25 - X ^ 29 + X ^ 30 := by
      unfold Phi35; ring
    rw [hexp]
    simp only [map_add, map_sub, L_X_pow]
    unfold wgt
    decide

private lemma L_Phi35_mul (q : Polynomial ℤ) : Lhom (Phi35 * q) = 0 := by
  have hq := Polynomial.as_sum_range_C_mul_X_pow q
  calc Lhom (Phi35 * q)
      = ∑ i ∈ Finset.range (q.natDegree + 1),
          (q.coeff i : ZMod 5) * Lhom (X ^ i * Phi35) := by
        conv_lhs => rw [hq, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hterm : Phi35 * (C (q.coeff i) * X ^ i)
            = C (q.coeff i) * (X ^ i * Phi35) := by ring
        rw [hterm, L_C_mul]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hmod : Lhom (X ^ i * Phi35) = Lhom (X ^ (i % 7) * Phi35) := by
          have hi : i = 7 * (i / 7) + i % 7 := (Nat.div_add_mod i 7).symm
          nth_rewrite 1 [hi]
          rw [pow_add]
          have hterm : X ^ (7 * (i / 7)) * X ^ (i % 7) * Phi35
              = X ^ (7 * (i / 7)) * (X ^ (i % 7) * Phi35) := by ring
          rw [hterm, L_X_pow_seven_mul_iter]
        rw [hmod, L_X_pow_mul_Phi35_of_lt _ (Nat.mod_lt i (by norm_num)), mul_zero]

theorem Conjectures.ArxivProblems.CayleyFourZeta35TraceThreeColor :
    ∀ α : ℂ, IsIntegral ℤ α →
      minpoly ℤ α = (1 - Polynomial.X + Polynomial.X ^ 5 - Polynomial.X ^ 6 + Polynomial.X ^ 7 - Polynomial.X ^ 8 + Polynomial.X ^ 10 - Polynomial.X ^ 11 + Polynomial.X ^ 12 - Polynomial.X ^ 13 + Polynomial.X ^ 14 - Polynomial.X ^ 16 + Polynomial.X ^ 17 - Polynomial.X ^ 18 + Polynomial.X ^ 19 - Polynomial.X ^ 23 + Polynomial.X ^ 24 : Polynomial ℤ) →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 3,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro α hα hmin
  have hmin' : minpoly ℤ α = Phi35 := hmin
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have hrep : ∀ x : Algebra.adjoin ℤ ({α} : Set ℂ),
      ∃ p : Polynomial ℤ, Polynomial.aeval α p = (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ (Polynomial.aeval α : Polynomial ℤ →ₐ[ℤ] ℂ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ α]
      exact x.2
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, hp⟩
  choose rep hrep using hrep
  have hadj : ∀ z : ZMod 5,
      (if (z + 1).val = 0 ∧ (5 : ℕ) % 2 = 1 then (2 : Fin 3)
       else if (z + 1).val % 2 = 0 then 0 else 1) ≠
      (if z.val = 0 ∧ (5 : ℕ) % 2 = 1 then (2 : Fin 3)
       else if z.val % 2 = 0 then 0 else 1) := by
    intro z
    have hr : z.val < 5 := ZMod.val_lt z
    have hval : (z + 1).val = (z.val + 1) % 5 := by
      have h1 : z + 1 = ((z.val + 1 : ℕ) : ZMod 5) := by
        push_cast
        rw [ZMod.natCast_val]
        simp
      rw [h1, ZMod.val_natCast]
    rw [hval]
    by_cases hlt : z.val + 1 < 5
    · have k : (z.val + 1) % 5 = z.val + 1 := Nat.mod_eq_of_lt hlt
      rw [k]
      split_ifs <;> first | decide | (exfalso; omega) | (exfalso; simp_all)
    · have heq : z.val + 1 = 5 := by omega
      have hmod : (z.val + 1) % 5 = 0 := by rw [heq]
      rw [hmod]
      split_ifs <;> first | decide | (exfalso; omega) | (exfalso; simp_all)
  refine ⟨fun x => if (Lhom (rep x)).val = 0 ∧ (5 : ℕ) % 2 = 1 then 2
                    else if (Lhom (rep x)).val % 2 = 0 then 0 else 1, ?_⟩
  intro x y hxyedge
  obtain ⟨n, hn⟩ := hxyedge
  have hkey : Lhom (rep y) = Lhom (rep x) + 1 ∨
              Lhom (rep y) = Lhom (rep x) - 1 := by
    obtain ⟨s, hs, hdiff⟩ :
        ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (y : ℂ) - x = (s : ℂ) * α ^ n := by
      rcases hn with hn | hn
      · exact ⟨1, Or.inl rfl, by simpa using hn⟩
      · exact ⟨-1, Or.inr rfl, by push_cast; simpa using hn⟩
    have hzero :
        Polynomial.aeval α (rep y - rep x - Polynomial.C s * Polynomial.X ^ n) = 0 := by
      have h1 : Polynomial.aeval α (rep y - rep x - Polynomial.C s * Polynomial.X ^ n)
          = (y : ℂ) - x - (s : ℂ) * α ^ n := by
        simp [map_sub, map_mul, hrep x, hrep y]
      rw [h1, hdiff, sub_self]
    have hdvd : minpoly ℤ α ∣ rep y - rep x - Polynomial.C s * Polynomial.X ^ n := by
      have hmonic : (minpoly ℤ α).Monic := minpoly.monic hα
      set p := rep y - rep x - Polynomial.C s * Polynomial.X ^ n with hpdef
      have hdiv : p %ₘ minpoly ℤ α + minpoly ℤ α * (p /ₘ minpoly ℤ α) = p :=
        Polynomial.modByMonic_add_div p (minpoly ℤ α)
      have hr0 : p %ₘ minpoly ℤ α = 0 := by
        by_contra hr
        have hf1 : minpoly ℤ α ≠ 1 := by
          intro h0
          have h1 := minpoly.aeval ℤ α
          rw [h0] at h1
          simp at h1
        have hdeg : (p %ₘ minpoly ℤ α).natDegree < (minpoly ℤ α).natDegree :=
          Polynomial.natDegree_modByMonic_lt p hmonic hf1
        have haevalr : Polynomial.aeval α (p %ₘ minpoly ℤ α) = 0 := by
          have h1 : Polynomial.aeval α (p %ₘ minpoly ℤ α)
              + Polynomial.aeval α (minpoly ℤ α)
                * Polynomial.aeval α (p /ₘ minpoly ℤ α) = 0 := by
            have h2 := congrArg (Polynomial.aeval α) hdiv
            simpa [map_add, map_mul, hzero] using h2
          rw [minpoly.aeval] at h1
          simpa using h1
        have hdvdq : minpoly ℚ α ∣ (p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ) := by
          apply minpoly.dvd
          rw [Polynomial.aeval_map_algebraMap]
          exact haevalr
        have hmapne : (p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ) ≠ 0 := by
          intro h0
          apply hr
          have hinj : Function.Injective (algebraMap ℤ ℚ) := by
            rw [algebraMap_int_eq]
            exact Int.cast_injective
          have h2 := Polynomial.map_injective (algebraMap ℤ ℚ) hinj
          apply h2
          rw [h0]
          simp
        have hdegq : (minpoly ℚ α).natDegree
            ≤ ((p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ)).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvdq hmapne
        have hdegf : (minpoly ℚ α).natDegree = (minpoly ℤ α).natDegree := by
          rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα]
          exact hmonic.natDegree_map (algebraMap ℤ ℚ)
        have hdegmap : ((p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ)).natDegree
            ≤ (p %ₘ minpoly ℤ α).natDegree :=
          Polynomial.natDegree_map_le
        omega
      refine ⟨p /ₘ minpoly ℤ α, ?_⟩
      rw [hr0, zero_add] at hdiv
      exact hdiv.symm
    obtain ⟨q, hq⟩ := hdvd
    rw [hmin'] at hq
    have hL : Lhom (rep y - rep x - Polynomial.C s * Polynomial.X ^ n) = 0 := by
      rw [hq]
      exact L_Phi35_mul q
    have hexp : Lhom (rep y) - Lhom (rep x) - (s : ZMod 5) * wgt n = 0 := by
      have h2 := hL
      simp only [map_sub] at h2
      rw [L_C_mul, L_X_pow] at h2
      exact h2
    have hw : wgt n = 1 ∨ wgt n = 4 := by
      unfold wgt
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hprod : (s : ZMod 5) * wgt n = 1 ∨ (s : ZMod 5) * wgt n = -1 := by
      rcases hs with rfl | rfl <;> rcases hw with h | h <;> rw [h] <;> decide
    rcases hprod with h | h <;> rw [h] at hexp
    · left
      linear_combination hexp
    · right
      linear_combination hexp
  dsimp only
  rcases hkey with h | h
  · rw [h]
    exact Ne.symm (hadj _)
  · have h2 := hadj (Lhom (rep x) - 1)
    rw [sub_add_cancel] at h2
    rw [h]
    exact h2
