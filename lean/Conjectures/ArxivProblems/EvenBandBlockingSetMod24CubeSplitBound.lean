import Mathlib

theorem Conjectures.ArxivProblems.EvenBandBlockingSetMod24CubeSplitBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ x : ZMod ℓ, x ^ 3 = 2) ∧ 43 ^ L.card ≤ 3 ^ (B + 1) + 1 ∧ ∀ Y : ℕ, L.card ≤ (Y / 6 + 4) + (L.filter (fun ℓ => Y < ℓ)).card ∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤ 3 ^ (B + 1) + 1) := by
  intro t B L ht hmax hL
  have hNpos : 0 < 2 ^ (6 * t - 1) + 1 := by positivity
  have hmem : ∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2 ^ (6 * t - 1) + 1 := by
    intro ℓ hℓ
    rw [hL] at hℓ
    have h := Finset.mem_filter.mp hℓ
    have hdvd := (Nat.mem_divisors.mp h.1).1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, hdvd⟩
  have hprod_dvd : (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 :=
    Finset.prod_primes_dvd (2 ^ (6 * t - 1) + 1) (fun ℓ hℓ => (hmem ℓ hℓ).1.prime) (fun ℓ hℓ => (hmem ℓ hℓ).2.2.2)
  have hprod_le : (∏ ℓ ∈ L, ℓ) ≤ 2 ^ (6 * t - 1) + 1 := Nat.le_of_dvd hNpos hprod_dvd
  have hNle : 2 ^ (6 * t - 1) + 1 ≤ 3 ^ (B + 1) + 1 := by
    have h2 : 2 ^ (6 * t - 1) * 2 = 2 ^ (6 * t) := by
      rw [← pow_succ]
      congr 1
      omega
    omega
  have hpow_le_prod : ∀ s : Finset ℕ, ∀ c : ℕ, (∀ ℓ ∈ s, c ≤ ℓ) → c ^ s.card ≤ ∏ ℓ ∈ s, ℓ := by
    intro s
    induction s using Finset.induction with
    | empty => intro c _; simp
    | insert a s ha ih =>
        intro c hc
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact Nat.mul_le_mul (hc a (Finset.mem_insert_self a s))
          (ih c (fun ℓ hℓ => hc ℓ (Finset.mem_insert_of_mem hℓ)))
  have hodd : Odd (2 ^ (6 * t - 1) + 1) := by
    obtain ⟨k, hk⟩ : ∃ k, 6 * t - 1 = k + 1 := ⟨6 * t - 2, by omega⟩
    rw [hk, pow_succ]
    exact ⟨2 ^ k, by ring⟩
  have hstruct : ∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ x : ZMod ℓ, x ^ 3 = 2 := by
    intro ℓ hℓ
    have h := hmem ℓ hℓ
    have hne2 : ℓ ≠ 2 := by
      intro h2
      obtain ⟨q, hq⟩ := h.2.2.2
      rw [h2] at hq
      exact Nat.not_even_iff_odd.mpr hodd ⟨q, by omega⟩
    haveI : Fact ℓ.Prime := ⟨h.1⟩
    have hcast : ((2 ^ (6 * t - 1) + 1 : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h.2.2.2
    push_cast at hcast
    have heq : (2 : ZMod ℓ) ^ (6 * t - 1) = -1 := by
      have := eq_neg_of_add_eq_zero_left hcast
      simpa using this
    have h6 : (2 : ZMod ℓ) ^ (6 * t) = -2 := by
      rw [show 6 * t = (6 * t - 1) + 1 by omega, pow_succ, heq]
      ring
    have hsq : IsSquare (-2 : ZMod ℓ) := by
      refine ⟨(2 : ZMod ℓ) ^ (3 * t), ?_⟩
      rw [← pow_add, show 3 * t + 3 * t = 6 * t by ring]
      exact h6.symm
    have hmod8 : ℓ % 8 = 1 ∨ ℓ % 8 = 3 :=
      (ZMod.exists_sq_eq_neg_two_iff hne2).mp hsq
    have hmod3 : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by
      by_contra hcon
      push_neg at hcon
      have hdvd3 : 3 ∣ ℓ := by omega
      rcases h.1.eq_one_or_self_of_dvd 3 hdvd3 with h1 | h1
      · omega
      · exact h.2.1 h1.symm
    have hmod24 : ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19 := by omega
    have hcube : ∃ x : ZMod ℓ, x ^ 3 = 2 := by
      refine ⟨-(2 : ZMod ℓ) ^ (2 * t), ?_⟩
      have hpow : ((2 : ZMod ℓ) ^ (2 * t)) ^ 3 = (2 : ZMod ℓ) ^ (6 * t) := by
        rw [← pow_mul]
        congr 1
        ring
      calc (-(2 : ZMod ℓ) ^ (2 * t)) ^ 3 = -(((2 : ZMod ℓ) ^ (2 * t)) ^ 3) := by ring
        _ = -((2 : ZMod ℓ) ^ (6 * t)) := by rw [hpow]
        _ = 2 := by rw [h6]; ring
    refine ⟨?_, hmod24, hcube⟩
    by_contra hlt
    push_neg at hlt
    have h2le : 2 ≤ ℓ := h.1.two_le
    have hprime : Nat.Prime ℓ := h.1
    have hne3 : ℓ ≠ 3 := h.2.1
    have hne11 : ℓ ≠ 11 := h.2.2.1
    have hsmall : ℓ = 17 ∨ ℓ = 19 ∨ ℓ = 41 := by
      interval_cases ℓ <;> first | omega | norm_num at hprime
    rcases hsmall with rfl | rfl | rfl
    · have h4 : (2 : ZMod 17) ^ (4 * (6 * t - 1)) = 1 := by
        rw [mul_comm, pow_mul, heq]
        norm_num
      have hmul : (2 : ZMod 17) ^ (4 * (6 * t - 1)) * (2 : ZMod 17) ^ 4 = 1 := by
        rw [← pow_add, show 4 * (6 * t - 1) + 4 = 8 * (3 * t) by omega, pow_mul,
          show (2 : ZMod 17) ^ 8 = 1 by
            have hcast : ((256 : ℕ) : ZMod 17) = ((1 : ℕ) : ZMod 17) :=
              (ZMod.natCast_eq_natCast_iff 256 1 17).mpr rfl
            push_cast at hcast
            rw [show (2 : ZMod 17) ^ 8 = 256 by ring]
            exact hcast, one_pow]
      rw [h4] at hmul
      have hcast : ((16 : ℕ) : ZMod 17) = ((1 : ℕ) : ZMod 17) := by
        push_cast
        linear_combination hmul
      have hmod := (ZMod.natCast_eq_natCast_iff 16 1 17).mp hcast
      norm_num [Nat.ModEq] at hmod
    · have h3 : (2 : ZMod 19) ^ (3 * (6 * t - 1)) = -1 := by
        rw [mul_comm, pow_mul, heq]
        norm_num
      have hmul : (2 : ZMod 19) ^ (3 * (6 * t - 1)) * (2 : ZMod 19) ^ 3 = 1 := by
        rw [← pow_add, show 3 * (6 * t - 1) + 3 = 18 * t by omega, pow_mul,
          show (2 : ZMod 19) ^ 18 = 1 by
            have hcast : ((262144 : ℕ) : ZMod 19) = ((1 : ℕ) : ZMod 19) :=
              (ZMod.natCast_eq_natCast_iff 262144 1 19).mpr rfl
            push_cast at hcast
            rw [show (2 : ZMod 19) ^ 18 = 262144 by ring]
            exact hcast, one_pow]
      rw [h3] at hmul
      have h19 : ((19 : ℕ) : ZMod 19) = 0 := ZMod.natCast_self 19
      push_cast at h19
      have hcast : ((11 : ℕ) : ZMod 19) = ((1 : ℕ) : ZMod 19) := by
        push_cast
        linear_combination hmul + h19
      have hmod := (ZMod.natCast_eq_natCast_iff 11 1 19).mp hcast
      norm_num [Nat.ModEq] at hmod
    · have h10 : (2 : ZMod 41) ^ (10 * (6 * t - 1)) = 1 := by
        rw [mul_comm, pow_mul, heq]
        norm_num
      have hmul : (2 : ZMod 41) ^ (10 * (6 * t - 1)) * (2 : ZMod 41) ^ 10 = 1 := by
        rw [← pow_add, show 10 * (6 * t - 1) + 10 = 20 * (3 * t) by omega, pow_mul,
          show (2 : ZMod 41) ^ 20 = 1 by
            have hcast : ((1048576 : ℕ) : ZMod 41) = ((1 : ℕ) : ZMod 41) :=
              (ZMod.natCast_eq_natCast_iff 1048576 1 41).mpr rfl
            push_cast at hcast
            rw [show (2 : ZMod 41) ^ 20 = 1048576 by ring]
            exact hcast, one_pow]
      rw [h10] at hmul
      have hcast : ((1024 : ℕ) : ZMod 41) = ((1 : ℕ) : ZMod 41) := by
        push_cast
        linear_combination hmul
      have hmod := (ZMod.natCast_eq_natCast_iff 1024 1 41).mp hcast
      norm_num [Nat.ModEq] at hmod
  have h43 : 43 ^ L.card ≤ 3 ^ (B + 1) + 1 :=
    le_trans (le_trans (hpow_le_prod L 43 (fun ℓ hℓ => (hstruct ℓ hℓ).1)) hprod_le) hNle
  refine ⟨hstruct, h43, fun Y => ⟨?_, ?_⟩⟩
  · have hcard := Finset.card_filter_add_card_filter_not (s := L) (fun ℓ => Y < ℓ)
    have hsmall : (L.filter (fun ℓ => ¬ Y < ℓ)).card ≤ Y / 6 + 4 := by
      have hle := Finset.card_le_card_of_injOn
        (fun ℓ => 4 * (ℓ / 24) + (if ℓ % 24 = 1 then 0 else if ℓ % 24 = 11 then 1 else if ℓ % 24 = 17 then 2 else 3))
        (s := L.filter (fun ℓ => ¬ Y < ℓ)) (t := Finset.range (Y / 6 + 4)) ?_ ?_
      · rwa [Finset.card_range] at hle
      · intro ℓ hℓ
        have h := Finset.mem_filter.mp hℓ
        have hleY : ℓ ≤ Y := by omega
        have h24 := (hstruct ℓ h.1).2.1
        rw [Finset.mem_coe, Finset.mem_range]
        show 4 * (ℓ / 24) + (if ℓ % 24 = 1 then 0 else if ℓ % 24 = 11 then 1 else if ℓ % 24 = 17 then 2 else 3) < Y / 6 + 4
        rcases h24 with h24 | h24 | h24 | h24 <;> simp [h24] <;> omega
      · intro a ha b hb hab
        have haL := (Finset.mem_filter.mp ha).1
        have hbL := (Finset.mem_filter.mp hb).1
        have ha24 := (hstruct a haL).2.1
        have hb24 := (hstruct b hbL).2.1
        simp only [] at hab
        rcases ha24 with ha24 | ha24 | ha24 | ha24 <;> rcases hb24 with hb24 | hb24 | hb24 | hb24 <;>
          simp [ha24, hb24] at hab <;> omega
    omega
  · have hlarge_prod : (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) ≤ ∏ ℓ ∈ L, ℓ := by
      have hprodpos : 0 < ∏ ℓ ∈ L, ℓ :=
        Finset.prod_pos (fun ℓ hℓ => (hmem ℓ hℓ).1.pos)
      apply Nat.le_of_dvd hprodpos
      refine ⟨∏ ℓ ∈ L.filter (fun ℓ => ¬ Y < ℓ), ℓ, ?_⟩
      exact (Finset.prod_filter_mul_prod_filter_not L (fun ℓ => Y < ℓ) (fun ℓ => ℓ)).symm
    have hpow : (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card
        ≤ ∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ := by
      apply hpow_le_prod
      intro ℓ hℓ
      have h := (Finset.mem_filter.mp hℓ).2
      omega
    exact le_trans (le_trans (le_trans hpow hlarge_prod) hprod_le) hNle
