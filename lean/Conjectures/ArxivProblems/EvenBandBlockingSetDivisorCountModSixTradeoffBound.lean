import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.ArxivProblems.EvenBandBlockingSetDivisorCountModSixTradeoffBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ) ∧ 6 * t - 1 ≤ 2 * B + 2 ∧ 5 * (6 * t - 1) ≤ 8 * B + 11 ∧ ∀ Y : ℕ, ∃ D : Finset ℕ, ∃ f : ℕ → ℕ, D = (6 * t - 1).divisors.filter (fun d => 7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) ∧ (∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2 ^ (f ℓ) + 1 ∧ 2 * f ℓ ∣ ℓ - 1) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ ∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10)) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ D.card * Nat.sqrt (Y / 10) ∧ D.card ≤ (6 * t - 1).divisors.card ∧ D.card ≤ 2 * Nat.sqrt (6 * t - 1) ∧ D.card ≤ 2 * Nat.sqrt (2 * B + 2) ∧ D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3 + 1) ∧ D.card ≤ 2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (2 * Nat.sqrt (2 * B + 2)) * Nat.sqrt (Y / 10) ∧ (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * Nat.sqrt (Y / 10) ∧ (∀ d ∈ D, 10 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ^ 2 ≤ Y) ∧ L.card ≤ D.card * Nat.sqrt (Y / 10) + (L.filter (fun ℓ => Y < ℓ)).card ∧ L.card ≤ ((Y / 6 + 4) - 7) + (L.filter (fun ℓ => Y < ℓ)).card ∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤ 3 ^ (B + 1) + 1 ∧ (∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * (2 * Nat.sqrt (2 * B + 2) * s) + (B + 1)) ∧ ∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 → k * L.card ≤ k * ((2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * s) + (B + 1)) := by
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
  have hstruct : ∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ := by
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
    have hge : 43 ≤ ℓ := by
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
    have hcop : Nat.Coprime 2 ℓ :=
      (Nat.coprime_primes Nat.prime_two h.1).mpr (Ne.symm hne2)
    set u : (ZMod ℓ)ˣ := ZMod.unitOfCoprime 2 hcop with hu
    have huval : (u : ZMod ℓ) = 2 := ZMod.coe_unitOfCoprime 2 hcop
    have hum : u ^ (6 * t - 1) ≠ 1 := by
      intro hcon
      have hv : ((u ^ (6 * t - 1) : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by
        rw [hcon]
        simp
      rw [Units.val_pow_eq_pow_val, huval, heq] at hv
      have h2z : ((2 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        linear_combination -hv
      have hdvd2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2z
      have hle2 : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      omega
    have hu2m : u ^ (2 * (6 * t - 1)) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, huval, show 2 * (6 * t - 1) = (6 * t - 1) * 2 by ring,
        pow_mul, heq]
      simp
    have hord_dvd : orderOf u ∣ 2 * (6 * t - 1) :=
      orderOf_dvd_iff_pow_eq_one.mpr hu2m
    have hord_not : ¬ orderOf u ∣ 6 * t - 1 :=
      fun hd => hum (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hord_even : Even (orderOf u) := by
      by_contra hcon
      have hcop2 : Nat.Coprime (orderOf u) 2 := by
        apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact fun hdvd => hcon (even_iff_two_dvd.mpr hdvd)
      exact hord_not (hcop2.dvd_of_dvd_mul_left hord_dvd)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, orderOf u = 2 * d := even_iff_two_dvd.mp hord_even
    have hdvd_m : d ∣ 6 * t - 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by norm_num)
      rwa [hd] at hord_dvd
    have hdpos : 0 < d := by
      have hpos : 0 < orderOf u := orderOf_pos u
      omega
    have hpowd_ne : (2 : ZMod ℓ) ^ d ≠ 1 := by
      intro hcon
      have hud : u ^ d = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, huval, hcon]
        simp
      have hdvd : orderOf u ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hud
      rw [hd] at hdvd
      have hle : 2 * d ≤ d := Nat.le_of_dvd hdpos hdvd
      omega
    have hpowd_sq : ((2 : ZMod ℓ) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, show d * 2 = 2 * d by ring, ← hd, ← huval,
        ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
      simp
    have hpowd : (2 : ZMod ℓ) ^ d = -1 := by
      have hfact : ((2 : ZMod ℓ) ^ d - 1) * ((2 : ZMod ℓ) ^ d + 1) = 0 := by
        linear_combination hpowd_sq
      rcases mul_eq_zero.mp hfact with hfact | hfact
      · exact absurd (eq_of_sub_eq_zero hfact) hpowd_ne
      · linear_combination hfact
    have hdvd_nat : ℓ ∣ 2 ^ d + 1 := by
      have hcast0 : ((2 ^ d + 1 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        rw [hpowd]
        ring
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast0
    have h3not : ¬ 3 ∣ d := by
      intro h3
      have h3m : 3 ∣ 6 * t - 1 := dvd_trans h3 hdvd_m
      obtain ⟨k, hk⟩ := h3m
      omega
    have hodd_d : Odd d := by
      by_contra hcon
      have h2d : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hcon)
      have h2m : 2 ∣ 6 * t - 1 := dvd_trans h2d hdvd_m
      obtain ⟨k, hk⟩ := h2m
      omega
    have hdge7 : 7 ≤ d := by
      by_contra hlt
      push_neg at hlt
      have hmod2 : d % 2 = 1 := Nat.odd_iff.mp hodd_d
      have hmod3 : d % 3 ≠ 0 := by
        intro hmod
        exact h3not (Nat.dvd_of_mod_eq_zero hmod)
      have hcases : d = 1 ∨ d = 5 := by omega
      rcases hcases with rfl | rfl
      · norm_num at hdvd_nat
        have hle : ℓ ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd_nat
        omega
      · norm_num at hdvd_nat
        have hle : ℓ ≤ 33 := Nat.le_of_dvd (by norm_num) hdvd_nat
        omega
    have h2d_dvd : 2 * d ∣ ℓ - 1 := by
      have hcard : orderOf u ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime h.1, hd] at hcard
      exact hcard
    have hle_ell : 2 * d + 1 ≤ ℓ := by
      have hle : 2 * d ≤ ℓ - 1 := Nat.le_of_dvd (by omega) h2d_dvd
      omega
    exact ⟨hge, hmod24, d, hdge7, hdvd_m, h3not, hodd_d, hdvd_nat, h2d_dvd, hle_ell⟩
  have hgroup : ∀ d : ℕ, ∀ S : Finset ℕ, 0 < d → S ⊆ L →
      (∀ ℓ ∈ S, ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1) →
      (∏ ℓ ∈ S, ℓ) ∣ 2 ^ d + 1 ∧ 43 ^ S.card ≤ 2 ^ d + 1 ∧
      (2 * d + 1) ^ S.card ≤ 2 ^ d + 1 ∧ (d ≤ 10 → S.card ≤ 1) ∧
      (d ≤ 16 → S.card ≤ 2) ∧ (d ≤ 21 → S.card ≤ 3) ∧ (d ≤ 27 → S.card ≤ 4) ∧
      ∀ Y : ℕ, (∀ ℓ ∈ S, ℓ ≤ Y) → S.card ≤ Y / (2 * d) := by
    intro d S hdpos hSL hS
    have hprod_dvd : (∏ ℓ ∈ S, ℓ) ∣ 2 ^ d + 1 :=
      Finset.prod_primes_dvd (2 ^ d + 1)
        (fun ℓ hℓ => (hmem ℓ (hSL hℓ)).1.prime) (fun ℓ hℓ => (hS ℓ hℓ).1)
    have hprod_le : (∏ ℓ ∈ S, ℓ) ≤ 2 ^ d + 1 :=
      Nat.le_of_dvd (by positivity) hprod_dvd
    have h43S : 43 ^ S.card ≤ 2 ^ d + 1 :=
      le_trans (hpow_le_prod S 43 (fun ℓ hℓ => (hstruct ℓ (hSL hℓ)).1)) hprod_le
    have h2dS : (2 * d + 1) ^ S.card ≤ 2 ^ d + 1 := by
      apply le_trans _ hprod_le
      apply hpow_le_prod
      intro ℓ hℓ
      have hge : 43 ≤ ℓ := (hstruct ℓ (hSL hℓ)).1
      have hle : 2 * d ≤ ℓ - 1 := Nat.le_of_dvd (by omega) (hS ℓ hℓ).2
      omega
    have hcap : ∀ c e : ℕ, d ≤ e → 2 ^ e + 1 < 43 ^ (c + 1) → S.card ≤ c := by
      intro c e hde hlt
      by_contra hcon
      push_neg at hcon
      have h1 : 43 ^ (c + 1) ≤ 43 ^ S.card :=
        Nat.pow_le_pow_right (by norm_num) hcon
      have h2 : 2 ^ d + 1 ≤ 2 ^ e + 1 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hde
        omega
      omega
    refine ⟨hprod_dvd, h43S, h2dS, fun hd => hcap 1 10 hd (by norm_num),
      fun hd => hcap 2 16 hd (by norm_num), fun hd => hcap 3 21 hd (by norm_num),
      fun hd => hcap 4 27 hd (by norm_num), ?_⟩
    intro Y hY
    have hle := Finset.card_le_card_of_injOn
      (fun ℓ => (ℓ - 1) / (2 * d) - 1)
      (s := S) (t := Finset.range (Y / (2 * d))) ?_ ?_
    · rwa [Finset.card_range] at hle
    · intro ℓ hℓ
      have hge : 43 ≤ ℓ := (hstruct ℓ (hSL hℓ)).1
      obtain ⟨k, hk⟩ := (hS ℓ hℓ).2
      have hkpos : 0 < k := by
        by_contra hcon
        push_neg at hcon
        interval_cases k
        simp at hk
        omega
      have hdiv : (ℓ - 1) / (2 * d) = k := by
        rw [hk]
        exact Nat.mul_div_cancel_left k (by omega)
      have hkY : k ≤ Y / (2 * d) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)]
        have hleY : ℓ ≤ Y := hY ℓ hℓ
        have : k * (2 * d) = ℓ - 1 := by rw [hk]; ring
        omega
      rw [Finset.mem_coe, Finset.mem_range]
      show (ℓ - 1) / (2 * d) - 1 < Y / (2 * d)
      rw [hdiv]
      omega
    · intro a ha b hb hab
      have hage : 43 ≤ a := (hstruct a (hSL ha)).1
      have hbge : 43 ≤ b := (hstruct b (hSL hb)).1
      obtain ⟨ka, hka⟩ := (hS a ha).2
      obtain ⟨kb, hkb⟩ := (hS b hb).2
      have hapos : 0 < ka := by
        by_contra hcon
        push_neg at hcon
        interval_cases ka
        simp at hka
        omega
      have hbpos : 0 < kb := by
        by_contra hcon
        push_neg at hcon
        interval_cases kb
        simp at hkb
        omega
      have hdiva : (a - 1) / (2 * d) = ka := by
        rw [hka]
        exact Nat.mul_div_cancel_left ka (by omega)
      have hdivb : (b - 1) / (2 * d) = kb := by
        rw [hkb]
        exact Nat.mul_div_cancel_left kb (by omega)
      change (a - 1) / (2 * d) - 1 = (b - 1) / (2 * d) - 1 at hab
      rw [hdiva, hdivb] at hab
      have hkk : ka = kb := by omega
      rw [hkk] at hka
      omega
  have hex : ∀ ℓ : ℕ, ∃ d : ℕ, ℓ ∈ L → 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧
      ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 := by
    intro ℓ
    by_cases hℓ : ℓ ∈ L
    · obtain ⟨-, -, d, hd7, hdvd, hd3, hdodd, hℓd, h2d, -⟩ := hstruct ℓ hℓ
      exact ⟨d, fun _ => ⟨hd7, hdvd, hd3, hdodd, hℓd, h2d⟩⟩
    · exact ⟨7, fun h => (hℓ h).elim⟩
  choose f hf using hex
  set D : Finset ℕ := (6 * t - 1).divisors.filter (fun d => 7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) with hD
  have hfD : ∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2 ^ (f ℓ) + 1 ∧ 2 * f ℓ ∣ ℓ - 1 := by
    intro ℓ hℓ
    obtain ⟨hd7, hdvd, hd3, hdodd, hℓd, h2d⟩ := hf ℓ hℓ
    refine ⟨?_, hℓd, h2d⟩
    rw [hD, Finset.mem_filter]
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hd7, hd3, hdodd⟩
  have hDprop : ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD, Finset.mem_filter] at hd
    exact ⟨hd.2.1, (Nat.mem_divisors.mp hd.1).1, hd.2.2.1, hd.2.2.2⟩
  have hfiber : ∀ Y : ℕ, ∀ d ∈ D,
      10 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ^ 2 ≤ Y ∧
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤
        min (Y / (2 * d)) (Nat.sqrt (Y / 10)) := by
    intro Y d hd
    set S : Finset ℕ := L.filter (fun ℓ => ℓ ≤ Y) with hSdef
    obtain ⟨hd7, -, -, -⟩ := hDprop d hd
    set m := (S.filter (fun ℓ => f ℓ = d)).card with hm
    have hsub : S.filter (fun ℓ => f ℓ = d) ⊆ L := by
      intro ℓ hℓ
      have h1 := (Finset.mem_filter.mp hℓ).1
      rw [hSdef] at h1
      exact (Finset.mem_filter.mp h1).1
    have hprop : ∀ ℓ ∈ S.filter (fun ℓ => f ℓ = d), ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 := by
      intro ℓ hℓ
      have hℓL : ℓ ∈ L := hsub hℓ
      have hfeq : f ℓ = d := (Finset.mem_filter.mp hℓ).2
      obtain ⟨-, h1, h2⟩ := hfD ℓ hℓL
      rw [hfeq] at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨-, h43, -, -, -, -, -, hcount⟩ :=
      hgroup d (S.filter (fun ℓ => f ℓ = d)) (by omega) hsub hprop
    have hmY : m ≤ Y / (2 * d) := by
      apply hcount
      intro ℓ hℓ
      have h1 := (Finset.mem_filter.mp hℓ).1
      rw [hSdef] at h1
      exact (Finset.mem_filter.mp h1).2
    have h5m : 5 * m ≤ d := by
      by_contra hcon
      push_neg at hcon
      have h32 : 32 ^ m ≤ 43 ^ m := Nat.pow_le_pow_left (by norm_num) m
      have hpow : (32 : ℕ) ^ m = 2 ^ (5 * m) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
      have hle : 2 ^ (d + 1) ≤ 2 ^ (5 * m) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 128 ≤ 2 ^ d := by
        have h7 : (2 : ℕ) ^ 7 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd7
        norm_num at h7
        exact h7
      have hsucc : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hcontra : 2 ^ (d + 1) ≤ 2 ^ d + 1 :=
        le_trans hle (by rw [← hpow]; exact le_trans h32 h43)
      omega
    have hmY2 : m * (2 * d) ≤ Y :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mp hmY
    have h10 : 10 * m ^ 2 ≤ Y := by
      calc 10 * m ^ 2 = (5 * m) * (2 * m) := by ring
        _ ≤ d * (2 * m) := Nat.mul_le_mul_right (2 * m) h5m
        _ = m * (2 * d) := by ring
        _ ≤ Y := hmY2
    have hsqrt : m ≤ Nat.sqrt (Y / 10) := by
      apply Nat.le_sqrt.mpr
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 10)]
      have : m * m * 10 = 10 * m ^ 2 := by ring
      omega
    exact ⟨h10, le_min hmY hsqrt⟩
  have hsmall_min : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      ∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10)) := by
    intro Y
    have hsum : (L.filter (fun ℓ => ℓ ≤ Y)).card =
        ∑ d ∈ D, ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro ℓ hℓ
      exact (hfD ℓ (Finset.mem_filter.mp hℓ).1).1
    rw [hsum]
    exact Finset.sum_le_sum (fun d hd => (hfiber Y d hd).2)
  have hsmall_sqrt : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      D.card * Nat.sqrt (Y / 10) := by
    intro Y
    apply le_trans (hsmall_min Y)
    calc (∑ d ∈ D, min (Y / (2 * d)) (Nat.sqrt (Y / 10)))
        ≤ ∑ _d ∈ D, Nat.sqrt (Y / 10) :=
          Finset.sum_le_sum (fun d _ => min_le_right _ _)
      _ = D.card * Nat.sqrt (Y / 10) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcard_split : ∀ Y : ℕ, L.card = (L.filter (fun ℓ => ℓ ≤ Y)).card +
      (L.filter (fun ℓ => Y < ℓ)).card := by
    intro Y
    have h := Finset.card_filter_add_card_filter_not (s := L) (fun ℓ => Y < ℓ)
    have heq : L.filter (fun ℓ => ¬ Y < ℓ) = L.filter (fun ℓ => ℓ ≤ Y) := by
      apply Finset.filter_congr
      intro ℓ _
      omega
    rw [heq] at h
    omega
  have hold_small : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤ (Y / 6 + 4) - 7 := by
    intro Y
    set S : Finset ℕ := L.filter (fun ℓ => ℓ ≤ Y) with hSdef
    have hle := Finset.card_le_card_of_injOn
      (fun ℓ => (4 * (ℓ / 24) + (if ℓ % 24 = 1 then 0 else if ℓ % 24 = 11 then 1 else if ℓ % 24 = 17 then 2 else 3)) - 7)
      (s := S) (t := Finset.range ((Y / 6 + 4) - 7)) ?_ ?_
    · rwa [Finset.card_range] at hle
    · intro ℓ hℓ
      rw [hSdef] at hℓ
      have h := Finset.mem_filter.mp hℓ
      have h24 := (hstruct ℓ h.1).2.1
      have hge : 43 ≤ ℓ := (hstruct ℓ h.1).1
      rw [Finset.mem_coe, Finset.mem_range]
      show (4 * (ℓ / 24) + (if ℓ % 24 = 1 then 0 else if ℓ % 24 = 11 then 1 else if ℓ % 24 = 17 then 2 else 3)) - 7 < (Y / 6 + 4) - 7
      rcases h24 with h24 | h24 | h24 | h24 <;> simp [h24] <;> omega
    · intro a ha b hb hab
      rw [hSdef] at ha hb
      have haL := (Finset.mem_filter.mp ha).1
      have hbL := (Finset.mem_filter.mp hb).1
      have ha24 := (hstruct a haL).2.1
      have hb24 := (hstruct b hbL).2.1
      have hage : 43 ≤ a := (hstruct a haL).1
      have hbge : 43 ≤ b := (hstruct b hbL).1
      simp only [] at hab
      rcases ha24 with ha24 | ha24 | ha24 | ha24 <;> rcases hb24 with hb24 | hb24 | hb24 | hb24 <;>
        simp [ha24, hb24] at hab <;> omega
  have hlarge : ∀ Y : ℕ, (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤
      3 ^ (B + 1) + 1 := by
    intro Y
    have hlarge_prod : (∏ ℓ ∈ L.filter (fun ℓ => Y < ℓ), ℓ) ≤ ∏ ℓ ∈ L, ℓ := by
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
  have h6t : 6 * t - 1 ≤ 2 * B + 2 := by
    by_contra hcon
    push_neg at hcon
    have hle : 2 ^ (2 * B + 4) ≤ 2 ^ (6 * t) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h16 : 2 ^ (2 * B + 4) = 16 * 4 ^ B := by
      calc 2 ^ (2 * B + 4) = 2 ^ 4 * 2 ^ (2 * B) := by
            rw [show 2 * B + 4 = 4 + 2 * B by ring, pow_add]
        _ = 16 * 4 ^ B := by
            rw [pow_mul]
            norm_num
    have h34 : 3 ^ B ≤ 4 ^ B := Nat.pow_le_pow_left (by norm_num) B
    have hR : 2 * 3 ^ (B + 1) + 1 = 6 * 3 ^ B + 1 := by
      rw [pow_succ]
      ring
    have h3pos : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by norm_num)
    omega
  have hn : 5 * (6*t-1) ≤ 8*B+11 := by
    have hh : (2:ℕ)^(5*(6*t-1)) ≤ 2^(8*(B+1)) := by
      rw [mul_comm 5, pow_mul, pow_mul]
      refine (Nat.pow_le_pow_left (show (2:ℕ)^(6*t-1) ≤ 3^(B+1) by omega) 5).trans ?_
      rw [← pow_mul, mul_comm (B+1), pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have := (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp hh
    omega
  have cnt (n : ℕ) (hn2 : ¬2 ∣ n) (hn3 : ¬3 ∣ n) :
      n.divisors.card ≤ 2*(n.sqrt / 3 + 1) := by
    let S := n.divisors.filter (fun i => i ≤ n.sqrt)
    have sc : S.card ≤ n.sqrt / 3 + 1 := by
      rw [← Finset.card_range (n.sqrt / 3 + 1)]
      apply Finset.card_le_card_of_injOn (fun i => i / 3)
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by dsimp; omega)
      · have res (i : ℕ) (hi : i ∈ S) : i % 6 = 1 ∨ i % 6 = 5 := by
          have h := (Nat.mem_divisors.mp (Finset.mem_filter.mp hi).1).1
          have h2 : ¬2 ∣ i := fun a => hn2 (a.trans h)
          have h3 : ¬3 ∣ i := fun a => hn3 (a.trans h)
          omega
        intro i hi j hj e
        change i / 3 = j / 3 at e
        have := res i hi
        have := res j hj
        omega
    have sub : n.divisors ⊆ S ∪ S.image (fun i => n / i) := by
      intro d hd
      obtain ⟨⟨e,he⟩,hne⟩ := Nat.mem_divisors.mp hd
      have ep : 0 < e := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he; exact hne he)
      apply Finset.mem_union.mpr
      by_cases h : d ≤ n.sqrt
      · exact Or.inl (Finset.mem_filter.mpr ⟨hd,h⟩)
      right
      have ed : e ≤ d := by
        by_contra! he'
        exact h (Nat.le_sqrt.mpr ((Nat.mul_le_mul_left d he'.le).trans he.ge))
      have em : e ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨d,by rw [he,mul_comm]⟩,hne⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨em,Nat.le_sqrt.mpr ((Nat.mul_le_mul_right e ed).trans he.ge)⟩,
        by rw [he,Nat.mul_div_cancel _ ep]⟩
    have hh := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have hh' : (S.image (fun i => n / i)).card ≤ S.card := Finset.card_image_le
    omega
  have hD_tau : D.card ≤ (6*t-1).divisors.card := by
    rw [hD]
    exact Finset.card_filter_le _ _
  have h1 := hD_tau.trans (cnt (6*t-1) (by omega) (by omega))
  have h2 : D.card ≤ 2*(Nat.sqrt ((8*B+11)/5) / 3 + 1) := by
    have hh := Nat.sqrt_le_sqrt (show 6*t-1 ≤ (8*B+11)/5 by omega)
    omega
  have hD_sqrt_t : D.card ≤ 2 * Nat.sqrt (6*t-1) := by
    have := Nat.le_sqrt.mpr (show 1*1 ≤ 6*t-1 by omega)
    omega
  have hD_sqrt_B := hD_sqrt_t.trans (Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt h6t))
  have hsmall_B : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      (2 * Nat.sqrt (2 * B + 2)) * Nat.sqrt (Y / 10) :=
    fun Y => le_trans (hsmall_sqrt Y)
      (Nat.mul_le_mul_right (Nat.sqrt (Y / 10)) hD_sqrt_B)
  have htradeoff : ∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * (2 * Nat.sqrt (2 * B + 2) * s) + (B + 1) := by
    intro s k hk
    have hsqrtY : Nat.sqrt (10 * s ^ 2 / 10) = s := by
      rw [Nat.mul_div_cancel_left (s ^ 2) (by norm_num : 0 < 10),
        show s ^ 2 = s * s by ring]
      apply le_antisymm
      · have h := Nat.sqrt_le (s * s)
        nlinarith [h]
      · exact Nat.le_sqrt.mpr le_rfl
    have hsmall0 : (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤
        2 * Nat.sqrt (2 * B + 2) * s := by
      have h := hsmall_B (10 * s ^ 2)
      rw [hsqrtY] at h
      exact h
    have hlarge0 := hlarge (10 * s ^ 2)
    have hke : k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤ B + 1 := by
      by_contra hcon
      push_neg at hcon
      have h1 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤
          (10 * s ^ 2 + 1) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card :=
        Nat.pow_le_pow_left hk _
      have h2 : 3 ^ (B + 2) ≤
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card =
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) := by
        rw [← pow_mul]
      have h4 : 3 ^ (B + 2) = 3 * 3 ^ (B + 1) := by
        rw [pow_succ]
        ring
      have h5 : 1 ≤ 3 ^ (B + 1) := Nat.one_le_pow (B + 1) 3 (by norm_num)
      omega
    have hsplit0 := hcard_split (10 * s ^ 2)
    calc k * L.card = k * (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card +
            k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card := by
          rw [hsplit0]
          ring
      _ ≤ k * (2 * Nat.sqrt (2 * B + 2) * s) + (B + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left k hsmall0) hke
  have hsmall_C : ∀ Y : ℕ, (L.filter (fun ℓ => ℓ ≤ Y)).card ≤
      (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1)) * Nat.sqrt (Y / 10) :=
    fun Y => le_trans (hsmall_sqrt Y)
      (Nat.mul_le_mul_right (Nat.sqrt (Y / 10)) h2)
  have htradeoffC : ∀ s k : ℕ, 3 ^ k ≤ 10 * s ^ 2 + 1 →
      k * L.card ≤ k * (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1) * s) + (B + 1) := by
    intro s k hk
    have hsqrtY : Nat.sqrt (10 * s ^ 2 / 10) = s := by
      rw [Nat.mul_div_cancel_left (s ^ 2) (by norm_num : 0 < 10),
        show s ^ 2 = s * s by ring]
      apply le_antisymm
      · have h := Nat.sqrt_le (s * s)
        nlinarith [h]
      · exact Nat.le_sqrt.mpr le_rfl
    have hsmall0 : (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card ≤
        2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1) * s := by
      have h := hsmall_C (10 * s ^ 2)
      rw [hsqrtY] at h
      exact h
    have hlarge0 := hlarge (10 * s ^ 2)
    have hke : k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤ B + 1 := by
      by_contra hcon
      push_neg at hcon
      have h1 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card ≤
          (10 * s ^ 2 + 1) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card :=
        Nat.pow_le_pow_left hk _
      have h2 : 3 ^ (B + 2) ≤
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (3 ^ k) ^ (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card =
          3 ^ (k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card) := by
        rw [← pow_mul]
      have h4 : 3 ^ (B + 2) = 3 * 3 ^ (B + 1) := by
        rw [pow_succ]
        ring
      have h5 : 1 ≤ 3 ^ (B + 1) := Nat.one_le_pow (B + 1) 3 (by norm_num)
      omega
    have hsplit0 := hcard_split (10 * s ^ 2)
    calc k * L.card = k * (L.filter (fun ℓ => ℓ ≤ 10 * s ^ 2)).card +
            k * (L.filter (fun ℓ => 10 * s ^ 2 < ℓ)).card := by
          rw [hsplit0]
          ring
      _ ≤ k * (2 * (Nat.sqrt ((8 * B + 11) / 5) / 3 + 1) * s) + (B + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left k hsmall0) hke
  refine ⟨hstruct, h6t, hn, fun Y => ⟨D, f, rfl, hfD, hsmall_min Y, hsmall_sqrt Y,
    hD_tau, hD_sqrt_t, hD_sqrt_B, h1, h2, hsmall_B Y, hsmall_C Y,
    fun d hd => (hfiber Y d hd).1, ?_, ?_, hlarge Y, htradeoff, htradeoffC⟩⟩
  · have h1 := hcard_split Y
    have h2 := hsmall_sqrt Y
    omega
  · have h1 := hcard_split Y
    have h2 := hold_small Y
    omega

