import Mathlib

namespace LiJiaminSevenOrbitWork

private def bigOmega (n : ℕ) : ℕ := n.primeFactorsList.length

private def stepP (x : ℕ) : ℕ :=
  if x = 1 then 1
  else if x % 4 = 3 then
    if bigOmega ((x + 1) / 2).divisors.card = 2 then x + 1 else 3 * x + 1
  else if x % 4 = 2 then x / 2
  else if x % 4 = 1 then x - 4
  else 6 * 2 ^ (bigOmega x) - 1

private def stateX (a b : ℕ) : ℕ := 2 ^ a * 3 ^ (b - 1) - 1

private lemma bigOmega_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    bigOmega (m * n) = bigOmega m + bigOmega n := by
  unfold bigOmega
  have hp := Nat.perm_primeFactorsList_mul hm hn
  rw [hp.length_eq, List.length_append]

private lemma bigOmega_prime {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  unfold bigOmega
  rw [Nat.primeFactorsList_prime hp, List.length_singleton]

private lemma divisors_prime_pow_card {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  have h : (p ^ k).divisors = (Finset.range (k + 1)).image (fun i => p ^ i) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hd, _⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero k hp.ne_zero⟩
  rw [h, Finset.card_image_of_injective _ (Nat.pow_right_injective hp.two_le), Finset.card_range]

private lemma bigOmega_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : bigOmega (p ^ k) = k := by
  induction k with
  | zero => simp [bigOmega]
  | succ k ih =>
    rw [pow_succ, bigOmega_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih, bigOmega_prime hp]

private lemma bigOmega_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ bigOmega n := by
  unfold bigOmega
  have hne : n.primeFactorsList ≠ [] := by
    intro h
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    rw [h, List.prod_nil] at hprod
    omega
  exact List.length_pos_iff.mpr hne

private lemma bigOmega_eq_one_iff {n : ℕ} (hn : 2 ≤ n) : bigOmega n = 1 ↔ n.Prime := by
  constructor
  · intro h
    unfold bigOmega at h
    rcases List.length_eq_one_iff.mp h with ⟨p, hp⟩
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    rw [hp, List.prod_singleton] at hprod
    have hmem : p ∈ n.primeFactorsList := by rw [hp]; simp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
    rwa [← hprod]
  · exact bigOmega_prime

private lemma bigOmega_mul_eq_two_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    bigOmega (a * b) = 2 ↔ a.Prime ∧ b.Prime := by
  rw [bigOmega_mul (by omega) (by omega)]
  have ha1 := bigOmega_pos_of_two_le ha
  have hb1 := bigOmega_pos_of_two_le hb
  constructor
  · intro h
    have hae : bigOmega a = 1 := by omega
    have hbe : bigOmega b = 1 := by omega
    exact ⟨(bigOmega_eq_one_iff ha).mp hae, (bigOmega_eq_one_iff hb).mp hbe⟩
  · rintro ⟨hap, hbp⟩
    rw [bigOmega_prime hap, bigOmega_prime hbp]

private lemma stateX_pos_aux {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    12 ≤ 2 ^ a * 3 ^ (b - 1) := by
  have h2 : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h3 : 3 ≤ 3 ^ (b - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.mul_le_mul h2 h3

private lemma four_dvd_pow_two_mul {a k : ℕ} (ha : 2 ≤ a) : 4 ∣ 2 ^ a * k := by
  have h4 : 4 ∣ 2 ^ a := by
    have : a = 2 + (a - 2) := by omega
    rw [this, pow_add]
    exact ⟨2 ^ (a - 2), by norm_num⟩
  exact dvd_mul_of_dvd_left h4 k

private lemma stateX_mod4 {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    stateX a b % 4 = 3 := by
  unfold stateX
  have h12 := stateX_pos_aux ha hb
  obtain ⟨m, hm⟩ := four_dvd_pow_two_mul (k := 3 ^ (b - 1)) ha
  omega

private lemma stateX_ne_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    stateX a b ≠ 1 := by
  unfold stateX
  have h12 := stateX_pos_aux ha hb
  omega

private lemma stateX_half_divisors_card {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((stateX a b + 1) / 2).divisors.card = a * b := by
  have h12 := stateX_pos_aux ha hb
  have hhalf : (stateX a b + 1) / 2 = 2 ^ (a - 1) * 3 ^ (b - 1) := by
    unfold stateX
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      have : a = (a - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ a * 3 ^ (b - 1)), hpow, mul_assoc,
      Nat.mul_div_right _ (by norm_num)]
  rw [hhalf]
  have hcop : Nat.Coprime (2 ^ (a - 1)) (3 ^ (b - 1)) :=
    Nat.Coprime.pow (a - 1) (b - 1) (by decide)
  rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product,
    divisors_prime_pow_card (by decide : Nat.Prime 2),
    divisors_prime_pow_card (by decide : Nat.Prime 3)]
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  rw [ha1, hb1]

private lemma stepP_stateX_prime {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.Prime ∧ b.Prime) :
    stepP (stateX a b) = 2 ^ a * 3 ^ (b - 1) := by
  have hne := stateX_ne_one ha hb
  have hm4 := stateX_mod4 ha hb
  have hcard := stateX_half_divisors_card ha hb
  have h12 := stateX_pos_aux ha hb
  have hom : bigOmega ((stateX a b + 1) / 2).divisors.card = 2 := by
    rw [hcard]
    exact (bigOmega_mul_eq_two_iff ha hb).mpr h
  unfold stepP
  rw [ite_eq_right hne, ite_eq_left hm4, ite_eq_left hom]
  unfold stateX
  omega

private lemma stepP_pow_two_three {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    stepP (2 ^ a * 3 ^ (b - 1)) = stateX (a + b) 2 := by
  have h12 := stateX_pos_aux ha hb
  obtain ⟨m, hm⟩ := four_dvd_pow_two_mul (k := 3 ^ (b - 1)) ha
  have hne : 2 ^ a * 3 ^ (b - 1) ≠ 1 := by omega
  have hm3 : 2 ^ a * 3 ^ (b - 1) % 4 ≠ 3 := by omega
  have hm2 : 2 ^ a * 3 ^ (b - 1) % 4 ≠ 2 := by omega
  have hm1 : 2 ^ a * 3 ^ (b - 1) % 4 ≠ 1 := by omega
  unfold stepP
  rw [ite_eq_right hne, ite_eq_right hm3, ite_eq_right hm2, ite_eq_right hm1]
  have hom : bigOmega (2 ^ a * 3 ^ (b - 1)) = a + b - 1 := by
    rw [bigOmega_mul (pow_ne_zero a (by norm_num)) (pow_ne_zero (b - 1) (by norm_num)),
      bigOmega_pow (by decide : Nat.Prime 2),
      bigOmega_pow (by decide : Nat.Prime 3)]
    omega
  rw [hom]
  unfold stateX
  have hpow : 6 * 2 ^ (a + b - 1) = 2 ^ (a + b) * 3 ^ (2 - 1) := by
    have h1 : a + b = (a + b - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ]
    ring
  rw [hpow]

private lemma stepP_stateX_not_prime {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : ¬ (a.Prime ∧ b.Prime)) :
    stepP (stateX a b) = 2 ^ a * 3 ^ b - 2 := by
  have hne := stateX_ne_one ha hb
  have hm4 := stateX_mod4 ha hb
  have hcard := stateX_half_divisors_card ha hb
  have h12 := stateX_pos_aux ha hb
  have hom : bigOmega ((stateX a b + 1) / 2).divisors.card ≠ 2 := by
    rw [hcard]
    intro heq
    exact h ((bigOmega_mul_eq_two_iff ha hb).mp heq)
  unfold stepP
  rw [ite_eq_right hne, ite_eq_left hm4, ite_eq_right hom]
  unfold stateX
  have h3 : 3 * (2 ^ a * 3 ^ (b - 1)) = 2 ^ a * 3 ^ b := by
    have hb1 : b = (b - 1) + 1 := by omega
    conv_rhs => rw [hb1, pow_succ]
    ring
  omega

private lemma stepP_fail_second {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    stepP (2 ^ a * 3 ^ b - 2) = 2 ^ (a - 1) * 3 ^ b - 1 := by
  have h12 : 12 ≤ 2 ^ a * 3 ^ b := by
    have h2 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h3 : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul h2 h3
  obtain ⟨m, hm⟩ := four_dvd_pow_two_mul (k := 3 ^ b) ha
  have hne : 2 ^ a * 3 ^ b - 2 ≠ 1 := by omega
  have hm3 : (2 ^ a * 3 ^ b - 2) % 4 ≠ 3 := by omega
  have hm2 : (2 ^ a * 3 ^ b - 2) % 4 = 2 := by omega
  unfold stepP
  rw [ite_eq_right hne, ite_eq_right hm3, ite_eq_left hm2]
  have hpow : 2 ^ a * 3 ^ b = 2 * (2 ^ (a - 1) * 3 ^ b) := by
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  omega

private lemma stepP_iter_four_mul_succ (t : ℕ) :
    stepP^[t] (4 * t + 1) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 : stepP (4 * (t + 1) + 1) = 4 * t + 1 := by
      unfold stepP
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    rw [h1, ih]

private lemma fail_at_two_reaches_one {b : ℕ} (hb : 2 ≤ b) (h : ¬ (Nat.Prime 2 ∧ b.Prime)) :
    ∃ m : ℕ, stepP^[m] (stateX 2 b) = 1 := by
  have hstep1 := stepP_stateX_not_prime (a := 2) (b := b) (by omega) hb h
  have hstep2 := stepP_fail_second (a := 2) (b := b) (by omega) hb
  have hodd : 3 ^ b % 2 = 1 := by
    have : Odd (3 ^ b) := Odd.pow (by decide : Odd 3)
    exact Nat.odd_iff.mp this
  have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
  set t := (3 ^ b - 1) / 2
  have h4t : 2 ^ (2 - 1) * 3 ^ b - 1 = 4 * t + 1 := by omega
  refine ⟨t + 2, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
    hstep1, hstep2, h4t, stepP_iter_four_mul_succ]

private lemma segment_success :
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      (∃ a' : ℕ, 2 ≤ a' ∧ a' ≤ a ∧ a'.Prime ∧ (a + b - a').Prime) →
      ∃ m : ℕ, 0 < m ∧ stepP^[m] (stateX a b) = stateX (a + b) 2 ∧
        ∀ j ≤ m, stepP^[j] (stateX a b) ≠ 1 := by
  intro a
  induction a with
  | zero => intro _ ha; omega
  | succ a ih =>
    intro b ha hb hex
    by_cases hp : (a + 1).Prime ∧ b.Prime
    · refine ⟨2, by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, Function.iterate_one,
          stepP_stateX_prime ha hb hp, stepP_pow_two_three ha hb]
      · intro j hj
        have h12 := stateX_pos_aux ha hb
        interval_cases j
        · exact stateX_ne_one ha hb
        · simp only [Function.iterate_one, stepP_stateX_prime ha hb hp]
          omega
        · rw [Function.iterate_succ_apply, Function.iterate_one,
            stepP_stateX_prime ha hb hp, stepP_pow_two_three ha hb]
          exact stateX_ne_one (by omega) (by omega)
    · obtain ⟨a', ha'2, ha'le, ha'p, hqp⟩ := hex
      have ha'lt : a' < a + 1 := by
        by_contra hge
        have heq : a' = a + 1 := by omega
        rw [heq] at ha'p hqp
        have hsub : a + 1 + b - (a + 1) = b := by omega
        rw [hsub] at hqp
        exact hp ⟨ha'p, hqp⟩
      have ha2 : 2 ≤ a := by omega
      have hstep1 := stepP_stateX_not_prime ha hb hp
      have hstep2 := stepP_fail_second ha hb
      have hstate : 2 ^ (a + 1 - 1) * 3 ^ b - 1 = stateX a (b + 1) := by
        unfold stateX
        simp
      have hex' : ∃ a' : ℕ, 2 ≤ a' ∧ a' ≤ a ∧ a'.Prime ∧ (a + (b + 1) - a').Prime := by
        refine ⟨a', ha'2, by omega, ha'p, ?_⟩
        have : a + (b + 1) - a' = a + 1 + b - a' := by omega
        rwa [this]
      obtain ⟨m', hm'pos, hm'eq, hm'ne⟩ := ih (b + 1) ha2 (by omega) hex'
      have hsum : a + (b + 1) = a + 1 + b := by omega
      rw [hsum] at hm'eq
      refine ⟨m' + 2, by omega, ?_, ?_⟩
      · rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
          hstep1, hstep2, hstate, hm'eq]
      · intro j hj
        by_cases hj2 : j < 2
        · interval_cases j
          · exact stateX_ne_one ha hb
          · simp only [Function.iterate_one, hstep1]
            have h12 : 12 ≤ 2 ^ (a + 1) * 3 ^ b := by
              have h2 : 4 ≤ 2 ^ (a + 1) := by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) ha
              have h3 : 3 ≤ 3 ^ b := by
                calc 3 = 3 ^ 1 := by norm_num
                  _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact Nat.mul_le_mul h2 h3
            omega
        · have hj' : j = (j - 2) + 2 := by omega
          rw [hj', Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
            hstep1, hstep2, hstate]
          exact hm'ne (j - 2) (by omega)

private lemma segment_failure :
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      (∀ a' : ℕ, 2 ≤ a' → a' ≤ a → ¬ (a'.Prime ∧ (a + b - a').Prime)) →
      ∃ m : ℕ, stepP^[m] (stateX a b) = 1 := by
  intro a
  induction a with
  | zero => intro _ ha; omega
  | succ a ih =>
    intro b ha hb hno
    have hp : ¬ ((a + 1).Prime ∧ b.Prime) := by
      have h := hno (a + 1) ha le_rfl
      have hsub : a + 1 + b - (a + 1) = b := by omega
      rwa [hsub] at h
    by_cases ha2 : a + 1 = 2
    · rw [ha2] at hp ⊢
      exact fail_at_two_reaches_one hb hp
    · have ha_ge2 : 2 ≤ a := by omega
      have hstep1 := stepP_stateX_not_prime ha hb hp
      have hstep2 := stepP_fail_second ha hb
      have hstate : 2 ^ (a + 1 - 1) * 3 ^ b - 1 = stateX a (b + 1) := by
        unfold stateX
        simp
      have hno' : ∀ a' : ℕ, 2 ≤ a' → a' ≤ a → ¬ (a'.Prime ∧ (a + (b + 1) - a').Prime) := by
        intro a' ha'2 ha'le
        have h := hno a' ha'2 (by omega)
        have hsub : a + (b + 1) - a' = a + 1 + b - a' := by omega
        rwa [hsub]
      obtain ⟨m', hm'⟩ := ih (b + 1) ha_ge2 (by omega) hno'
      refine ⟨m' + 2, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
        hstep1, hstep2, hstate, hm']

private lemma start_seven_one : stepP 7 = 22 := by
  have h4 : (4 : ℕ).divisors.card = 3 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      divisors_prime_pow_card (by decide : Nat.Prime 2)]
  have hom : bigOmega ((7 + 1) / 2).divisors.card ≠ 2 := by
    rw [show (7 + 1) / 2 = 4 by norm_num, h4, bigOmega_prime (by decide : Nat.Prime 3)]
    omega
  unfold stepP
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hom]

private lemma start_seven_two : stepP^[2] 7 = stateX 2 2 := by
  rw [Function.iterate_succ_apply, Function.iterate_one, start_seven_one]
  unfold stepP stateX
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  norm_num

private lemma goldbach_to_prefix
    (hG : ∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) :
    ∀ r : ℕ, ∃ t : ℕ, r ≤ t ∧ stepP^[t] 7 = stateX (2 * r + 2) 2 ∧
      ∀ j ≤ t, stepP^[j] 7 ≠ 1 := by
  intro r
  induction r with
  | zero =>
    refine ⟨2, by omega, start_seven_two, ?_⟩
    intro j hj
    interval_cases j
    · decide
    · rw [Function.iterate_one, start_seven_one]; decide
    · rw [start_seven_two]; unfold stateX; decide
  | succ r ih =>
    obtain ⟨t, hrt, hteq, htne⟩ := ih
    have hN : 4 ≤ 2 * r + 4 := by omega
    have hev : Even (2 * r + 4) := ⟨r + 2, by omega⟩
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (2 * r + 4) hN hev
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hex : ∃ a' : ℕ, 2 ≤ a' ∧ a' ≤ 2 * r + 2 ∧ a'.Prime ∧ (2 * r + 2 + 2 - a').Prime := by
      refine ⟨p, hp2, by omega, hp, ?_⟩
      have : 2 * r + 2 + 2 - p = q := by omega
      rwa [this]
    obtain ⟨m, hmpos, hmeq, hmne⟩ := segment_success (2 * r + 2) 2 (by omega) (by omega) hex
    refine ⟨t + m, by omega, ?_, ?_⟩
    · have htm : t + m = m + t := by omega
      rw [htm, Function.iterate_add_apply, hteq, hmeq]
      have : 2 * r + 2 + 2 = 2 * (r + 1) + 2 := by omega
      rw [this]
    · intro j hj
      by_cases hjt : j ≤ t
      · exact htne j hjt
      · have hj' : j = (j - t) + t := by omega
        rw [hj', Function.iterate_add_apply, hteq]
        exact hmne (j - t) (by omega)

private lemma reach_upto_bad (r : ℕ)
    (hgood : ∀ j < r, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * j + 4) :
    ∃ t : ℕ, stepP^[t] 7 = stateX (2 * r + 2) 2 := by
  induction r with
  | zero => exact ⟨2, start_seven_two⟩
  | succ r ih =>
    obtain ⟨t, hteq⟩ := ih (fun j hj => hgood j (by omega))
    obtain ⟨p, q, hp, hq, hpq⟩ := hgood r (by omega)
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hex : ∃ a' : ℕ, 2 ≤ a' ∧ a' ≤ 2 * r + 2 ∧ a'.Prime ∧ (2 * r + 2 + 2 - a').Prime := by
      refine ⟨p, hp2, by omega, hp, ?_⟩
      have : 2 * r + 2 + 2 - p = q := by omega
      rwa [this]
    obtain ⟨m, _, hmeq, _⟩ := segment_success (2 * r + 2) 2 (by omega) (by omega) hex
    refine ⟨m + t, ?_⟩
    rw [Function.iterate_add_apply, hteq, hmeq]
    have : 2 * r + 2 + 2 = 2 * (r + 1) + 2 := by omega
    rw [this]

private lemma main_iff :
    (∀ k : ℕ, stepP^[k] 7 ≠ 1) ↔
      (∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N) := by
  constructor
  · intro hne
    by_contra hnotG
    push Not at hnotG
    obtain ⟨N, hN4, ⟨h, hNh⟩, hnoN⟩ := hnotG
    have hexBad : ∃ r : ℕ, ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * r + 4 := by
      refine ⟨h - 2, ?_⟩
      have heq : 2 * (h - 2) + 4 = N := by omega
      rw [heq]
      rintro ⟨p, q, hp, hq, hpq⟩
      exact hnoN p q hp hq hpq
    classical
    let r := Nat.find hexBad
    have hrBad : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * r + 4 := Nat.find_spec hexBad
    have hrMin : ∀ j < r, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * j + 4 := by
      intro j hj
      by_contra hjBad
      exact Nat.find_min hexBad hj hjBad
    obtain ⟨t, hteq⟩ := reach_upto_bad r hrMin
    have hno : ∀ a' : ℕ, 2 ≤ a' → a' ≤ 2 * r + 2 → ¬ (a'.Prime ∧ (2 * r + 2 + 2 - a').Prime) := by
      intro a' ha'2 ha'le ⟨hp, hq⟩
      exact hrBad ⟨a', 2 * r + 2 + 2 - a', hp, hq, by omega⟩
    obtain ⟨m, hmeq⟩ := segment_failure (2 * r + 2) 2 (by omega) (by omega) hno
    have hhit : stepP^[m + t] 7 = 1 := by
      rw [Function.iterate_add_apply, hteq, hmeq]
    exact hne (m + t) hhit
  · intro hG k
    obtain ⟨t, hkt, _, htne⟩ := goldbach_to_prefix hG k
    exact htne k hkt

end LiJiaminSevenOrbitWork

theorem Conjectures.Goldbach.LiJiaminSevenOrbitIff : (by
  classical
  let bigOmega (n : ℕ) : ℕ := n.primeFactorsList.length
  let P (x : ℕ) : ℕ :=
    if x = 1 then 1
    else if x % 4 = 3 then
      if bigOmega ((x + 1) / 2).divisors.card = 2 then x + 1 else 3 * x + 1
    else if x % 4 = 2 then x / 2
    else if x % 4 = 1 then x - 4
    else 6 * 2 ^ (bigOmega x) - 1
  exact (∀ k : ℕ, P^[k] 7 ≠ 1) ↔
    (∀ N : ℕ, 4 ≤ N → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N)) :=
  LiJiaminSevenOrbitWork.main_iff
