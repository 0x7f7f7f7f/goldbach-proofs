import Mathlib

def eu01Ind (b : Bool) : ℤ := if b then 1 else 0

def eu01Hb (x3 x5 x7 n3 n5 n7 : Bool) : Bool :=
  ((x3 && x5 && !x7) || (x3 && !x5 && x7) || (!x3 && x5 && x7)) &&
    !(x3 && n3) && !(x5 && n5) && !(x7 && n7)

theorem eu01_core_strong : ∀ x3 x5 x7 y3 y5 y7 n3 n5 n7 : Bool,
    ((x3 && y3) = true → n3 = true) → ((x3 && n3) = true → y3 = true) →
    ((y3 && n3) = true → x3 = true) →
    ((x5 && y5) = true → n5 = true) → ((x5 && n5) = true → y5 = true) →
    ((y5 && n5) = true → x5 = true) →
    ((x7 && y7) = true → n7 = true) → ((x7 && n7) = true → y7 = true) →
    ((y7 && n7) = true → x7 = true) →
    (eu01Ind x3 + eu01Ind x5 + eu01Ind x7 - 1 = 1 ∨ eu01Ind x3 + eu01Ind x5 + eu01Ind x7 - 1 = -1) →
    (eu01Ind y3 + eu01Ind y5 + eu01Ind y7 - 1 = 1 ∨ eu01Ind y3 + eu01Ind y5 + eu01Ind y7 - 1 = -1) →
    (eu01Ind x3 + eu01Ind x5 + eu01Ind x7 - 1) * (eu01Ind y3 + eu01Ind y5 + eu01Ind y7 - 1)
      = 1 - 2 * eu01Ind (eu01Hb x3 x5 x7 n3 n5 n7) - 2 * eu01Ind (eu01Hb y3 y5 y7 n3 n5 n7) := by
  intro x3 x5 x7 y3 y5 y7 n3 n5 n7
  cases x3 <;> cases x5 <;> cases x7 <;> cases y3 <;> cases y5 <;> cases y7 <;>
    cases n3 <;> cases n5 <;> cases n7 <;> decide

theorem eu01_core_weak : ∀ x3 x5 y3 y5 n3 n5 : Bool,
    ((x3 && y3) = true → n3 = true) → ((x3 && n3) = true → y3 = true) →
    ((y3 && n3) = true → x3 = true) →
    ((x5 && y5) = true → n5 = true) → ((x5 && n5) = true → y5 = true) →
    ((y5 && n5) = true → x5 = true) →
    (eu01Ind x3 + eu01Ind x5 - 1 = 1 ∨ eu01Ind x3 + eu01Ind x5 - 1 = -1) →
    (eu01Ind y3 + eu01Ind y5 - 1 = 1 ∨ eu01Ind y3 + eu01Ind y5 - 1 = -1) →
    (eu01Ind x3 + eu01Ind x5 - 1) * (eu01Ind y3 + eu01Ind y5 - 1)
      = (if (n3 && n5) = true then 1
          else -(eu01Ind x3 + eu01Ind x5 - 1) - (eu01Ind y3 + eu01Ind y5 - 1) - 1) := by
  decide

open scoped Classical in
noncomputable def eu01C (n a : ℕ) : ℝ :=
  -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n), (ArithmeticFunction.moebius d : ℝ))

open scoped Classical in
noncomputable def eu01Sig (n u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u

theorem eu01_mu9 : ArithmeticFunction.moebius 9 = 0 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow (p := 3) (k := 2) Nat.prime_three (by norm_num)
  simpa using h

theorem eu01_sum11 (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 11, f d
      = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [show Finset.Icc 1 11 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) by rfl]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals decide

theorem eu01_term_prime (a n l : ℕ) (hl : l.Prime) :
    (if l ∣ a ∧ l^16 ≤ n then ((ArithmeticFunction.moebius l : ℤ) : ℝ) else 0)
      = -((eu01Ind (decide (l ∣ a ∧ l^16 ≤ n)) : ℤ) : ℝ) := by
  rw [ArithmeticFunction.moebius_apply_prime hl]
  by_cases h : l ∣ a ∧ l^16 ≤ n
  · rw [if_pos h, decide_eq_true h]; simp [eu01Ind]
  · rw [if_neg h, decide_eq_false h]; simp [eu01Ind]

theorem eu01_term_zero (a n d : ℕ) (hd : ¬ d ∣ a) :
    (if d ∣ a ∧ d^16 ≤ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) = 0 := by
  rw [if_neg (fun h => hd h.1)]

theorem eu01_term_nine (a n : ℕ) :
    (if 9 ∣ a ∧ 9^16 ≤ n then ((ArithmeticFunction.moebius 9 : ℤ) : ℝ) else 0) = 0 := by
  rw [eu01_mu9]; simp

theorem eu01_term_one (a n : ℕ) (hn : 1 ≤ n) :
    (if 1 ∣ a ∧ 1^16 ≤ n then ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) else 0) = 1 := by
  rw [if_pos ⟨one_dvd a, by rw [one_pow]; exact hn⟩, ArithmeticFunction.moebius_apply_one]
  simp

theorem eu01_cval (n a : ℕ) (hn1 : 1 ≤ n) (hn : n < 12^16) (ha : Odd a) :
    eu01C n a = ((eu01Ind (decide (3 ∣ a ∧ 3^16 ≤ n)) + eu01Ind (decide (5 ∣ a ∧ 5^16 ≤ n))
        + eu01Ind (decide (7 ∣ a ∧ 7^16 ≤ n)) + eu01Ind (decide (11 ∣ a ∧ 11^16 ≤ n)) - 1 : ℤ) : ℝ) := by
  have ha0 : 0 < a := ha.pos
  unfold eu01C
  have hset : (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n)
      = (Finset.Icc 1 11).filter (fun d => d ∣ a ∧ d^16 ≤ n) := by
    ext d
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hd, hdn⟩
      refine ⟨⟨h1, ?_⟩, hd, hdn⟩
      by_contra hc
      push_neg at hc
      have h12 : 12^16 ≤ d^16 := Nat.pow_le_pow_left hc 16
      exact absurd (lt_of_le_of_lt (h12.trans hdn) hn) (lt_irrefl _)
    · rintro ⟨⟨h1, _⟩, hd, hdn⟩
      exact ⟨⟨h1, Nat.le_of_dvd ha0 hd⟩, hd, hdn⟩
  have h2 : ¬ 2 ∣ a := by intro h; obtain ⟨k, hk⟩ := ha; omega
  have h4 : ¬ 4 ∣ a := by intro h; obtain ⟨k, hk⟩ := ha; omega
  have h6 : ¬ 6 ∣ a := by intro h; obtain ⟨k, hk⟩ := ha; omega
  have h8 : ¬ 8 ∣ a := by intro h; obtain ⟨k, hk⟩ := ha; omega
  have h10 : ¬ 10 ∣ a := by intro h; obtain ⟨k, hk⟩ := ha; omega
  rw [hset, Finset.sum_filter, eu01_sum11]
  rw [eu01_term_one a n hn1, eu01_term_zero a n 2 h2, eu01_term_prime a n 3 Nat.prime_three,
    eu01_term_zero a n 4 h4, eu01_term_prime a n 5 (by norm_num), eu01_term_zero a n 6 h6,
    eu01_term_prime a n 7 (by norm_num), eu01_term_zero a n 8 h8, eu01_term_nine a n,
    eu01_term_zero a n 10 h10, eu01_term_prime a n 11 (by norm_num)]
  push_cast
  ring

theorem eu01_cval11 (n a : ℕ) (hn1 : 1 ≤ n) (hn : n < 11^16) (ha : Odd a) :
    eu01C n a = ((eu01Ind (decide (3 ∣ a ∧ 3^16 ≤ n)) + eu01Ind (decide (5 ∣ a ∧ 5^16 ≤ n))
        + eu01Ind (decide (7 ∣ a ∧ 7^16 ≤ n)) - 1 : ℤ) : ℝ) := by
  rw [eu01_cval n a hn1 (lt_trans hn (by norm_num)) ha]
  have h11 : decide (11 ∣ a ∧ 11^16 ≤ n) = false :=
    decide_eq_false (fun h => absurd h.2 (not_le.mpr hn))
  have hz : eu01Ind false = 0 := rfl
  rw [h11, hz]
  push_cast
  ring

theorem eu01_cval7 (n a : ℕ) (hn1 : 1 ≤ n) (hn : n < 7^16) (ha : Odd a) :
    eu01C n a = ((eu01Ind (decide (3 ∣ a ∧ 3^16 ≤ n)) + eu01Ind (decide (5 ∣ a ∧ 5^16 ≤ n))
        - 1 : ℤ) : ℝ) := by
  rw [eu01_cval11 n a hn1 (lt_trans hn (by norm_num)) ha]
  have h7 : decide (7 ∣ a ∧ 7^16 ≤ n) = false :=
    decide_eq_false (fun h => absurd h.2 (not_le.mpr hn))
  have hz : eu01Ind false = 0 := rfl
  rw [h7, hz]
  push_cast
  ring

theorem eu01_cval_one (n a : ℕ) (hn1 : 1 ≤ n) (hn : n < 12^16) (ha : Odd a)
    (h : eu01Ind (decide (3 ∣ a ∧ 3^16 ≤ n)) + eu01Ind (decide (5 ∣ a ∧ 5^16 ≤ n))
        + eu01Ind (decide (7 ∣ a ∧ 7^16 ≤ n)) + eu01Ind (decide (11 ∣ a ∧ 11^16 ≤ n)) - 1 = 1) :
    eu01C n a = 1 := by
  rw [eu01_cval n a hn1 hn ha, h]
  norm_num

theorem eu01_cval_neg (n a : ℕ) (hn1 : 1 ≤ n) (hn : n < 12^16) (ha : Odd a)
    (h : eu01Ind (decide (3 ∣ a ∧ 3^16 ≤ n)) + eu01Ind (decide (5 ∣ a ∧ 5^16 ≤ n))
        + eu01Ind (decide (7 ∣ a ∧ 7^16 ≤ n)) + eu01Ind (decide (11 ∣ a ∧ 11^16 ≤ n)) - 1 = -1) :
    eu01C n a = -1 := by
  rw [eu01_cval n a hn1 hn ha, h]
  norm_num

theorem eu01_dvd_other (l a b p q n : ℕ) (hl : l.Prime) (hn : a*p + b*q = n) (hq : q.Prime)
    (hqn : n < q^2) (hla : l ∣ a) (hl16 : l^16 ≤ n) (hln : l ∣ n) : l ∣ b := by
  have h1 : l ∣ b * q := by
    have h0 : l ∣ a * p + b * q := by rw [hn]; exact hln
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hla p)).mp h0
  rcases (Nat.Prime.dvd_mul hl).mp h1 with h | h
  · exact h
  · exfalso
    have hlq : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).mp h
    subst hlq
    have h2 : l^2 ≤ l^16 := Nat.pow_le_pow_right hl.pos (by norm_num)
    exact absurd (lt_of_lt_of_le hqn (h2.trans hl16)) (lt_irrefl _)

theorem eu01_cons (l a b p q n : ℕ) (hl : l.Prime) (heq : a*p + b*q = n) (hp : p.Prime)
    (hq : q.Prime) (hpn : n < p^2) (hqn : n < q^2) :
    ((decide (l ∣ a ∧ l^16 ≤ n) && decide (l ∣ b ∧ l^16 ≤ n)) = true → decide (l ∣ n) = true) ∧
    ((decide (l ∣ a ∧ l^16 ≤ n) && decide (l ∣ n)) = true → decide (l ∣ b ∧ l^16 ≤ n) = true) ∧
    ((decide (l ∣ b ∧ l^16 ≤ n) && decide (l ∣ n)) = true → decide (l ∣ a ∧ l^16 ≤ n) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
    apply decide_eq_true
    rw [← heq]
    exact dvd_add (dvd_mul_of_dvd_left h.1.1 p) (dvd_mul_of_dvd_left h.2.1 q)
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
    apply decide_eq_true
    exact ⟨eu01_dvd_other l a b p q n hl heq hq hqn h.1.1 h.1.2 h.2, h.1.2⟩
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
    apply decide_eq_true
    have heq' : b*q + a*p = n := by rw [add_comm]; exact heq
    exact ⟨eu01_dvd_other l b a q p n hl heq' hp hpn h.1.1 h.1.2 h.2, h.1.2⟩

theorem eu01_abs_one (v : ℤ) (h : |(v:ℝ)| = 1) : v = 1 ∨ v = -1 := by
  have h' : |v| = 1 := by exact_mod_cast h
  exact (abs_eq (by norm_num)).mp h'

noncomputable def eu01Fw (n : ℕ) (x : ℝ) : ℝ := if 3 ∣ n ∧ 5 ∣ n then 1 else -x - 1

noncomputable def eu01Gw (n : ℕ) (y : ℝ) : ℝ := if 3 ∣ n ∧ 5 ∣ n then 0 else -y

def eu01Hs (n : ℕ) (S : Finset ℕ) : ℤ :=
  eu01Ind (eu01Hb (decide (3 ∈ S)) (decide (5 ∈ S)) (decide (7 ∈ S))
    (decide (3 ∣ n)) (decide (5 ∣ n)) (decide (7 ∣ n)))

noncomputable def eu01Fs (n : ℕ) (S : Finset ℕ) : ℝ := 1 - 2 * ((eu01Hs n S : ℤ) : ℝ)

noncomputable def eu01Gs (n : ℕ) (S : Finset ℕ) : ℝ := -2 * ((eu01Hs n S : ℤ) : ℝ)

theorem eu01_dec_sig (n u l : ℕ) (hl : 1 ≤ l) :
    decide (l ∈ eu01Sig n u) = decide (l ∣ u ∧ l^16 ≤ n) := by
  apply decide_eq_decide.mpr
  unfold eu01Sig
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hl, le_trans (Nat.le_self_pow (by norm_num) l) h2⟩, h2, h1⟩

theorem eu01_elem_weak (n a b p q : ℕ) (hn1 : 1 ≤ n) (hn : n < 7^16) (heq : a*p + b*q = n)
    (hp : p.Prime) (hq : q.Prime) (hpn : n < p^2) (hqn : n < q^2) (ha : Odd a) (hb : Odd b)
    (hca : |eu01C n a| = 1) (hcb : |eu01C n b| = 1) :
    eu01C n a * eu01C n b = eu01Fw n (eu01C n a) + eu01Gw n (eu01C n b) := by
  have hca' := hca
  rw [eu01_cval7 n a hn1 hn ha] at hca'
  have hcb' := hcb
  rw [eu01_cval7 n b hn1 hn hb] at hcb'
  have hA := eu01_abs_one _ hca'
  have hB := eu01_abs_one _ hcb'
  have c3 := eu01_cons 3 a b p q n Nat.prime_three heq hp hq hpn hqn
  have c5 := eu01_cons 5 a b p q n (by norm_num) heq hp hq hpn hqn
  have key := eu01_core_weak _ _ _ _ _ _ c3.1 c3.2.1 c3.2.2 c5.1 c5.2.1 c5.2.2 hA hB
  unfold eu01Fw eu01Gw
  rw [eu01_cval7 n a hn1 hn ha, eu01_cval7 n b hn1 hn hb]
  by_cases h15 : 3 ∣ n ∧ 5 ∣ n
  · have hd : (decide (3 ∣ n) && decide (5 ∣ n)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact h15
    rw [if_pos hd] at key
    rw [if_pos h15, if_pos h15]
    have key' := (Int.cast_inj (α := ℝ)).mpr key
    push_cast at key' ⊢
    linear_combination key'
  · have hd : ¬ ((decide (3 ∣ n) && decide (5 ∣ n)) = true) := by
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact h15
    rw [if_neg hd] at key
    rw [if_neg h15, if_neg h15]
    have key' := (Int.cast_inj (α := ℝ)).mpr key
    push_cast at key' ⊢
    linear_combination key'

theorem eu01_elem_strong (n a b p q : ℕ) (hn1 : 1 ≤ n) (hn : n < 11^16) (heq : a*p + b*q = n)
    (hp : p.Prime) (hq : q.Prime) (hpn : n < p^2) (hqn : n < q^2) (ha : Odd a) (hb : Odd b)
    (hca : |eu01C n a| = 1) (hcb : |eu01C n b| = 1) :
    eu01C n a * eu01C n b = eu01Fs n (eu01Sig n a) + eu01Gs n (eu01Sig n b) := by
  have hca' := hca
  rw [eu01_cval11 n a hn1 hn ha] at hca'
  have hcb' := hcb
  rw [eu01_cval11 n b hn1 hn hb] at hcb'
  have hA := eu01_abs_one _ hca'
  have hB := eu01_abs_one _ hcb'
  have c3 := eu01_cons 3 a b p q n Nat.prime_three heq hp hq hpn hqn
  have c5 := eu01_cons 5 a b p q n (by norm_num) heq hp hq hpn hqn
  have c7 := eu01_cons 7 a b p q n (by norm_num) heq hp hq hpn hqn
  have key := eu01_core_strong _ _ _ _ _ _ _ _ _ c3.1 c3.2.1 c3.2.2 c5.1 c5.2.1 c5.2.2
    c7.1 c7.2.1 c7.2.2 hA hB
  unfold eu01Fs eu01Gs eu01Hs
  rw [eu01_dec_sig n a 3 (by norm_num), eu01_dec_sig n a 5 (by norm_num),
    eu01_dec_sig n a 7 (by norm_num), eu01_dec_sig n b 3 (by norm_num),
    eu01_dec_sig n b 5 (by norm_num), eu01_dec_sig n b 7 (by norm_num),
    eu01_cval11 n a hn1 hn ha, eu01_cval11 n b hn1 hn hb]
  have key' := (Int.cast_inj (α := ℝ)).mpr key
  push_cast at key' ⊢
  linear_combination key'

theorem eu01_fiber {α β : Type*} (S : Finset α) (r : α → β) (F : β → ℝ) (t : β)
    (inst : DecidablePred fun e => r e = t) :
    (∑ e ∈ @Finset.filter α (fun e => r e = t) inst S, F (r e))
      = (@Finset.filter α (fun e => r e = t) inst S).card • F t := by
  have hc : ∀ e ∈ @Finset.filter α (fun e => r e = t) inst S, F (r e) = F t := by
    intro e he
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const]

theorem eu01_sum_bal {α β : Type*} (U V : Finset α) (r : α → β) (F : β → ℝ)
    (dp : ∀ t : β, DecidablePred fun e => r e = t)
    (h : ∀ t : β, (@Finset.filter α (fun e => r e = t) (dp t) U).card
      = (@Finset.filter α (fun e => r e = t) (dp t) V).card) :
    ∑ e ∈ U, F (r e) = ∑ e ∈ V, F (r e) := by
  classical
  have h' : ∀ t : β, (U.filter fun e => r e = t).card = (V.filter fun e => r e = t).card := by
    intro t
    convert h t
  rw [← Finset.sum_fiberwise_of_maps_to (s := U) (t := (U ∪ V).image r) (g := r)
        (fun e he => Finset.mem_image_of_mem r (Finset.mem_union_left V he)) (fun e => F (r e)),
      ← Finset.sum_fiberwise_of_maps_to (s := V) (t := (U ∪ V).image r) (g := r)
        (fun e he => Finset.mem_image_of_mem r (Finset.mem_union_right U he)) (fun e => F (r e))]
  apply Finset.sum_congr rfl
  intro t _
  rw [eu01_fiber U r F t _, eu01_fiber V r F t _]
  congr 1
  convert h' t

theorem eu01_finish {α β γ : Type*} (U V : Finset α) (w : α → ℝ) (r : α → β) (s : α → γ)
    (F : β → ℝ) (G : γ → ℝ)
    (keyU : ∀ e ∈ U, w e = F (r e) + G (s e)) (keyV : ∀ e ∈ V, w e = F (r e) + G (s e))
    (dr : ∀ t : β, DecidablePred fun e => r e = t) (ds : ∀ t : γ, DecidablePred fun e => s e = t)
    (hr : ∀ t, (@Finset.filter α (fun e => r e = t) (dr t) U).card
      = (@Finset.filter α (fun e => r e = t) (dr t) V).card)
    (hs : ∀ t, (@Finset.filter α (fun e => s e = t) (ds t) U).card
      = (@Finset.filter α (fun e => s e = t) (ds t) V).card) :
    ∑ e ∈ U, w e = ∑ e ∈ V, w e := by
  rw [Finset.sum_congr rfl keyU, Finset.sum_congr rfl keyV, Finset.sum_add_distrib,
    Finset.sum_add_distrib, eu01_sum_bal U V r F dr hr, eu01_sum_bal U V s G ds hs]

theorem eu01_floor_zero (n : ℕ) (h1 : 3^28 ≤ n) (h2 : n < 29^12) :
    ⌊(n:ℝ)/(1 + Real.log n)^12⌋₊ = 0 := by
  have hn0 : (0:ℝ) < n := by
    have h0 : (0:ℕ) < n := lt_of_lt_of_le (by norm_num) h1
    exact_mod_cast h0
  have h3 : (3:ℝ)^28 ≤ n := by exact_mod_cast h1
  have he : Real.exp 28 < 3^28 := by
    have h := Real.exp_one_lt_d9
    have hpos := Real.exp_pos 1
    have h28 : Real.exp 28 = (Real.exp 1)^28 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h28]
    exact pow_lt_pow_left₀ (by linarith) hpos.le (by norm_num)
  have hlog : (28:ℝ) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith
  have hL : (29:ℝ) ≤ 1 + Real.log n := by linarith
  have hL12 : (29:ℝ)^12 ≤ (1 + Real.log n)^12 := pow_le_pow_left₀ (by norm_num) hL 12
  have hn29 : (n:ℝ) < 29^12 := by exact_mod_cast h2
  have hpos : (0:ℝ) < (1 + Real.log n)^12 := by positivity
  rw [Nat.floor_eq_zero, div_lt_one hpos]
  linarith

theorem eu01_exp_lt (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2^60) :
    Real.exp ((1 + Real.log n)^(3/50:ℝ)) < 8 := by
  have hn0' : 0 < n := h1
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn0'
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  have hlog : Real.log n < 42 := by
    have h2r : (n:ℝ) ≤ (2:ℝ)^(60:ℕ) := by exact_mod_cast h2
    have h1' : Real.log n ≤ Real.log ((2:ℝ)^(60:ℕ)) := Real.log_le_log hn0 h2r
    rw [Real.log_pow] at h1'
    have h2l := Real.log_two_lt_d9
    push_cast at h1'
    linarith
  have hL0 : (0:ℝ) ≤ 1 + Real.log n := by linarith
  have hL100 : 1 + Real.log n < 100 := by linarith
  have hr : (1 + Real.log n)^(3/50:ℝ) < 2 := by
    have h50 : ((1 + Real.log n)^(3/50:ℝ))^(50:ℕ) = (1 + Real.log n)^(3:ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0, ← Real.rpow_natCast]
      congr 1
      norm_num
    have hL3 : (1 + Real.log n)^(3:ℕ) < 2^50 := by
      have h100 : (1 + Real.log n)^(3:ℕ) < 100^3 := pow_lt_pow_left₀ hL100 hL0 (by norm_num)
      have h100' : (100:ℝ)^3 < 2^50 := by norm_num
      linarith
    by_contra hc
    push_neg at hc
    have h2le : (2:ℝ)^(50:ℕ) ≤ ((1 + Real.log n)^(3/50:ℝ))^(50:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hc 50
    linarith
  have h2' : Real.exp 2 < 8 := by
    have h := Real.exp_one_lt_d9
    have hpos := Real.exp_pos 1
    have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h22]
    nlinarith
  calc Real.exp ((1 + Real.log n)^(3/50:ℝ)) < Real.exp 2 := Real.exp_lt_exp.mpr hr
    _ < 8 := h2'

theorem eu01_memI (n a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ n) : a ∈ Finset.Icc 1 n :=
  Finset.mem_Icc.mpr ⟨h1, h2⟩

theorem eu01_predE (n a b p q : ℕ) (ha1 : 1 ≤ a)
    (heq : a*p+b*q = n) (hpq : p ≠ q) (hp : p.Prime) (hq : q.Prime) (hpn : n < p^2)
    (hqn : n < q^2) (hm : ⌊(n:ℝ)/(1 + Real.log n)^12⌋₊ = 0) (hap : 0 < a*p) (hapn : a*p < n)
    (ha4 : n < a^4) (hb3 : b^3 ≤ n) (hexp : Real.exp ((1 + Real.log n)^(3/50:ℝ)) < 8)
    (hb8 : 8*a ≤ b) :
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
        ⌊(n:ℝ)/(1 + Real.log n)^12⌋₊ < a*p ∧ a*p+⌊(n:ℝ)/(1 + Real.log n)^12⌋₊ < n ∧
        n < a^4 ∧ b^3 ≤ n ∧
        (a:ℝ)*Real.exp ((1 + Real.log n)^(3/50:ℝ)) < b := by
  refine ⟨heq, hpq, hp, hq, hpn, hqn, ?_, ?_, ha4, hb3, ?_⟩
  · rw [hm]; exact hap
  · rw [hm, add_zero]; exact hapn
  · have ha1' : (1:ℝ) ≤ a := by exact_mod_cast ha1
    have hb8' : (8:ℝ) * a ≤ b := by exact_mod_cast hb8
    calc (a:ℝ) * Real.exp ((1 + Real.log n)^(3/50:ℝ)) < a * 8 :=
          mul_lt_mul_of_pos_left hexp (by linarith)
      _ ≤ b := by linarith

theorem eu01_card_two {α β : Type*} [DecidableEq α] (r : α → β) (t : β)
    (dp : DecidablePred fun e => r e = t) (x y : α) (hxy : x ≠ y) :
    (@Finset.filter α (fun e => r e = t) dp {x, y}).card
      = (@ite ℕ (r x = t) (dp x) 1 0) + (@ite ℕ (r y = t) (dp y) 1 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simpa using hxy), Finset.sum_singleton]

theorem eu01_card_straight {α β : Type*} [DecidableEq α] (r : α → β) (t : β)
    (dp : DecidablePred fun e => r e = t) (e1 e3 e2 e4 : α) (h13 : e1 ≠ e3) (h24 : e2 ≠ e4)
    (h12 : r e1 = r e2) (h34 : r e3 = r e4) :
    (@Finset.filter α (fun e => r e = t) dp {e1, e3}).card
      = (@Finset.filter α (fun e => r e = t) dp {e2, e4}).card := by
  rw [eu01_card_two r t dp e1 e3 h13, eu01_card_two r t dp e2 e4 h24]
  by_cases h1 : r e1 = t <;> by_cases h3 : r e3 = t
  · rw [if_pos h1, if_pos (h12.symm.trans h1), if_pos h3, if_pos (h34.symm.trans h3)]
  · rw [if_pos h1, if_pos (h12.symm.trans h1), if_neg h3, if_neg (fun h => h3 (h34.trans h))]
  · rw [if_neg h1, if_neg (fun h => h1 (h12.trans h)), if_pos h3, if_pos (h34.symm.trans h3)]
  · rw [if_neg h1, if_neg (fun h => h1 (h12.trans h)), if_neg h3, if_neg (fun h => h3 (h34.trans h))]

theorem eu01_card_cross {α β : Type*} [DecidableEq α] (r : α → β) (t : β)
    (dp : DecidablePred fun e => r e = t) (e1 e3 e2 e4 : α) (h13 : e1 ≠ e3) (h24 : e2 ≠ e4)
    (h14 : r e1 = r e4) (h32 : r e3 = r e2) :
    (@Finset.filter α (fun e => r e = t) dp {e1, e3}).card
      = (@Finset.filter α (fun e => r e = t) dp {e2, e4}).card := by
  rw [eu01_card_two r t dp e1 e3 h13, eu01_card_two r t dp e2 e4 h24]
  by_cases h1 : r e1 = t <;> by_cases h3 : r e3 = t
  · rw [if_pos h1, if_pos (h14.symm.trans h1), if_pos h3, if_pos (h32.symm.trans h3)]
  · rw [if_pos h1, if_pos (h14.symm.trans h1), if_neg h3, if_neg (fun h => h3 (h32.trans h))]
  · rw [if_neg h1, if_neg (fun h => h1 (h14.trans h)), if_pos h3, if_pos (h32.symm.trans h3)]
  · rw [if_neg h1, if_neg (fun h => h1 (h14.trans h)), if_neg h3, if_neg (fun h => h3 (h32.trans h))]

theorem eu01_forall4 {α : Type*} [DecidableEq α] (P : α → Prop) (e1 e3 e2 e4 : α)
    (h1 : P e1) (h3 : P e3) (h2 : P e2) (h4 : P e4) :
    ∀ e ∈ ({e1, e3} : Finset α) ∪ {e2, e4}, P e := by
  intro e he
  rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with (rfl | rfl) | (rfl | rfl) <;> assumption

theorem eu01_forall2 {α : Type*} [DecidableEq α] (P : α → Prop) (e1 e3 : α)
    (h1 : P e1) (h3 : P e3) : ∀ e ∈ ({e1, e3} : Finset α), P e := by
  intro e he
  rw [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> assumption

theorem eu01_sig_eq (n u v : ℕ) (hn : n < 12^16) (h : ∀ d < 12, (d ∣ u ↔ d ∣ v)) :
    eu01Sig n u = eu01Sig n v := by
  unfold eu01Sig
  apply Finset.filter_congr
  intro d _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : d < 12 := by
      by_contra hc
      push_neg at hc
      have h12 : 12^16 ≤ d^16 := Nat.pow_le_pow_left hc 16
      exact absurd (lt_of_le_of_lt (h12.trans h1) hn) (lt_irrefl _)
    exact ⟨h1, (h d hd).mp h2⟩
  · rintro ⟨h1, h2⟩
    have hd : d < 12 := by
      by_contra hc
      push_neg at hc
      have h12 : 12^16 ≤ d^16 := Nat.pow_le_pow_left hc 16
      exact absurd (lt_of_le_of_lt (h12.trans h1) hn) (lt_irrefl _)
    exact ⟨h1, (h d hd).mpr h2⟩

set_option maxRecDepth 100000 in
theorem eu01_wp1 : Nat.Prime 5673048349 := by norm_num

set_option maxRecDepth 100000 in
theorem eu01_wq1 : Nat.Prime 965527417 := by norm_num

set_option maxRecDepth 100000 in
theorem eu01_wq2 : Nat.Prime 778601647 := by norm_num

set_option maxRecDepth 100000 in
theorem eu01_wp2 : Nat.Prime 4414286497 := by norm_num

set_option maxRecDepth 100000 in
theorem eu01_sp1 : Nat.Prime 62898514883 := by norm_num

set_option maxRecDepth 100000 in
theorem eu01_sq1 : Nat.Prime 178448635591 := by norm_num

set_option maxRecDepth 100000 in
theorem eu01_sq2 : Nat.Prime 181270860349 := by norm_num

set_option maxRecDepth 100000 in
theorem eu01_sp2 : Nat.Prime 35758677347 := by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.TriangleLogSaving.Eu01 : (open scoped Classical in
∀ strong : Bool,
let t : ℕ := if strong then 11 else 7
let trial := fun (n : ℕ) (attain : Bool) =>
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let J := Finset.Icc 1 n
 let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
   let a := e.1.1
   let b := e.1.2
   let p := e.2.1
   let q := e.2.2
   a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
   m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
   (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
 let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
   (ArithmeticFunction.moebius d : ℝ))
 let w := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 * c e.1.2
 let row := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, c e.1.1)
 let col := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, c e.1.2)
 let bal := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
  ∀ t : ℕ × ℝ, ((U.filter fun e => row e = t).card = (V.filter fun e => row e = t).card) ∧
   ((U.filter fun e => col e = t).card = (V.filter fun e => col e = t).card)
 let pair := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
  U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ bal U V ∧
  ∀ e ∈ U ∪ V, |c e.1.1| = 1 ∧ |c e.1.2| = 1
 let flip := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
  pair U V ∧ (∀ e ∈ U, w e = 1) ∧ (∀ e ∈ V, w e = -1)
 let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
 let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
 let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
 let full := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
  ∀ t : ℕ × Finset ℕ, ((U.filter fun e => sr e = t).card = (V.filter fun e => sr e = t).card) ∧
   ((U.filter fun e => sc e = t).card = (V.filter fun e => sc e = t).card)
 let odd := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) => ∀ e ∈ U ∪ V, Odd e.1.1 ∧ Odd e.1.2
 let W := fun U : Finset ((ℕ × ℕ) × (ℕ × ℕ)) => ∑ e ∈ U, w e
 if attain then ∃ U V, flip U V ∧ odd U V ∧ (strong = true → full U V) ∧ U.Nonempty ∧ V.Nonempty
  else ∀ U V, pair U V → odd U V → (strong = true → full U V) → W U = W V
(∀ n : ℕ, 4 ≤ n → Even n → n < t^16 → trial n false) ∧
(∃ n : ℕ, 4 ≤ n ∧ Even n ∧ t^16 ≤ n ∧ n < (t+1)^16 ∧ trial n true)) := by
  intro strong
  cases strong
  · intro t trial
    refine ⟨?_, ?_⟩
    · intro n hn4 _ hlt
      have hn7 : n < 7^16 := hlt
      unfold trial
      intro L m J E c w row col bal pair flip sig sr sc full odd W
      show ∀ U V, pair U V → odd U V → (false = true → full U V) → W U = W V
      intro U V hpair hodd _
      obtain ⟨hUE, hVE, _, hbal, hc1⟩ := hpair
      have key : ∀ e, e ∈ U ∨ e ∈ V → w e = eu01Fw n (row e).2 + eu01Gw n (col e).2 := by
        intro e he
        have heE : e ∈ E := by
          rcases he with h | h
          · exact hUE h
          · exact hVE h
        have he' : e ∈ U ∪ V := Finset.mem_union.mpr he
        obtain ⟨_, heq, _, hp, hq, hpn, hqn, _⟩ := Finset.mem_filter.mp heE
        obtain ⟨ha, hb⟩ := hodd e he'
        obtain ⟨hca, hcb⟩ := hc1 e he'
        exact eu01_elem_weak n e.1.1 e.1.2 e.2.1 e.2.2 (by omega) hn7 heq hp hq hpn hqn ha hb hca hcb
      exact eu01_finish U V w row col (fun t => eu01Fw n t.2) (fun t => eu01Gw n t.2)
        (fun e he => key e (Or.inl he)) (fun e he => key e (Or.inr he)) _ _
        (fun t => (hbal t).1) (fun t => (hbal t).2)
    · refine ⟨39720686015148, by norm_num, ⟨19860343007574, by norm_num⟩,
        by show 7^16 ≤ 39720686015148; norm_num, by show 39720686015148 < (7+1)^16; norm_num, ?_⟩
      unfold trial
      intro L m J E c w row col bal pair flip sig sr sc full odd W
      have hfz := eu01_floor_zero 39720686015148 (by norm_num) (by norm_num)
      have hex := eu01_exp_lt 39720686015148 (by norm_num) (by norm_num)
      have hP1 := eu01_predE 39720686015148 2895 24129 5673048349 965527417 (by norm_num)
        (by norm_num) (by norm_num) eu01_wp1 eu01_wq1 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE1 : ({((2895, 24129), (5673048349, 965527417))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 39720686015148 2895 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 24129 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 39720686015148 5673048349 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 965527417 (by norm_num) (by norm_num)⟩⟩, hP1⟩
      have hP2 := eu01_predE 39720686015148 2905 29849 5673048349 778601647 (by norm_num)
        (by norm_num) (by norm_num) eu01_wp1 eu01_wq2 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE2 : ({((2905, 29849), (5673048349, 778601647))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 39720686015148 2905 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 29849 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 39720686015148 5673048349 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 778601647 (by norm_num) (by norm_num)⟩⟩, hP2⟩
      have hP3 := eu01_predE 39720686015148 3551 30883 4414286497 778601647 (by norm_num)
        (by norm_num) (by norm_num) eu01_wp2 eu01_wq2 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE3 : ({((3551, 30883), (4414286497, 778601647))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 39720686015148 3551 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 30883 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 39720686015148 4414286497 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 778601647 (by norm_num) (by norm_num)⟩⟩, hP3⟩
      have hP4 := eu01_predE 39720686015148 2759 28525 4414286497 965527417 (by norm_num)
        (by norm_num) (by norm_num) eu01_wp2 eu01_wq1 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE4 : ({((2759, 28525), (4414286497, 965527417))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 39720686015148 2759 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 28525 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 39720686015148 4414286497 (by norm_num) (by norm_num),
          eu01_memI 39720686015148 965527417 (by norm_num) (by norm_num)⟩⟩, hP4⟩
      have hcA1 : c 2895 = 1 :=
        eu01_cval_one 39720686015148 2895 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB1 : c 24129 = 1 :=
        eu01_cval_one 39720686015148 24129 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcA2 : c 2905 = 1 :=
        eu01_cval_one 39720686015148 2905 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB2 : c 29849 = -1 :=
        eu01_cval_neg 39720686015148 29849 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcA3 : c 3551 = -1 :=
        eu01_cval_neg 39720686015148 3551 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB3 : c 30883 = -1 :=
        eu01_cval_neg 39720686015148 30883 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcA4 : c 2759 = -1 :=
        eu01_cval_neg 39720686015148 2759 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB4 : c 28525 = 1 :=
        eu01_cval_one 39720686015148 28525 (by norm_num) (by norm_num) (by decide) (by decide)
      have kA1 : |c 2895| = 1 := by rw [hcA1]; norm_num
      have kB1 : |c 24129| = 1 := by rw [hcB1]; norm_num
      have kA2 : |c 2905| = 1 := by rw [hcA2]; norm_num
      have kB2 : |c 29849| = 1 := by rw [hcB2]; norm_num
      have kA3 : |c 3551| = 1 := by rw [hcA3]; norm_num
      have kB3 : |c 30883| = 1 := by rw [hcB3]; norm_num
      have kA4 : |c 2759| = 1 := by rw [hcA4]; norm_num
      have kB4 : |c 28525| = 1 := by rw [hcB4]; norm_num
      show ∃ U V, flip U V ∧ odd U V ∧ (false = true → full U V) ∧ U.Nonempty ∧ V.Nonempty
      refine ⟨{((2895, 24129), (5673048349, 965527417)), ((3551, 30883), (4414286497, 778601647))},
        {((2905, 29849), (5673048349, 778601647)), ((2759, 28525), (4414286497, 965527417))},
        ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, fun h => absurd h (by decide), ?_, ?_⟩
      · rw [Finset.insert_eq]
        exact Finset.union_subset hE1 hE3
      · rw [Finset.insert_eq]
        exact Finset.union_subset hE2 hE4
      · decide
      · intro t
        refine ⟨eu01_card_straight row t _ _ _ _ _ (by decide) (by decide) ?_ ?_,
          eu01_card_cross col t _ _ _ _ _ (by decide) (by decide) ?_ ?_⟩
        · show (5673048349, c 2895) = (5673048349, c 2905)
          rw [hcA1, hcA2]
        · show (4414286497, c 3551) = (4414286497, c 2759)
          rw [hcA3, hcA4]
        · show (965527417, c 24129) = (965527417, c 28525)
          rw [hcB1, hcB4]
        · show (778601647, c 30883) = (778601647, c 29849)
          rw [hcB3, hcB2]
      · refine eu01_forall4 (fun e : (ℕ × ℕ) × (ℕ × ℕ) => |c e.1.1| = 1 ∧ |c e.1.2| = 1)
          _ _ _ _ ?_ ?_ ?_ ?_
        · exact ⟨kA1, kB1⟩
        · exact ⟨kA3, kB3⟩
        · exact ⟨kA2, kB2⟩
        · exact ⟨kA4, kB4⟩
      · refine eu01_forall2 (fun e => w e = 1) _ _ ?_ ?_
        · show c 2895 * c 24129 = 1
          rw [hcA1, hcB1]
          norm_num
        · show c 3551 * c 30883 = 1
          rw [hcA3, hcB3]
          norm_num
      · refine eu01_forall2 (fun e => w e = -1) _ _ ?_ ?_
        · show c 2905 * c 29849 = -1
          rw [hcA2, hcB2]
          norm_num
        · show c 2759 * c 28525 = -1
          rw [hcA4, hcB4]
          norm_num
      · refine eu01_forall4 (fun e : (ℕ × ℕ) × (ℕ × ℕ) => Odd e.1.1 ∧ Odd e.1.2)
          _ _ _ _ ?_ ?_ ?_ ?_
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
      · exact Finset.insert_nonempty _ _
      · exact Finset.insert_nonempty _ _
  · intro t trial
    refine ⟨?_, ?_⟩
    · intro n hn4 _ hlt
      have hn11 : n < 11^16 := hlt
      unfold trial
      intro L m J E c w row col bal pair flip sig sr sc full odd W
      show ∀ U V, pair U V → odd U V → (true = true → full U V) → W U = W V
      intro U V hpair hodd hfull
      obtain ⟨hUE, hVE, _, _, hc1⟩ := hpair
      have hf := hfull rfl
      have key : ∀ e, e ∈ U ∨ e ∈ V → w e = eu01Fs n (sr e).2 + eu01Gs n (sc e).2 := by
        intro e he
        have heE : e ∈ E := by
          rcases he with h | h
          · exact hUE h
          · exact hVE h
        have he' : e ∈ U ∪ V := Finset.mem_union.mpr he
        obtain ⟨_, heq, _, hp, hq, hpn, hqn, _⟩ := Finset.mem_filter.mp heE
        obtain ⟨ha, hb⟩ := hodd e he'
        obtain ⟨hca, hcb⟩ := hc1 e he'
        exact eu01_elem_strong n e.1.1 e.1.2 e.2.1 e.2.2 (by omega) hn11 heq hp hq hpn hqn ha hb
          hca hcb
      exact eu01_finish U V w sr sc (fun t => eu01Fs n t.2) (fun t => eu01Gs n t.2)
        (fun e he => key e (Or.inl he)) (fun e he => key e (Or.inr he)) _ _
        (fun t => (hf t).1) (fun t => (hf t).2)
    · refine ⟨63767298664966564, by norm_num, ⟨31883649332483282, by norm_num⟩,
        by show 11^16 ≤ 63767298664966564; norm_num,
        by show 63767298664966564 < (11+1)^16; norm_num, ?_⟩
      unfold trial
      intro L m J E c w row col bal pair flip sig sr sc full odd W
      have hfz := eu01_floor_zero 63767298664966564 (by norm_num) (by norm_num)
      have hex := eu01_exp_lt 63767298664966564 (by norm_num) (by norm_num)
      have hP1 := eu01_predE 63767298664966564 40155 343189 62898514883 178448635591 (by norm_num)
        (by norm_num) (by norm_num) eu01_sp1 eu01_sq1 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE1 : ({((40155, 343189), (62898514883, 178448635591))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 63767298664966564 40155 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 343189 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 63767298664966564 62898514883 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 178448635591 (by norm_num) (by norm_num)⟩⟩, hP1⟩
      have hP2 := eu01_predE 63767298664966564 17805 345601 62898514883 181270860349 (by norm_num)
        (by norm_num) (by norm_num) eu01_sp1 eu01_sq2 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE2 : ({((17805, 345601), (62898514883, 181270860349))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 63767298664966564 17805 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 345601 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 63767298664966564 62898514883 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 181270860349 (by norm_num) (by norm_num)⟩⟩, hP2⟩
      have hP3 := eu01_predE 63767298664966564 38233 344237 35758677347 181270860349 (by norm_num)
        (by norm_num) (by norm_num) eu01_sp2 eu01_sq2 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE3 : ({((38233, 344237), (35758677347, 181270860349))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 63767298664966564 38233 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 344237 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 63767298664966564 35758677347 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 181270860349 (by norm_num) (by norm_num)⟩⟩, hP3⟩
      have hP4 := eu01_predE 63767298664966564 19141 353507 35758677347 178448635591 (by norm_num)
        (by norm_num) (by norm_num) eu01_sp2 eu01_sq1 (by norm_num) (by norm_num) hfz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex (by norm_num)
      have hE4 : ({((19141, 353507), (35758677347, 178448635591))} : Finset ((ℕ × ℕ) × (ℕ × ℕ))) ⊆ E := by
        rw [Finset.singleton_subset_iff]
        unfold E
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨⟨eu01_memI 63767298664966564 19141 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 353507 (by norm_num) (by norm_num)⟩,
          ⟨eu01_memI 63767298664966564 35758677347 (by norm_num) (by norm_num),
          eu01_memI 63767298664966564 178448635591 (by norm_num) (by norm_num)⟩⟩, hP4⟩
      have hcA1 : c 40155 = 1 :=
        eu01_cval_one 63767298664966564 40155 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB1 : c 343189 = 1 :=
        eu01_cval_one 63767298664966564 343189 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcA2 : c 17805 = 1 :=
        eu01_cval_one 63767298664966564 17805 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB2 : c 345601 = -1 :=
        eu01_cval_neg 63767298664966564 345601 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcA3 : c 38233 = -1 :=
        eu01_cval_neg 63767298664966564 38233 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB3 : c 344237 = -1 :=
        eu01_cval_neg 63767298664966564 344237 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcA4 : c 19141 = -1 :=
        eu01_cval_neg 63767298664966564 19141 (by norm_num) (by norm_num) (by decide) (by decide)
      have hcB4 : c 353507 = 1 :=
        eu01_cval_one 63767298664966564 353507 (by norm_num) (by norm_num) (by decide) (by decide)
      have kA1 : |c 40155| = 1 := by rw [hcA1]; norm_num
      have kB1 : |c 343189| = 1 := by rw [hcB1]; norm_num
      have kA2 : |c 17805| = 1 := by rw [hcA2]; norm_num
      have kB2 : |c 345601| = 1 := by rw [hcB2]; norm_num
      have kA3 : |c 38233| = 1 := by rw [hcA3]; norm_num
      have kB3 : |c 344237| = 1 := by rw [hcB3]; norm_num
      have kA4 : |c 19141| = 1 := by rw [hcA4]; norm_num
      have kB4 : |c 353507| = 1 := by rw [hcB4]; norm_num
      have hs1 : sig 40155 = sig 17805 :=
        eu01_sig_eq 63767298664966564 40155 17805 (by norm_num) (by decide)
      have hs2 : sig 38233 = sig 19141 :=
        eu01_sig_eq 63767298664966564 38233 19141 (by norm_num) (by decide)
      have hs3 : sig 343189 = sig 353507 :=
        eu01_sig_eq 63767298664966564 343189 353507 (by norm_num) (by decide)
      have hs4 : sig 344237 = sig 345601 :=
        eu01_sig_eq 63767298664966564 344237 345601 (by norm_num) (by decide)
      show ∃ U V, flip U V ∧ odd U V ∧ (true = true → full U V) ∧ U.Nonempty ∧ V.Nonempty
      refine ⟨{((40155, 343189), (62898514883, 178448635591)),
          ((38233, 344237), (35758677347, 181270860349))},
        {((17805, 345601), (62898514883, 181270860349)),
          ((19141, 353507), (35758677347, 178448635591))},
        ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [Finset.insert_eq]
        exact Finset.union_subset hE1 hE3
      · rw [Finset.insert_eq]
        exact Finset.union_subset hE2 hE4
      · decide
      · intro t
        refine ⟨eu01_card_straight row t _ _ _ _ _ (by decide) (by decide) ?_ ?_,
          eu01_card_cross col t _ _ _ _ _ (by decide) (by decide) ?_ ?_⟩
        · show (62898514883, c 40155) = (62898514883, c 17805)
          rw [hcA1, hcA2]
        · show (35758677347, c 38233) = (35758677347, c 19141)
          rw [hcA3, hcA4]
        · show (178448635591, c 343189) = (178448635591, c 353507)
          rw [hcB1, hcB4]
        · show (181270860349, c 344237) = (181270860349, c 345601)
          rw [hcB3, hcB2]
      · refine eu01_forall4 (fun e : (ℕ × ℕ) × (ℕ × ℕ) => |c e.1.1| = 1 ∧ |c e.1.2| = 1)
          _ _ _ _ ?_ ?_ ?_ ?_
        · exact ⟨kA1, kB1⟩
        · exact ⟨kA3, kB3⟩
        · exact ⟨kA2, kB2⟩
        · exact ⟨kA4, kB4⟩
      · refine eu01_forall2 (fun e => w e = 1) _ _ ?_ ?_
        · show c 40155 * c 343189 = 1
          rw [hcA1, hcB1]
          norm_num
        · show c 38233 * c 344237 = 1
          rw [hcA3, hcB3]
          norm_num
      · refine eu01_forall2 (fun e => w e = -1) _ _ ?_ ?_
        · show c 17805 * c 345601 = -1
          rw [hcA2, hcB2]
          norm_num
        · show c 19141 * c 353507 = -1
          rw [hcA4, hcB4]
          norm_num
      · refine eu01_forall4 (fun e : (ℕ × ℕ) × (ℕ × ℕ) => Odd e.1.1 ∧ Odd e.1.2)
          _ _ _ _ ?_ ?_ ?_ ?_
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
      · intro _ t
        refine ⟨eu01_card_straight sr t _ _ _ _ _ (by decide) (by decide) ?_ ?_,
          eu01_card_cross sc t _ _ _ _ _ (by decide) (by decide) ?_ ?_⟩
        · show (62898514883, sig 40155) = (62898514883, sig 17805)
          rw [hs1]
        · show (35758677347, sig 38233) = (35758677347, sig 19141)
          rw [hs2]
        · show (178448635591, sig 343189) = (178448635591, sig 353507)
          rw [hs3]
        · show (181270860349, sig 344237) = (181270860349, sig 345601)
          rw [hs4]
      · exact Finset.insert_nonempty _ _
      · exact Finset.insert_nonempty _ _
