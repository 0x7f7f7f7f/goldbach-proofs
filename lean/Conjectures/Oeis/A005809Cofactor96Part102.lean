import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

namespace Conjectures.Oeis

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : Nat.Prime q) :
    ∀ {l : List ℕ}, (∀ r ∈ l, Nat.Prime r) → q ∣ l.prod → q ∈ l := by
  intro l
  induction l with
  | nil =>
    intro _ hdvd
    simp only [List.prod_nil, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.ne_one
  | cons r l ih =>
    intro hl hdvd
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h | h
    · have hr : Nat.Prime r := hl r (by simp)
      have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
      simp [hqr]
    · exact List.mem_cons_of_mem r
        (ih (fun s hs => hl s (List.mem_cons_of_mem r hs)) h)

private theorem lucas_of_factor_list {p : ℕ} (a : ZMod p) {l : List ℕ}
    (hl : ∀ q ∈ l, Nat.Prime q) (hprod : p - 1 = l.prod)
    (hpow : a ^ (p - 1) = 1)
    (hmin : ∀ q ∈ l, a ^ ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a hpow
  intro q hq hdvd
  rw [hprod] at hdvd
  exact hmin q (prime_mem_of_dvd_prod hq hl hdvd)

private theorem cube_not_dvd_small_mul {p c : ℕ} (hp : 0 < p) (hc : 0 < c)
    (h : c < p ^ 2) : ¬ p ^ 3 ∣ c * p := by
  intro hdvd
  have hle : p ^ 3 ≤ c * p := Nat.le_of_dvd (Nat.mul_pos hc hp) hdvd
  have hlt : c * p < p ^ 2 * p := mul_lt_mul_of_pos_right h hp
  have hpow : p ^ 2 * p = p ^ 3 := by ring
  omega

private theorem prime_witness_0 : Nat.Prime 32363 := by
  apply lucas_of_factor_list (2 : ZMod 32363) (l := [2, 11, 1471])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_1 : Nat.Prime 194179 := by
  apply lucas_of_factor_list (3 : ZMod 194179) (l := [2, 3, 32363])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_0 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_2 : Nat.Prime 10485667 := by
  apply lucas_of_factor_list (3 : ZMod 10485667) (l := [2, 3, 3, 3, 194179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_1 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_3 : Nat.Prime 293598677 := by
  apply lucas_of_factor_list (2 : ZMod 293598677) (l := [2, 2, 7, 10485667])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_2 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_4 : Nat.Prime 50123 := by
  apply lucas_of_factor_list (2 : ZMod 50123) (l := [2, 19, 1319])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_5 : Nat.Prime 6329 := by
  apply lucas_of_factor_list (3 : ZMod 6329) (l := [2, 2, 2, 7, 113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_6 : Nat.Prime 59557 := by
  apply lucas_of_factor_list (2 : ZMod 59557) (l := [2, 2, 3, 7, 709])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_7 : Nat.Prime 22026911 := by
  apply lucas_of_factor_list (14 : ZMod 22026911) (l := [2, 5, 1103, 1997])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_8 : Nat.Prime 49816447785026899 := by
  apply lucas_of_factor_list (10 : ZMod 49816447785026899) (l := [2, 3, 6329, 59557, 22026911])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_5 | exact prime_witness_6 | exact prime_witness_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_9 : Nat.Prime 13513 := by
  apply lucas_of_factor_list (5 : ZMod 13513) (l := [2, 2, 2, 3, 563])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_10 : Nat.Prime 7027 := by
  apply lucas_of_factor_list (2 : ZMod 7027) (l := [2, 3, 1171])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_11 : Nat.Prime 4806469 := by
  apply lucas_of_factor_list (7 : ZMod 4806469) (l := [2, 2, 3, 3, 19, 7027])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_12 : Nat.Prime 396953 := by
  apply lucas_of_factor_list (3 : ZMod 396953) (l := [2, 2, 2, 29, 29, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_13 : Nat.Prime 1436969861 := by
  apply lucas_of_factor_list (3 : ZMod 1436969861) (l := [2, 2, 5, 181, 396953])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_12 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_14 : Nat.Prime 6389 := by
  apply lucas_of_factor_list (2 : ZMod 6389) (l := [2, 2, 1597])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_15 : Nat.Prime 12073 := by
  apply lucas_of_factor_list (7 : ZMod 12073) (l := [2, 2, 2, 3, 503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_16 : Nat.Prime 1447866599 := by
  apply lucas_of_factor_list (7 : ZMod 1447866599) (l := [2, 61, 983, 12073])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_17 : Nat.Prime 55502518206067 := by
  apply lucas_of_factor_list (3 : ZMod 55502518206067) (l := [2, 3, 6389, 1447866599])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | exact prime_witness_16 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_18 : Nat.Prime 3615710848552954461985077845070243023 := by
  apply lucas_of_factor_list (5 : ZMod 3615710848552954461985077845070243023) (l := [2, 349, 13513, 4806469, 1436969861, 55502518206067])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_9 | exact prime_witness_11 | exact prime_witness_13 | exact prime_witness_17 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_19 : Nat.Prime 7744852637600428457572036744140460555267 := by
  apply lucas_of_factor_list (22 : ZMod 7744852637600428457572036744140460555267) (l := [2, 3, 3, 7, 17, 3615710848552954461985077845070243023])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_20 : Nat.Prime 50125413617205872008790768217617888536138369092514846051912952929 := by
  apply lucas_of_factor_list (11 : ZMod 50125413617205872008790768217617888536138369092514846051912952929) (l := [2, 2, 2, 2, 2, 3, 3, 3, 3, 50123, 49816447785026899, 7744852637600428457572036744140460555267])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_4 | exact prime_witness_8 | exact prime_witness_19 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_21 : Nat.Prime 41161 := by
  apply lucas_of_factor_list (22 : ZMod 41161) (l := [2, 2, 2, 3, 5, 7, 7, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_22 : Nat.Prime 35081 := by
  apply lucas_of_factor_list (3 : ZMod 35081) (l := [2, 2, 2, 5, 877])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_23 : Nat.Prime 70163 := by
  apply lucas_of_factor_list (2 : ZMod 70163) (l := [2, 35081])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_22 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_24 : Nat.Prime 325709 := by
  apply lucas_of_factor_list (2 : ZMod 325709) (l := [2, 2, 107, 761])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_25 : Nat.Prime 551751047 := by
  apply lucas_of_factor_list (5 : ZMod 551751047) (l := [2, 7, 11, 11, 325709])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_24 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_26 : Nat.Prime 4861 := by
  apply lucas_of_factor_list (11 : ZMod 4861) (l := [2, 2, 3, 3, 3, 3, 3, 5])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_27 : Nat.Prime 2965211 := by
  apply lucas_of_factor_list (2 : ZMod 2965211) (l := [2, 5, 61, 4861])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_26 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_28 : Nat.Prime 5930423 := by
  apply lucas_of_factor_list (5 : ZMod 5930423) (l := [2, 2965211])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_27 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_29 : Nat.Prime 20827645577 := by
  apply lucas_of_factor_list (3 : ZMod 20827645577) (l := [2, 2, 2, 439, 5930423])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_28 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_30 : Nat.Prime 60077 := by
  apply lucas_of_factor_list (2 : ZMod 60077) (l := [2, 2, 23, 653])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_31 : Nat.Prime 518704819 := by
  apply lucas_of_factor_list (2 : ZMod 518704819) (l := [2, 3, 1439, 60077])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_30 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_32 : Nat.Prime 8837 := by
  apply lucas_of_factor_list (2 : ZMod 8837) (l := [2, 2, 47, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_33 : Nat.Prime 816329 := by
  apply lucas_of_factor_list (3 : ZMod 816329) (l := [2, 2, 2, 67, 1523])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_34 : Nat.Prime 7300466165477 := by
  apply lucas_of_factor_list (2 : ZMod 7300466165477) (l := [2, 2, 11, 23, 8837, 816329])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_32 | exact prime_witness_33 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_35 : Nat.Prime 39607 := by
  apply lucas_of_factor_list (3 : ZMod 39607) (l := [2, 3, 7, 23, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_36 : Nat.Prime 158429 := by
  apply lucas_of_factor_list (2 : ZMod 158429) (l := [2, 2, 39607])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_35 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_37 : Nat.Prime 316859 := by
  apply lucas_of_factor_list (2 : ZMod 316859) (l := [2, 158429])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_36 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_38 : Nat.Prime 6661 := by
  apply lucas_of_factor_list (6 : ZMod 6661) (l := [2, 2, 3, 3, 5, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_39 : Nat.Prime 9538553 := by
  apply lucas_of_factor_list (3 : ZMod 9538553) (l := [2, 2, 2, 179, 6661])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_38 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_40 : Nat.Prime 114462637 := by
  apply lucas_of_factor_list (2 : ZMod 114462637) (l := [2, 2, 3, 9538553])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_39 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_41 : Nat.Prime 507759233760563 := by
  apply lucas_of_factor_list (2 : ZMod 507759233760563) (l := [2, 7, 316859, 114462637])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_37 | exact prime_witness_40 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_42 : Nat.Prime 2918774052820619968115003800267825584343 := by
  apply lucas_of_factor_list (5 : ZMod 2918774052820619968115003800267825584343) (l := [2, 3, 11, 23, 518704819, 7300466165477, 507759233760563])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_31 | exact prime_witness_34 | exact prime_witness_41 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_43 : Nat.Prime 770556349944643671582361003270705954266553 := by
  apply lucas_of_factor_list (10 : ZMod 770556349944643671582361003270705954266553) (l := [2, 2, 2, 3, 11, 2918774052820619968115003800267825584343])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_42 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_44 : Nat.Prime 3025316731109762972608400323547269099519809994739 := by
  apply lucas_of_factor_list (2 : ZMod 3025316731109762972608400323547269099519809994739) (l := [2, 7, 23, 89, 137, 770556349944643671582361003270705954266553])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_43 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_45 : Nat.Prime 21652655468530502424692597131956050999330128509635238280406980708514434093 := by
  apply lucas_of_factor_list (5 : ZMod 21652655468530502424692597131956050999330128509635238280406980708514434093) (l := [2, 2, 3, 17, 43, 71, 551751047, 20827645577, 3025316731109762972608400323547269099519809994739])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_25 | exact prime_witness_29 | exact prime_witness_44 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor96Part102 : ∀ m q : ℕ, (m = 96 ∨ m = 102) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 96 hq h5
    rw [mul_comm q 96] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (96 * q)) (96 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨96 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 96) 96) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 288 0 = 1 := Nat.choose_zero_right 288
    have hc1 : Nat.choose 288 1 = 288 := by
      have h := Nat.choose_succ_right_eq 288 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((288 - 0 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 288 2 = 41328 := by
      have h := Nat.choose_succ_right_eq 288 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((288 - 1 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 288 3 = 3939936 := by
      have h := Nat.choose_succ_right_eq 288 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((288 - 2 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 288 4 = 280720440 := by
      have h := Nat.choose_succ_right_eq 288 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((288 - 3 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 288 5 = 15944920992 := by
      have h := Nat.choose_succ_right_eq 288 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((288 - 4 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 288 6 = 752068773456 := by
      have h := Nat.choose_succ_right_eq 288 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((288 - 5 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 288 7 = 30297627730656 := by
      have h := Nat.choose_succ_right_eq 288 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((288 - 6 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 288 8 = 1064204174039292 := by
      have h := Nat.choose_succ_right_eq 288 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((288 - 7 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 288 9 = 33108574303444640 := by
      have h := Nat.choose_succ_right_eq 288 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((288 - 8 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 288 10 = 923729223066105456 := by
      have h := Nat.choose_succ_right_eq 288 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((288 - 9 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 288 11 = 23345156728397937888 := by
      have h := Nat.choose_succ_right_eq 288 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((288 - 10 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 288 12 = 538884034480519066248 := by
      have h := Nat.choose_succ_right_eq 288 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((288 - 11 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 288 13 = 11440922578201789406496 := by
      have h := Nat.choose_succ_right_eq 288 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((288 - 12 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 288 14 = 224732407786106577627600 := by
      have h := Nat.choose_succ_right_eq 288 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((288 - 13 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 288 15 = 4105111982226213484664160 := by
      have h := Nat.choose_succ_right_eq 288 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((288 - 14 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 288 16 = 70043473196734767582082230 := by
      have h := Nat.choose_succ_right_eq 288 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((288 - 15 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 288 17 = 1120695571147756281313315680 := by
      have h := Nat.choose_succ_right_eq 288 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((288 - 16 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 288 18 = 16872694432280108457550474960 := by
      have h := Nat.choose_succ_right_eq 288 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((288 - 17 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 288 19 = 239769868248191014923085696800 := by
      have h := Nat.choose_succ_right_eq 288 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((288 - 18 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 288 20 = 3224904727938169150715502621960 := by
      have h := Nat.choose_succ_right_eq 288 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((288 - 19 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 288 21 = 41155927004163301542464509651680 := by
      have h := Nat.choose_succ_right_eq 288 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((288 - 20 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 288 22 = 499483295914163705083546548954480 := by
      have h := Nat.choose_succ_right_eq 288 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((288 - 21 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 288 23 = 5776632900572501980531451392256160 := by
      have h := Nat.choose_succ_right_eq 288 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((288 - 22 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 288 24 = 63783654943821376035034775789495100 := by
      have h := Nat.choose_succ_right_eq 288 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((288 - 23 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 288 25 = 673555396206753730929967232337068256 := by
      have h := Nat.choose_succ_right_eq 288 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((288 - 24 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 288 26 = 6813271892399085816714668542486498128 := by
      have h := Nat.choose_succ_right_eq 288 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((288 - 25 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 288 27 = 66113971696613351258490487338202315168 := by
      have h := Nat.choose_succ_right_eq 288 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((288 - 26 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 288 28 = 616276664743431595659500614116814437816 := by
      have h := Nat.choose_succ_right_eq 288 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((288 - 27 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 288 29 = 5525239063216972926602419298978336339040 := by
      have h := Nat.choose_succ_right_eq 288 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((288 - 28 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 288 30 = 47701230579106532933000886614512970393712 := by
      have h := Nat.choose_succ_right_eq 288 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((288 - 29 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 288 31 = 396997338368047919248846088598204721341216 := by
      have h := Nat.choose_succ_right_eq 288 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((288 - 30 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 288 32 = 3188384873768384851467295149054331668271641 := by
      have h := Nat.choose_succ_right_eq 288 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((288 - 31 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 288 33 = 24734137202566864302291744186603300214470912 := by
      have h := Nat.choose_succ_right_eq 288 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((288 - 32 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 288 34 = 185506029019251482267188081399524751608531840 := by
      have h := Nat.choose_succ_right_eq 288 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((288 - 33 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 288 35 = 1346243753453996471310450647870836768816202496 := by
      have h := Nat.choose_succ_right_eq 288 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((288 - 34 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 288 36 = 9461101933996141867820667053092269514180534208 := by
      have h := Nat.choose_succ_right_eq 288 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((288 - 35 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 288 37 = 64437775334243993261913732361601403177662016768 := by
      have h := Nat.choose_succ_right_eq 288 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((288 - 36 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 288 38 = 425628463391980060756324916388472426252451742336 := by
      have h := Nat.choose_succ_right_eq 288 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((288 - 37 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 288 39 = 2728387585846026030489262284541489911874690656000 := by
      have h := Nat.choose_succ_right_eq 288 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((288 - 38 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 288 40 = 16984212721891512039795657721270774701419949333600 := by
      have h := Nat.choose_succ_right_eq 288 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((288 - 39 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 288 41 = 102733774512904755752910319875003710389076766700800 := by
      have h := Nat.choose_succ_right_eq 288 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((288 - 40 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 288 42 = 604172435825892254070686881169664677764332413692800 := by
      have h := Nat.choose_succ_right_eq 288 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((288 - 41 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 288 43 = 3456428353794639407009045878319476993721529622521600 := by
      have h := Nat.choose_succ_right_eq 288 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((288 - 42 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 288 44 = 19246021515447423970845823640642542351403971761768000 := by
      have h := Nat.choose_succ_right_eq 288 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((288 - 43 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 288 45 = 104356205550426032197475132629261785194279313552697600 := by
      have h := Nat.choose_succ_right_eq 288 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((288 - 44 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 288 46 = 551272998885946213564922983237187256569779852028380800 := by
      have h := Nat.choose_succ_right_eq 288 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((288 - 45 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 288 47 = 2838469483625510291121518339221262044465674982784428800 := by
      have h := Nat.choose_succ_right_eq 288 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((288 - 46 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 288 48 = 14251482199036416253339289994840086514921409809396819600 := by
      have h := Nat.choose_succ_right_eq 288 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((288 - 47 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 288 49 = 69803178117729385730641420382890219664921190903168096000 := by
      have h := Nat.choose_succ_right_eq 288 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((288 - 48 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 288 50 = 333659191402746463792465989430215249998323292517143498880 := by
      have h := Nat.choose_succ_right_eq 288 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((288 - 49 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 288 51 = 1557076226546150164364841284007671166658842031746669661440 := by
      have h := Nat.choose_succ_right_eq 288 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((288 - 50 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 288 52 = 7096674340219953633739757390573424355733568490845398264640 := by
      have h := Nat.choose_succ_right_eq 288 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((288 - 51 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 288 53 = 31600285741356774670992127248591097131190984223387056423680 := by
      have h := Nat.choose_succ_right_eq 288 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((288 - 52 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 288 54 = 137519762022571149031169442655905700478331135046221449251200 := by
      have h := Nat.choose_succ_right_eq 288 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((288 - 53 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 288 55 = 585084078423302706787157265117853343853263374560287620450560 := by
      have h := Nat.choose_succ_right_eq 288 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((288 - 54 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 288 56 = 2434367683439813047882279335222496948532327969152625277946080 := by
      have h := Nat.choose_succ_right_eq 288 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((288 - 55 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 288 57 = 9908303553649765387871733434589812141394738400761562534798080 := by
      have h := Nat.choose_succ_right_eq 288 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((288 - 56 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 288 58 = 39462381394708548355144317644659424218313527078895188716178560 := by
      have h := Nat.choose_succ_right_eq 288 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((288 - 57 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 288 59 = 153836402047168917316664289123248602884951037765184633978323200 := by
      have h := Nat.choose_succ_right_eq 288 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((288 - 58 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 288 60 = 587142267813361367758602036820398834344229794137121353017266880 := by
      have h := Nat.choose_succ_right_eq 288 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((288 - 59 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 288 61 = 2194564541990924456540348596640179249680072017430551942425194240 := by
      have h := Nat.choose_succ_right_eq 288 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((288 - 60 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 288 62 = 8034937919869997607010631152214849833506070128334440176298695040 := by
      have h := Nat.choose_succ_right_eq 288 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((288 - 61 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 288 63 = 28823745553819356494990518101596127974164632523866404441960398080 := by
      have h := Nat.choose_succ_right_eq 288 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((288 - 62 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 288 64 = 101333480462646175177701040200923887409172536216717828116267024500 := by
      have h := Nat.choose_succ_right_eq 288 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((288 - 63 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 288 65 = 349210763440503742150846661615491550456225355577612207662212515200 := by
      have h := Nat.choose_succ_right_eq 288 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((288 - 64 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 288 66 = 1179909094655035371206648568791736602299064458997083671343536225600 := by
      have h := Nat.choose_succ_right_eq 288 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((288 - 65 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 288 67 = 3909549537513699289669790780175604861349138953691829478183060329600 := by
      have h := Nat.choose_succ_right_eq 288 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((288 - 66 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 288 68 = 12706035996919522691426820035570715799384701599498445804094946071200 := by
      have h := Nat.choose_succ_right_eq 288 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((288 - 67 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 288 69 = 40511998830757898436433339243848659070501947128835624302911422256000 := by
      have h := Nat.choose_succ_right_eq 288 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((288 - 68 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 288 70 = 126744682056228282251127161348612233377713234588785738890537163915200 := by
      have h := Nat.choose_succ_right_eq 288 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((288 - 69 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 288 71 = 389159728003630500433038326394330519385091340005004099692071855401600 := by
      have h := Nat.choose_succ_right_eq 288 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((288 - 70 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 288 72 = 1172884180233164147138462733716246148702289177515081800460827675307600 := by
      have h := Nat.choose_succ_right_eq 288 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((288 - 71 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 288 73 = 3470451820963882955916547266886426960543759758126817382185462710499200 := by
      have h := Nat.choose_succ_right_eq 288 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((288 - 72 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 288 74 = 10083069479827497777325103545683537790769031729692780232025330848072000 := by
      have h := Nat.choose_succ_right_eq 288 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((288 - 73 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 288 75 = 28770358249107793657967628783683694496327637202056732928712277353165440 := by
      have h := Nat.choose_succ_right_eq 288 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((288 - 74 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 288 76 = 80632714566578421699304012249008249048918246368922159392312040476634720 := by
      have h := Nat.choose_succ_right_eq 288 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((288 - 75 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 288 77 = 222001759585904225977304553205061672706112574418331140145066916636968320 := by
      have h := Nat.choose_succ_right_eq 288 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((288 - 76 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 288 78 = 600543221443920406169375137516256576166535297464972699623193838594875840 := by
      have h := Nat.choose_succ_right_eq 288 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((288 - 77 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 288 79 = 1596380715230674497412263023777390898670536866679041353428743115252201600 := by
      have h := Nat.choose_succ_right_eq 288 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((288 - 78 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 288 80 = 4170544618540137124489537149618433722776777564198995535832591388596376680 := by
      have h := Nat.choose_succ_right_eq 288 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((288 - 79 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 288 81 = 10709546674769734838195354655810298942439132510535692240162703812691930240 := by
      have h := Nat.choose_succ_right_eq 288 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((288 - 80 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 288 82 = 27035075142406525750078517240886974159571956459523027972118044990575970240 := by
      have h := Nat.choose_succ_right_eq 288 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((288 - 81 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 288 83 = 67099102160671618126700898212321887673154494345322214003088159856128311680 := by
      have h := Nat.choose_succ_right_eq 288 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((288 - 82 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 288 84 = 163753761225448591856829573018166511583293706437988736555155628220313141600 := by
      have h := Nat.choose_succ_right_eq 288 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((288 - 83 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 288 85 = 393009026941076620456390975243599627799904895451172967732373507728751539840 := by
      have h := Nat.choose_succ_right_eq 288 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((288 - 84 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 288 86 = 927684098477192487821481022958729353992798764844047819182230489173680960320 := by
      have h := Nat.choose_succ_right_eq 288 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((288 - 85 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 288 87 = 2153933194165435431493553639513371603523509775844800683618512170265328206720 := by
      have h := Nat.choose_succ_right_eq 288 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((288 - 86 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 288 88 = 4919779227582415019661412290252132867138925738009147015992283479810579199440 := by
      have h := Nat.choose_succ_right_eq 288 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((288 - 87 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 288 89 = 11055683657488573077890814135398051386829046602267746103353446022046245392000 := by
      have h := Nat.choose_succ_right_eq 288 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((288 - 88 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 288 90 = 24445344976002511583336355699380135844210891931680905272970397315413364811200 := by
      have h := Nat.choose_succ_right_eq 288 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((288 - 89 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 288 91 = 53188772585148321906599982730519416452239083543657354330199326026943365193600 := by
      have h := Nat.choose_succ_right_eq 288 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((288 - 90 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 288 92 = 113893349992111080604349963020786141750990211501092378294013774209867858077600 := by
      have h := Nat.choose_succ_right_eq 288 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((288 - 91 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 288 93 = 240033296757567438693038631742732083690258940367893614469104298334775270787200 := by
      have h := Nat.choose_succ_right_eq 288 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((288 - 92 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 288 94 = 497941413486443090905771629679071875740430780550417604483780193354055083016000 := by
      have h := Nat.choose_succ_right_eq 288 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((288 - 93 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 288 95 = 1016848781224946943533891538502525725196248120281905423893193236954596695843200 := by
      have h := Nat.choose_succ_right_eq 288 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((288 - 94 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 288 96 = 2044289737254320417729594447197786093363290491816747362618607236794137107268100 := by
      have h := Nat.choose_succ_right_eq 288 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((288 - 95 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 288 96 = 40783498623393 * 50125413617205872008790768217617888536138369092514846051912952929 + 3 :=
      hc96.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 40783498623393 * 50125413617205872008790768217617888536138369092514846051912952929 := by
      have hle : 3 ≤ Nat.choose 288 96 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 288 96 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 40783498623393 * 50125413617205872008790768217617888536138369092514846051912952929 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 19, 2437, 293598677, 50125413617205872008790768217617888536138369092514846051912952929] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_3 | exact prime_witness_20 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 102 hq h5
    rw [mul_comm q 102] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (102 * q)) (102 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨102 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 102) 102) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 306 0 = 1 := Nat.choose_zero_right 306
    have hc1 : Nat.choose 306 1 = 306 := by
      have h := Nat.choose_succ_right_eq 306 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((306 - 0 : ℕ) = 306) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 306 2 = 46665 := by
      have h := Nat.choose_succ_right_eq 306 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((306 - 1 : ℕ) = 305) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 306 3 = 4728720 := by
      have h := Nat.choose_succ_right_eq 306 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((306 - 2 : ℕ) = 304) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 306 4 = 358200540 := by
      have h := Nat.choose_succ_right_eq 306 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((306 - 3 : ℕ) = 303) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 306 5 = 21635312616 := by
      have h := Nat.choose_succ_right_eq 306 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((306 - 4 : ℕ) = 302) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 306 6 = 1085371516236 := by
      have h := Nat.choose_succ_right_eq 306 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((306 - 5 : ℕ) = 301) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 306 7 = 46515922124400 := by
      have h := Nat.choose_succ_right_eq 306 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((306 - 6 : ℕ) = 300) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 306 8 = 1738532589399450 := by
      have h := Nat.choose_succ_right_eq 306 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((306 - 7 : ℕ) = 299) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 306 9 = 57564745737892900 := by
      have h := Nat.choose_succ_right_eq 306 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((306 - 8 : ℕ) = 298) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 306 10 = 1709672948415419130 := by
      have h := Nat.choose_succ_right_eq 306 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((306 - 9 : ℕ) = 297) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 306 11 = 46005744793724005680 := by
      have h := Nat.choose_succ_right_eq 306 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((306 - 10 : ℕ) = 296) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 306 12 = 1130974559512381806300 := by
      have h := Nat.choose_succ_right_eq 306 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((306 - 11 : ℕ) = 295) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 306 13 = 25577424653587711619400 := by
      have h := Nat.choose_succ_right_eq 306 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((306 - 12 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 306 14 = 535298958821514250320300 := by
      have h := Nat.choose_succ_right_eq 306 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((306 - 13 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 306 15 = 10420486398392144072901840 := by
      have h := Nat.choose_succ_right_eq 306 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((306 - 14 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 306 16 = 189522596370757120325902215 := by
      have h := Nat.choose_succ_right_eq 306 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((306 - 15 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 306 17 = 3233032526324680287912449550 := by
      have h := Nat.choose_succ_right_eq 306 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((306 - 16 : ℕ) = 290) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 306 18 = 51908133339324033511483217775 := by
      have h := Nat.choose_succ_right_eq 306 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((306 - 17 : ℕ) = 289) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 306 19 = 786818021143437981647745616800 := by
      have h := Nat.choose_succ_right_eq 306 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((306 - 18 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 306 20 = 11290838603408335036645149601080 := by
      have h := Nat.choose_succ_right_eq 306 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((306 - 19 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 306 21 = 153770468598799229546691085043280 := by
      have h := Nat.choose_succ_right_eq 306 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((306 - 20 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 306 22 = 1992026525029899110036679965333400 := by
      have h := Nat.choose_succ_right_eq 306 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((306 - 21 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 306 23 = 24597197091673536836974656963247200 := by
      have h := Nat.choose_succ_right_eq 306 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((306 - 22 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 306 24 = 290041949039317121869326163358289900 := by
      have h := Nat.choose_succ_right_eq 306 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((306 - 23 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 306 25 = 3271673185163497134685999122681510072 := by
      have h := Nat.choose_succ_right_eq 306 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((306 - 24 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 306 26 = 35359237116574719032567913595134781932 := by
      have h := Nat.choose_succ_right_eq 306 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((306 - 25 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 306 27 = 366688384912626715893296881727323664480 := by
      have h := Nat.choose_succ_right_eq 306 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((306 - 26 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 306 28 = 3653787835379387633365351071497260799640 := by
      have h := Nat.choose_succ_right_eq 306 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((306 - 27 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 306 29 = 35025966146050681450881641306077189734480 := by
      have h := Nat.choose_succ_right_eq 306 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((306 - 28 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 306 30 = 323406420748534625396473821392779385215032 := by
      have h := Nat.choose_succ_right_eq 306 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((306 - 29 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 306 31 = 2879360391180501826110541119497003558688672 := by
      have h := Nat.choose_succ_right_eq 306 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((306 - 30 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 306 32 = 24744503361707437568137462745677374332480775 := by
      have h := Nat.choose_succ_right_eq 306 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((306 - 31 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 306 33 = 205454361245692057383929236130775774760597950 := by
      have h := Nat.choose_succ_right_eq 306 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((306 - 32 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 306 34 = 1649677665296292107818020043050052544401271775 := by
      have h := Nat.choose_succ_right_eq 306 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((306 - 33 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 306 35 = 12820352141731184380757184334560408345061312080 := by
      have h := Nat.choose_succ_right_eq 306 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((306 - 34 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 306 36 = 96508761955809749088477693185163073930878210380 := by
      have h := Nat.choose_succ_right_eq 306 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((306 - 35 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 306 37 = 704253127785638709564566950270108917873976129800 := by
      have h := Nat.choose_succ_right_eq 306 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((306 - 36 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 306 38 = 4985370825640442444022855516385771023897357339900 := by
      have h := Nat.choose_succ_right_eq 306 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((306 - 37 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 306 39 = 34258445673631758333285263548497093189858763258800 := by
      have h := Nat.choose_succ_right_eq 306 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((306 - 38 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 306 40 = 228675124871491986874679134186218097042307244752490 := by
      have h := Nat.choose_succ_right_eq 306 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((306 - 39 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 306 41 = 1483599590629679719723528041305707653981798222052740 := by
      have h := Nat.choose_succ_right_eq 306 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((306 - 40 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 306 42 = 9360806940877741088731784070143155435837536401047050 := by
      have h := Nat.choose_succ_right_eq 306 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((306 - 41 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 306 43 = 57471000753295898777330023128320768257235107206428400 := by
      have h := Nat.choose_succ_right_eq 306 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((306 - 42 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 306 44 = 343519845411745940419040820062462773901200754438424300 := by
      have h := Nat.choose_succ_right_eq 306 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((306 - 43 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 306 45 = 2000048877730609697550859885697005483602546614730381480 := by
      have h := Nat.choose_succ_right_eq 306 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((306 - 44 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 306 46 = 11348103414949763718712487612324313722179666661839773180 := by
      have h := Nat.choose_succ_right_eq 306 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((306 - 45 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 306 47 = 62776742295466778018409505940517480165249219831454064400 := by
      have h := Nat.choose_succ_right_eq 306 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((306 - 46 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 306 48 = 338732838635956156391001292470708903391657248673887555825 := by
      have h := Nat.choose_succ_right_eq 306 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((306 - 47 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 306 49 = 1783532089144422211201598641988630552551991227711489579650 := by
      have h := Nat.choose_succ_right_eq 306 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((306 - 48 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 306 50 = 9167354938202330165576217019821561040117234910437056439401 := by
      have h := Nat.choose_succ_right_eq 306 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((306 - 49 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 306 51 = 46016526748623461223284540334790580907255139942586008793856 := by
      have h := Nat.choose_succ_right_eq 306 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((306 - 50 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 306 52 = 225657967709595819460337649718684579449039628564604466200640 := by
      have h := Nat.choose_succ_right_eq 306 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((306 - 51 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 306 53 = 1081455166004478078168410623180111003397284257649236498395520 := by
      have h := Nat.choose_succ_right_eq 306 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((306 - 52 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 306 54 = 5066817722206165810677923845640149701102091058986237668408640 := by
      have h := Nat.choose_succ_right_eq 306 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((306 - 53 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 306 55 = 23215237563562796078015214710933049539595035397536943498890496 := by
      have h := Nat.choose_succ_right_eq 306 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((306 - 54 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 306 56 = 104054011222397532421103908793646347043542033656817371753955616 := by
      have h := Nat.choose_succ_right_eq 306 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((306 - 55 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 306 57 = 456377242203497949215368021024764680015535235336918297166472000 := by
      have h := Nat.choose_succ_right_eq 306 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((306 - 56 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 306 58 = 1959274712218465333700459262675282850411521958601597517145716000 := by
      have h := Nat.choose_succ_right_eq 306 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((306 - 57 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 306 59 = 8235595400511515300978201646499494015289109249715189563595552000 := by
      have h := Nat.choose_succ_right_eq 306 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((306 - 58 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 306 60 = 33903201065439071322360263444756250362940166411327530370135022400 := by
      have h := Nat.choose_succ_right_eq 306 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((306 - 59 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 306 61 = 136724384624557566316403685367377665398086572740763483132019926400 := by
      have h := Nat.choose_succ_right_eq 306 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((306 - 60 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 306 62 = 540281842468009737863208111532379484234374360023984731731369064000 := by
      have h := Nat.choose_succ_right_eq 306 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((306 - 61 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 306 63 = 2092520151780863111724171098633342764336307045172258326070699232000 := by
      have h := Nat.choose_succ_right_eq 306 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((306 - 62 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 306 64 = 7945037451292964627327712140123473308339415812138418331799686146500 := by
      have h := Nat.choose_succ_right_eq 306 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((306 - 63 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 306 65 = 29579985587890729843281635967844316009509825023653803635315754576200 := by
      have h := Nat.choose_succ_right_eq 306 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((306 - 64 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 306 66 = 108011765555782816548952640428037578155937391374251010244107528073700 := by
      have h := Nat.choose_succ_right_eq 306 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((306 - 65 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 306 67 = 386907816916236954802218413473567444140671252683884215799788160264000 := by
      have h := Nat.choose_succ_right_eq 306 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((306 - 66 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 306 68 = 1359867180043832826437208835590920869847359255756593052590431916222000 := by
      have h := Nat.choose_succ_right_eq 306 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((306 - 67 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 306 69 = 4690556360151191488290662360444045898893789896667668790094533276244000 := by
      have h := Nat.choose_succ_right_eq 306 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((306 - 68 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 306 70 = 15880883676511891181784099706074841114826117221574821475034348378140400 := by
      have h := Nat.choose_succ_right_eq 306 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((306 - 69 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 306 71 = 52787162643053610125366866628643133846464276961854336170536707285086400 := by
      have h := Nat.choose_succ_right_eq 306 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((306 - 70 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 306 72 = 172291433626633310825850189690710228526654237306052347223279530722157000 := by
      have h := Nat.choose_succ_right_eq 306 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((306 - 71 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 306 73 = 552276650255235544291081429967482102400508103145428071921197399849106000 := by
      have h := Nat.choose_succ_right_eq 306 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((306 - 72 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 306 74 = 1738925128506349754321918556519234187288086324768712712941067488714077000 := by
      have h := Nat.choose_succ_right_eq 306 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((306 - 73 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 306 75 = 5379075064179641906702468068166164419344480364617884658697702098422211520 := by
      have h := Nat.choose_succ_right_eq 306 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((306 - 74 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 306 76 = 16349557102967069479582501628241894485112828476667517844199594535993827120 := by
      have h := Nat.choose_succ_right_eq 306 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((306 - 75 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 306 77 = 48836339398473064679272407460982282228259098047188689664492295367254288800 := by
      have h := Nat.choose_succ_right_eq 306 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((306 - 76 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 306 78 = 143378483618593997584017709084165931157324787856489870938060713321810668400 := by
      have h := Nat.choose_succ_right_eq 306 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((306 - 77 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 306 79 = 413801193228347233533620730015061168403418375079489754099719527055352308800 := by
      have h := Nat.choose_succ_right_eq 306 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((306 - 78 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 306 80 = 1174160885785435275151648821417736065344699639288052177257954158019562176220 := by
      have h := Nat.choose_succ_right_eq 306 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((306 - 79 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 306 81 = 3276053829475412002274970785684053713183976771346911013090094317437296936120 := by
      have h := Nat.choose_succ_right_eq 306 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((306 - 80 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 306 82 = 8989172093072776835510590570474537627638960653086036316405746602724290373500 := by
      have h := Nat.choose_succ_right_eq 306 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((306 - 81 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 306 83 = 24259934323473518206679184190196342513146110678208098010540810108557121008000 := by
      have h := Nat.choose_succ_right_eq 306 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((306 - 82 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 306 84 = 64404349453983268572493548504926004528947412871909593527983341121526642676000 := by
      have h := Nat.choose_succ_right_eq 306 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((306 - 83 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 306 85 = 168209006809226889683453738448159682416780301853693291331909432105634290283200 := by
      have h := Nat.choose_succ_right_eq 306 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((306 - 84 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 306 86 = 432258029126036542093526467407480114117540078019374620748278889480757885495200 := by
      have h := Nat.choose_succ_right_eq 306 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((306 - 85 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 306 87 = 1093066280548598152420411756662593392021365714531751914535877651560537181712000 := by
      have h := Nat.choose_succ_right_eq 306 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((306 - 86 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 306 88 = 2720244493637988583864433803512590373325898766846064423674513701042700486306000 := by
      have h := Nat.choose_succ_right_eq 306 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((306 - 87 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 306 89 = 6663070782169455182948837855794884285225235181712831959112853784576502314772000 := by
      have h := Nat.choose_succ_right_eq 306 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((306 - 88 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 306 90 = 16065403997008575274443309052305443221043067049240939279194325236145566692283600 := by
      have h := Nat.choose_succ_right_eq 306 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((306 - 89 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 306 91 = 38133266630262112739337964343933799293904422886110361365999717044037828632233600 := by
      have h := Nat.choose_succ_right_eq 306 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((306 - 90 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 306 92 = 89115786146808198249539807977671378784667944788192692322716730048566664738372000 := by
      have h := Nat.choose_succ_right_eq 306 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((306 - 91 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 306 93 = 205062131563623165864532461367975000644289679405088560828616991724658776924856000 := by
      have h := Nat.choose_succ_right_eq 306 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((306 - 92 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 306 94 = 464662064075018450310057598631688033374826613971104930388249140822897015797812000 := by
      have h := Nat.choose_succ_right_eq 306 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((306 - 93 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 306 95 = 1036930079830567489112970641157030137636455180651307844655882293204780708938275200 := by
      have h := Nat.choose_succ_right_eq 306 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((306 - 94 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 306 96 = 2279085904627601460446216721709722490013458782473187033566574623606340933187250700 := by
      have h := Nat.choose_succ_right_eq 306 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((306 - 95 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 306 97 = 4934103504863879450450572284113832194874498395045044093288460525333315422364151000 := by
      have h := Nat.choose_succ_right_eq 306 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((306 - 96 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 306 98 = 10522730944046436787185404156936642129885409842494022607115186222394519625245995500 := by
      have h := Nat.choose_succ_right_eq 306 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((306 - 97 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc99 : Nat.choose 306 99 = 22108364003653119714490546107503248111274396436755118204848068022808687697486536000 := by
      have h := Nat.choose_succ_right_eq 306 98
      rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
        show ((306 - 98 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc100 : Nat.choose 306 100 = 45764313487561957808995430442531723590338000624083094684035500807213983533797129520 := by
      have h := Nat.choose_succ_right_eq 306 99
      rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
        show ((306 - 99 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc101 : Nat.choose 306 101 = 93341075034037260481713452189718168907026021074862549553577358082040402059031769120 := by
      have h := Nat.choose_succ_right_eq 306 100
      rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
        show ((306 - 100 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc102 : Nat.choose 306 102 = 187597258646839592144620173518551221822944454121047280965523121635473357079426594800 := by
      have h := Nat.choose_succ_right_eq 306 101
      rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
        show ((306 - 101 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 306 102 = 8663937729 * 21652655468530502424692597131956050999330128509635238280406980708514434093 + 3 :=
      hc102.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 8663937729 * 21652655468530502424692597131956050999330128509635238280406980708514434093 := by
      have hle : 3 ≤ Nat.choose 306 102 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 306 102 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 8663937729 * 21652655468530502424692597131956050999330128509635238280406980708514434093 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 41161, 70163, 21652655468530502424692597131956050999330128509635238280406980708514434093] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_21 | exact prime_witness_23 | exact prime_witness_45 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
