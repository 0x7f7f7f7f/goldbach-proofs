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

private theorem prime_witness_0 : Nat.Prime 34127 := by
  apply lucas_of_factor_list (5 : ZMod 34127) (l := [2, 113, 151])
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

private theorem prime_witness_1 : Nat.Prime 125551 := by
  apply lucas_of_factor_list (3 : ZMod 125551) (l := [2, 3, 3, 3, 3, 5, 5, 31])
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

private theorem prime_witness_2 : Nat.Prime 180907 := by
  apply lucas_of_factor_list (12 : ZMod 180907) (l := [2, 3, 11, 2741])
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

private theorem prime_witness_3 : Nat.Prime 15227 := by
  apply lucas_of_factor_list (2 : ZMod 15227) (l := [2, 23, 331])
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

private theorem prime_witness_4 : Nat.Prime 37833552373 := by
  apply lucas_of_factor_list (6 : ZMod 37833552373) (l := [2, 2, 3, 7, 11, 2689, 15227])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_3 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_5 : Nat.Prime 5722854466149473 := by
  apply lucas_of_factor_list (3 : ZMod 5722854466149473) (l := [2, 2, 2, 2, 2, 29, 163, 37833552373])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_6 : Nat.Prime 42331 := by
  apply lucas_of_factor_list (3 : ZMod 42331) (l := [2, 3, 5, 17, 83])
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

private theorem prime_witness_7 : Nat.Prime 12360653 := by
  apply lucas_of_factor_list (2 : ZMod 12360653) (l := [2, 2, 73, 42331])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_6 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_8 : Nat.Prime 1928261869 := by
  apply lucas_of_factor_list (2 : ZMod 1928261869) (l := [2, 2, 3, 13, 12360653])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_9 : Nat.Prime 404032565935309 := by
  apply lucas_of_factor_list (2 : ZMod 404032565935309) (l := [2, 2, 3, 19, 919, 1928261869])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_8 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_10 : Nat.Prime 6181698258810227701 := by
  apply lucas_of_factor_list (6 : ZMod 6181698258810227701) (l := [2, 2, 3, 3, 5, 5, 17, 404032565935309])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_9 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_11 : Nat.Prime 13655506362684725517587786878824507179 := by
  apply lucas_of_factor_list (2 : ZMod 13655506362684725517587786878824507179) (l := [2, 193, 5722854466149473, 6181698258810227701])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_5 | exact prime_witness_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_12 : Nat.Prime 620316527500440144416973139866374310700333201007 := by
  apply lucas_of_factor_list (5 : ZMod 620316527500440144416973139866374310700333201007) (l := [2, 125551, 180907, 13655506362684725517587786878824507179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_1 | exact prime_witness_2 | exact prime_witness_11 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_13 : Nat.Prime 224513 := by
  apply lucas_of_factor_list (3 : ZMod 224513) (l := [2, 2, 2, 2, 2, 2, 2, 2, 877])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_14 : Nat.Prime 228427 := by
  apply lucas_of_factor_list (2 : ZMod 228427) (l := [2, 3, 11, 3461])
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

private theorem prime_witness_15 : Nat.Prime 16889111 := by
  apply lucas_of_factor_list (13 : ZMod 16889111) (l := [2, 5, 7, 31, 43, 181])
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

private theorem prime_witness_16 : Nat.Prime 23147573750383 := by
  apply lucas_of_factor_list (3 : ZMod 23147573750383) (l := [2, 3, 228427, 16889111])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | exact prime_witness_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_17 : Nat.Prime 16729 := by
  apply lucas_of_factor_list (13 : ZMod 16729) (l := [2, 2, 2, 3, 17, 41])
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

private theorem prime_witness_18 : Nat.Prime 17303959 := by
  apply lucas_of_factor_list (3 : ZMod 17303959) (l := [2, 3, 3, 7, 7, 23, 853])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_19 : Nat.Prime 692158361 := by
  apply lucas_of_factor_list (3 : ZMod 692158361) (l := [2, 2, 2, 5, 17303959])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_20 : Nat.Prime 1384316723 := by
  apply lucas_of_factor_list (2 : ZMod 1384316723) (l := [2, 692158361])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_19 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_21 : Nat.Prime 99563 := by
  apply lucas_of_factor_list (2 : ZMod 99563) (l := [2, 67, 743])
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

private theorem prime_witness_22 : Nat.Prime 438479 := by
  apply lucas_of_factor_list (13 : ZMod 438479) (l := [2, 271, 809])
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

private theorem prime_witness_23 : Nat.Prime 64990412498095069 := by
  apply lucas_of_factor_list (2 : ZMod 64990412498095069) (l := [2, 2, 3, 131, 947, 99563, 438479])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_21 | exact prime_witness_22 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_24 : Nat.Prime 779884949977140829 := by
  apply lucas_of_factor_list (2 : ZMod 779884949977140829) (l := [2, 2, 3, 64990412498095069])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_23 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_25 : Nat.Prime 625733039776368218832990721517928779 := by
  apply lucas_of_factor_list (2 : ZMod 625733039776368218832990721517928779) (l := [2, 17, 1019, 16729, 1384316723, 779884949977140829])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_17 | exact prime_witness_20 | exact prime_witness_24 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_26 : Nat.Prime 402972077615981132928446024657546133677 := by
  apply lucas_of_factor_list (2 : ZMod 402972077615981132928446024657546133677) (l := [2, 2, 7, 23, 625733039776368218832990721517928779])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_25 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor73Part77 : ∀ m q : ℕ, (m = 73 ∨ m = 77) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 73 hq h5
    rw [mul_comm q 73] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (73 * q)) (73 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨73 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 73) 73) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 219 0 = 1 := Nat.choose_zero_right 219
    have hc1 : Nat.choose 219 1 = 219 := by
      have h := Nat.choose_succ_right_eq 219 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((219 - 0 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 219 2 = 23871 := by
      have h := Nat.choose_succ_right_eq 219 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((219 - 1 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 219 3 = 1726669 := by
      have h := Nat.choose_succ_right_eq 219 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((219 - 2 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 219 4 = 93240126 := by
      have h := Nat.choose_succ_right_eq 219 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((219 - 3 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 219 5 = 4009325418 := by
      have h := Nat.choose_succ_right_eq 219 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((219 - 4 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 219 6 = 142999273242 := by
      have h := Nat.choose_succ_right_eq 219 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((219 - 5 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 219 7 = 4351263600078 := by
      have h := Nat.choose_succ_right_eq 219 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((219 - 6 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 219 8 = 115308485402067 := by
      have h := Nat.choose_succ_right_eq 219 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((219 - 7 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 219 9 = 2703343379981793 := by
      have h := Nat.choose_succ_right_eq 219 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((219 - 8 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 219 10 = 56770210979617653 := by
      have h := Nat.choose_succ_right_eq 219 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((219 - 9 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 219 11 = 1078634008612735407 := by
      have h := Nat.choose_succ_right_eq 219 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((219 - 10 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 219 12 = 18696322815954080388 := by
      have h := Nat.choose_succ_right_eq 219 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((219 - 11 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 219 13 = 297702986377114972332 := by
      have h := Nat.choose_succ_right_eq 219 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((219 - 12 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 219 14 = 4380486799548977450028 := by
      have h := Nat.choose_succ_right_eq 219 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((219 - 13 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 219 15 = 59866652927169358483716 := by
      have h := Nat.choose_succ_right_eq 219 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((219 - 14 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 219 16 = 763299824821409320667379 := by
      have h := Nat.choose_succ_right_eq 219 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((219 - 15 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 219 17 = 9114697908161534829145761 := by
      have h := Nat.choose_succ_right_eq 219 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((219 - 16 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 219 18 = 102287165413812779749302429 := by
      have h := Nat.choose_succ_right_eq 219 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((219 - 17 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 219 19 = 1082090539377703617347883591 := by
      have h := Nat.choose_succ_right_eq 219 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((219 - 18 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 219 20 = 10820905393777036173478835910 := by
      have h := Nat.choose_succ_right_eq 219 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((219 - 19 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 219 21 = 102540960636268104691537540290 := by
      have h := Nat.choose_succ_right_eq 219 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((219 - 20 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 219 22 = 922868645726412942223837862610 := by
      have h := Nat.choose_succ_right_eq 219 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((219 - 21 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 219 23 = 7904570574265363026873741692790 := by
      have h := Nat.choose_succ_right_eq 219 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((219 - 22 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 219 24 = 64553993023167131386135557157785 := by
      have h := Nat.choose_succ_right_eq 219 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((219 - 23 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 219 25 = 503521145580703624811857345830723 := by
      have h := Nat.choose_succ_right_eq 219 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((219 - 24 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 219 26 = 3757042393948327046673089426583087 := by
      have h := Nat.choose_succ_right_eq 219 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((219 - 25 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 219 27 = 26855895630815819259552083678908733 := by
      have h := Nat.choose_succ_right_eq 219 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((219 - 26 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 219 28 = 184154712897022760636928573798231312 := by
      have h := Nat.choose_succ_right_eq 219 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((219 - 27 : ℕ) = 192) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 219 29 = 1212881040114874044194943365360764848 := by
      have h := Nat.choose_succ_right_eq 219 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((219 - 28 : ℕ) = 191) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 219 30 = 7681579920727535613234641313951510704 := by
      have h := Nat.choose_succ_right_eq 219 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((219 - 29 : ℕ) = 190) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 219 31 = 46832858226371104222624103494736629776 := by
      have h := Nat.choose_succ_right_eq 219 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((219 - 30 : ℕ) = 189) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 219 32 = 275143042079930237307916608031577699934 := by
      have h := Nat.choose_succ_right_eq 219 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((219 - 31 : ℕ) = 188) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 219 33 = 1559143905119604678078194112178940299626 := by
      have h := Nat.choose_succ_right_eq 219 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((219 - 32 : ℕ) = 187) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 219 34 = 8529434304477837356545414848978908697954 := by
      have h := Nat.choose_succ_right_eq 219 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((219 - 33 : ℕ) = 186) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 219 35 = 45084152752239997456025764201745660260614 := by
      have h := Nat.choose_succ_right_eq 219 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((219 - 34 : ℕ) = 185) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 219 36 = 230430114067004431441909461475588930220916 := by
      have h := Nat.choose_succ_right_eq 219 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((219 - 35 : ℕ) = 184) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 219 37 = 1139694888493562458212687336487372276498044 := by
      have h := Nat.choose_succ_right_eq 219 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((219 - 36 : ℕ) = 183) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 219 38 = 5458538676469167563018660401071098797964316 := by
      have h := Nat.choose_succ_right_eq 219 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((219 - 37 : ℕ) = 182) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 219 39 = 25333217960023572536060962374201766216193364 := by
      have h := Nat.choose_succ_right_eq 219 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((219 - 38 : ℕ) = 181) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 219 40 = 113999480820106076412274330683907947972870138 := by
      have h := Nat.choose_succ_right_eq 219 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((219 - 39 : ℕ) = 180) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 219 41 = 497705050409731406775539151034622504564481822 := by
      have h := Nat.choose_succ_right_eq 219 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((219 - 40 : ℕ) = 179) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 219 42 = 2109321404117433104905856402003876328868518198 := by
      have h := Nat.choose_succ_right_eq 219 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((219 - 41 : ℕ) = 178) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 219 43 = 8682555547181061850426432166388049074644830722 := by
      have h := Nat.choose_succ_right_eq 219 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((219 - 42 : ℕ) = 177) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 219 44 = 34730222188724247401705728665552196298579322888 := by
      have h := Nat.choose_succ_right_eq 219 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((219 - 43 : ℕ) = 176) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 219 45 = 135061975178372073228855611477147430050030700120 := by
      have h := Nat.choose_succ_right_eq 219 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((219 - 44 : ℕ) = 175) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 219 46 = 510886601761668276996106008630948974537072648280 := by
      have h := Nat.choose_succ_right_eq 219 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((219 - 45 : ℕ) = 174) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 219 47 = 1880497491590821530219709350918173884998161024520 := by
      have h := Nat.choose_succ_right_eq 219 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((219 - 46 : ℕ) = 173) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 219 48 = 6738449344867110483287291840790123087910077004530 := by
      have h := Nat.choose_succ_right_eq 219 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((219 - 47 : ℕ) = 172) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 219 49 = 23515813019842365155961773566839000980257615668870 := by
      have h := Nat.choose_succ_right_eq 219 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((219 - 48 : ℕ) = 171) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 219 50 = 79953764267464041530270030127252603332875893274158 := by
      have h := Nat.choose_succ_right_eq 219 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((219 - 49 : ℕ) = 170) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 219 51 = 264944826690223980757169315519719411044235803202602 := by
      have h := Nat.choose_succ_right_eq 219 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((219 - 50 : ℕ) = 169) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 219 52 = 855975593922262091677008557832939635681377210346868 := by
      have h := Nat.choose_succ_right_eq 219 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((219 - 51 : ℕ) = 168) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 219 53 = 2697130645000335270001140172794356965260188568451452 := by
      have h := Nat.choose_succ_right_eq 219 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((219 - 52 : ℕ) = 167) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 219 54 = 8291179390186215830003504975627097337651690784498908 := by
      have h := Nat.choose_succ_right_eq 219 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((219 - 53 : ℕ) = 166) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 219 55 = 24873538170558647490010514926881292012955072353496724 := by
      have h := Nat.choose_succ_right_eq 219 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((219 - 54 : ℕ) = 165) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 219 56 = 72843933213778896220745079428723783752225569035240406 := by
      have h := Nat.choose_succ_right_eq 219 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((219 - 55 : ℕ) = 164) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 219 57 = 208308089716595790947042946436525907923031013206038354 := by
      have h := Nat.choose_succ_right_eq 219 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((219 - 56 : ℕ) = 163) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 219 58 = 581826043691181347127947540046848225578121105851348506 := by
      have h := Nat.choose_succ_right_eq 219 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((219 - 57 : ℕ) = 162) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 219 59 = 1587694797191189777755924643178687530814872848170628974 := by
      have h := Nat.choose_succ_right_eq 219 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((219 - 58 : ℕ) = 161) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 219 60 = 4233852792509839407349132381809833415506327595121677264 := by
      have h := Nat.choose_succ_right_eq 219 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((219 - 59 : ℕ) = 160) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 219 61 = 11035780229656794520795279487012516607631247338104044016 := by
      have h := Nat.choose_succ_right_eq 219 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((219 - 60 : ℕ) = 159) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 219 62 = 28123439940093121520736357402386735871060275474523208944 := by
      have h := Nat.choose_succ_right_eq 219 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((219 - 61 : ℕ) = 158) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 219 63 = 70085397945946350456438224002773294154864496023811806416 := by
      have h := Nat.choose_succ_right_eq 219 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((219 - 62 : ℕ) = 157) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 219 64 = 170833157493244229237568171006759904502482209058041278139 := by
      have h := Nat.choose_succ_right_eq 219 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((219 - 63 : ℕ) = 156) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 219 65 = 407371375560813162028047177016119772275149883138406124793 := by
      have h := Nat.choose_succ_right_eq 219 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((219 - 64 : ℕ) = 155) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 219 66 = 950533209641897378065443413037612801975349727322947624517 := by
      have h := Nat.choose_succ_right_eq 219 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((219 - 65 : ℕ) = 154) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 219 67 = 2170620613062840281253923017832160577645201616125537112703 := by
      have h := Nat.choose_succ_right_eq 219 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((219 - 66 : ℕ) = 153) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 219 68 = 4851975488022819452214651451624829526501038906633553546042 := by
      have h := Nat.choose_succ_right_eq 219 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((219 - 67 : ℕ) = 152) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 219 69 = 10618091285383271554846556075294916789879085143502414281918 := by
      have h := Nat.choose_succ_right_eq 219 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((219 - 68 : ℕ) = 151) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 219 70 = 22753052754392724760385477304203393121169468164648030604110 := by
      have h := Nat.choose_succ_right_eq 219 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((219 - 69 : ℕ) = 150) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 219 71 = 47749364231049520976020227018680360212031700796233190986090 := by
      have h := Nat.choose_succ_right_eq 219 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((219 - 70 : ℕ) = 149) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 219 72 = 98151470919379570895152688871731851546954051636701559249185 := by
      have h := Nat.choose_succ_right_eq 219 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((219 - 71 : ℕ) = 148) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 219 73 = 197647482536284889336814318686912084621948569734179852186715 := by
      have h := Nat.choose_succ_right_eq 219 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((219 - 72 : ℕ) = 147) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 219 73 = 318623595816 * 620316527500440144416973139866374310700333201007 + 3 :=
      hc73.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 318623595816 * 620316527500440144416973139866374310700333201007 := by
      have hle : 3 ≤ Nat.choose 219 73 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 219 73 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 318623595816 * 620316527500440144416973139866374310700333201007 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [2, 2, 2, 3, 73, 73, 73, 34127, 620316527500440144416973139866374310700333201007] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_0 | exact prime_witness_12 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 77 hq h5
    rw [mul_comm q 77] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (77 * q)) (77 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨77 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 77) 77) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 231 0 = 1 := Nat.choose_zero_right 231
    have hc1 : Nat.choose 231 1 = 231 := by
      have h := Nat.choose_succ_right_eq 231 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((231 - 0 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 231 2 = 26565 := by
      have h := Nat.choose_succ_right_eq 231 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((231 - 1 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 231 3 = 2027795 := by
      have h := Nat.choose_succ_right_eq 231 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((231 - 2 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 231 4 = 115584315 := by
      have h := Nat.choose_succ_right_eq 231 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((231 - 3 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 231 5 = 5247527901 := by
      have h := Nat.choose_succ_right_eq 231 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((231 - 4 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 231 6 = 197656884271 := by
      have h := Nat.choose_succ_right_eq 231 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((231 - 5 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 231 7 = 6353256994425 := by
      have h := Nat.choose_succ_right_eq 231 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((231 - 6 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 231 8 = 177891195843900 := by
      have h := Nat.choose_succ_right_eq 231 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((231 - 7 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 231 9 = 4407748519243300 := by
      have h := Nat.choose_succ_right_eq 231 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((231 - 8 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 231 10 = 97852017127201260 := by
      have h := Nat.choose_succ_right_eq 231 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((231 - 9 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 231 11 = 1965935980464679860 := by
      have h := Nat.choose_succ_right_eq 231 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((231 - 10 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 231 12 = 36042159641852464100 := by
      have h := Nat.choose_succ_right_eq 231 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((231 - 11 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 231 13 = 607171766274283818300 := by
      have h := Nat.choose_succ_right_eq 231 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((231 - 12 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 231 14 = 9454531789128133742100 := by
      have h := Nat.choose_succ_right_eq 231 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((231 - 13 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 231 15 = 136775559882720334802380 := by
      have h := Nat.choose_succ_right_eq 231 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((231 - 14 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 231 16 = 1846470058416724519832130 := by
      have h := Nat.choose_succ_right_eq 231 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((231 - 15 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 231 17 = 23352415444682104221406350 := by
      have h := Nat.choose_succ_right_eq 231 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((231 - 16 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 231 18 = 277634272508998350187831050 := by
      have h := Nat.choose_succ_right_eq 231 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((231 - 17 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 231 19 = 3112426318127192031053053350 := by
      have h := Nat.choose_succ_right_eq 231 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((231 - 18 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 231 20 = 32991718972148235529162365510 := by
      have h := Nat.choose_succ_right_eq 231 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((231 - 19 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 231 21 = 331488223958251318888250434410 := by
      have h := Nat.choose_succ_right_eq 231 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((231 - 20 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 231 22 = 3164205774146944407569663237550 := by
      have h := Nat.choose_succ_right_eq 231 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((231 - 21 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 231 23 = 28753000295509190486176505071650 := by
      have h := Nat.choose_succ_right_eq 231 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((231 - 22 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 231 24 = 249192669227746317546863043954300 := by
      have h := Nat.choose_succ_right_eq 231 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((231 - 23 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 231 25 = 2063315301205739509288026003941604 := by
      have h := Nat.choose_succ_right_eq 231 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((231 - 24 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 231 26 = 16347805848014705342820513723537324 := by
      have h := Nat.choose_succ_right_eq 231 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((231 - 25 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 231 27 = 124122229586778318343637233826857460 := by
      have h := Nat.choose_succ_right_eq 231 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((231 - 26 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 231 28 = 904319101275099176503642703595675780 := by
      have h := Nat.choose_succ_right_eq 231 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((231 - 27 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 231 29 = 6330233708925694235525498925169730460 := by
      have h := Nat.choose_succ_right_eq 231 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((231 - 28 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 231 30 = 42623573640099674519205026096142851764 := by
      have h := Nat.choose_succ_right_eq 231 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((231 - 29 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 231 31 = 276365751666452728334200330494345587244 := by
      have h := Nat.choose_succ_right_eq 231 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((231 - 30 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 231 32 = 1727285947915329552088752065589659920275 := by
      have h := Nat.choose_succ_right_eq 231 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((231 - 31 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 231 33 = 10416057685913653965626110940980070428325 := by
      have h := Nat.choose_succ_right_eq 231 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((231 - 32 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 231 34 = 60658218288555984858646175479825116023775 := by
      have h := Nat.choose_succ_right_eq 231 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((231 - 33 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 231 35 = 341419114367015114775808473415015653048105 := by
      have h := Nat.choose_succ_right_eq 231 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((231 - 34 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 231 36 = 1858837400442637847112735021926196333261905 := by
      have h := Nat.choose_succ_right_eq 231 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((231 - 35 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 231 37 = 9796575488819307572621171061502926621245175 := by
      have h := Nat.choose_succ_right_eq 231 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((231 - 36 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 231 38 = 50014095916603833397065978577146520118988525 := by
      have h := Nat.choose_succ_right_eq 231 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((231 - 37 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 231 39 = 247505654151398457580352150394596881614481675 := by
      have h := Nat.choose_succ_right_eq 231 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((231 - 38 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 231 40 = 1188027139926712596385690321894065031749512040 := by
      have h := Nat.choose_succ_right_eq 231 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((231 - 39 : ℕ) = 192) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 231 41 = 5534467895756148924626020767847961489369678040 := by
      have h := Nat.choose_succ_right_eq 231 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((231 - 40 : ℕ) = 191) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 231 42 = 25036878576039721325689141568836016261434257800 := by
      have h := Nat.choose_succ_right_eq 231 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((231 - 41 : ℕ) = 190) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 231 43 = 110045815136546682105935994337442024963048249400 := by
      have h := Nat.choose_succ_right_eq 231 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((231 - 42 : ℕ) = 189) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 231 44 = 470195755583426732634453793987252288478478883800 := by
      have h := Nat.choose_succ_right_eq 231 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((231 - 43 : ℕ) = 188) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 231 45 = 1953924584313351088947619099458137287677234472680 := by
      have h := Nat.choose_succ_right_eq 231 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((231 - 44 : ℕ) = 187) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 231 46 = 7900651580049637011831677228243772511042730693880 := by
      have h := Nat.choose_succ_right_eq 231 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((231 - 45 : ℕ) = 186) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 231 47 = 31098309410833677599762984834576551373253301667400 := by
      have h := Nat.choose_succ_right_eq 231 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((231 - 46 : ℕ) = 185) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 231 48 = 119210186074862430799091441865876780264137656391700 := by
      have h := Nat.choose_succ_right_eq 231 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((231 - 47 : ℕ) = 184) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 231 49 = 445213552075506629310892527784805118129330431013900 := by
      have h := Nat.choose_succ_right_eq 231 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((231 - 48 : ℕ) = 183) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 231 50 = 1620577329554844130691648801136690629990762768890596 := by
      have h := Nat.choose_succ_right_eq 231 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((231 - 49 : ℕ) = 182) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 231 51 = 5751460718616211522650753588347862824084863944494076 := by
      have h := Nat.choose_succ_right_eq 231 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((231 - 50 : ℕ) = 181) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 231 52 = 19908902487517655270714147036588755929524529038633340 := by
      have h := Nat.choose_succ_right_eq 231 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((231 - 51 : ℕ) = 180) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 231 53 = 67239500854069062140713817349988439837450767885195620 := by
      have h := Nat.choose_succ_right_eq 231 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((231 - 52 : ℕ) = 179) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 231 54 = 221641317630079501130501101635147079464189568214163340 := by
      have h := Nat.choose_succ_right_eq 231 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((231 - 53 : ℕ) = 178) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 231 55 = 713282058554983121819976272534927873912028246798307476 := by
      have h := Nat.choose_succ_right_eq 231 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((231 - 54 : ℕ) = 177) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 231 56 = 2241743612601375525719925427966916175152088775651823496 := by
      have h := Nat.choose_succ_right_eq 231 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((231 - 55 : ℕ) = 176) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 231 57 = 6882546179039310824578718419196672467572202381387177400 := by
      have h := Nat.choose_succ_right_eq 231 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((231 - 56 : ℕ) = 175) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 231 58 = 20647638537117932473736155257590017402716607144161532200 := by
      have h := Nat.choose_succ_right_eq 231 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((231 - 57 : ℕ) = 174) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 231 59 = 60543075710532242677226353551916491706270729422710933400 := by
      have h := Nat.choose_succ_right_eq 231 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((231 - 58 : ℕ) = 173) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 231 60 = 173556817036859095674715546848827276224642757678438009080 := by
      have h := Nat.choose_succ_right_eq 231 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((231 - 59 : ℕ) = 172) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 231 61 = 486528126447588612465186205100810889088752648573981959880 := by
      have h := Nat.choose_succ_right_eq 231 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((231 - 60 : ℕ) = 171) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 231 62 = 1334028733807904259985187981728029857178837907380273115800 := by
      have h := Nat.choose_succ_right_eq 231 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((231 - 61 : ℕ) = 170) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 231 63 = 3578585016087870157738043950984715013701962005512161215400 := by
      have h := Nat.choose_succ_right_eq 231 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((231 - 62 : ℕ) = 169) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 231 64 = 9393785667230659164062365371334876910967650264469423190425 := by
      have h := Nat.choose_succ_right_eq 231 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((231 - 63 : ℕ) = 168) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 231 65 = 24134803175808001236898692569429606832793809141021441120015 := by
      have h := Nat.choose_succ_right_eq 231 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((231 - 64 : ℕ) = 167) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 231 66 = 60702686775517094020078529795838102033996550263781200392765 := by
      have h := Nat.choose_succ_right_eq 231 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((231 - 65 : ℕ) = 166) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 231 67 = 149491691312840604676312797258407266203125832739162657683675 := by
      have h := Nat.choose_succ_right_eq 231 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((231 - 66 : ℕ) = 165) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 231 68 = 360538784930968517160519099270276347901656420135627586178275 := by
      have h := Nat.choose_succ_right_eq 231 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((231 - 67 : ℕ) = 164) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 231 69 = 851707564402143018799487147551522387072028934523294152855925 := by
      have h := Nat.choose_succ_right_eq 231 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((231 - 68 : ℕ) = 163) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 231 70 = 1971094649044959557793098827190666095795266962753909325180855 := by
      have h := Nat.choose_succ_right_eq 231 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((231 - 69 : ℕ) = 162) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 231 71 = 4469665330932936462037871988418271005958281422582808469776305 := by
      have h := Nat.choose_succ_right_eq 231 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((231 - 70 : ℕ) = 161) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 231 72 = 9932589624295414360084159974262824457685069827961796599502900 := by
      have h := Nat.choose_succ_right_eq 231 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((231 - 71 : ℕ) = 160) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 231 73 = 21633996578944806619909334738462864229752412365012680264670700 := by
      have h := Nat.choose_succ_right_eq 231 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((231 - 72 : ℕ) = 159) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 231 74 = 46191506209098370891157768765907196598660556130702749754296900 := by
      have h := Nat.choose_succ_right_eq 231 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((231 - 73 : ℕ) = 158) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 231 75 = 96694219664379256398823595949965731546529430833604422818994844 := by
      have h := Nat.choose_succ_right_eq 231 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((231 - 74 : ℕ) = 157) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 231 76 = 198477608784778473660743170634140185806034094868977499470568364 := by
      have h := Nat.choose_succ_right_eq 231 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((231 - 75 : ℕ) = 156) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 231 77 = 399532848852476148278119369458334140258899801359630031401793460 := by
      have h := Nat.choose_succ_right_eq 231 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((231 - 76 : ℕ) = 155) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 231 77 = 991465342254352287285141 * 402972077615981132928446024657546133677 + 3 :=
      hc77.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 991465342254352287285141 * 402972077615981132928446024657546133677 := by
      have hle : 3 ≤ Nat.choose 231 77 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 231 77 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 991465342254352287285141 * 402972077615981132928446024657546133677 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 19, 3347, 224513, 23147573750383, 402972077615981132928446024657546133677] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_13 | exact prime_witness_16 | exact prime_witness_26 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
