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

private theorem prime_witness_0 : Nat.Prime 9319 := by
  apply lucas_of_factor_list (3 : ZMod 9319) (l := [2, 3, 1553])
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

private theorem prime_witness_1 : Nat.Prime 316847 := by
  apply lucas_of_factor_list (10 : ZMod 316847) (l := [2, 17, 9319])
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

private theorem prime_witness_2 : Nat.Prime 70973729 := by
  apply lucas_of_factor_list (3 : ZMod 70973729) (l := [2, 2, 2, 2, 2, 7, 316847])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_1 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_3 : Nat.Prime 2980896619 := by
  apply lucas_of_factor_list (2 : ZMod 2980896619) (l := [2, 3, 7, 70973729])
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

private theorem prime_witness_4 : Nat.Prime 77741783823521 := by
  apply lucas_of_factor_list (3 : ZMod 77741783823521) (l := [2, 2, 2, 2, 2, 5, 163, 2980896619])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_3 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_5 : Nat.Prime 6961 := by
  apply lucas_of_factor_list (13 : ZMod 6961) (l := [2, 2, 2, 2, 3, 5, 29])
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

private theorem prime_witness_6 : Nat.Prime 29583762731 := by
  apply lucas_of_factor_list (6 : ZMod 29583762731) (l := [2, 5, 113, 3761, 6961])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_5 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_7 : Nat.Prime 2546156123206247 := by
  apply lucas_of_factor_list (10 : ZMod 2546156123206247) (l := [2, 23, 1871, 29583762731])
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

private theorem prime_witness_8 : Nat.Prime 7735222302300578387 := by
  apply lucas_of_factor_list (5 : ZMod 7735222302300578387) (l := [2, 7, 7, 31, 2546156123206247])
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

private theorem prime_witness_9 : Nat.Prime 3452925883523955186172931 := by
  apply lucas_of_factor_list (2 : ZMod 3452925883523955186172931) (l := [2, 5, 7, 7, 911, 7735222302300578387])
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

private theorem prime_witness_10 : Nat.Prime 11256538380288093906923755061 := by
  apply lucas_of_factor_list (2 : ZMod 11256538380288093906923755061) (l := [2, 2, 5, 163, 3452925883523955186172931])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_9 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_11 : Nat.Prime 129443 := by
  apply lucas_of_factor_list (2 : ZMod 129443) (l := [2, 61, 1061])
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

private theorem prime_witness_12 : Nat.Prime 258887 := by
  apply lucas_of_factor_list (5 : ZMod 258887) (l := [2, 129443])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_11 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_13 : Nat.Prime 3729258950617 := by
  apply lucas_of_factor_list (13 : ZMod 3729258950617) (l := [2, 2, 2, 3, 3, 59, 3391, 258887])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_12 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_14 : Nat.Prime 21503 := by
  apply lucas_of_factor_list (5 : ZMod 21503) (l := [2, 13, 827])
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

private theorem prime_witness_15 : Nat.Prime 1161163 := by
  apply lucas_of_factor_list (2 : ZMod 1161163) (l := [2, 3, 3, 3, 21503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_16 : Nat.Prime 411051703 := by
  apply lucas_of_factor_list (21 : ZMod 411051703) (l := [2, 3, 59, 1161163])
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

private theorem prime_witness_17 : Nat.Prime 24663102181 := by
  apply lucas_of_factor_list (2 : ZMod 24663102181) (l := [2, 2, 3, 5, 411051703])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_16 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_18 : Nat.Prime 39174378242256781 := by
  apply lucas_of_factor_list (2 : ZMod 39174378242256781) (l := [2, 2, 3, 5, 23, 1151, 24663102181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_17 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_19 : Nat.Prime 7907 := by
  apply lucas_of_factor_list (2 : ZMod 7907) (l := [2, 59, 67])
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

private theorem prime_witness_20 : Nat.Prime 61489297 := by
  apply lucas_of_factor_list (5 : ZMod 61489297) (l := [2, 2, 2, 2, 3, 3, 11, 11, 3529])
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

private theorem prime_witness_21 : Nat.Prime 22279 := by
  apply lucas_of_factor_list (3 : ZMod 22279) (l := [2, 3, 47, 79])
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

private theorem prime_witness_22 : Nat.Prime 36251 := by
  apply lucas_of_factor_list (2 : ZMod 36251) (l := [2, 5, 5, 5, 5, 29])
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

private theorem prime_witness_23 : Nat.Prime 72503 := by
  apply lucas_of_factor_list (5 : ZMod 72503) (l := [2, 36251])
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

private theorem prime_witness_24 : Nat.Prime 26101081 := by
  apply lucas_of_factor_list (11 : ZMod 26101081) (l := [2, 2, 2, 3, 3, 5, 72503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_23 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_25 : Nat.Prime 2326023934397 := by
  apply lucas_of_factor_list (2 : ZMod 2326023934397) (l := [2, 2, 22279, 26101081])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_21 | exact prime_witness_24 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_26 : Nat.Prime 6785419401795356075540779 := by
  apply lucas_of_factor_list (3 : ZMod 6785419401795356075540779) (l := [2, 3, 7907, 61489297, 2326023934397])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_19 | exact prime_witness_20 | exact prime_witness_25 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_27 : Nat.Prime 405442380096076116225712626809 := by
  apply lucas_of_factor_list (3 : ZMod 405442380096076116225712626809) (l := [2, 2, 2, 7, 11, 97, 6785419401795356075540779])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_26 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_28 : Nat.Prime 20272119004803805811285631340451 := by
  apply lucas_of_factor_list (7 : ZMod 20272119004803805811285631340451) (l := [2, 5, 5, 405442380096076116225712626809])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_27 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor59Part75 : ∀ m q : ℕ, (m = 59 ∨ m = 75) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 59 hq h5
    rw [mul_comm q 59] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (59 * q)) (59 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨59 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 59) 59) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 177 0 = 1 := Nat.choose_zero_right 177
    have hc1 : Nat.choose 177 1 = 177 := by
      have h := Nat.choose_succ_right_eq 177 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((177 - 0 : ℕ) = 177) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 177 2 = 15576 := by
      have h := Nat.choose_succ_right_eq 177 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((177 - 1 : ℕ) = 176) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 177 3 = 908600 := by
      have h := Nat.choose_succ_right_eq 177 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((177 - 2 : ℕ) = 175) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 177 4 = 39524100 := by
      have h := Nat.choose_succ_right_eq 177 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((177 - 3 : ℕ) = 174) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 177 5 = 1367533860 := by
      have h := Nat.choose_succ_right_eq 177 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((177 - 4 : ℕ) = 173) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 177 6 = 39202637320 := by
      have h := Nat.choose_succ_right_eq 177 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((177 - 5 : ℕ) = 172) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 177 7 = 957664425960 := by
      have h := Nat.choose_succ_right_eq 177 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((177 - 6 : ℕ) = 171) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 177 8 = 20350369051650 := by
      have h := Nat.choose_succ_right_eq 177 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((177 - 7 : ℕ) = 170) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 177 9 = 382134707747650 := by
      have h := Nat.choose_succ_right_eq 177 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((177 - 8 : ℕ) = 169) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 177 10 = 6419863090160520 := by
      have h := Nat.choose_succ_right_eq 177 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((177 - 9 : ℕ) = 168) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 177 11 = 97465194186982440 := by
      have h := Nat.choose_succ_right_eq 177 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((177 - 10 : ℕ) = 167) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 177 12 = 1348268519586590420 := by
      have h := Nat.choose_succ_right_eq 177 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((177 - 11 : ℕ) = 166) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 177 13 = 17112638902445186100 := by
      have h := Nat.choose_succ_right_eq 177 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((177 - 12 : ℕ) = 165) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 177 14 = 200462341428643608600 := by
      have h := Nat.choose_succ_right_eq 177 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((177 - 13 : ℕ) = 164) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 177 15 = 2178357443524593880120 := by
      have h := Nat.choose_succ_right_eq 177 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((177 - 14 : ℕ) = 163) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 177 16 = 22055869115686513036215 := by
      have h := Nat.choose_succ_right_eq 177 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((177 - 15 : ℕ) = 162) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 177 17 = 208882054566207564637095 := by
      have h := Nat.choose_succ_right_eq 177 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((177 - 16 : ℕ) = 161) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 177 18 = 1856729373921845018996400 := by
      have h := Nat.choose_succ_right_eq 177 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((177 - 17 : ℕ) = 160) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 177 19 = 15537893181767018843180400 := by
      have h := Nat.choose_succ_right_eq 177 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((177 - 18 : ℕ) = 159) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 177 20 = 122749356135959448861125160 := by
      have h := Nat.choose_succ_right_eq 177 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((177 - 19 : ℕ) = 158) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 177 21 = 917697567302173022437935720 := by
      have h := Nat.choose_succ_right_eq 177 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((177 - 20 : ℕ) = 157) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 177 22 = 6507310022688135977287180560 := by
      have h := Nat.choose_succ_right_eq 177 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((177 - 21 : ℕ) = 156) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 177 23 = 43853611022463525064326651600 := by
      have h := Nat.choose_succ_right_eq 177 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((177 - 22 : ℕ) = 155) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 177 24 = 281394004060807619162762681100 := by
      have h := Nat.choose_succ_right_eq 177 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((177 - 23 : ℕ) = 154) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 177 25 = 1722131304852142629276107608332 := by
      have h := Nat.choose_succ_right_eq 177 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((177 - 24 : ℕ) = 153) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 177 26 = 10067844551443295371152629094864 := by
      have h := Nat.choose_succ_right_eq 177 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((177 - 25 : ℕ) = 152) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 177 27 = 56305352861775466705335073826832 := by
      have h := Nat.choose_succ_right_eq 177 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((177 - 26 : ℕ) = 151) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 177 28 = 301635818902368571635723609786600 := by
      have h := Nat.choose_succ_right_eq 177 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((177 - 27 : ℕ) = 150) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 177 29 = 1549784035050100592197338546834600 := by
      have h := Nat.choose_succ_right_eq 177 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((177 - 28 : ℕ) = 149) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 177 30 = 7645601239580496254840203497717360 := by
      have h := Nat.choose_succ_right_eq 177 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((177 - 29 : ℕ) = 148) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 177 31 = 36254947813494611272951932714982320 := by
      have h := Nat.choose_succ_right_eq 177 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((177 - 30 : ℕ) = 147) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 177 32 = 165413199399069163932843193012106835 := by
      have h := Nat.choose_succ_right_eq 177 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((177 - 31 : ℕ) = 146) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 177 33 = 726815573117122083947341302628954275 := by
      have h := Nat.choose_succ_right_eq 177 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((177 - 32 : ℕ) = 145) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 177 34 = 3078277721437222943776974928781453400 := by
      have h := Nat.choose_succ_right_eq 177 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((177 - 33 : ℕ) = 144) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 177 35 = 12576963261872082313145926137592795320 := by
      have h := Nat.choose_succ_right_eq 177 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((177 - 34 : ℕ) = 143) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 177 36 = 49609132866273213568520041987171581540 := by
      have h := Nat.choose_succ_right_eq 177 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((177 - 35 : ℕ) = 142) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 177 37 = 189051019841743867923279078924086297220 := by
      have h := Nat.choose_succ_right_eq 177 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((177 - 36 : ℕ) = 141) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 177 38 = 696503757311687934454186080246633726600 := by
      have h := Nat.choose_succ_right_eq 177 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((177 - 37 : ℕ) = 140) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 177 39 = 2482410827341656997157227311648258666600 := by
      have h := Nat.choose_succ_right_eq 177 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((177 - 38 : ℕ) = 139) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 177 40 = 8564317354328716640192434225186492399770 := by
      have h := Nat.choose_succ_right_eq 177 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((177 - 39 : ℕ) = 138) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 177 41 = 28617353110805711700155207045135352652890 := by
      have h := Nat.choose_succ_right_eq 177 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((177 - 40 : ℕ) = 137) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 177 42 = 92665714834989923600502575193771618114120 := by
      have h := Nat.choose_succ_right_eq 177 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((177 - 41 : ℕ) = 136) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 177 43 = 290927244249386969443438317468817870823400 := by
      have h := Nat.choose_succ_right_eq 177 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((177 - 42 : ℕ) = 135) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 177 44 = 886005698395860316032289421382308970234900 := by
      have h := Nat.choose_succ_right_eq 177 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((177 - 43 : ℕ) = 134) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 177 45 = 2618639064147764934050988734307713178694260 := by
      have h := Nat.choose_succ_right_eq 177 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((177 - 44 : ℕ) = 133) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 177 46 = 7514355575380542854233272020187350860600920 := by
      have h := Nat.choose_succ_right_eq 177 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((177 - 45 : ℕ) = 132) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 177 47 = 20944267667550023700096992226479637505079160 := by
      have h := Nat.choose_succ_right_eq 177 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((177 - 46 : ℕ) = 131) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 177 48 = 56724058266281314187762687280049018242922725 := by
      have h := Nat.choose_succ_right_eq 177 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((177 - 47 : ℕ) = 130) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 177 49 = 149334765639801827147375237941353537823204725 := by
      have h := Nat.choose_succ_right_eq 177 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((177 - 48 : ℕ) = 129) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 177 50 = 382297000037892677497280609129865056827404096 := by
      have h := Nat.choose_succ_right_eq 177 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((177 - 49 : ℕ) = 128) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 177 51 = 951994490290438628277541909009663965040790592 := by
      have h := Nat.choose_succ_right_eq 177 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((177 - 50 : ℕ) = 127) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 177 52 = 2306755880319139753134043856446493453752684896 := by
      have h := Nat.choose_succ_right_eq 177 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((177 - 51 : ℕ) = 126) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 177 53 = 5440461981884763568712367585958710975831804000 := by
      have h := Nat.choose_succ_right_eq 177 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((177 - 52 : ℕ) = 125) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 177 54 = 12492912699142790417043214456645928907465624000 := by
      have h := Nat.choose_succ_right_eq 177 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((177 - 53 : ℕ) = 124) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 177 55 = 27938695672628422205387552330317259193059486400 := by
      have h := Nat.choose_succ_right_eq 177 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((177 - 54 : ℕ) = 123) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 177 56 = 60866444143940491233165739005334028956308166800 := by
      have h := Nat.choose_succ_right_eq 177 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((177 - 55 : ℕ) = 122) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 177 57 = 129207714761698235775667621397288026380934880400 := by
      have h := Nat.choose_succ_right_eq 177 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((177 - 56 : ℕ) = 121) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 177 58 = 267326306403513591260001975304733847684692856000 := by
      have h := Nat.choose_succ_right_eq 177 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((177 - 57 : ℕ) = 120) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 177 59 = 539183567152849446778648051885819116516583896000 := by
      have h := Nat.choose_succ_right_eq 177 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((177 - 58 : ℕ) = 119) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 177 59 = 47899589459672758377 * 11256538380288093906923755061 + 3 :=
      hc59.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 47899589459672758377 * 11256538380288093906923755061 := by
      have hle : 3 ≤ Nat.choose 177 59 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 177 59 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 47899589459672758377 * 11256538380288093906923755061 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 59, 59, 59, 77741783823521, 11256538380288093906923755061] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_4 | exact prime_witness_10 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 75 hq h5
    rw [mul_comm q 75] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (75 * q)) (75 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨75 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 75) 75) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 225 0 = 1 := Nat.choose_zero_right 225
    have hc1 : Nat.choose 225 1 = 225 := by
      have h := Nat.choose_succ_right_eq 225 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((225 - 0 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 225 2 = 25200 := by
      have h := Nat.choose_succ_right_eq 225 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((225 - 1 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 225 3 = 1873200 := by
      have h := Nat.choose_succ_right_eq 225 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((225 - 2 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 225 4 = 103962600 := by
      have h := Nat.choose_succ_right_eq 225 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((225 - 3 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 225 5 = 4595146920 := by
      have h := Nat.choose_succ_right_eq 225 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((225 - 4 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 225 6 = 168488720400 := by
      have h := Nat.choose_succ_right_eq 225 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((225 - 5 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 225 7 = 5271289966800 := by
      have h := Nat.choose_succ_right_eq 225 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((225 - 6 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 225 8 = 143642651595300 := by
      have h := Nat.choose_succ_right_eq 225 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((225 - 7 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 225 9 = 3463383932908900 := by
      have h := Nat.choose_succ_right_eq 225 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((225 - 8 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 225 10 = 74809092950832240 := by
      have h := Nat.choose_succ_right_eq 225 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((225 - 9 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 225 11 = 1462177725857175600 := by
      have h := Nat.choose_succ_right_eq 225 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((225 - 10 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 225 12 = 26075502777786298200 := by
      have h := Nat.choose_succ_right_eq 225 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((225 - 11 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 225 13 = 427237083974498578200 := by
      have h := Nat.choose_succ_right_eq 225 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((225 - 12 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 225 14 = 6469590128756692755600 := by
      have h := Nat.choose_succ_right_eq 225 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((225 - 13 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 225 15 = 91005567811177478095440 := by
      have h := Nat.choose_succ_right_eq 225 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((225 - 14 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 225 16 = 1194448077521704400002650 := by
      have h := Nat.choose_succ_right_eq 225 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((225 - 15 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 225 17 = 14684685188355071741209050 := by
      have h := Nat.choose_succ_right_eq 225 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((225 - 16 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 225 18 = 169689695509880829009526800 := by
      have h := Nat.choose_succ_right_eq 225 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((225 - 17 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 225 19 = 1848724577397122716051160400 := by
      have h := Nat.choose_succ_right_eq 225 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((225 - 18 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 225 20 = 19041863147190363975326952120 := by
      have h := Nat.choose_succ_right_eq 225 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((225 - 19 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 225 21 = 185884854532096410235334532600 := by
      have h := Nat.choose_succ_right_eq 225 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((225 - 20 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 225 22 = 1723659560206712167636738393200 := by
      have h := Nat.choose_succ_right_eq 225 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((225 - 21 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 225 23 = 15213169161824459566532951905200 := by
      have h := Nat.choose_succ_right_eq 225 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((225 - 22 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 225 24 = 128044173778689201351652345202100 := by
      have h := Nat.choose_succ_right_eq 225 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((225 - 23 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 225 25 = 1029475157180661178867284855424884 := by
      have h := Nat.choose_succ_right_eq 225 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((225 - 24 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 225 26 = 7919039670620470606671421964806800 := by
      have h := Nat.choose_succ_right_eq 225 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((225 - 25 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 225 27 = 58366255350128653730652332259131600 := by
      have h := Nat.choose_succ_right_eq 225 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((225 - 26 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 225 28 = 412732805690195479952470063832430600 := by
      have h := Nat.choose_succ_right_eq 225 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((225 - 27 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 225 29 = 2803736645550638260366779399137545800 := by
      have h := Nat.choose_succ_right_eq 225 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((225 - 28 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 225 30 = 18317746084264169967729625407698632560 := by
      have h := Nat.choose_succ_right_eq 225 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((225 - 29 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 225 31 = 115224531820371391732492804983910753200 := by
      have h := Nat.choose_succ_right_eq 225 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((225 - 30 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 225 32 = 698548724161001562378237630214958941275 := by
      have h := Nat.choose_succ_right_eq 225 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((225 - 31 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 225 33 = 4085451629184039440575753413075365929275 := by
      have h := Nat.choose_succ_right_eq 225 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((225 - 32 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 225 34 = 23070785670686340370310136920896184071200 := by
      have h := Nat.choose_succ_right_eq 225 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((225 - 33 : ℕ) = 192) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 225 35 = 125900573231459743163692461482604890217120 := by
      have h := Nat.choose_succ_right_eq 225 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((225 - 34 : ℕ) = 191) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 225 36 = 664475247610481977808376880047081365034800 := by
      have h := Nat.choose_succ_right_eq 225 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((225 - 35 : ℕ) = 190) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 225 37 = 3394211399956245778534681900781037243015600 := by
      have h := Nat.choose_succ_right_eq 225 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((225 - 36 : ℕ) = 189) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 225 38 = 16792414294520373851697899930179868465445600 := by
      have h := Nat.choose_succ_right_eq 225 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((225 - 37 : ℕ) = 188) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 225 39 = 80517473668597690006859161203682959052264800 := by
      have h := Nat.choose_succ_right_eq 225 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((225 - 38 : ℕ) = 187) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 225 40 = 374406252558979258531895099597125759593031320 := by
      have h := Nat.choose_succ_right_eq 225 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((225 - 39 : ℕ) = 186) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 225 41 = 1689394066424662508009770571352884524992946200 := by
      have h := Nat.choose_succ_right_eq 225 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((225 - 40 : ℕ) = 185) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 225 42 = 7401154957669950035090423455450732204731002400 := by
      have h := Nat.choose_succ_right_eq 225 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((225 - 41 : ℕ) = 184) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 225 43 = 31497938540781415265617383542964744034087754400 := by
      have h := Nat.choose_succ_right_eq 225 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((225 - 42 : ℕ) = 183) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 225 44 = 130286927600504944962326450109535986686453893200 := by
      have h := Nat.choose_succ_right_eq 225 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((225 - 43 : ℕ) = 182) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 225 45 = 524042975459808778626246388218355857561070103760 := by
      have h := Nat.choose_succ_right_eq 225 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((225 - 44 : ℕ) = 181) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 225 46 = 2050602947451425655494007606071827268717230840800 := by
      have h := Nat.choose_succ_right_eq 225 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((225 - 45 : ℕ) = 180) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 225 47 = 7809743140293727496455901308231001725540091925600 := by
      have h := Nat.choose_succ_right_eq 225 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((225 - 46 : ℕ) = 179) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 225 48 = 28961130811922572799357300684689964732211174224100 := by
      have h := Nat.choose_succ_right_eq 225 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((225 - 47 : ℕ) = 178) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 225 49 = 104614697014495824193596780024288239951048527299300 := by
      have h := Nat.choose_succ_right_eq 225 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((225 - 48 : ℕ) = 177) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 225 50 = 368243733491025301161460665685494604627690816093536 := by
      have h := Nat.choose_succ_right_eq 225 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((225 - 49 : ℕ) = 176) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 225 51 = 1263581438449596621632463068528657957055801819928800 := by
      have h := Nat.choose_succ_right_eq 225 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((225 - 50 : ℕ) = 175) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 225 52 = 4228137890196727157000934113922817010148259935915600 := by
      have h := Nat.choose_succ_right_eq 225 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((225 - 51 : ℕ) = 174) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 225 53 = 13801280283094977323795501919031081938785829602139600 := by
      have h := Nat.choose_succ_right_eq 225 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((225 - 52 : ℕ) = 173) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 225 54 = 43959633494302520364681969075432335064280790584592800 := by
      have h := Nat.choose_succ_right_eq 225 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((225 - 53 : ℕ) = 172) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 225 55 = 136674496864104199679283940216344169018036639817552160 := by
      have h := Nat.choose_succ_right_eq 225 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((225 - 54 : ℕ) = 171) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 225 56 = 414904722623173463312111961371044798804754085160426200 := by
      have h := Nat.choose_succ_right_eq 225 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((225 - 55 : ℕ) = 170) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 225 57 = 1230156107426602022802577569679062649087779656001965400 := by
      have h := Nat.choose_succ_right_eq 225 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((225 - 56 : ℕ) = 169) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 225 58 = 3563210793925329997083328132863491811150810038074658400 := by
      have h := Nat.choose_succ_right_eq 225 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((225 - 57 : ℕ) = 168) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 225 59 = 10085698348907289991744335562511917499359072480651999200 := by
      have h := Nat.choose_succ_right_eq 225 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((225 - 58 : ℕ) = 167) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 225 60 = 27903765431976835643825995056282971748226767196470531120 := by
      have h := Nat.choose_succ_right_eq 225 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((225 - 59 : ℕ) = 166) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 225 61 = 75477398299609473462808019414535907187826501433076026800 := by
      have h := Nat.choose_succ_right_eq 225 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((225 - 60 : ℕ) = 165) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 225 62 = 199649892276386349159685728773933689980702358629426909600 := by
      have h := Nat.choose_succ_right_eq 225 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((225 - 61 : ℕ) = 164) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 225 63 = 516554483191285316079821806192876055029436261215818829600 := by
      have h := Nat.choose_succ_right_eq 225 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((225 - 62 : ℕ) = 163) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 225 64 = 1307528535577940956327048946925717514293260536202541412425 := by
      have h := Nat.choose_succ_right_eq 225 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((225 - 63 : ℕ) = 162) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 225 65 = 3238647603508438368748536622385238766172537635824756421545 := by
      have h := Nat.choose_succ_right_eq 225 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((225 - 64 : ℕ) = 161) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 225 66 = 7851266917596214227269179690630881857387970026241833749200 := by
      have h := Nat.choose_succ_right_eq 225 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((225 - 65 : ℕ) = 160) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 225 67 = 18632111043250717345310441355377764407831152748842560688400 := by
      have h := Nat.choose_succ_right_eq 225 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((225 - 66 : ℕ) = 159) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 225 68 = 43292258012259019714103672561024805535842972563487126305400 := by
      have h := Nat.choose_succ_right_eq 225 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((225 - 67 : ℕ) = 158) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 225 69 = 98505572578618349204554733218563687958367343369093896086200 := by
      have h := Nat.choose_succ_right_eq 225 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((225 - 68 : ℕ) = 157) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 225 70 = 219526704603778035370150548315656218878647222365409254134960 := by
      have h := Nat.choose_succ_right_eq 225 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((225 - 69 : ℕ) = 156) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 225 71 = 479248439627966133554554013928545266566060837558287808322800 := by
      have h := Nat.choose_succ_right_eq 225 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((225 - 70 : ℕ) = 155) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 225 72 = 1025059162537594230102796085347166264599630124777448923357100 := by
      have h := Nat.choose_succ_right_eq 225 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((225 - 71 : ℕ) = 154) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 225 73 = 2148411669428108454872983576138581349092375466999310757173100 := by
      have h := Nat.choose_succ_right_eq 225 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((225 - 72 : ℕ) = 153) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 225 74 = 4412953699365844393793155453690058987324879337620205879598800 := by
      have h := Nat.choose_succ_right_eq 225 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((225 - 73 : ℕ) = 152) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 225 75 = 8884746781389900046170219646762652094480757066408681170925584 := by
      have h := Nat.choose_succ_right_eq 225 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((225 - 74 : ℕ) = 151) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 225 75 = 438274202084375880353737151631 * 20272119004803805811285631340451 + 3 :=
      hc75.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 438274202084375880353737151631 * 20272119004803805811285631340451 := by
      have hle : 3 ≤ Nat.choose 225 75 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 225 75 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 438274202084375880353737151631 * 20272119004803805811285631340451 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 3729258950617, 39174378242256781, 20272119004803805811285631340451] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_13 | exact prime_witness_18 | exact prime_witness_28 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
