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

private theorem prime_witness_0 : Nat.Prime 532757 := by
  apply lucas_of_factor_list (2 : ZMod 532757) (l := [2, 2, 7, 53, 359])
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

private theorem prime_witness_1 : Nat.Prime 58603271 := by
  apply lucas_of_factor_list (11 : ZMod 58603271) (l := [2, 5, 11, 532757])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_0 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_2 : Nat.Prime 70323925201 := by
  apply lucas_of_factor_list (7 : ZMod 70323925201) (l := [2, 2, 2, 2, 3, 5, 5, 58603271])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_1 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_3 : Nat.Prime 52153 := by
  apply lucas_of_factor_list (5 : ZMod 52153) (l := [2, 2, 2, 3, 41, 53])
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

private theorem prime_witness_4 : Nat.Prime 30859 := by
  apply lucas_of_factor_list (2 : ZMod 30859) (l := [2, 3, 37, 139])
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

private theorem prime_witness_5 : Nat.Prime 341609131 := by
  apply lucas_of_factor_list (13 : ZMod 341609131) (l := [2, 3, 3, 3, 5, 41, 30859])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_6 : Nat.Prime 334423 := by
  apply lucas_of_factor_list (5 : ZMod 334423) (l := [2, 3, 3, 3, 11, 563])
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

private theorem prime_witness_7 : Nat.Prime 30259 := by
  apply lucas_of_factor_list (3 : ZMod 30259) (l := [2, 3, 3, 41, 41])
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

private theorem prime_witness_8 : Nat.Prime 12708781 := by
  apply lucas_of_factor_list (2 : ZMod 12708781) (l := [2, 2, 3, 5, 7, 30259])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_9 : Nat.Prime 12810451249 := by
  apply lucas_of_factor_list (11 : ZMod 12810451249) (l := [2, 2, 2, 2, 3, 3, 7, 12708781])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_8 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_10 : Nat.Prime 1233823546956766177 := by
  apply lucas_of_factor_list (5 : ZMod 1233823546956766177) (l := [2, 2, 2, 2, 2, 3, 3, 334423, 12810451249])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_6 | exact prime_witness_9 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_11 : Nat.Prime 1274940196632696641530740425239439 := by
  apply lucas_of_factor_list (7 : ZMod 1274940196632696641530740425239439) (l := [2, 29, 52153, 341609131, 1233823546956766177])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_3 | exact prime_witness_5 | exact prime_witness_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_12 : Nat.Prime 143719 := by
  apply lucas_of_factor_list (6 : ZMod 143719) (l := [2, 3, 17, 1409])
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

private theorem prime_witness_13 : Nat.Prime 1242307037 := by
  apply lucas_of_factor_list (2 : ZMod 1242307037) (l := [2, 2, 2161, 143719])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_12 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_14 : Nat.Prime 255149 := by
  apply lucas_of_factor_list (2 : ZMod 255149) (l := [2, 2, 227, 281])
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

private theorem prime_witness_15 : Nat.Prime 2717287 := by
  apply lucas_of_factor_list (5 : ZMod 2717287) (l := [2, 3, 11, 13, 3167])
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

private theorem prime_witness_16 : Nat.Prime 195514283135167 := by
  apply lucas_of_factor_list (3 : ZMod 195514283135167) (l := [2, 3, 47, 255149, 2717287])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | exact prime_witness_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_17 : Nat.Prime 11699911 := by
  apply lucas_of_factor_list (3 : ZMod 11699911) (l := [2, 3, 3, 3, 5, 17, 2549])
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

private theorem prime_witness_18 : Nat.Prime 116999111 := by
  apply lucas_of_factor_list (11 : ZMod 116999111) (l := [2, 5, 11699911])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_17 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_19 : Nat.Prime 233998223 := by
  apply lucas_of_factor_list (5 : ZMod 233998223) (l := [2, 116999111])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_20 : Nat.Prime 16847872057 := by
  apply lucas_of_factor_list (10 : ZMod 16847872057) (l := [2, 2, 2, 3, 3, 233998223])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_19 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_21 : Nat.Prime 22039 := by
  apply lucas_of_factor_list (6 : ZMod 22039) (l := [2, 3, 3673])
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

private theorem prime_witness_22 : Nat.Prime 12149 := by
  apply lucas_of_factor_list (2 : ZMod 12149) (l := [2, 2, 3037])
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

private theorem prime_witness_23 : Nat.Prime 583153 := by
  apply lucas_of_factor_list (10 : ZMod 583153) (l := [2, 2, 2, 2, 3, 12149])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_22 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_24 : Nat.Prime 2827463972741 := by
  apply lucas_of_factor_list (2 : ZMod 2827463972741) (l := [2, 2, 5, 11, 22039, 583153])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_21 | exact prime_witness_23 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_25 : Nat.Prime 14627 := by
  apply lucas_of_factor_list (2 : ZMod 14627) (l := [2, 71, 103])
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

private theorem prime_witness_26 : Nat.Prime 1521209 := by
  apply lucas_of_factor_list (3 : ZMod 1521209) (l := [2, 2, 2, 13, 14627])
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

private theorem prime_witness_27 : Nat.Prime 2700851 := by
  apply lucas_of_factor_list (2 : ZMod 2700851) (l := [2, 5, 5, 19, 2843])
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

private theorem prime_witness_28 : Nat.Prime 16205107 := by
  apply lucas_of_factor_list (3 : ZMod 16205107) (l := [2, 3, 2700851])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_27 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_29 : Nat.Prime 1944612841 := by
  apply lucas_of_factor_list (11 : ZMod 1944612841) (l := [2, 2, 2, 3, 5, 16205107])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_28 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_30 : Nat.Prime 1899140360467141699 := by
  apply lucas_of_factor_list (10 : ZMod 1899140360467141699) (l := [2, 3, 107, 1521209, 1944612841])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_26 | exact prime_witness_29 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_31 : Nat.Prime 43313 := by
  apply lucas_of_factor_list (3 : ZMod 43313) (l := [2, 2, 2, 2, 2707])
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

private theorem prime_witness_32 : Nat.Prime 606383 := by
  apply lucas_of_factor_list (5 : ZMod 606383) (l := [2, 7, 43313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_31 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_33 : Nat.Prime 20399 := by
  apply lucas_of_factor_list (7 : ZMod 20399) (l := [2, 7, 31, 47])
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

private theorem prime_witness_34 : Nat.Prime 163193 := by
  apply lucas_of_factor_list (3 : ZMod 163193) (l := [2, 2, 2, 20399])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_33 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_35 : Nat.Prime 12479 := by
  apply lucas_of_factor_list (23 : ZMod 12479) (l := [2, 17, 367])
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

private theorem prime_witness_36 : Nat.Prime 2795297 := by
  apply lucas_of_factor_list (3 : ZMod 2795297) (l := [2, 2, 2, 2, 2, 7, 12479])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_35 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_37 : Nat.Prime 22632793 := by
  apply lucas_of_factor_list (15 : ZMod 22632793) (l := [2, 2, 2, 3, 7, 13, 43, 241])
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

private theorem prime_witness_38 : Nat.Prime 29422630901 := by
  apply lucas_of_factor_list (2 : ZMod 29422630901) (l := [2, 2, 5, 5, 13, 22632793])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_37 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_39 : Nat.Prime 5798220607346978932799473 := by
  apply lucas_of_factor_list (5 : ZMod 5798220607346978932799473) (l := [2, 2, 2, 2, 3, 3, 3, 163193, 2795297, 29422630901])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_34 | exact prime_witness_36 | exact prime_witness_38 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_40 : Nat.Prime 3747938350298340694407434539460115457 := by
  apply lucas_of_factor_list (5 : ZMod 3747938350298340694407434539460115457) (l := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 347, 606383, 5798220607346978932799473])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_32 | exact prime_witness_39 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_41 : Nat.Prime 397004898522807569352523754936489750584324504094213137717838283054376956396867550279 := by
  apply lucas_of_factor_list (6 : ZMod 397004898522807569352523754936489750584324504094213137717838283054376956396867550279) (l := [2, 3, 13, 17, 883, 16847872057, 2827463972741, 1899140360467141699, 3747938350298340694407434539460115457])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_20 | exact prime_witness_24 | exact prime_witness_30 | exact prime_witness_40 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor55Part139 : ∀ m q : ℕ, (m = 55 ∨ m = 139) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 55 hq h5
    rw [mul_comm q 55] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (55 * q)) (55 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨55 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 55) 55) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 165 0 = 1 := Nat.choose_zero_right 165
    have hc1 : Nat.choose 165 1 = 165 := by
      have h := Nat.choose_succ_right_eq 165 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((165 - 0 : ℕ) = 165) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 165 2 = 13530 := by
      have h := Nat.choose_succ_right_eq 165 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((165 - 1 : ℕ) = 164) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 165 3 = 735130 := by
      have h := Nat.choose_succ_right_eq 165 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((165 - 2 : ℕ) = 163) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 165 4 = 29772765 := by
      have h := Nat.choose_succ_right_eq 165 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((165 - 3 : ℕ) = 162) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 165 5 = 958683033 := by
      have h := Nat.choose_succ_right_eq 165 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((165 - 4 : ℕ) = 161) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 165 6 = 25564880880 := by
      have h := Nat.choose_succ_right_eq 165 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((165 - 5 : ℕ) = 160) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 165 7 = 580688008560 := by
      have h := Nat.choose_succ_right_eq 165 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((165 - 6 : ℕ) = 159) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 165 8 = 11468588169060 := by
      have h := Nat.choose_succ_right_eq 165 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((165 - 7 : ℕ) = 158) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 165 9 = 200063149171380 := by
      have h := Nat.choose_succ_right_eq 165 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((165 - 8 : ℕ) = 157) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 165 10 = 3120985127073528 := by
      have h := Nat.choose_succ_right_eq 165 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((165 - 9 : ℕ) = 156) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 165 11 = 43977517699672440 := by
      have h := Nat.choose_succ_right_eq 165 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((165 - 10 : ℕ) = 155) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 165 12 = 564378143812462980 := by
      have h := Nat.choose_succ_right_eq 165 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((165 - 11 : ℕ) = 154) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 165 13 = 6642296615638987380 := by
      have h := Nat.choose_succ_right_eq 165 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((165 - 12 : ℕ) = 153) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 165 14 = 72116363255509005840 := by
      have h := Nat.choose_succ_right_eq 165 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((165 - 13 : ℕ) = 152) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 165 15 = 725971390105457325456 := by
      have h := Nat.choose_succ_right_eq 165 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((165 - 14 : ℕ) = 151) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 165 16 = 6805981782238662426150 := by
      have h := Nat.choose_succ_right_eq 165 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((165 - 15 : ℕ) = 150) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 165 17 = 59652428561974158911550 := by
      have h := Nat.choose_succ_right_eq 165 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((165 - 16 : ℕ) = 149) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 165 18 = 490475523731787528828300 := by
      have h := Nat.choose_succ_right_eq 165 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((165 - 17 : ℕ) = 148) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 165 19 = 3794731683609092986197900 := by
      have h := Nat.choose_succ_right_eq 165 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((165 - 18 : ℕ) = 147) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 165 20 = 27701541290346378799244670 := by
      have h := Nat.choose_succ_right_eq 165 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((165 - 19 : ℕ) = 146) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 165 21 = 191272547004772615518594150 := by
      have h := Nat.choose_succ_right_eq 165 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((165 - 20 : ℕ) = 145) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 165 22 = 1251965762213057119758070800 := by
      have h := Nat.choose_succ_right_eq 165 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((165 - 21 : ℕ) = 144) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 165 23 = 7783961043324659483713222800 := by
      have h := Nat.choose_succ_right_eq 165 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((165 - 22 : ℕ) = 143) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 165 24 = 46055102839670901945303234900 := by
      have h := Nat.choose_succ_right_eq 165 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((165 - 23 : ℕ) = 142) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 165 25 = 259750780015743886971510244836 := by
      have h := Nat.choose_succ_right_eq 165 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((165 - 24 : ℕ) = 141) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 165 26 = 1398658046238620929846593626040 := by
      have h := Nat.choose_succ_right_eq 165 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((165 - 25 : ℕ) = 140) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 165 27 = 7200498830635863305506537556280 := by
      have h := Nat.choose_succ_right_eq 165 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((165 - 26 : ℕ) = 139) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 165 28 = 35488172808133897719996506527380 := by
      have h := Nat.choose_succ_right_eq 165 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((165 - 27 : ℕ) = 138) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 165 29 = 167651023266011861642742117043140 := by
      have h := Nat.choose_succ_right_eq 165 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((165 - 28 : ℕ) = 137) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 165 30 = 760017972139253772780430930595568 := by
      have h := Nat.choose_succ_right_eq 165 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((165 - 29 : ℕ) = 136) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 165 31 = 3309755685122556752430908891303280 := by
      have h := Nat.choose_succ_right_eq 165 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((165 - 30 : ℕ) = 135) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 165 32 = 13859601931450706400804430982332485 := by
      have h := Nat.choose_succ_right_eq 165 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((165 - 31 : ℕ) = 134) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 165 33 = 55858395663119513675969373353036985 := by
      have h := Nat.choose_succ_right_eq 165 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((165 - 32 : ℕ) = 133) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 165 34 = 216862006692111053094939920076496530 := by
      have h := Nat.choose_succ_right_eq 165 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((165 - 33 : ℕ) = 132) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 165 35 = 811683510761901370155346558000601298 := by
      have h := Nat.choose_succ_right_eq 165 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((165 - 34 : ℕ) = 131) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 165 36 = 2931079344417977170005418126113282465 := by
      have h := Nat.choose_succ_right_eq 165 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((165 - 35 : ℕ) = 130) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 165 37 = 10219168525132947430559430764016579405 := by
      have h := Nat.choose_succ_right_eq 165 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((165 - 36 : ℕ) = 129) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 165 38 = 34422462400447822923989661520897951680 := by
      have h := Nat.choose_succ_right_eq 165 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((165 - 37 : ℕ) = 128) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 165 39 = 112093659611714705419145820850103586240 := by
      have h := Nat.choose_succ_right_eq 165 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((165 - 38 : ℕ) = 127) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 165 40 = 353095027776901322070309335677826296656 := by
      have h := Nat.choose_succ_right_eq 165 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((165 - 39 : ℕ) = 126) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 165 41 = 1076509231027138177043626023408007002000 := by
      have h := Nat.choose_succ_right_eq 165 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((165 - 40 : ℕ) = 125) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 165 42 = 3178265348746788903652610164347449244000 := by
      have h := Nat.choose_succ_right_eq 165 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((165 - 41 : ℕ) = 124) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 165 43 = 9091317160368721747657466284063633884000 := by
      have h := Nat.choose_succ_right_eq 165 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((165 - 42 : ℕ) = 123) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 165 44 = 25207743035567819391232065605812803042000 := by
      have h := Nat.choose_succ_right_eq 165 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((165 - 43 : ℕ) = 122) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 165 45 = 67780820162304581029757331962296648179600 := by
      have h := Nat.choose_succ_right_eq 165 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((165 - 44 : ℕ) = 121) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 165 46 = 176819530858185863555888692075556473512000 := by
      have h := Nat.choose_succ_right_eq 165 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((165 - 45 : ℕ) = 120) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 165 47 = 447692003662215271556399028872153624424000 := by
      have h := Nat.choose_succ_right_eq 165 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((165 - 46 : ℕ) = 119) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 165 48 = 1100576175669612542576147612644044326709000 := by
      have h := Nat.choose_succ_right_eq 165 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((165 - 47 : ℕ) = 118) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 165 49 = 2627906378639687091457332054680677269897000 := by
      have h := Nat.choose_succ_right_eq 165 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((165 - 48 : ℕ) = 117) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 165 50 = 6096742798444074052181010366859171266161040 := by
      have h := Nat.choose_succ_right_eq 165 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((165 - 49 : ℕ) = 116) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 165 51 = 13747557290609186588251297886054994031539600 := by
      have h := Nat.choose_succ_right_eq 165 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((165 - 50 : ℕ) = 115) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 165 52 = 30138875598643216751166306904043640761452200 := by
      have h := Nat.choose_succ_right_eq 165 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((165 - 51 : ℕ) = 114) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 165 53 = 64258357408427990431731937361451535963096200 := by
      have h := Nat.choose_succ_right_eq 165 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((165 - 52 : ℕ) = 113) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 165 54 = 133276593143406202376925499712640222738273600 := by
      have h := Nat.choose_succ_right_eq 165 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((165 - 53 : ℕ) = 112) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 165 55 = 268976397071237972069795099420055722253606720 := by
      have h := Nat.choose_succ_right_eq 165 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((165 - 54 : ℕ) = 111) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 165 55 = 210971775603 * 1274940196632696641530740425239439 + 3 :=
      hc55.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 210971775603 * 1274940196632696641530740425239439 := by
      have hle : 3 ≤ Nat.choose 165 55 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 165 55 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 210971775603 * 1274940196632696641530740425239439 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 70323925201, 1274940196632696641530740425239439] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        all_goals first | exact prime_witness_2 | exact prime_witness_11 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 139 hq h5
    rw [mul_comm q 139] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (139 * q)) (139 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨139 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 139) 139) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 417 0 = 1 := Nat.choose_zero_right 417
    have hc1 : Nat.choose 417 1 = 417 := by
      have h := Nat.choose_succ_right_eq 417 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((417 - 0 : ℕ) = 417) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 417 2 = 86736 := by
      have h := Nat.choose_succ_right_eq 417 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((417 - 1 : ℕ) = 416) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 417 3 = 11998480 := by
      have h := Nat.choose_succ_right_eq 417 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((417 - 2 : ℕ) = 415) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 417 4 = 1241842680 := by
      have h := Nat.choose_succ_right_eq 417 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((417 - 3 : ℕ) = 414) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 417 5 = 102576205368 := by
      have h := Nat.choose_succ_right_eq 417 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((417 - 4 : ℕ) = 413) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 417 6 = 7043566101936 := by
      have h := Nat.choose_succ_right_eq 417 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((417 - 5 : ℕ) = 412) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 417 7 = 413557952556528 := by
      have h := Nat.choose_succ_right_eq 417 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((417 - 6 : ℕ) = 411) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 417 8 = 21194845068522060 := by
      have h := Nat.choose_succ_right_eq 417 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((417 - 7 : ℕ) = 410) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 417 9 = 963187959225058060 := by
      have h := Nat.choose_succ_right_eq 417 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((417 - 8 : ℕ) = 409) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 417 10 = 39298068736382368848 := by
      have h := Nat.choose_succ_right_eq 417 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((417 - 9 : ℕ) = 408) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 417 11 = 1454028543246147647376 := by
      have h := Nat.choose_succ_right_eq 417 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((417 - 10 : ℕ) = 407) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 417 12 = 49194632379827995402888 := by
      have h := Nat.choose_succ_right_eq 417 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((417 - 11 : ℕ) = 406) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 417 13 = 1532602008756179856782280 := by
      have h := Nat.choose_succ_right_eq 417 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((417 - 12 : ℕ) = 405) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 417 14 = 44226515109821190152860080 := by
      have h := Nat.choose_succ_right_eq 417 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((417 - 13 : ℕ) = 404) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 417 15 = 1188219039283862642106840816 := by
      have h := Nat.choose_succ_right_eq 417 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((417 - 14 : ℕ) = 403) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 417 16 = 29854003362007048882934375502 := by
      have h := Nat.choose_succ_right_eq 417 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((417 - 15 : ℕ) = 402) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 417 17 = 704203255774401564826863798606 := by
      have h := Nat.choose_succ_right_eq 417 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((417 - 16 : ℕ) = 401) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 417 18 = 15648961239431145885041417746800 := by
      have h := Nat.choose_succ_right_eq 417 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((417 - 17 : ℕ) = 400) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 417 19 = 328628186028054063585869772682800 := by
      have h := Nat.choose_succ_right_eq 417 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((417 - 18 : ℕ) = 399) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 417 20 = 6539700901958275865358808476387720 := by
      have h := Nat.choose_succ_right_eq 417 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((417 - 19 : ℕ) = 398) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 417 21 = 123631488479877881835592712625044040 := by
      have h := Nat.choose_succ_right_eq 417 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((417 - 20 : ℕ) = 397) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 417 22 = 2225366792637801873040668827250792720 := by
      have h := Nat.choose_succ_right_eq 417 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((417 - 21 : ℕ) = 396) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 417 23 = 38218255786605727819611486381046222800 := by
      have h := Nat.choose_succ_right_eq 417 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((417 - 22 : ℕ) = 395) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 417 24 = 627416365830110698371955234755508824300 := by
      have h := Nat.choose_succ_right_eq 417 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((417 - 23 : ℕ) = 394) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 417 25 = 9862985270849340178407136290356598717996 := by
      have h := Nat.choose_succ_right_eq 417 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((417 - 24 : ℕ) = 393) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 417 26 = 148703470237420821151369131762299488363632 := by
      have h := Nat.choose_succ_right_eq 417 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((417 - 25 : ℕ) = 392) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 417 27 = 2153446550475242261858715945150337035191856 := by
      have h := Nat.choose_succ_right_eq 417 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((417 - 26 : ℕ) = 391) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 417 28 = 29994434095905160075889257807451122990172280 := by
      have h := Nat.choose_succ_right_eq 417 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((417 - 27 : ℕ) = 390) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 417 29 = 402339133217486457569686940934430580799207480 := by
      have h := Nat.choose_succ_right_eq 417 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((417 - 28 : ℕ) = 389) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 417 30 = 5203586122946158184567951102751968845003083408 := by
      have h := Nat.choose_succ_right_eq 417 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((417 - 29 : ℕ) = 388) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 417 31 = 64960897728392361852509583121451998161812686416 := by
      have h := Nat.choose_succ_right_eq 417 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((417 - 30 : ℕ) = 387) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 417 32 = 783590828848732864845896846402514727826865529893 := by
      have h := Nat.choose_succ_right_eq 417 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((417 - 31 : ℕ) = 386) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 417 33 = 9141893003235216756535463208029338491313431182085 := by
      have h := Nat.choose_succ_right_eq 417 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((417 - 32 : ℕ) = 385) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 417 34 = 103249615095362448073812290349507822960716399232960 := by
      have h := Nat.choose_succ_right_eq 417 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((417 - 33 : ℕ) = 384) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 417 35 = 1129845788043537646064860205824614176970125168749248 := by
      have h := Nat.choose_succ_right_eq 417 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((417 - 34 : ℕ) = 383) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 417 36 = 11988919195350871688799349961805628211182994846172576 := by
      have h := Nat.choose_succ_right_eq 417 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((417 - 35 : ℕ) = 382) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 417 37 = 123453465227802219281960873931025522931370838821398688 := by
      have h := Nat.choose_succ_right_eq 417 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((417 - 36 : ℕ) = 381) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 417 38 = 1234534652278022192819608739310255229313708388213986880 := by
      have h := Nat.choose_succ_right_eq 417 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((417 - 37 : ℕ) = 380) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 417 39 = 11997144441368472078939274671758634151535781516233359680 := by
      have h := Nat.choose_succ_right_eq 417 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((417 - 38 : ℕ) = 379) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 417 40 = 113373014970932061145976145648119092732013135328405248976 := by
      have h := Nat.choose_succ_right_eq 417 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((417 - 39 : ℕ) = 378) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 417 41 = 1042478698635155781756902607544899950243145171190458021072 := by
      have h := Nat.choose_succ_right_eq 417 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((417 - 40 : ℕ) = 377) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 417 42 = 9332666444924251760490366200878151935510061532562195617216 := by
      have h := Nat.choose_succ_right_eq 417 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((417 - 41 : ℕ) = 376) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 417 43 = 81389532949920800236834588961146673856192397086298217592000 := by
      have h := Nat.choose_succ_right_eq 417 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((417 - 42 : ℕ) = 375) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 417 44 = 691811030074326802013094006169746727777635375233534849532000 := by
      have h := Nat.choose_succ_right_eq 417 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((417 - 43 : ℕ) = 374) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 417 45 = 5734344760393864381130756984473678432467955443602411086120800 := by
      have h := Nat.choose_succ_right_eq 417 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((417 - 44 : ℕ) = 373) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 417 46 = 46373396757967772821318295613569747323436509239567324435585600 := by
      have h := Nat.choose_succ_right_eq 417 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((417 - 45 : ℕ) = 372) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 417 47 = 366053833983107313121469950481582473553083934635733560970260800 := by
      have h := Nat.choose_succ_right_eq 417 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((417 - 46 : ℕ) = 371) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 417 48 = 2821664970286452205311330868295531566971688662817112865812427000 := by
      have h := Nat.choose_succ_right_eq 417 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((417 - 47 : ℕ) = 370) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 417 49 = 21248864776238793137956756946960227514541900338357441785403787000 := by
      have h := Nat.choose_succ_right_eq 417 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((417 - 48 : ℕ) = 369) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 417 50 = 156391644753117517495361731129627274507028386490310771540571872320 := by
      have h := Nat.choose_succ_right_eq 417 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((417 - 49 : ℕ) = 368) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 417 51 = 1125406541654786841584269712246533524393714075332236336380193669440 := by
      have h := Nat.choose_succ_right_eq 417 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((417 - 50 : ℕ) = 367) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 417 52 = 7921130658570230461920052205427524421694218299453817290675978519520 := by
      have h := Nat.choose_succ_right_eq 417 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((417 - 51 : ℕ) = 366) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 417 53 = 54551182837323285256619227452472573847516786401898930398051550181600 := by
      have h := Nat.choose_succ_right_eq 417 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((417 - 52 : ℕ) = 365) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 417 54 = 367715380607142145063137014679629942231409449079466864164643782705600 := by
      have h := Nat.choose_succ_right_eq 417 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((417 - 53 : ℕ) = 364) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 417 55 = 2426921512007138157416704296885557618727302363924481303486648965856960 := by
      have h := Nat.choose_succ_right_eq 417 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((417 - 54 : ℕ) = 363) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 417 56 = 15688314059760428803300838490581640321058633138226111283252980815003920 := by
      have h := Nat.choose_succ_right_eq 417 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((417 - 55 : ℕ) = 362) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 417 57 = 99359322378482715754238643773683722033371343208765371460602211828358160 := by
      have h := Nat.choose_succ_right_eq 417 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((417 - 56 : ℕ) = 361) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 417 58 = 616713035452651339164239857905623102276097992330267822858910280313947200 := by
      have h := Nat.choose_succ_right_eq 417 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((417 - 57 : ℕ) = 360) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 417 59 = 3752542029279692046779018796408791418934223377060443193327945603944187200 := by
      have h := Nat.choose_succ_right_eq 417 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((417 - 58 : ℕ) = 359) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 417 60 = 22390167441368829212448145485239122132974199483127311053523408770200316960 := by
      have h := Nat.choose_succ_right_eq 417 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((417 - 59 : ℕ) = 358) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 417 61 = 131037537320797902112196523577546993466750642876663115509964867720680543520 := by
      have h := Nat.choose_succ_right_eq 417 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((417 - 60 : ℕ) = 357) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 417 62 = 752409085261355695999063909574302091518761755872452727766895046912294733760 := by
      have h := Nat.choose_succ_right_eq 417 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((417 - 61 : ℕ) = 356) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 417 63 = 4239765480440972572693137903156781626812070211662233624718218121489914769600 := by
      have h := Nat.choose_succ_right_eq 417 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((417 - 62 : ℕ) = 355) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 417 64 = 23451202813689129542708919026835948373304263358256729736722643984491091069350 := by
      have h := Nat.choose_succ_right_eq 417 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((417 - 63 : ℕ) = 354) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 417 65 = 127358070665111734285788437176509073473483153314840393800970666561928540730470 := by
      have h := Nat.choose_succ_right_eq 417 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((417 - 64 : ℕ) = 353) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 417 66 = 679243043547262582857538331608048391858576817679148766938510221663618883895840 := by
      have h := Nat.choose_succ_right_eq 417 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((417 - 65 : ℕ) = 352) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 417 67 = 3558422511717748754970088871558581873766574074707182346200255041849704899215520 := by
      have h := Nat.choose_succ_right_eq 417 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((417 - 66 : ℕ) = 351) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 417 68 = 18315409986782530356463692721257406703210307737463438546618959774226422275374000 := by
      have h := Nat.choose_succ_right_eq 417 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((417 - 67 : ℕ) = 350) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 417 69 = 92638812831697146295736648691577317962614455077894783373478506684130744552254000 := by
      have h := Nat.choose_succ_right_eq 417 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((417 - 68 : ℕ) = 349) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 417 70 = 460547240934722955870233624923841523585569005244391208771007433229678558631205600 := by
      have h := Nat.choose_succ_right_eq 417 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((417 - 69 : ℕ) = 348) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 417 71 = 2250843557807730502633395321810887446256231617180334499204782807474626195000399200 := by
      have h := Nat.choose_succ_right_eq 417 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((417 - 70 : ℕ) = 347) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 417 72 = 10816553763909371582099371963146764672286890827005496343400761824808620325974140600 := by
      have h := Nat.choose_succ_right_eq 417 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((417 - 71 : ℕ) = 346) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 417 73 = 51119329432174427340058675716241559067657223771464332033880312733684575513165459000 := by
      have h := Nat.choose_succ_right_eq 417 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((417 - 72 : ℕ) = 345) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 417 74 = 237635801684702743310543033059285085395595742937617975941281453789020188872012404000 := by
      have h := Nat.choose_succ_right_eq 417 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((417 - 73 : ℕ) = 344) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 417 75 = 1086787733038040546073550137857797123875857864368039543304793848661785663774670060960 := by
      have h := Nat.choose_succ_right_eq 417 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((417 - 74 : ℕ) = 343) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 417 76 = 4890544798671182457330975620360087057441360389656177944871572318978035486986015274320 := by
      have h := Nat.choose_succ_right_eq 417 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((417 - 75 : ℕ) = 342) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 417 77 = 21658126965543808025322892033023242682954596011334502327288391698331300013795210500560 := by
      have h := Nat.choose_succ_right_eq 417 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((417 - 76 : ℕ) = 341) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 417 78 = 94407220106216599084740811425998750156468751844278599888180168941444128265261173976800 := by
      have h := Nat.choose_succ_right_eq 417 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((417 - 77 : ℕ) = 340) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 417 79 = 405114526784904140376292849030551598772695023736841080532823762925943790910424531368800 := by
      have h := Nat.choose_succ_right_eq 417 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((417 - 78 : ℕ) = 339) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 417 80 = 1711608875666219993089837287154080504814636475288153565251180398362112516596543645033180 := by
      have h := Nat.choose_succ_right_eq 417 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((417 - 79 : ℕ) = 338) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 417 81 = 7121138161722421452731792170011421359537438174964293228267256719111505161642409979952860 := by
      have h := Nat.choose_succ_right_eq 417 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((417 - 80 : ℕ) = 337) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 417 82 = 29179297833399190342901002062485824107372917399853689325582905580749582125754265283709280 := by
      have h := Nat.choose_succ_right_eq 417 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((417 - 81 : ℕ) = 336) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 417 83 = 117771864749261792347853442059430735855059365409048023181569558669290482073827456265573600 := by
      have h := Nat.choose_succ_right_eq 417 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((417 - 82 : ℕ) = 335) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 417 84 = 468283366979207602906941067236307925899878905316929044555288483280274059674504409436923600 := by
      have h := Nat.choose_succ_right_eq 417 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((417 - 83 : ℕ) = 334) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 417 85 = 1834568955342072138447192651643418109701878534947498492198953705086250139665999627558771280 := by
      have h := Nat.choose_succ_right_eq 417 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((417 - 84 : ℕ) = 333) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 417 86 = 7082289455506604069354278608669939679314228762820575574535495698705058678710603213366419360 := by
      have h := Nat.choose_succ_right_eq 417 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((417 - 85 : ℕ) = 332) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 417 87 = 26945262181295240769612255396204023377620801384984028910014357198521545087967927168095227680 := by
      have h := Nat.choose_succ_right_eq 417 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((417 - 86 : ℕ) = 331) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 417 88 = 101044733179857152886045957735765087666078005193690108412553839494455794079879726880357103800 := by
      have h := Nat.choose_succ_right_eq 417 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((417 - 87 : ℕ) = 330) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 417 89 = 373524912541269699994484495450187795979097345041843209749777676333437710699780113973454911800 := by
      have h := Nat.choose_succ_right_eq 417 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((417 - 88 : ℕ) = 329) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 417 90 = 1361290792372627351091010161196239967568265879708050808865856420415195212328087526481035678560 := by
      have h := Nat.choose_succ_right_eq 417 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((417 - 89 : ℕ) = 328) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 417 91 = 4891671308855485096777585963859016147195856512797061697792692851382075103640490342409875460320 := by
      have h := Nat.choose_succ_right_eq 417 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((417 - 90 : ℕ) = 327) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 417 92 = 17333530942248784147277098089326513738976621990998283842178455103810396562899998387234993478960 := by
      have h := Nat.choose_succ_right_eq 417 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((417 - 91 : ℕ) = 326) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 417 93 = 60574167271299514493172654613237816829757012334133787620516106545573966483252682536036267534000 := by
      have h := Nat.choose_succ_right_eq 417 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((417 - 92 : ℕ) = 325) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 417 94 = 208787555275543007401999362709458006945119914853822842436672537454957075963551799379529262564000 := by
      have h := Nat.choose_succ_right_eq 417 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((417 - 93 : ℕ) = 324) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 417 95 = 709877687936846225166797833212157223613407710502997664284686627346854058276076117890399492717600 := by
      have h := Nat.choose_succ_right_eq 417 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((417 - 94 : ℕ) = 323) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 417 96 = 2381048078288171713580301065565777354203305028978804665621553062559239653801005312090714965156950 := by
      have h := Nat.choose_succ_right_eq 417 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((417 - 95 : ℕ) = 322) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 417 97 = 7879550857015496083085326206666129182466607363940168017159984877129030194537347476094015503251350 := by
      have h := Nat.choose_succ_right_eq 417 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((417 - 96 : ℕ) = 321) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 417 98 = 25729145655560803536605146797277156514176677106743405770318317966135608798489297881123315928984000 := by
      have h := Nat.choose_succ_right_eq 417 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((417 - 97 : ℕ) = 320) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc99 : Nat.choose 417 99 = 82905024890140366951283250791226393212347070677284307482136802335325850572909959839175129104504000 := by
      have h := Nat.choose_succ_right_eq 417 98
      rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
        show ((417 - 98 : ℕ) = 319) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc100 : Nat.choose 417 100 = 263637979150646366905080737516099930415263684753764097793195031426336204821853672288576910552322720 := by
      have h := Nat.choose_succ_right_eq 417 99
      rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
        show ((417 - 99 : ℕ) = 318) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc101 : Nat.choose 417 101 = 827457815750048498108025681114887900412263248187556623766760643189589870579481327876028521238478240 := by
      have h := Nat.choose_succ_right_eq 417 100
      rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
        show ((417 - 100 : ℕ) = 317) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc102 : Nat.choose 417 102 = 2563496762519758092177805051297103691473286141443802873630356502430494108854079407929656987366265920 := by
      have h := Nat.choose_succ_right_eq 417 101
      rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
        show ((417 - 101 : ℕ) = 316) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc103 : Nat.choose 417 103 = 7839820196055570864427267875326093813728981888881533060131672798695200429990631199008174281751201600 := by
      have h := Nat.choose_succ_right_eq 417 102
      rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
        show ((417 - 102 : ℕ) = 315) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc104 : Nat.choose 417 104 = 23670226361167781263751558777426860168374041472200013277705242872983585913625559581620833889133435600 := by
      have h := Nat.choose_succ_right_eq 417 103
      rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
        show ((417 - 103 : ℕ) = 314) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc105 : Nat.choose 417 105 = 70559817629004909862421313307948640311438809340939087199254676373751070390140953800450676259988241360 := by
      have h := Nat.choose_succ_right_eq 417 104
      rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
        show ((417 - 104 : ℕ) = 313) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc106 : Nat.choose 417 106 = 207685500945750300727126884453584677143102910512952784963843953100097490204943184771137839557701238720 := by
      have h := Nat.choose_succ_right_eq 417 105
      rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
        show ((417 - 105 : ℕ) = 312) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc107 : Nat.choose 417 107 = 603646642935778911459219262290325556929953319341386131997714667421778686483526452932933346751823226560 := by
      have h := Nat.choose_succ_right_eq 417 106
      rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
        show ((417 - 106 : ℕ) = 311) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc108 : Nat.choose 417 108 = 1732689438056402431040351586203712246743384527739163897400847656488438822313825929714901273083937039200 := by
      have h := Nat.choose_succ_right_eq 417 107
      rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
        show ((417 - 107 : ℕ) = 310) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc109 : Nat.choose 417 109 = 4911936113389250928362097615935294350859686413499097654099650695916766936651121213595454067733362799200 := by
      have h := Nat.choose_succ_right_eq 417 108
      rw [hc108, show ((108 + 1 : ℕ) = 109) from rfl,
        show ((417 - 108 : ℕ) = 309) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc110 : Nat.choose 417 110 = 13753421117489902599413873324618824182407121957797473431479021948566947422623139398067271389653415837760 := by
      have h := Nat.choose_succ_right_eq 417 109
      rw [hc109, show ((109 + 1 : ℕ) = 110) from rfl,
        show ((417 - 109 : ℕ) = 308) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc111 : Nat.choose 417 111 = 38038741288913514396577109105026838054044922892286705796973511155045521249957691848708579429041429389120 := by
      have h := Nat.choose_succ_right_eq 417 110
      rw [hc110, show ((110 + 1 : ℕ) = 111) from rfl,
        show ((417 - 110 : ℕ) = 307) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc112 : Nat.choose 417 112 = 103927275307210137547791030233376896826229878616426178338159771548606513415062979515221654511488191009560 := by
      have h := Nat.choose_succ_right_eq 417 111
      rw [hc111, show ((111 + 1 : ℕ) = 112) from rfl,
        show ((417 - 111 : ℕ) = 306) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc113 : Nat.choose 417 113 = 280511672289372495151117382488318172849558521929291897284413542675442359217647865063208890495609719096600 := by
      have h := Nat.choose_succ_right_eq 417 112
      rw [hc112, show ((112 + 1 : ℕ) = 113) from rfl,
        show ((417 - 112 : ℕ) = 305) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc114 : Nat.choose 417 114 = 748031126104993320402979686635515127598822725144778392758436113801179624580394306835223707988292584257600 := by
      have h := Nat.choose_succ_right_eq 417 113
      rw [hc113, show ((113 + 1 : ℕ) = 114) from rfl,
        show ((417 - 113 : ℕ) = 304) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc115 : Nat.choose 417 115 = 1970899401824460661583503000439661597064724223642329156572227325928325445633560651922372030612631765478720 := by
      have h := Nat.choose_succ_right_eq 417 114
      rw [hc114, show ((114 + 1 : ℕ) = 115) from rfl,
        show ((417 - 114 : ℕ) = 303) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc116 : Nat.choose 417 116 = 5131134649577475170674292294248084502702988927068822459351833210606502453287373421384106493491506837711840 := by
      have h := Nat.choose_succ_right_eq 417 115
      rw [hc115, show ((115 + 1 : ℕ) = 116) from rfl,
        show ((417 - 115 : ℕ) = 302) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc117 : Nat.choose 417 117 = 13200611363442906208315914363834815686441022795279620173204288858056044772987174357577914996076440667959520 := by
      have h := Nat.choose_succ_right_eq 417 116
      rw [hc116, show ((116 + 1 : ℕ) = 117) from rfl,
        show ((417 - 116 : ℕ) = 301) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc118 : Nat.choose 417 118 = 33560876347736202224531985670766480558748363038846491965773615740820452812679256841299783888329933901592000 := by
      have h := Nat.choose_succ_right_eq 417 117
      rw [hc117, show ((117 + 1 : ℕ) = 118) from rfl,
        show ((417 - 117 : ℕ) = 300) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc119 : Nat.choose 417 119 = 84325227125824575337269442987892249471140844946345387376187488289960633537740317609652398173198741483832000 := by
      have h := Nat.choose_succ_right_eq 417 118
      rw [hc118, show ((118 + 1 : ℕ) = 119) from rfl,
        show ((417 - 118 : ℕ) = 299) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc120 : Nat.choose 417 120 = 209407647362464362087552450086599086186666431616757711984198929253402239952055122063970122130110208018182800 := by
      have h := Nat.choose_succ_right_eq 417 119
      rw [hc119, show ((119 + 1 : ℕ) = 120) from rfl,
        show ((417 - 119 : ℕ) = 298) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc121 : Nat.choose 417 121 = 514000588980594343305810559303470484276363059422950747597579189985623679882317117793381208864815965135539600 := by
      have h := Nat.choose_succ_right_eq 417 120
      rw [hc120, show ((120 + 1 : ℕ) = 121) from rfl,
        show ((417 - 120 : ℕ) = 297) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc122 : Nat.choose 417 122 = 1247083396215212505069835455359239863490192340895028043351503608489709911845621859564269162491684636722292800 := by
      have h := Nat.choose_succ_right_eq 417 121
      rw [hc121, show ((121 + 1 : ℕ) = 122) from rfl,
        show ((417 - 121 : ℕ) = 296) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc123 : Nat.choose 417 123 = 2990972373036485276387003734398176908370786508650677014542224101662312390198849175377718723049162340106312000 := by
      have h := Nat.choose_succ_right_eq 417 122
      rw [hc122, show ((122 + 1 : ℕ) = 123) from rfl,
        show ((417 - 122 : ℕ) = 295) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc124 : Nat.choose 417 124 = 7091499013489731219820799176718258153717832528574992276414628112005805183213400464202010520777852645090772000 := by
      have h := Nat.choose_succ_right_eq 417 123
      rw [hc123, show ((123 + 1 : ℕ) = 124) from rfl,
        show ((417 - 123 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc125 : Nat.choose 417 125 = 16622473687619929979259953270227597112314599446979781895915888294541607349452210688089512660703286600092769568 := by
      have h := Nat.choose_succ_right_eq 417 124
      rw [hc124, show ((124 + 1 : ℕ) = 125) from rfl,
        show ((417 - 124 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc126 : Nat.choose 417 126 = 38521923149087456777332590118305225053935420940619812012757455412747217032063853340651886483534600692278481856 := by
      have h := Nat.choose_succ_right_eq 417 125
      rw [hc125, show ((125 + 1 : ℕ) = 126) from rfl,
        show ((417 - 125 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc127 : Nat.choose 417 127 = 88266768790428739544911682869502523548781161367876892092223775788263308317563632457714165092193455129551482048 := by
      have h := Nat.choose_succ_right_eq 417 126
      rw [hc126, show ((126 + 1 : ℕ) = 127) from rfl,
        show ((417 - 126 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc128 : Nat.choose 417 128 = 199979398040815113031440531501216654915207318724096083646444492020284057906980104787008655287000796777890076515 := by
      have h := Nat.choose_succ_right_eq 417 127
      rw [hc127, show ((127 + 1 : ℕ) = 128) from rfl,
        show ((417 - 127 : ℕ) = 290) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc129 : Nat.choose 417 129 = 448015860727097423768110958169392350934069109389641613750561691425287540582304265763143421534443645494652962115 := by
      have h := Nat.choose_succ_right_eq 417 128
      rw [hc128, show ((128 + 1 : ℕ) = 129) from rfl,
        show ((417 - 128 : ℕ) = 289) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc130 : Nat.choose 417 130 = 992527445303108138809353507329115362069322334647821421232013593311406243751566373382963887707075153095846562224 := by
      have h := Nat.choose_succ_right_eq 417 129
      rw [hc129, show ((129 + 1 : ℕ) = 130) from rfl,
        show ((417 - 129 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc131 : Nat.choose 417 131 = 2174468525206046075101408065675237472625156565220799602241129017407431999669462207335195692915500526248152392048 := by
      have h := Nat.choose_succ_right_eq 417 130
      rw [hc130, show ((130 + 1 : ℕ) = 131) from rfl,
        show ((417 - 130 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc132 : Nat.choose 417 132 = 4711348471279766496053050808963014524021172557978399138189112871049435999283834782559590667983584473537663516104 := by
      have h := Nat.choose_succ_right_eq 417 131
      rw [hc131, show ((131 + 1 : ℕ) = 132) from rfl,
        show ((417 - 131 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc133 : Nat.choose 417 133 = 10095746724170928205827966019206459694331084052810855296119527580820219998465360248341980002821966729009278963080 := by
      have h := Nat.choose_succ_right_eq 417 132
      rw [hc132, show ((132 + 1 : ℕ) = 133) from rfl,
        show ((417 - 132 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc134 : Nat.choose 417 134 = 21396955743765250824292107085482347411865879634315544060432431589201063280329569481560614334339093664467427056080 := by
      have h := Nat.choose_succ_right_eq 417 133
      rw [hc133, show ((133 + 1 : ℕ) = 134) from rfl,
        show ((417 - 133 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc135 : Nat.choose 417 135 = 44854359077670859135367898556974106055985510640824436808165763998102969691357541950234473011984914866994680421264 := by
      have h := Nat.choose_succ_right_eq 417 134
      rw [hc134, show ((134 + 1 : ℕ) = 135) from rfl,
        show ((417 - 134 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc136 : Nat.choose 417 136 = 93006832793405752030689319066666896380793485299356552793402540054889981271785491396809716098380485238915440285268 := by
      have h := Nat.choose_succ_right_eq 417 135
      rw [hc135, show ((135 + 1 : ℕ) = 136) from rfl,
        show ((417 - 135 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc137 : Nat.choose 417 137 = 190765839525160703070245975603893415204401236270943002444862144200175801002713307171558614771130776292957946862484 := by
      have h := Nat.choose_succ_right_eq 417 136
      rw [hc136, show ((136 + 1 : ℕ) = 137) from rfl,
        show ((417 - 136 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc138 : Nat.choose 417 138 = 387061123674239107678759950500653306211828595332348120902618843304704523773621202956785595187801575087161051605040 := by
      have h := Nat.choose_succ_right_eq 417 137
      rw [hc137, show ((137 + 1 : ℕ) = 138) from rfl,
        show ((417 - 137 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc139 : Nat.choose 417 139 = 776906859749012309657367094889800521101440130199461336200220555985701885847772054855706338542421866541855635955440 := by
      have h := Nat.choose_succ_right_eq 417 138
      rw [hc138, show ((138 + 1 : ℕ) = 139) from rfl,
        show ((417 - 138 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 417 139 = 1956920084965600793719595567403 * 397004898522807569352523754936489750584324504094213137717838283054376956396867550279 + 3 :=
      hc139.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 1956920084965600793719595567403 * 397004898522807569352523754936489750584324504094213137717838283054376956396867550279 := by
      have hle : 3 ≤ Nat.choose 417 139 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 417 139 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 1956920084965600793719595567403 * 397004898522807569352523754936489750584324504094213137717838283054376956396867550279 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 139, 139, 139, 1242307037, 195514283135167, 397004898522807569352523754936489750584324504094213137717838283054376956396867550279] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_13 | exact prime_witness_16 | exact prime_witness_41 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
