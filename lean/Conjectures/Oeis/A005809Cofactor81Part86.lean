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

private theorem prime_witness_0 : Nat.Prime 688867 := by
  apply lucas_of_factor_list (2 : ZMod 688867) (l := [2, 3, 29, 37, 107])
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

private theorem prime_witness_1 : Nat.Prime 33427 := by
  apply lucas_of_factor_list (2 : ZMod 33427) (l := [2, 3, 3, 3, 619])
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

private theorem prime_witness_2 : Nat.Prime 8156189 := by
  apply lucas_of_factor_list (2 : ZMod 8156189) (l := [2, 2, 61, 33427])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_1 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_3 : Nat.Prime 56477 := by
  apply lucas_of_factor_list (2 : ZMod 56477) (l := [2, 2, 7, 2017])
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

private theorem prime_witness_4 : Nat.Prime 3433004935439 := by
  apply lucas_of_factor_list (14 : ZMod 3433004935439) (l := [2, 13, 37, 179, 353, 56477])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_3 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_5 : Nat.Prime 30258505500959346001 := by
  apply lucas_of_factor_list (7 : ZMod 30258505500959346001) (l := [2, 2, 2, 2, 3, 5, 5, 5, 13, 113, 3433004935439])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_6 : Nat.Prime 181551033005756076007 := by
  apply lucas_of_factor_list (3 : ZMod 181551033005756076007) (l := [2, 3, 30258505500959346001])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_5 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_7 : Nat.Prime 81703 := by
  apply lucas_of_factor_list (3 : ZMod 81703) (l := [2, 3, 3, 3, 17, 89])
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

private theorem prime_witness_8 : Nat.Prime 4248557 := by
  apply lucas_of_factor_list (2 : ZMod 4248557) (l := [2, 2, 13, 81703])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_9 : Nat.Prime 12569 := by
  apply lucas_of_factor_list (3 : ZMod 12569) (l := [2, 2, 2, 1571])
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

private theorem prime_witness_10 : Nat.Prime 10935031 := by
  apply lucas_of_factor_list (3 : ZMod 10935031) (l := [2, 3, 5, 29, 12569])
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

private theorem prime_witness_11 : Nat.Prime 5791 := by
  apply lucas_of_factor_list (6 : ZMod 5791) (l := [2, 3, 5, 193])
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

private theorem prime_witness_12 : Nat.Prime 127403 := by
  apply lucas_of_factor_list (2 : ZMod 127403) (l := [2, 11, 5791])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_11 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_13 : Nat.Prime 1286005883 := by
  apply lucas_of_factor_list (2 : ZMod 1286005883) (l := [2, 7, 7, 103, 127403])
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

private theorem prime_witness_14 : Nat.Prime 716944717540324452849133 := by
  apply lucas_of_factor_list (2 : ZMod 716944717540324452849133) (l := [2, 2, 3, 4248557, 10935031, 1286005883])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_8 | exact prime_witness_10 | exact prime_witness_13 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_15 : Nat.Prime 5014311354477029223226836203 := by
  apply lucas_of_factor_list (2 : ZMod 5014311354477029223226836203) (l := [2, 13, 269, 716944717540324452849133])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_16 : Nat.Prime 81837558732753248192694052535444872686001282073135145408853169 := by
  apply lucas_of_factor_list (3 : ZMod 81837558732753248192694052535444872686001282073135145408853169) (l := [2, 2, 2, 2, 688867, 8156189, 181551033005756076007, 5014311354477029223226836203])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_0 | exact prime_witness_2 | exact prime_witness_6 | exact prime_witness_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_17 : Nat.Prime 14479 := by
  apply lucas_of_factor_list (3 : ZMod 14479) (l := [2, 3, 19, 127])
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

private theorem prime_witness_18 : Nat.Prime 57917 := by
  apply lucas_of_factor_list (2 : ZMod 57917) (l := [2, 2, 14479])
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

private theorem prime_witness_19 : Nat.Prime 63013697 := by
  apply lucas_of_factor_list (3 : ZMod 63013697) (l := [2, 2, 2, 2, 2, 2, 17, 57917])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_20 : Nat.Prime 7703 := by
  apply lucas_of_factor_list (5 : ZMod 7703) (l := [2, 3851])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_21 : Nat.Prime 128403648713 := by
  apply lucas_of_factor_list (3 : ZMod 128403648713) (l := [2, 2, 2, 563, 3701, 7703])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_20 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_22 : Nat.Prime 4177 := by
  apply lucas_of_factor_list (5 : ZMod 4177) (l := [2, 2, 2, 2, 3, 3, 29])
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

private theorem prime_witness_23 : Nat.Prime 142019 := by
  apply lucas_of_factor_list (2 : ZMod 142019) (l := [2, 17, 4177])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_22 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_24 : Nat.Prime 22709 := by
  apply lucas_of_factor_list (2 : ZMod 22709) (l := [2, 2, 7, 811])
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

private theorem prime_witness_25 : Nat.Prime 37787777 := by
  apply lucas_of_factor_list (3 : ZMod 37787777) (l := [2, 2, 2, 2, 2, 2, 2, 13, 22709])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_24 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_26 : Nat.Prime 529028879 := by
  apply lucas_of_factor_list (7 : ZMod 529028879) (l := [2, 7, 37787777])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_25 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_27 : Nat.Prime 1352378742600619 := by
  apply lucas_of_factor_list (3 : ZMod 1352378742600619) (l := [2, 3, 3, 142019, 529028879])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_23 | exact prime_witness_26 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_28 : Nat.Prime 8706614344862785123 := by
  apply lucas_of_factor_list (2 : ZMod 8706614344862785123) (l := [2, 3, 29, 37, 1352378742600619])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_27 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_29 : Nat.Prime 9463 := by
  apply lucas_of_factor_list (3 : ZMod 9463) (l := [2, 3, 19, 83])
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

private theorem prime_witness_30 : Nat.Prime 113557 := by
  apply lucas_of_factor_list (5 : ZMod 113557) (l := [2, 2, 3, 9463])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_29 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_31 : Nat.Prime 67091617 := by
  apply lucas_of_factor_list (5 : ZMod 67091617) (l := [2, 2, 2, 2, 2, 3, 3, 29, 29, 277])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_32 : Nat.Prime 3783881769193 := by
  apply lucas_of_factor_list (5 : ZMod 3783881769193) (l := [2, 2, 2, 3, 3, 7, 31, 163, 733, 2027])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_33 : Nat.Prime 627016528209533587869345294751 := by
  apply lucas_of_factor_list (6 : ZMod 627016528209533587869345294751) (l := [2, 3, 5, 5, 5, 29, 113557, 67091617, 3783881769193])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_30 | exact prime_witness_31 | exact prime_witness_32 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor81Part86 : ∀ m q : ℕ, (m = 81 ∨ m = 86) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 81 hq h5
    rw [mul_comm q 81] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (81 * q)) (81 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨81 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 81) 81) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 243 0 = 1 := Nat.choose_zero_right 243
    have hc1 : Nat.choose 243 1 = 243 := by
      have h := Nat.choose_succ_right_eq 243 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((243 - 0 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 243 2 = 29403 := by
      have h := Nat.choose_succ_right_eq 243 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((243 - 1 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 243 3 = 2362041 := by
      have h := Nat.choose_succ_right_eq 243 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((243 - 2 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 243 4 = 141722460 := by
      have h := Nat.choose_succ_right_eq 243 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((243 - 3 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 243 5 = 6774333588 := by
      have h := Nat.choose_succ_right_eq 243 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((243 - 4 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 243 6 = 268715232324 := by
      have h := Nat.choose_succ_right_eq 243 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((243 - 5 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 243 7 = 9097930008684 := by
      have h := Nat.choose_succ_right_eq 243 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((243 - 6 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 243 8 = 268388935256178 := by
      have h := Nat.choose_succ_right_eq 243 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((243 - 7 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 243 9 = 7007933309466870 := by
      have h := Nat.choose_succ_right_eq 243 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((243 - 8 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 243 10 = 163985639441524758 := by
      have h := Nat.choose_succ_right_eq 243 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((243 - 9 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 243 11 = 3473513999079569874 := by
      have h := Nat.choose_succ_right_eq 243 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((243 - 10 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 243 12 = 67154603982205017564 := by
      have h := Nat.choose_succ_right_eq 243 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((243 - 11 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 243 13 = 1193285655376104542868 := by
      have h := Nat.choose_succ_right_eq 243 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((243 - 12 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 243 14 = 19603978624036003204260 := by
      have h := Nat.choose_succ_right_eq 243 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((243 - 13 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 243 15 = 299287406993616315585036 := by
      have h := Nat.choose_succ_right_eq 243 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((243 - 14 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 243 16 = 4264845549659032497086763 := by
      have h := Nat.choose_succ_right_eq 243 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((243 - 15 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 243 17 = 56948231751329433931687953 := by
      have h := Nat.choose_succ_right_eq 243 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((243 - 16 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 243 18 = 715016687544469559364526521 := by
      have h := Nat.choose_succ_right_eq 243 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((243 - 17 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 243 19 = 8467302878816086887211498275 := by
      have h := Nat.choose_succ_right_eq 243 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((243 - 18 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 243 20 = 94833792242740173136768780680 := by
      have h := Nat.choose_succ_right_eq 243 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((243 - 19 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 243 21 = 1007044555720526600452354194840 := by
      have h := Nat.choose_succ_right_eq 243 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((243 - 20 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 243 22 = 10161995062270768422746483238840 := by
      have h := Nat.choose_succ_right_eq 243 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((243 - 21 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 243 23 = 97643517772253905279433599816680 := by
      have h := Nat.choose_succ_right_eq 243 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((243 - 22 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 243 24 = 895065579578994131728141331652900 := by
      have h := Nat.choose_succ_right_eq 243 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((243 - 23 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 243 25 = 7840774477111988593938518065279404 := by
      have h := Nat.choose_succ_right_eq 243 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((243 - 24 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 243 26 = 65741878308092827441484497624265772 := by
      have h := Nat.choose_succ_right_eq 243 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((243 - 25 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 243 27 = 528369910846523835363042073498728612 := by
      have h := Nat.choose_succ_right_eq 243 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((243 - 26 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 243 28 = 4075996455101755301372038852704477864 := by
      have h := Nat.choose_succ_right_eq 243 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((243 - 27 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 243 29 = 30218594408513013441206494942464232440 := by
      have h := Nat.choose_succ_right_eq 243 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((243 - 28 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 243 30 = 215559306780726162547272997256244858072 := by
      have h := Nat.choose_succ_right_eq 243 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((243 - 29 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 243 31 = 1481101043364344278147391884373553379656 := by
      have h := Nat.choose_succ_right_eq 243 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((243 - 30 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 243 32 = 9812294412288780842726471233974791140221 := by
      have h := Nat.choose_succ_right_eq 243 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((243 - 31 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 243 33 = 62739215787664629024705619102081240320807 := by
      have h := Nat.choose_succ_right_eq 243 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((243 - 32 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 243 34 = 387506921041458002799652353277560601981455 := by
      have h := Nat.choose_succ_right_eq 243 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((243 - 33 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 243 35 = 2313969899933277788146495481000290451832117 := by
      have h := Nat.choose_succ_right_eq 243 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((243 - 34 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 243 36 = 13369603866281160553735307223557233721696676 := by
      have h := Nat.choose_succ_right_eq 243 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((243 - 35 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 243 37 = 74797513522167573908735367439901280551113836 := by
      have h := Nat.choose_succ_right_eq 243 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((243 - 36 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 243 38 = 405481257514908426978933834016306941934985532 := by
      have h := Nat.choose_succ_right_eq 243 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((243 - 37 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 243 39 = 2131375840783493013607216307008792899914667540 := by
      have h := Nat.choose_succ_right_eq 243 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((243 - 38 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 243 40 = 10870016787995814369396803165744843789564804454 := by
      have h := Nat.choose_succ_right_eq 243 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((243 - 39 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 243 41 = 53819839218613422365550025430395202177601348882 := by
      have h := Nat.choose_succ_right_eq 243 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((243 - 40 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 243 42 = 258847798146664555186692979450948353330368392242 := by
      have h := Nat.choose_succ_right_eq 243 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((243 - 41 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 243 43 = 1209962963429757571919192764410246953939628996294 := by
      have h := Nat.choose_succ_right_eq 243 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((243 - 42 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 243 44 = 5499831651953443508723603474592031608816495437700 := by
      have h := Nat.choose_succ_right_eq 243 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((243 - 43 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 243 45 = 24321477749749672405244379809862539781210724268940 := by
      have h := Nat.choose_succ_right_eq 243 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((243 - 44 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 243 46 = 104688099879357285570399721790277888623472247940220 := by
      have h := Nat.choose_succ_right_eq 243 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((243 - 45 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 243 47 = 438799056941135856539760536014569022528170911579220 := by
      have h := Nat.choose_succ_right_eq 243 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((243 - 46 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 243 48 = 1791762815842971414204022188726156841990031222281815 := by
      have h := Nat.choose_succ_right_eq 243 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((243 - 47 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 243 49 = 7130484675293457668771108710236746616082777313162325 := by
      have h := Nat.choose_succ_right_eq 243 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((243 - 48 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 243 50 = 27666280540138615754831901795718576870401175975069821 := by
      have h := Nat.choose_succ_right_eq 243 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((243 - 49 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 243 51 = 104697885181308879229069746011248732078184842415460303 := by
      have h := Nat.choose_succ_right_eq 243 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((243 - 50 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 243 52 = 386576806823294323307334446810764549211759418149391888 := by
      have h := Nat.choose_succ_right_eq 243 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((243 - 51 : ℕ) = 192) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 243 53 = 1393135284966966334937752440393509979234831110689317936 := by
      have h := Nat.choose_succ_right_eq 243 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((243 - 52 : ℕ) = 191) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 243 54 = 4901772298957844511818017845829016593604035389462414960 := by
      have h := Nat.choose_succ_right_eq 243 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((243 - 53 : ℕ) = 190) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 243 55 = 16844272081873320231520097688394257021657503429243571408 := by
      have h := Nat.choose_succ_right_eq 243 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((243 - 54 : ℕ) = 189) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 243 56 = 56548627703431860777246042239609291429850190083889132584 := by
      have h := Nat.choose_succ_right_eq 243 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((243 - 55 : ℕ) = 188) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 243 57 = 185519182114767683602544033312402412234771676240127505144 := by
      have h := Nat.choose_succ_right_eq 243 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((243 - 56 : ℕ) = 187) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 243 58 = 594940825402530847415055003381152563373578134149374413048 := by
      have h := Nat.choose_succ_right_eq 243 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((243 - 57 : ℕ) = 186) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 243 59 = 1865492418635054352064155519076495325832406013858207905320 := by
      have h := Nat.choose_succ_right_eq 243 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((243 - 58 : ℕ) = 185) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 243 60 = 5720843417147500012996743591834585665886045109165170909648 := by
      have h := Nat.choose_succ_right_eq 243 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((243 - 59 : ℕ) = 184) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 243 61 = 17162530251442500038990230775503756997658135327495512728944 := by
      have h := Nat.choose_succ_right_eq 243 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((243 - 60 : ℕ) = 183) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 243 62 = 50380330738105403340261645179704576993125494025873924462384 := by
      have h := Nat.choose_succ_right_eq 243 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((243 - 61 : ℕ) = 182) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 243 63 = 144743489898366317533132663135341721202471657439415560757008 := by
      have h := Nat.choose_succ_right_eq 243 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((243 - 62 : ℕ) = 181) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 243 64 = 407091065339155268061935615068148590881951536548356264629085 := by
      have h := Nat.choose_succ_right_eq 243 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((243 - 63 : ℕ) = 180) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 243 65 = 1121066164549366045893638078418439965659528077571627251824711 := by
      have h := Nat.choose_succ_right_eq 243 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((243 - 64 : ℕ) = 179) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 243 66 = 3023481474087684184379811787249732028596909057693176527648463 := by
      have h := Nat.choose_succ_right_eq 243 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((243 - 65 : ℕ) = 178) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 243 67 = 7987406282291344785600398303629889090472431391219287244683253 := by
      have h := Nat.choose_succ_right_eq 243 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((243 - 66 : ℕ) = 177) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 243 68 = 20673286848283480621553972079983242351810998894920508162709596 := by
      have h := Nat.choose_succ_right_eq 243 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((243 - 67 : ℕ) = 176) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 243 69 = 52432249252892885634376016144885034950245287052334622151799700 := by
      have h := Nat.choose_succ_right_eq 243 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((243 - 68 : ℕ) = 175) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 243 70 = 130331591000048030005448954417285658304895427815803203634473540 := by
      have h := Nat.choose_succ_right_eq 243 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((243 - 69 : ℕ) = 174) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 243 71 = 317568524549412805506234776256203082911928295945548651109351020 := by
      have h := Nat.choose_succ_right_eq 243 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((243 - 70 : ℕ) = 173) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 243 72 = 758635919756930590931560854389818475845162040314366222094560770 := by
      have h := Nat.choose_succ_right_eq 243 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((243 - 71 : ℕ) = 172) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 243 73 = 1777078661348426452730094604118615881774283683476118136687258790 := by
      have h := Nat.choose_succ_right_eq 243 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((243 - 72 : ℕ) = 171) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 243 74 = 4082478005800439148163730847299522971643624678255947070768026950 := by
      have h := Nat.choose_succ_right_eq 243 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((243 - 73 : ℕ) = 170) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 243 75 = 9199183773070322880528940175914925096103634275003400732797287394 := by
      have h := Nat.choose_succ_right_eq 243 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((243 - 74 : ℕ) = 169) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 243 76 = 20335037814155450578011341441496150212439612607902254251446635292 := by
      have h := Nat.choose_succ_right_eq 243 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((243 - 75 : ℕ) = 168) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 243 77 = 44103263830700782422440182087400741369836562409346447532358286932 := by
      have h := Nat.choose_succ_right_eq 243 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((243 - 76 : ℕ) = 167) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 243 78 = 93860792255081152334936797775750295735806017435275772953480456804 := by
      have h := Nat.choose_succ_right_eq 243 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((243 - 77 : ℕ) = 166) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 243 79 = 196038363570739115636260400417706313878582188314183576421826270540 := by
      have h := Nat.choose_succ_right_eq 243 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((243 - 78 : ℕ) = 165) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 243 80 = 401878645320015187054333820856297943451093486044076331664743854607 := by
      have h := Nat.choose_succ_right_eq 243 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((243 - 79 : ℕ) = 164) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 243 81 = 808718755397067598640202627155266231883064669446721506930287016061 := by
      have h := Nat.choose_succ_right_eq 243 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((243 - 80 : ℕ) = 163) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 243 81 = 9882 * 81837558732753248192694052535444872686001282073135145408853169 + 3 :=
      hc81.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 9882 * 81837558732753248192694052535444872686001282073135145408853169 := by
      have hle : 3 ≤ Nat.choose 243 81 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 243 81 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 9882 * 81837558732753248192694052535444872686001282073135145408853169 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [2, 3, 3, 3, 3, 61, 81837558732753248192694052535444872686001282073135145408853169] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_16 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 86 hq h5
    rw [mul_comm q 86] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (86 * q)) (86 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨86 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 86) 86) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 258 0 = 1 := Nat.choose_zero_right 258
    have hc1 : Nat.choose 258 1 = 258 := by
      have h := Nat.choose_succ_right_eq 258 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((258 - 0 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 258 2 = 33153 := by
      have h := Nat.choose_succ_right_eq 258 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((258 - 1 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 258 3 = 2829056 := by
      have h := Nat.choose_succ_right_eq 258 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((258 - 2 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 258 4 = 180352320 := by
      have h := Nat.choose_succ_right_eq 258 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((258 - 3 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 258 5 = 9161897856 := by
      have h := Nat.choose_succ_right_eq 258 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((258 - 4 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 258 6 = 386326692928 := by
      have h := Nat.choose_succ_right_eq 258 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((258 - 5 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 258 7 = 13907760945408 := by
      have h := Nat.choose_succ_right_eq 258 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((258 - 6 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 258 8 = 436355999662176 := by
      have h := Nat.choose_succ_right_eq 258 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((258 - 7 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 258 9 = 12120999990616000 := by
      have h := Nat.choose_succ_right_eq 258 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((258 - 8 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 258 10 = 301812899766338400 := by
      have h := Nat.choose_succ_right_eq 258 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((258 - 9 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 258 11 = 6804509012913811200 := by
      have h := Nat.choose_succ_right_eq 258 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((258 - 10 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 258 12 = 140059477182475947200 := by
      have h := Nat.choose_succ_right_eq 258 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((258 - 11 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 258 13 = 2650356260529929462400 := by
      have h := Nat.choose_succ_right_eq 258 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((258 - 12 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 258 14 = 46381234559273765592000 := by
      have h := Nat.choose_succ_right_eq 258 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((258 - 13 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 258 15 = 754468082164186586963200 := by
      have h := Nat.choose_succ_right_eq 258 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((258 - 14 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 258 16 = 11458483997868583789503600 := by
      have h := Nat.choose_succ_right_eq 258 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((258 - 15 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 258 17 = 163114889852011604532933600 := by
      have h := Nat.choose_succ_right_eq 258 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((258 - 16 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 258 18 = 2183927136351933149579833200 := by
      have h := Nat.choose_succ_right_eq 258 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((258 - 17 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 258 19 = 27586448038129681889429472000 := by
      have h := Nat.choose_succ_right_eq 258 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((258 - 18 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 258 20 = 329658054055649698578682190400 := by
      have h := Nat.choose_succ_right_eq 258 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((258 - 19 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 258 21 = 3736124612630696583891731491200 := by
      have h := Nat.choose_succ_right_eq 258 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((258 - 20 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 258 22 = 40248251508794322290106380155200 := by
      have h := Nat.choose_succ_right_eq 258 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((258 - 21 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 258 23 = 412982058959802611324569813766400 := by
      have h := Nat.choose_succ_right_eq 258 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((258 - 22 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 258 24 = 4043782660648067235886412759796000 := by
      have h := Nat.choose_succ_right_eq 258 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((258 - 23 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 258 25 = 37849805703665909327896823431690560 := by
      have h := Nat.choose_succ_right_eq 258 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((258 - 24 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 258 26 = 339192489575159879746152302291688480 := by
      have h := Nat.choose_succ_right_eq 258 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((258 - 25 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 258 27 = 2914542873386558966707679041913767680 := by
      have h := Nat.choose_succ_right_eq 258 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((258 - 26 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 258 28 = 24044978705439111475338352095788583360 := by
      have h := Nat.choose_succ_right_eq 258 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((258 - 27 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 258 29 = 190701555250034332390614516621771523200 := by
      have h := Nat.choose_succ_right_eq 258 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((258 - 28 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 258 30 = 1455688538408595403915024143546189293760 := by
      have h := Nat.choose_succ_right_eq 258 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((258 - 29 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 258 31 = 10706354411521282325568564668662295450880 := by
      have h := Nat.choose_succ_right_eq 258 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((258 - 30 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 258 32 = 75948201606729096497002005618323158354680 := by
      have h := Nat.choose_succ_right_eq 258 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((258 - 31 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 258 33 = 520130107973356842676437977870940417822960 := by
      have h := Nat.choose_succ_right_eq 258 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((258 - 32 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 258 34 = 3442037479235449694182310147675341000299000 := by
      have h := Nat.choose_succ_right_eq 258 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((258 - 33 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 258 35 = 22029039867106878042766784945122182401913600 := by
      have h := Nat.choose_succ_right_eq 258 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((258 - 34 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 258 36 = 136457663621245383431583140076729074322964800 := by
      have h := Nat.choose_succ_right_eq 258 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((258 - 35 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 258 37 = 818745981727472300589498840460374445937788800 := by
      have h := Nat.choose_succ_right_eq 258 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((258 - 36 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 258 38 = 4761654262151878379744190624782704014532929600 := by
      have h := Nat.choose_succ_right_eq 258 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((258 - 37 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 258 39 = 26860613786497775475480049678261407261467808000 := by
      have h := Nat.choose_succ_right_eq 258 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((258 - 38 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 258 40 = 147061860481075320728253271988481204756536248800 := by
      have h := Nat.choose_succ_right_eq 258 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((258 - 39 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 258 41 = 781938672801815119969736909597290308217680542400 := by
      have h := Nat.choose_succ_right_eq 258 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((258 - 40 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 258 42 = 4040016476142711453176974032919333259124682802400 := by
      have h := Nat.choose_succ_right_eq 258 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((258 - 41 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 258 43 = 20294036252251759857819218397920371720254220588800 := by
      have h := Nat.choose_succ_right_eq 258 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((258 - 42 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 258 44 = 99164040778048372032525726262565452723969486968000 := by
      have h := Nat.choose_succ_right_eq 258 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((258 - 43 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 258 45 = 471580105033385591443566787115311264065099338025600 := by
      have h := Nat.choose_succ_right_eq 258 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((258 - 44 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 258 46 = 2183620921132850673423472296860028244475351282596800 := by
      have h := Nat.choose_succ_right_eq 258 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((258 - 45 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 258 47 = 9849524154897113675867577168815446549548393019372800 := by
      have h := Nat.choose_succ_right_eq 258 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((258 - 46 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 258 48 = 43296866597568562200167891304584567124056477647659600 := by
      have h := Nat.choose_succ_right_eq 258 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((258 - 47 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 258 49 = 185557999703865266572148105591076716245956332775684000 := by
      have h := Nat.choose_succ_right_eq 258 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((258 - 48 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 258 50 = 775632438762156814271579081370700673908097471002359120 := by
      have h := Nat.choose_succ_right_eq 258 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((258 - 49 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 258 51 = 3163363671814286615068400959315798826919299489578248960 := by
      have h := Nat.choose_succ_right_eq 258 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((258 - 50 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 258 52 = 12592620770491487102291519203430199176390288352744183360 := by
      have h := Nat.choose_succ_right_eq 258 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((258 - 51 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 258 53 = 48944903372098987605133074639747566610120743408779278720 := by
      have h := Nat.choose_succ_right_eq 258 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((258 - 52 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 258 54 = 185809355394079489982449635206449095464347266644439854400 := by
      have h := Nat.choose_succ_right_eq 258 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((258 - 53 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 258 55 = 689183790916222108298540465129374826813215316281195096320 := by
      have h := Nat.choose_succ_right_eq 258 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((258 - 54 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 258 56 = 2498291242071305142582209186093983747197905521519332224160 := by
      have h := Nat.choose_succ_right_eq 258 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((258 - 55 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 258 57 = 8853593524533397171958004484052363454982051146436931741760 := by
      have h := Nat.choose_succ_right_eq 258 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((258 - 56 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 258 58 = 30682281007434703992475153470595259559506763455755573794720 := by
      have h := Nat.choose_succ_right_eq 258 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((258 - 57 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 258 59 = 104007732228592216923644588035916134100022926968662962016000 := by
      have h := Nat.choose_succ_right_eq 258 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((258 - 58 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 258 60 = 344958978558164186130087883652455178098409374446065490686400 := by
      have h := Nat.choose_succ_right_eq 258 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((258 - 59 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 258 61 = 1119702914008467358258318048576821725630902559677392904195200 := by
      have h := Nat.choose_succ_right_eq 258 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((258 - 60 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 258 62 = 3557765710639807573820784767252159354020771036394296808491200 := by
      have h := Nat.choose_succ_right_eq 258 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((258 - 61 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 258 63 = 11068604433101623562997997053673384656953509891004478959750400 := by
      have h := Nat.choose_succ_right_eq 258 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((258 - 62 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 258 64 = 33724654132106509293509522272911093876655225449154271830489500 := by
      have h := Nat.choose_succ_right_eq 258 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((258 - 63 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 258 65 = 100655121563517889276013035706842341724170980571321980540230200 := by
      have h := Nat.choose_succ_right_eq 258 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((258 - 64 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 258 66 = 294339976693317464095007816536675332617651503791896094610067100 := by
      have h := Nat.choose_succ_right_eq 258 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((258 - 65 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 258 67 = 843481724255476912033455235448383042725210279523045524852729600 := by
      have h := Nat.choose_succ_right_eq 258 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((258 - 66 : ℕ) = 192) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 258 68 = 2369191313717589561741028676038840605301693579248554341865755200 := by
      have h := Nat.choose_succ_right_eq 258 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((258 - 67 : ℕ) = 191) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 258 69 = 6523860139222348068562252876048981376917706957351091666007152000 := by
      have h := Nat.choose_succ_right_eq 258 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((258 - 68 : ℕ) = 190) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 258 70 = 17614422375900339785118082765332249717677808784847947498219310400 := by
      have h := Nat.choose_succ_right_eq 258 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((258 - 69 : ℕ) = 189) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 258 71 = 46641005727736110980312669857499478125682085233118508868524371200 := by
      have h := Nat.choose_succ_right_eq 258 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((258 - 70 : ℕ) = 188) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 258 72 = 121137056542870177129423184213227811243090971369349460533528575200 := by
      have h := Nat.choose_succ_right_eq 258 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((258 - 71 : ℕ) = 187) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 258 73 = 308650582424299355425653592652881820427601653078068488482689246400 := by
      have h := Nat.choose_succ_right_eq 258 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((258 - 72 : ℕ) = 186) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 258 74 = 771626456060748388564133981632204551069004132695171221206723116000 := by
      have h := Nat.choose_succ_right_eq 258 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((258 - 73 : ℕ) = 185) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 258 75 = 1893056905535702713277342034937675165289290138878820062693827377920 := by
      have h := Nat.choose_succ_right_eq 258 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((258 - 74 : ℕ) = 184) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 258 76 = 4558281759382021006970442005178875726946580202826632519381189607360 := by
      have h := Nat.choose_succ_right_eq 258 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((258 - 75 : ℕ) = 183) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 258 77 = 10774120522175686016475590194059160809146462297590222318537357253760 := by
      have h := Nat.choose_succ_right_eq 258 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((258 - 76 : ℕ) = 182) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 258 78 = 25001484801458963704898484937496257775070636870049105636605918755520 := by
      have h := Nat.choose_succ_right_eq 258 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((258 - 77 : ℕ) = 181) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 258 79 = 56965408408387512239009206186700334171047020716567582463152726278400 := by
      have h := Nat.choose_succ_right_eq 258 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((258 - 78 : ℕ) = 180) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 258 80 = 127460101313767058634783098842741997707717708853319965761304225047920 := by
      have h := Nat.choose_succ_right_eq 258 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((258 - 79 : ℕ) = 179) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 258 81 = 280097506590747363419646809802568834468811755257913011179162371092960 := by
      have h := Nat.choose_succ_right_eq 258 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((258 - 80 : ℕ) = 178) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 258 82 = 604600715445881503966798601647008337816825374154275646081850483944560 := by
      have h := Nat.choose_succ_right_eq 258 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((258 - 81 : ℕ) = 177) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 258 83 = 1282044890584037887929597034817752619948930913869307394101273315352320 := by
      have h := Nat.choose_succ_right_eq 258 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((258 - 82 : ℕ) = 176) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 258 84 = 2670926855383412266519993822536984624893606070561057071044319406984000 := by
      have h := Nat.choose_succ_right_eq 258 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((258 - 83 : ℕ) = 175) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 258 85 = 5467544386314279227935046177899239114488087720913222710137783256649600 := by
      have h := Nat.choose_succ_right_eq 258 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((258 - 84 : ℕ) = 174) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 258 86 = 10998664870143840772473988241588004265191153206023110800626005853492800 := by
      have h := Nat.choose_succ_right_eq 258 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((258 - 85 : ℕ) = 173) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 258 86 = 17541267853896757221158594563584413264547 * 627016528209533587869345294751 + 3 :=
      hc86.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 17541267853896757221158594563584413264547 * 627016528209533587869345294751 := by
      have hle : 3 ≤ Nat.choose 258 86 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 258 86 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 17541267853896757221158594563584413264547 * 627016528209533587869345294751 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 83, 63013697, 128403648713, 8706614344862785123, 627016528209533587869345294751] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_19 | exact prime_witness_21 | exact prime_witness_28 | exact prime_witness_33 | norm_num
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
