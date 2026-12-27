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

private theorem prime_witness_0 : Nat.Prime 5923 := by
  apply lucas_of_factor_list (2 : ZMod 5923) (l := [2, 3, 3, 7, 47])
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

private theorem prime_witness_1 : Nat.Prime 1220682917 := by
  apply lucas_of_factor_list (2 : ZMod 1220682917) (l := [2, 2, 67, 769, 5923])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_0 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_2 : Nat.Prime 8599 := by
  apply lucas_of_factor_list (3 : ZMod 8599) (l := [2, 3, 1433])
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

private theorem prime_witness_3 : Nat.Prime 1555907 := by
  apply lucas_of_factor_list (2 : ZMod 1555907) (l := [2, 11, 197, 359])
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

private theorem prime_witness_4 : Nat.Prime 16661 := by
  apply lucas_of_factor_list (10 : ZMod 16661) (l := [2, 2, 5, 7, 7, 17])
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

private theorem prime_witness_5 : Nat.Prime 20753 := by
  apply lucas_of_factor_list (3 : ZMod 20753) (l := [2, 2, 2, 2, 1297])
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

private theorem prime_witness_6 : Nat.Prime 41507 := by
  apply lucas_of_factor_list (2 : ZMod 41507) (l := [2, 20753])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_5 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_7 : Nat.Prime 23512636319 := by
  apply lucas_of_factor_list (7 : ZMod 23512636319) (l := [2, 17, 16661, 41507])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_4 | exact prime_witness_6 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_8 : Nat.Prime 9437439158530958324011 := by
  apply lucas_of_factor_list (17 : ZMod 9437439158530958324011) (l := [2, 3, 5, 8599, 1555907, 23512636319])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_2 | exact prime_witness_3 | exact prime_witness_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_9 : Nat.Prime 8623 := by
  apply lucas_of_factor_list (3 : ZMod 8623) (l := [2, 3, 3, 479])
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

private theorem prime_witness_10 : Nat.Prime 5417 := by
  apply lucas_of_factor_list (3 : ZMod 5417) (l := [2, 2, 2, 677])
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

private theorem prime_witness_11 : Nat.Prime 45957829 := by
  apply lucas_of_factor_list (2 : ZMod 45957829) (l := [2, 2, 3, 7, 101, 5417])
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

private theorem prime_witness_12 : Nat.Prime 285937243 := by
  apply lucas_of_factor_list (2 : ZMod 285937243) (l := [2, 3, 23, 31, 89, 751])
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

private theorem prime_witness_13 : Nat.Prime 470101747 := by
  apply lucas_of_factor_list (3 : ZMod 470101747) (l := [2, 3, 61, 379, 3389])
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

private theorem prime_witness_14 : Nat.Prime 92369 := by
  apply lucas_of_factor_list (3 : ZMod 92369) (l := [2, 2, 2, 2, 23, 251])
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

private theorem prime_witness_15 : Nat.Prime 14036577979 := by
  apply lucas_of_factor_list (2 : ZMod 14036577979) (l := [2, 3, 19, 31, 43, 92369])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_16 : Nat.Prime 111225543814629961564977659919179391448211857 := by
  apply lucas_of_factor_list (5 : ZMod 111225543814629961564977659919179391448211857) (l := [2, 2, 2, 2, 3, 3, 1033, 8623, 45957829, 285937243, 470101747, 14036577979])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_9 | exact prime_witness_11 | exact prime_witness_12 | exact prime_witness_13 | exact prime_witness_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_17 : Nat.Prime 314905290787526886265314930351346976719592738318846963908673399528101 := by
  apply lucas_of_factor_list (2 : ZMod 314905290787526886265314930351346976719592738318846963908673399528101) (l := [2, 2, 3, 5, 5, 9437439158530958324011, 111225543814629961564977659919179391448211857])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_8 | exact prime_witness_16 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_18 : Nat.Prime 103393 := by
  apply lucas_of_factor_list (5 : ZMod 103393) (l := [2, 2, 2, 2, 2, 3, 3, 359])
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

private theorem prime_witness_19 : Nat.Prime 76362859 := by
  apply lucas_of_factor_list (2 : ZMod 76362859) (l := [2, 3, 3, 3, 11, 11, 13, 29, 31])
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

private theorem prime_witness_20 : Nat.Prime 135376229160919 := by
  apply lucas_of_factor_list (3 : ZMod 135376229160919) (l := [2, 3, 3, 149, 661, 76362859])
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

private theorem prime_witness_21 : Nat.Prime 325081 := by
  apply lucas_of_factor_list (19 : ZMod 325081) (l := [2, 2, 2, 3, 3, 3, 5, 7, 43])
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

private theorem prime_witness_22 : Nat.Prime 47061326209 := by
  apply lucas_of_factor_list (19 : ZMod 47061326209) (l := [2, 2, 2, 2, 2, 2, 2, 3, 13, 29, 325081])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_21 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_23 : Nat.Prime 527180976193219 := by
  apply lucas_of_factor_list (14 : ZMod 527180976193219) (l := [2, 3, 1867, 47061326209])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_22 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_24 : Nat.Prime 617161 := by
  apply lucas_of_factor_list (17 : ZMod 617161) (l := [2, 2, 2, 3, 5, 37, 139])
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

private theorem prime_witness_25 : Nat.Prime 6011 := by
  apply lucas_of_factor_list (2 : ZMod 6011) (l := [2, 5, 601])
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

private theorem prime_witness_26 : Nat.Prime 5049241 := by
  apply lucas_of_factor_list (11 : ZMod 5049241) (l := [2, 2, 2, 3, 5, 7, 6011])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_25 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_27 : Nat.Prime 2094082787866273 := by
  apply lucas_of_factor_list (5 : ZMod 2094082787866273) (l := [2, 2, 2, 2, 2, 3, 7, 617161, 5049241])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_24 | exact prime_witness_26 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_28 : Nat.Prime 7853107814254400760767 := by
  apply lucas_of_factor_list (5 : ZMod 7853107814254400760767) (l := [2, 11, 373, 457, 2094082787866273])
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

private theorem prime_witness_29 : Nat.Prime 189463 := by
  apply lucas_of_factor_list (3 : ZMod 189463) (l := [2, 3, 7, 13, 347])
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

private theorem prime_witness_30 : Nat.Prime 1894631 := by
  apply lucas_of_factor_list (7 : ZMod 1894631) (l := [2, 5, 189463])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_29 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_31 : Nat.Prime 20099819 := by
  apply lucas_of_factor_list (2 : ZMod 20099819) (l := [2, 109, 137, 673])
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

private theorem prime_witness_32 : Nat.Prime 740141 := by
  apply lucas_of_factor_list (3 : ZMod 740141) (l := [2, 2, 5, 23, 1609])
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

private theorem prime_witness_33 : Nat.Prime 26645077 := by
  apply lucas_of_factor_list (2 : ZMod 26645077) (l := [2, 2, 3, 3, 740141])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_32 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_34 : Nat.Prime 12703253620367 := by
  apply lucas_of_factor_list (5 : ZMod 12703253620367) (l := [2, 127, 1877, 26645077])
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

private theorem prime_witness_35 : Nat.Prime 6199893839510886109602407631409 := by
  apply lucas_of_factor_list (7 : ZMod 6199893839510886109602407631409) (l := [2, 2, 2, 2, 3, 3, 89, 1894631, 20099819, 12703253620367])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_30 | exact prime_witness_31 | exact prime_witness_34 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_36 : Nat.Prime 205340932522913779826449925127554604461794440314808970759316306423657 := by
  apply lucas_of_factor_list (3 : ZMod 205340932522913779826449925127554604461794440314808970759316306423657) (l := [2, 2, 2, 527180976193219, 7853107814254400760767, 6199893839510886109602407631409])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_23 | exact prime_witness_28 | exact prime_witness_35 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_37 : Nat.Prime 5748295363265737193858137459236192101046751709989133958638188101993790646410934309473439 := by
  apply lucas_of_factor_list (13 : ZMod 5748295363265737193858137459236192101046751709989133958638188101993790646410934309473439) (l := [2, 103393, 135376229160919, 205340932522913779826449925127554604461794440314808970759316306423657])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_18 | exact prime_witness_20 | exact prime_witness_36 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor103Part108 : ∀ m q : ℕ, (m = 103 ∨ m = 108) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 103 hq h5
    rw [mul_comm q 103] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (103 * q)) (103 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨103 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 103) 103) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 309 0 = 1 := Nat.choose_zero_right 309
    have hc1 : Nat.choose 309 1 = 309 := by
      have h := Nat.choose_succ_right_eq 309 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((309 - 0 : ℕ) = 309) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 309 2 = 47586 := by
      have h := Nat.choose_succ_right_eq 309 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((309 - 1 : ℕ) = 308) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 309 3 = 4869634 := by
      have h := Nat.choose_succ_right_eq 309 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((309 - 2 : ℕ) = 307) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 309 4 = 372527001 := by
      have h := Nat.choose_succ_right_eq 309 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((309 - 3 : ℕ) = 306) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 309 5 = 22724147061 := by
      have h := Nat.choose_succ_right_eq 309 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((309 - 4 : ℕ) = 305) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 309 6 = 1151356784424 := by
      have h := Nat.choose_succ_right_eq 309 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((309 - 5 : ℕ) = 304) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 309 7 = 49837300811496 := by
      have h := Nat.choose_succ_right_eq 309 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((309 - 6 : ℕ) = 303) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 309 8 = 1881358105633974 := by
      have h := Nat.choose_succ_right_eq 309 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((309 - 7 : ℕ) = 302) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 309 9 = 62920976643980686 := by
      have h := Nat.choose_succ_right_eq 309 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((309 - 8 : ℕ) = 301) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 309 10 = 1887629299319420580 := by
      have h := Nat.choose_succ_right_eq 309 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((309 - 9 : ℕ) = 300) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 309 11 = 51309196408773341220 := by
      have h := Nat.choose_succ_right_eq 309 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((309 - 10 : ℕ) = 299) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 309 12 = 1274178377484537973630 := by
      have h := Nat.choose_succ_right_eq 309 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((309 - 11 : ℕ) = 298) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 309 13 = 29110075239454444474470 := by
      have h := Nat.choose_succ_right_eq 309 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((309 - 12 : ℕ) = 297) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 309 14 = 615470162205608254603080 := by
      have h := Nat.choose_succ_right_eq 309 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((309 - 13 : ℕ) = 296) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 309 15 = 12104246523376962340527240 := by
      have h := Nat.choose_succ_right_eq 309 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((309 - 14 : ℕ) = 295) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 309 16 = 222415529867051683007188035 := by
      have h := Nat.choose_succ_right_eq 309 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((309 - 15 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 309 17 = 3833397073590949595359182015 := by
      have h := Nat.choose_succ_right_eq 309 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((309 - 16 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 309 18 = 62186219193808737880271174910 := by
      have h := Nat.choose_succ_right_eq 309 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((309 - 17 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 309 19 = 952431041336754880166258520990 := by
      have h := Nat.choose_succ_right_eq 309 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((309 - 18 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 309 20 = 13810250099382945762410748554355 := by
      have h := Nat.choose_succ_right_eq 309 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((309 - 19 : ℕ) = 290) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 309 21 = 190055346605793872635081253914695 := by
      have h := Nat.choose_succ_right_eq 309 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((309 - 20 : ℕ) = 289) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 309 22 = 2487997264657665241768336414883280 := by
      have h := Nat.choose_succ_right_eq 309 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((309 - 21 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 309 23 = 31045878911163040190761415263978320 := by
      have h := Nat.choose_succ_right_eq 309 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((309 - 22 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 309 24 = 369963390358026228939906865229074980 := by
      have h := Nat.choose_succ_right_eq 309 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((309 - 23 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 309 25 = 4217582650081499009914938263611454772 := by
      have h := Nat.choose_succ_right_eq 309 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((309 - 24 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 309 26 = 46068979716274835339070864110217429048 := by
      have h := Nat.choose_succ_right_eq 309 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((309 - 25 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 309 27 = 482871157766880681516927946044130830392 := by
      have h := Nat.choose_succ_right_eq 309 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((309 - 26 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 309 28 = 4863202374652155435277631456587317648948 := by
      have h := Nat.choose_succ_right_eq 309 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((309 - 27 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 309 29 = 47122754044043299217690153079346077908772 := by
      have h := Nat.choose_succ_right_eq 309 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((309 - 28 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 309 30 = 439812371077737459365108095407230060481872 := by
      have h := Nat.choose_succ_right_eq 309 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((309 - 29 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 309 31 = 3958311339699637134285972858665070544336848 := by
      have h := Nat.choose_succ_right_eq 309 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((309 - 30 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 309 32 = 34387829763640597604109389209652800353926367 := by
      have h := Nat.choose_succ_right_eq 309 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((309 - 31 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 309 33 = 288649358925104410192069721547691687819321323 := by
      have h := Nat.choose_succ_right_eq 309 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((309 - 32 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 309 34 = 2343153619509671094500330680798908995239196622 := by
      have h := Nat.choose_succ_right_eq 309 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((309 - 33 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 309 35 = 18410492724718844313931169634848570676879402030 := by
      have h := Nat.choose_succ_right_eq 309 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((309 - 34 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 309 36 = 140124305738137870611587235554125232374026559895 := by
      have h := Nat.choose_succ_right_eq 309 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((309 - 35 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 309 37 = 1033890147743557802080089602872329417246195968955 := by
      have h := Nat.choose_succ_right_eq 309 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((309 - 36 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 309 38 = 7400476847006519004362746631086147407656981672520 := by
      have h := Nat.choose_succ_right_eq 309 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((309 - 37 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 309 39 = 51423826295865811543136008641649896089103641878280 := by
      have h := Nat.choose_succ_right_eq 309 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((309 - 38 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 309 40 = 347110827497094227916168058331136798601449582678390 := by
      have h := Nat.choose_succ_right_eq 309 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((309 - 39 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 309 41 = 2277385673090691397791444090026238995702193603426510 := by
      have h := Nat.choose_succ_right_eq 309 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((309 - 40 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 309 42 = 14531889533054887966859690860167429782099711564721540 := by
      have h := Nat.choose_succ_right_eq 309 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((309 - 41 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 309 43 = 90232895472689653189570638596853575623735418320480260 := by
      have h := Nat.choose_succ_right_eq 309 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((309 - 42 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 309 44 = 545498868084896539736949769699160252634400483482903390 := by
      have h := Nat.choose_succ_right_eq 309 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((309 - 43 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 309 45 = 3212382223166612956228704199339499265513691736065986630 := by
      have h := Nat.choose_succ_right_eq 309 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((309 - 44 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 309 46 = 18436280585130126531399519752731039262948143876552618920 := by
      have h := Nat.choose_succ_right_eq 309 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((309 - 45 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 309 47 = 103164719018919644207618589254643900556497060415602952680 := by
      have h := Nat.choose_succ_right_eq 309 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((309 - 46 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 309 48 = 563107424644936391299918133014931290537546454768499450045 := by
      have h := Nat.choose_succ_right_eq 309 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((309 - 47 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 309 49 = 2999408935353640778148543524834634016944890299889354213505 := by
      have h := Nat.choose_succ_right_eq 309 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((309 - 48 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 309 50 = 15596926463838932046372426329140096888113429559424641910226 := by
      have h := Nat.choose_succ_right_eq 309 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((309 - 49 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 309 51 = 79207920669299674510008988612691864588654475605705534406834 := by
      have h := Nat.choose_succ_right_eq 309 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((309 - 50 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 309 52 = 392993144859217615838121520424509635843708744351385151480061 := by
      have h := Nat.choose_succ_right_eq 309 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((309 - 51 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 309 53 = 1905646004317338250384853410360358045506285798081244979818409 := by
      have h := Nat.choose_succ_right_eq 309 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((309 - 52 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 309 54 = 9034173650097010964787453204671327030548317857570346570990976 := by
      have h := Nat.choose_succ_right_eq 309 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((309 - 53 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 309 55 = 41885714195904323564014555767112516232542200976007970465503616 := by
      have h := Nat.choose_succ_right_eq 309 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((309 - 54 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 309 56 = 189981632245708896165351735086546055769030697284036151754248544 := by
      have h := Nat.choose_succ_right_eq 309 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((309 - 55 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 309 57 = 843251806283585100523403315384143019466048533558967480593418976 := by
      have h := Nat.choose_succ_right_eq 309 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((309 - 56 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 309 58 = 3663783710059714574687890266841448981128348800980341467405889344 := by
      have h := Nat.choose_succ_right_eq 309 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((309 - 57 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 309 59 = 15586605274999802682146787406393282953613822865187554378286071616 := by
      have h := Nat.choose_succ_right_eq 309 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((309 - 58 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 309 60 = 64944188645832511175611614193305345640057595271614809909525298400 := by
      have h := Nat.choose_succ_right_eq 309 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((309 - 59 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 309 61 = 265100048734627791520119539903820181383185921682493240450357365600 := by
      have h := Nat.choose_succ_right_eq 309 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((309 - 60 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 309 62 = 1060400194938511166080478159615280725532743686729972961801429462400 := by
      have h := Nat.choose_succ_right_eq 309 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((309 - 61 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 309 63 = 4157442034124004095585366752777370463596630009877830501031001225600 := by
      have h := Nat.choose_succ_right_eq 309 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((309 - 62 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 309 64 = 15980167818664140742406253455988017719449546600467910988337910960900 := by
      have h := Nat.choose_succ_right_eq 309 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((309 - 63 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 309 65 = 60232940239580222798300493795647143711771367955609818340658279775700 := by
      have h := Nat.choose_succ_right_eq 309 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((309 - 64 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 309 66 = 222679354825114763072504855850574288873821420926799934471524549473800 := by
      have h := Nat.choose_succ_right_eq 309 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((309 - 65 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 309 67 = 807628107798550558606248954801336599945352317689737075769857694360200 := by
      have h := Nat.choose_succ_right_eq 309 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((309 - 66 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 309 68 = 2874205913047782870334003633263580252746695012954652534357434735811300 := by
      have h := Nat.choose_succ_right_eq 309 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((309 - 67 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 309 69 = 10038893116587183648557896748065548419013818813363351605509301033775700 := by
      have h := Nat.choose_succ_right_eq 309 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((309 - 68 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 309 70 = 34419062114013201080769931707653308865190235931531491218889032115802400 := by
      have h := Nat.choose_succ_right_eq 309 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((309 - 69 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 309 71 = 115861349933086690962028361663790715757471357572338400018513784164461600 := by
      have h := Nat.choose_succ_right_eq 309 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((309 - 70 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 309 72 = 382986128945481006235593751055308199309419209753007488950087230988081400 := by
      have h := Nat.choose_succ_right_eq 309 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((309 - 71 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 309 73 = 1243393322740808198326516698631617030634689763170722943577680462248976600 := by
      have h := Nat.choose_succ_right_eq 309 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((309 - 72 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 309 74 = 3965416542795009929798080282122454313916037623085008306545034987712952400 := by
      have h := Nat.choose_succ_right_eq 309 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((309 - 73 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 309 75 = 12424971834091031113367318217317023516936917885666359360507776294833917520 := by
      have h := Nat.choose_succ_right_eq 309 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((309 - 74 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 309 76 = 38255834331280280006946742932265572407411036647972738031037100697251798680 := by
      have h := Nat.choose_succ_right_eq 309 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((309 - 75 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 309 77 = 115761161028419548592449235106725693128919110895813609886125252759216481720 := by
      have h := Nat.choose_succ_right_eq 309 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((309 - 76 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 309 78 = 344315248187094041967284904420004625716785047792676378122834085129977227680 := by
      have h := Nat.choose_succ_right_eq 309 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((309 - 77 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 309 79 = 1006795219382515489803073581278747703045282861267192953751578147658541007520 := by
      have h := Nat.choose_succ_right_eq 309 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((309 - 78 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 309 80 = 2894536255724732033183836546176399646255188226143179742035787174518305396620 := by
      have h := Nat.choose_succ_right_eq 309 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((309 - 79 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 309 81 = 8183318550135353525914797149066611345585655602306026678101176085983851059580 := by
      have h := Nat.choose_succ_right_eq 309 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((309 - 80 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 309 82 = 22753617432083665901324070121794968131628408260070415641549611556150220019320 := by
      have h := Nat.choose_succ_right_eq 309 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((309 - 81 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 309 83 = 62229772976903519995187517080089852600959622590794992176286287027061445113080 := by
      have h := Nat.choose_succ_right_eq 309 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((309 - 82 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 309 84 = 167427722533097565701337843572622698664486603637138907521913105572808173756620 := by
      have h := Nat.choose_succ_right_eq 309 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((309 - 83 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 309 85 = 443191030234670026856482527104001261170699833157132402263887632398609871708700 := by
      have h := Nat.choose_succ_right_eq 309 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((309 - 84 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 309 86 = 1154358032239140535068047512456933517467869332874391373338498019270797805380800 := by
      have h := Nat.choose_succ_right_eq 309 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((309 - 85 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 309 87 = 2958871737808371716323845922734438786153274267022865244304425957441240351723200 := by
      have h := Nat.choose_succ_right_eq 309 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((309 - 86 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 309 88 = 7464426429471119557089702214170970574159396446353137320858892756272219978210800 := by
      have h := Nat.choose_succ_right_eq 309 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((309 - 87 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 309 89 = 18535261133855251933896901003727915695384568703865655594492306731866973204321200 := by
      have h := Nat.choose_succ_right_eq 309 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((309 - 88 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 309 90 = 45308416104979504727303535786890460588717834609449380342092305344563712277229600 := by
      have h := Nat.choose_succ_right_eq 309 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((309 - 89 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 309 91 = 109038935461434192695378838871747372186035228345817739504595767807246736139706400 := by
      have h := Nat.choose_succ_right_eq 309 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((309 - 90 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 309 92 = 258374868810789717473832466022183990614735649775959426217411710673693353026695600 := by
      have h := Nat.choose_succ_right_eq 309 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((309 - 91 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 309 93 = 602874693891842674105609087385095978101049849477238661173960658238617823728956400 := by
      have h := Nat.choose_succ_right_eq 309 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((309 - 92 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 309 94 = 1385329083836574655391612371012560970955603909437059051208250023186611169419729600 := by
      have h := Nat.choose_succ_right_eq 309 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((309 - 93 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 309 95 = 3135218452893300535886280629133690618478472005568081010629197420896014751844651200 := by
      have h := Nat.choose_succ_right_eq 309 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((309 - 94 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 309 96 = 6988924467907982444579833902443852003691593845745513919527585917414032884320368300 := by
      have h := Nat.choose_succ_right_eq 309 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((309 - 95 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 309 97 = 15346813522313404749438191971345778111199066898389633658344080416589577364538540700 := by
      have h := Nat.choose_succ_right_eq 309 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((309 - 96 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 309 98 = 33199229252351447008988741815564336322185736555700023832336173962418269400838475800 := by
      have h := Nat.choose_succ_right_eq 309 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((309 - 97 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc99 : Nat.choose 309 99 = 70757953255011669887844692152364393575567579931845505339625582889598533773504226200 := by
      have h := Nat.choose_succ_right_eq 309 98
      rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
        show ((309 - 98 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc100 : Nat.choose 309 100 = 148591701835524506764473853519965226508691917856875561213213724068156920924358875020 := by
      have h := Nat.choose_succ_right_eq 309 99
      rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
        show ((309 - 99 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc101 : Nat.choose 309 101 = 307481838451728929839356785996759726141748622099871210827343250794502935378128761180 := by
      have h := Nat.choose_succ_right_eq 309 100
      rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
        show ((309 - 100 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc102 : Nat.choose 309 102 = 627021788215290366731237367522804147426310915654639331883209766326045201555399826720 := by
      have h := Nat.choose_succ_right_eq 309 101
      rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
        show ((309 - 101 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc103 : Nat.choose 309 103 = 1260131166607428212751127525021557849682003490684566424270140015820304434193861787680 := by
      have h := Nat.choose_succ_right_eq 309 102
      rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
        show ((309 - 102 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 309 103 = 4001619545533977 * 314905290787526886265314930351346976719592738318846963908673399528101 + 3 :=
      hc103.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 4001619545533977 * 314905290787526886265314930351346976719592738318846963908673399528101 := by
      have hle : 3 ≤ Nat.choose 309 103 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 309 103 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 4001619545533977 * 314905290787526886265314930351346976719592738318846963908673399528101 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 103, 103, 103, 1220682917, 314905290787526886265314930351346976719592738318846963908673399528101] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_1 | exact prime_witness_17 | norm_num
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
  · have hdesc := A005809JacobsthalDescent q 108 hq h5
    rw [mul_comm q 108] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (108 * q)) (108 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨108 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 108) 108) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 324 0 = 1 := Nat.choose_zero_right 324
    have hc1 : Nat.choose 324 1 = 324 := by
      have h := Nat.choose_succ_right_eq 324 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((324 - 0 : ℕ) = 324) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 324 2 = 52326 := by
      have h := Nat.choose_succ_right_eq 324 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((324 - 1 : ℕ) = 323) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 324 3 = 5616324 := by
      have h := Nat.choose_succ_right_eq 324 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((324 - 2 : ℕ) = 322) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 324 4 = 450710001 := by
      have h := Nat.choose_succ_right_eq 324 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((324 - 3 : ℕ) = 321) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 324 5 = 28845440064 := by
      have h := Nat.choose_succ_right_eq 324 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((324 - 4 : ℕ) = 320) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 324 6 = 1533615896736 := by
      have h := Nat.choose_succ_right_eq 324 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((324 - 5 : ℕ) = 319) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 324 7 = 69669979308864 := by
      have h := Nat.choose_succ_right_eq 324 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((324 - 6 : ℕ) = 318) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 324 8 = 2760672930113736 := by
      have h := Nat.choose_succ_right_eq 324 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((324 - 7 : ℕ) = 317) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 324 9 = 96930293990660064 := by
      have h := Nat.choose_succ_right_eq 324 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((324 - 8 : ℕ) = 316) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 324 10 = 3053304260705792016 := by
      have h := Nat.choose_succ_right_eq 324 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((324 - 9 : ℕ) = 315) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 324 11 = 87157957987419881184 := by
      have h := Nat.choose_succ_right_eq 324 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((324 - 10 : ℕ) = 314) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 324 12 = 2273370070838535234216 := by
      have h := Nat.choose_succ_right_eq 324 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((324 - 11 : ℕ) = 313) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 324 13 = 54560881700124845621184 := by
      have h := Nat.choose_succ_right_eq 324 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((324 - 12 : ℕ) = 312) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 324 14 = 1212031014909916213442016 := by
      have h := Nat.choose_succ_right_eq 324 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((324 - 13 : ℕ) = 311) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 324 15 = 25048640974804935077801664 := by
      have h := Nat.choose_succ_right_eq 324 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((324 - 14 : ℕ) = 310) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 324 16 = 483751878825920308690044636 := by
      have h := Nat.choose_succ_right_eq 324 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((324 - 15 : ℕ) = 309) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 324 17 = 8764445804610791475090220464 := by
      have h := Nat.choose_succ_right_eq 324 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((324 - 16 : ℕ) = 308) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 324 18 = 149482492334195165714038760136 := by
      have h := Nat.choose_succ_right_eq 324 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((324 - 17 : ℕ) = 307) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 324 19 = 2407454876540195826762940031664 := by
      have h := Nat.choose_succ_right_eq 324 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((324 - 18 : ℕ) = 306) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 324 20 = 36713686867237986358134835482876 := by
      have h := Nat.choose_succ_right_eq 324 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((324 - 19 : ℕ) = 305) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 324 21 = 531474324173349897755856666037824 := by
      have h := Nat.choose_succ_right_eq 324 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((324 - 20 : ℕ) = 304) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 324 22 = 7319850919296591773637480445884576 := by
      have h := Nat.choose_succ_right_eq 324 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((324 - 21 : ℕ) = 303) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 324 23 = 96112825114242205027761699767701824 := by
      have h := Nat.choose_succ_right_eq 324 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((324 - 22 : ℕ) = 302) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 324 24 = 1205415014974454321389844651253260376 := by
      have h := Nat.choose_succ_right_eq 324 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((324 - 23 : ℕ) = 301) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 324 25 = 14464980179693451856678135815039124512 := by
      have h := Nat.choose_succ_right_eq 324 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((324 - 24 : ℕ) = 300) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 324 26 = 166347272066474696351798561872949931888 := by
      have h := Nat.choose_succ_right_eq 324 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((324 - 25 : ℕ) = 299) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 324 27 = 1835981002807757759734665608819965914912 := by
      have h := Nat.choose_succ_right_eq 324 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((324 - 26 : ℕ) = 298) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 324 28 = 19474512779782287665756988779268924168888 := by
      have h := Nat.choose_succ_right_eq 324 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((324 - 27 : ℕ) = 297) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 324 29 = 198774337338467487898760988919434536344512 := by
      have h := Nat.choose_succ_right_eq 324 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((324 - 28 : ℕ) = 296) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 324 30 = 1954614317161596964337816391041106274054368 := by
      have h := Nat.choose_succ_right_eq 324 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((324 - 29 : ℕ) = 295) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 324 31 = 18537309975661597016623161902131782082967232 := by
      have h := Nat.choose_succ_right_eq 324 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((324 - 30 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 324 32 = 169732244464651497683455826166394129697168718 := by
      have h := Nat.choose_succ_right_eq 324 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((324 - 31 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 324 33 = 1501873193444795070411184886078396541562826232 := by
      have h := Nat.choose_succ_right_eq 324 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((324 - 32 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 324 34 = 12854267626248098984989847113200393929258306868 := by
      have h := Nat.choose_succ_right_eq 324 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((324 - 33 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 324 35 = 106506788903198534447058733223660406842425971192 := by
      have h := Nat.choose_succ_right_eq 324 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((324 - 34 : ℕ) = 290) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 324 36 = 855012833139566012644443719489940488262808490958 := by
      have h := Nat.choose_succ_right_eq 324 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((324 - 35 : ℕ) = 289) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 324 37 = 6655235025518784098421615978732509746478076902592 := by
      have h := Nat.choose_succ_right_eq 324 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((324 - 36 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 324 38 = 50264538219049764111763257523585007822084422922208 := by
      have h := Nat.choose_succ_right_eq 324 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((324 - 37 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 324 39 = 368606613606364936819597221839623390695285768096192 := by
      have h := Nat.choose_succ_right_eq 324 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((324 - 38 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 324 40 = 2626322121945350174839630205607316658703911097685368 := by
      have h := Nat.choose_succ_right_eq 324 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((324 - 39 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 324 41 = 18192084942255596333035487277865315391997823213235232 := by
      have h := Nat.choose_succ_right_eq 324 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((324 - 40 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 324 42 = 122580000920436518148786735705616291807985332603465968 := by
      have h := Nat.choose_succ_right_eq 324 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((324 - 41 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 324 43 = 803896750222397630650182778348460332322136367306451232 := by
      have h := Nat.choose_succ_right_eq 324 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((324 - 42 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 324 44 = 5133976973011221232106849107179939849602734527570745368 := by
      have h := Nat.choose_succ_right_eq 324 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((324 - 43 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 324 45 = 31944745609847598777553727778008514619750348171551304512 := by
      have h := Nat.choose_succ_right_eq 324 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((324 - 44 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 324 46 = 193751826633640870846467175001399469106746676953539433888 := by
      have h := Nat.choose_succ_right_eq 324 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((324 - 45 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 324 47 = 1146021442641535363730167545752958561950544174320935374912 := by
      have h := Nat.choose_succ_right_eq 324 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((324 - 46 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 324 48 = 6613498741910526994859508545282698367922932005977064559388 := by
      have h := Nat.choose_succ_right_eq 324 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((324 - 47 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 324 49 = 37251543934026641848596415479551525500953657829585098334512 := by
      have h := Nat.choose_succ_right_eq 324 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((324 - 48 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 324 50 = 204883491637146530167280285137533390255245118062718040839816 := by
      have h := Nat.choose_succ_right_eq 324 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((324 - 49 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 324 51 = 1100746602128983318937937218189885273136022791160485160590384 := by
      have h := Nat.choose_succ_right_eq 324 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((324 - 50 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 324 52 = 5778919661177162424424170395496897683964119653592547093099516 := by
      have h := Nat.choose_succ_right_eq 324 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((324 - 51 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 324 53 = 29657851846041286404591968822172757925249821618437222817416384 := by
      have h := Nat.choose_succ_right_eq 324 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((324 - 52 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 324 54 = 148838478708836826215637473163126248106346327011046062657774816 := by
      have h := Nat.choose_succ_right_eq 324 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((324 - 53 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 324 55 = 730661622752471692331311231891710672522063787145135216683621824 := by
      have h := Nat.choose_succ_right_eq 324 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((324 - 54 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 324 56 = 3509785295007408664948620024622681623364913548965024522998111976 := by
      have h := Nat.choose_succ_right_eq 324 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((324 - 55 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 324 57 = 16502148404596237231688248536822432895820997037239062669534982624 := by
      have h := Nat.choose_succ_right_eq 324 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((324 - 56 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 324 58 = 75966786621158540359668316540199820399727693257634995392514488976 := by
      have h := Nat.choose_succ_right_eq 324 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((324 - 57 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 324 59 = 342494326122511385350369020333782241124196040788659470752692441824 := by
      have h := Nat.choose_succ_right_eq 324 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((324 - 58 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 324 60 = 1512683273707758618630796506474204898298532513483245995824391618056 := by
      have h := Nat.choose_succ_right_eq 324 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((324 - 59 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 324 61 = 6546694823915545497025086519822788412308403009173392506518678478144 := by
      have h := Nat.choose_succ_right_eq 324 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((324 - 60 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 324 62 = 27770657075641749447058028301828925039308225667945197245393749028256 := by
      have h := Nat.choose_succ_right_eq 324 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((324 - 61 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 324 63 = 115490669108224418335384181191732989846011986111137169496716861038144 := by
      have h := Nat.choose_succ_right_eq 324 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((324 - 62 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 324 64 = 470985384956977706023988613922536099215767630859481269353798448921181 := by
      have h := Nat.choose_succ_right_eq 324 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((324 - 63 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 324 65 = 1883941539827910824095954455690144396863070523437925077415193795684724 := by
      have h := Nat.choose_succ_right_eq 324 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((324 - 64 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 324 66 = 7393043315385286415770487939753748466477807054097312046220230198217326 := by
      have h := Nat.choose_succ_right_eq 324 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((324 - 65 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 324 67 = 28468733960737371571175908782932344841063794327718007580967453599105524 := by
      have h := Nat.choose_succ_right_eq 324 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((324 - 66 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 324 68 = 107595068057492713144003067017847244472844046209169528651597581984854701 := by
      have h := Nat.choose_succ_right_eq 324 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((324 - 67 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 324 69 = 399193295981422240070504132703897022971711243906484048330564941856852224 := by
      have h := Nat.choose_succ_right_eq 324 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((324 - 68 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 324 70 = 1454204149646609588828265054849910583682662388516477604632772288192818816 := by
      have h := Nat.choose_succ_right_eq 324 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((324 - 69 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 324 71 = 5202364140989279374118018646927849130357693615256131148967945932408112384 := by
      have h := Nat.choose_succ_right_eq 324 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((324 - 70 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 324 72 = 18280529550976217800720259967677025416395784509163905287345698901378506016 := by
      have h := Nat.choose_succ_right_eq 324 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((324 - 71 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 324 73 = 63105389682822012133993226189789183629201886250812385375494741412977856384 := by
      have h := Nat.choose_succ_right_eq 324 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((324 - 72 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 324 74 = 214046659599842230346382429373474122850400992553431199043907839116992458816 := by
      have h := Nat.choose_succ_right_eq 324 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((324 - 73 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 324 75 = 713488865332807434487941431244913742834669975178103996813026130389974862720 := by
      have h := Nat.choose_succ_right_eq 324 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((324 - 74 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 324 76 = 2337614835103540147203913373420835815339905576570367042190046137725049221280 := by
      have h := Nat.choose_succ_right_eq 324 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((324 - 75 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 324 77 = 7528941287086726707877539176732042626029825753109753590430278469556002686720 := by
      have h := Nat.choose_succ_right_eq 324 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((324 - 76 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 324 78 = 23841647409107967908278874059651468315761114884847553036362548486927341841280 := by
      have h := Nat.choose_succ_right_eq 324 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((324 - 77 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 324 79 = 74241079273931140575146873654104572223762459008512633505635277566887672062720 := by
      have h := Nat.choose_succ_right_eq 324 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((324 - 78 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 324 80 = 227363305276414118011387300565695252435272530713569940111008037548593495692080 := by
      have h := Nat.choose_succ_right_eq 324 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((324 - 79 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 324 81 = 684896870215370923392327177012711624619833302396432906013406927924158184553920 := by
      have h := Nat.choose_succ_right_eq 324 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((324 - 80 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 324 82 = 2029633408077257736394335414805962497349018201004063367820218091287444376178080 := by
      have h := Nat.choose_succ_right_eq 324 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((324 - 81 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 324 83 = 5917726322345739424185893619072806317571836200517871506174611784235681193193920 := by
      have h := Nat.choose_succ_right_eq 324 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((324 - 82 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 324 84 = 16978238615301466681295242407101741934938244337200083726048588571438085328092080 := by
      have h := Nat.choose_succ_right_eq 324 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((324 - 83 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 324 85 = 47938556090262964747186566796522565463355042834447295226490132437001652691083520 := by
      have h := Nat.choose_succ_right_eq 324 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((324 - 84 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 324 86 = 133224591925265681099739412376382478438858781830615157664315600609806918525220480 := by
      have h := Nat.choose_succ_right_eq 324 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((324 - 85 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 324 87 = 364453481358772782778597472937689998487912529605590891081690953392345363321867520 := by
      have h := Nat.choose_succ_right_eq 324 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((324 - 86 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 324 88 = 981539489568513062710540921434460564109491699051420922572281317658930126219120480 := by
      have h := Nat.choose_succ_right_eq 324 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((324 - 87 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 324 89 = 2602733927395158233704355701781266214942022932316127390191667314241657413345083520 := by
      have h := Nat.choose_succ_right_eq 324 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((324 - 88 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 324 90 = 6796027477087357610228039887984417339015282101047665963278242431630994357067718080 := by
      have h := Nat.choose_succ_right_eq 324 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((324 - 89 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 324 91 = 17475499226796062426300673997674216014610725402693998191286909109908271203888417920 := by
      have h := Nat.choose_succ_right_eq 324 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((324 - 90 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 324 92 = 44258601302646549405739750450631438384829337161170669332280976332702469462021754080 := by
      have h := Nat.choose_succ_right_eq 324 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((324 - 91 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 324 93 = 110408553787247306044426044134908534465380712057974142850421360313838418442892977920 := by
      have h := Nat.choose_succ_right_eq 324 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((324 - 92 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 324 94 = 271323148136746039321940597820892249590456856227574755302631215239326326173492318080 := by
      have h := Nat.choose_succ_right_eq 324 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((324 - 93 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 324 95 = 656887621804753568884698289461107551640053441393075723364265047421526894946349822720 := by
      have h := Nat.choose_succ_right_eq 324 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((324 - 94 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 324 96 = 1566950681180089242443707377985350305474710813323066048441840581870100613986605306280 := by
      have h := Nat.choose_succ_right_eq 324 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((324 - 95 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 324 97 = 3683141807309900487393456517326390408744681086986175866440614975942092164834494946720 := by
      have h := Nat.choose_succ_right_eq 324 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((324 - 96 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 324 98 = 8531359084279055210595047239113169620255536803529203282469587750396478789973779111280 := by
      have h := Nat.choose_succ_right_eq 324 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((324 - 97 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc99 : Nat.choose 324 99 = 19475627808556227046408895717571478123007589066642423654930574056460648550849233122720 := by
      have h := Nat.choose_succ_right_eq 324 98
      rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
        show ((324 - 98 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc100 : Nat.choose 324 100 = 43820162569251510854420015364535825776767075399945453223593791627036459239410774526120 := by
      have h := Nat.choose_succ_right_eq 324 99
      rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
        show ((324 - 99 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc101 : Nat.choose 324 101 = 97185311044676618132575083580752722514810147421661203188960488360952147224039737562880 := by
      have h := Nat.choose_succ_right_eq 324 100
      rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
        show ((324 - 100 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc102 : Nat.choose 324 102 = 212473768264342018074159251357920167851006498774808316775864597102865968930988838005120 := by
      have h := Nat.choose_succ_right_eq 324 101
      rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
        show ((324 - 101 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc103 : Nat.choose 324 103 = 457953170433824543810323823315128905465276142990363556546038257833361602938636136282880 := by
      have h := Nat.choose_succ_right_eq 324 102
      rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
        show ((324 - 102 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc104 : Nat.choose 324 104 = 973150487171877155596938124544648924113711803854522557660331297895893406244601789601120 := by
      have h := Nat.choose_succ_right_eq 324 103
      rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
        show ((324 - 103 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc105 : Nat.choose 324 105 = 2038981973122028326012632260950692983857300922361856787478789386067586184512498987735680 := by
      have h := Nat.choose_succ_right_eq 324 104
      rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
        show ((324 - 104 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc106 : Nat.choose 324 106 = 4212613699186077390535532690077375127025933037709873928847687505177371456681483757680320 := by
      have h := Nat.choose_succ_right_eq 324 105
      rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
        show ((324 - 105 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc107 : Nat.choose 324 107 = 8582708284323036178848094639596895118613583198324789873727064262884738108005265973591680 := by
      have h := Nat.choose_succ_right_eq 324 106
      rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
        show ((324 - 106 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc108 : Nat.choose 324 108 = 17244886089797211581574412377708576303140255129967401875914564305981371939232802928420320 := by
      have h := Nat.choose_succ_right_eq 324 107
      rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
        show ((324 - 107 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 324 108 = 3 * 5748295363265737193858137459236192101046751709989133958638188101993790646410934309473439 + 3 :=
      hc108.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 3 * 5748295363265737193858137459236192101046751709989133958638188101993790646410934309473439 := by
      have hle : 3 ≤ Nat.choose 324 108 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 324 108 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 3 * 5748295363265737193858137459236192101046751709989133958638188101993790646410934309473439 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 5748295363265737193858137459236192101046751709989133958638188101993790646410934309473439] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        all_goals first | exact prime_witness_37 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · omega
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
