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

private theorem prime_witness_0 : Nat.Prime 27691 := by
  apply lucas_of_factor_list (3 : ZMod 27691) (l := [2, 3, 5, 13, 71])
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

private theorem prime_witness_1 : Nat.Prime 22928149 := by
  apply lucas_of_factor_list (6 : ZMod 22928149) (l := [2, 2, 3, 3, 23, 27691])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_0 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_2 : Nat.Prime 7119403 := by
  apply lucas_of_factor_list (2 : ZMod 7119403) (l := [2, 3, 769, 1543])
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

private theorem prime_witness_3 : Nat.Prime 197803 := by
  apply lucas_of_factor_list (2 : ZMod 197803) (l := [2, 3, 3, 3, 3, 3, 11, 37])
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

private theorem prime_witness_4 : Nat.Prime 10285757 := by
  apply lucas_of_factor_list (2 : ZMod 10285757) (l := [2, 2, 13, 197803])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_3 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_5 : Nat.Prime 585827593944569 := by
  apply lucas_of_factor_list (3 : ZMod 585827593944569) (l := [2, 2, 2, 7119403, 10285757])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_2 | exact prime_witness_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_6 : Nat.Prime 15809 := by
  apply lucas_of_factor_list (3 : ZMod 15809) (l := [2, 2, 2, 2, 2, 2, 13, 19])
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

private theorem prime_witness_7 : Nat.Prime 4691 := by
  apply lucas_of_factor_list (2 : ZMod 4691) (l := [2, 5, 7, 67])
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

private theorem prime_witness_8 : Nat.Prime 9103 := by
  apply lucas_of_factor_list (6 : ZMod 9103) (l := [2, 3, 37, 41])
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

private theorem prime_witness_9 : Nat.Prime 6234517259 := by
  apply lucas_of_factor_list (2 : ZMod 6234517259) (l := [2, 73, 4691, 9103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_7 | exact prime_witness_8 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_10 : Nat.Prime 84150945340871293 := by
  apply lucas_of_factor_list (6 : ZMod 84150945340871293) (l := [2, 2, 3, 3, 13, 151, 191, 6234517259])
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

private theorem prime_witness_11 : Nat.Prime 15971176218134644441057 := by
  apply lucas_of_factor_list (5 : ZMod 15971176218134644441057) (l := [2, 2, 2, 2, 2, 3, 3, 659, 84150945340871293])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_12 : Nat.Prime 281893 := by
  apply lucas_of_factor_list (2 : ZMod 281893) (l := [2, 2, 3, 13, 13, 139])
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

private theorem prime_witness_13 : Nat.Prime 6765433 := by
  apply lucas_of_factor_list (5 : ZMod 6765433) (l := [2, 2, 2, 3, 281893])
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

private theorem prime_witness_14 : Nat.Prime 79589 := by
  apply lucas_of_factor_list (2 : ZMod 79589) (l := [2, 2, 101, 197])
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

private theorem prime_witness_15 : Nat.Prime 6823 := by
  apply lucas_of_factor_list (3 : ZMod 6823) (l := [2, 3, 3, 379])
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

private theorem prime_witness_16 : Nat.Prime 163753 := by
  apply lucas_of_factor_list (5 : ZMod 163753) (l := [2, 2, 2, 3, 6823])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_17 : Nat.Prime 104263500137 := by
  apply lucas_of_factor_list (3 : ZMod 104263500137) (l := [2, 2, 2, 79589, 163753])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | exact prime_witness_16 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_18 : Nat.Prime 93111179636952090373 := by
  apply lucas_of_factor_list (2 : ZMod 93111179636952090373) (l := [2, 2, 3, 11, 6765433, 104263500137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_13 | exact prime_witness_17 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_19 : Nat.Prime 680828945505393684807377 := by
  apply lucas_of_factor_list (3 : ZMod 680828945505393684807377) (l := [2, 2, 2, 2, 457, 93111179636952090373])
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

private theorem prime_witness_20 : Nat.Prime 11345489756576439926355128829414276210243011280357667 := by
  apply lucas_of_factor_list (2 : ZMod 11345489756576439926355128829414276210243011280357667) (l := [2, 3, 11, 15809, 15971176218134644441057, 680828945505393684807377])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_6 | exact prime_witness_11 | exact prime_witness_19 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_21 : Nat.Prime 1340266919837845511189209600583329860751303225685338970369978224169462951 := by
  apply lucas_of_factor_list (11 : ZMod 1340266919837845511189209600583329860751303225685338970369978224169462951) (l := [2, 5, 5, 37, 109, 585827593944569, 11345489756576439926355128829414276210243011280357667])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_5 | exact prime_witness_20 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_22 : Nat.Prime 9257 := by
  apply lucas_of_factor_list (3 : ZMod 9257) (l := [2, 2, 2, 13, 89])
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

private theorem prime_witness_23 : Nat.Prime 8779877686999 := by
  apply lucas_of_factor_list (3 : ZMod 8779877686999) (l := [2, 3, 3, 3, 11, 47, 53, 641, 9257])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_22 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_24 : Nat.Prime 56364001 := by
  apply lucas_of_factor_list (23 : ZMod 56364001) (l := [2, 2, 2, 2, 2, 3, 5, 5, 5, 7, 11, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_25 : Nat.Prime 44865744797 := by
  apply lucas_of_factor_list (2 : ZMod 44865744797) (l := [2, 2, 199, 56364001])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_24 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_26 : Nat.Prime 628120427159 := by
  apply lucas_of_factor_list (7 : ZMod 628120427159) (l := [2, 7, 44865744797])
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

private theorem prime_witness_27 : Nat.Prime 13500820461355547 := by
  apply lucas_of_factor_list (2 : ZMod 13500820461355547) (l := [2, 11, 977, 628120427159])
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

private theorem prime_witness_28 : Nat.Prime 4723 := by
  apply lucas_of_factor_list (2 : ZMod 4723) (l := [2, 3, 787])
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

private theorem prime_witness_29 : Nat.Prime 5167 := by
  apply lucas_of_factor_list (6 : ZMod 5167) (l := [2, 3, 3, 7, 41])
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

private theorem prime_witness_30 : Nat.Prime 302399 := by
  apply lucas_of_factor_list (11 : ZMod 302399) (l := [2, 47, 3217])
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

private theorem prime_witness_31 : Nat.Prime 6673 := by
  apply lucas_of_factor_list (5 : ZMod 6673) (l := [2, 2, 2, 2, 3, 139])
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

private theorem prime_witness_32 : Nat.Prime 1307909 := by
  apply lucas_of_factor_list (3 : ZMod 1307909) (l := [2, 2, 7, 7, 6673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_31 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_33 : Nat.Prime 843585610093 := by
  apply lucas_of_factor_list (2 : ZMod 843585610093) (l := [2, 2, 3, 59, 911, 1307909])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_32 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_34 : Nat.Prime 1997189 := by
  apply lucas_of_factor_list (2 : ZMod 1997189) (l := [2, 2, 223, 2239])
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

private theorem prime_witness_35 : Nat.Prime 922701319 := by
  apply lucas_of_factor_list (6 : ZMod 922701319) (l := [2, 3, 7, 11, 1997189])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_34 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_36 : Nat.Prime 8969 := by
  apply lucas_of_factor_list (3 : ZMod 8969) (l := [2, 2, 2, 19, 59])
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

private theorem prime_witness_37 : Nat.Prime 70627 := by
  apply lucas_of_factor_list (7 : ZMod 70627) (l := [2, 3, 79, 149])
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

private theorem prime_witness_38 : Nat.Prime 1266907127 := by
  apply lucas_of_factor_list (5 : ZMod 1266907127) (l := [2, 8969, 70627])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_36 | exact prime_witness_37 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_39 : Nat.Prime 18719995710414275815183 := by
  apply lucas_of_factor_list (3 : ZMod 18719995710414275815183) (l := [2, 3, 17, 157, 922701319, 1266907127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_35 | exact prime_witness_38 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_40 : Nat.Prime 4232606829801047351461664314453 := by
  apply lucas_of_factor_list (5 : ZMod 4232606829801047351461664314453) (l := [2, 2, 3, 3, 79, 107, 743, 18719995710414275815183])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_39 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_41 : Nat.Prime 1048850894177364986304516660397840193160691682800387517 := by
  apply lucas_of_factor_list (2 : ZMod 1048850894177364986304516660397840193160691682800387517) (l := [2, 2, 47, 5167, 302399, 843585610093, 4232606829801047351461664314453])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_29 | exact prime_witness_30 | exact prime_witness_33 | exact prime_witness_40 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_42 : Nat.Prime 15792468200960627119048148212344089552565854455357542014017709 := by
  apply lucas_of_factor_list (2 : ZMod 15792468200960627119048148212344089552565854455357542014017709) (l := [2, 2, 797, 4723, 1048850894177364986304516660397840193160691682800387517])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_28 | exact prime_witness_41 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_43 : Nat.Prime 187196894077326304356217628021079551573938485643016333699624453360443995466735489728001917701 := by
  apply lucas_of_factor_list (2 : ZMod 187196894077326304356217628021079551573938485643016333699624453360443995466735489728001917701) (l := [2, 2, 5, 5, 8779877686999, 13500820461355547, 15792468200960627119048148212344089552565854455357542014017709])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_23 | exact prime_witness_27 | exact prime_witness_42 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor98Part115 : ∀ m q : ℕ, (m = 98 ∨ m = 115) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 98 hq h5
    rw [mul_comm q 98] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (98 * q)) (98 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨98 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 98) 98) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 294 0 = 1 := Nat.choose_zero_right 294
    have hc1 : Nat.choose 294 1 = 294 := by
      have h := Nat.choose_succ_right_eq 294 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((294 - 0 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 294 2 = 43071 := by
      have h := Nat.choose_succ_right_eq 294 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((294 - 1 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 294 3 = 4192244 := by
      have h := Nat.choose_succ_right_eq 294 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((294 - 2 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 294 4 = 304985751 := by
      have h := Nat.choose_succ_right_eq 294 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((294 - 3 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 294 5 = 17689173558 := by
      have h := Nat.choose_succ_right_eq 294 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((294 - 4 : ℕ) = 290) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 294 6 = 852028526377 := by
      have h := Nat.choose_succ_right_eq 294 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((294 - 5 : ℕ) = 289) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 294 7 = 35054887942368 := by
      have h := Nat.choose_succ_right_eq 294 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((294 - 6 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 294 8 = 1257594104932452 := by
      have h := Nat.choose_succ_right_eq 294 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((294 - 7 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 294 9 = 39963546001186808 := by
      have h := Nat.choose_succ_right_eq 294 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((294 - 8 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 294 10 = 1138961061033824028 := by
      have h := Nat.choose_succ_right_eq 294 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((294 - 9 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 294 11 = 29405903757600547632 := by
      have h := Nat.choose_succ_right_eq 294 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((294 - 10 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 294 12 = 693489230283412914988 := by
      have h := Nat.choose_succ_right_eq 294 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((294 - 11 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 294 13 = 15043381764609418617432 := by
      have h := Nat.choose_succ_right_eq 294 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((294 - 12 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 294 14 = 301942162561089045107028 := by
      have h := Nat.choose_succ_right_eq 294 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((294 - 13 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 294 15 = 5636253701140328841997856 := by
      have h := Nat.choose_succ_right_eq 294 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((294 - 14 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 294 16 = 98282173913634484182337614 := by
      have h := Nat.choose_succ_right_eq 294 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((294 - 15 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 294 17 = 1607202608705316858981756276 := by
      have h := Nat.choose_succ_right_eq 294 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((294 - 16 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 294 18 = 24733062367298487218774804914 := by
      have h := Nat.choose_succ_right_eq 294 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((294 - 17 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 294 19 = 359280274388125393283255060856 := by
      have h := Nat.choose_succ_right_eq 294 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((294 - 18 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 294 20 = 4940103772836724157644757086770 := by
      have h := Nat.choose_succ_right_eq 294 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((294 - 19 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 294 21 = 64456592083679162818793497227380 := by
      have h := Nat.choose_succ_right_eq 294 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((294 - 20 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 294 22 = 799847710856564156796846579230670 := by
      have h := Nat.choose_succ_right_eq 294 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((294 - 21 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 294 23 = 9459068580564584810814881284814880 := by
      have h := Nat.choose_succ_right_eq 294 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((294 - 22 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 294 24 = 106808649388875103488784701174368020 := by
      have h := Nat.choose_succ_right_eq 294 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((294 - 23 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 294 25 = 1153533413399851117678874772683174616 := by
      have h := Nat.choose_succ_right_eq 294 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((294 - 24 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 294 26 = 11934634161713844255985281301991306604 := by
      have h := Nat.choose_succ_right_eq 294 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((294 - 25 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 294 27 = 118462294642196676318668718108654450736 := by
      have h := Nat.choose_succ_right_eq 294 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((294 - 26 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 294 28 = 1129622595338089734895876704821812083804 := by
      have h := Nat.choose_succ_right_eq 294 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((294 - 27 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 294 29 = 10361365874480409292493213913193172906616 := by
      have h := Nat.choose_succ_right_eq 294 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((294 - 28 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 294 30 = 91525398557910282083690056233206360675108 := by
      have h := Nat.choose_succ_right_eq 294 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((294 - 29 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 294 31 = 779442103848010144196586285340854168329952 := by
      have h := Nat.choose_succ_right_eq 294 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((294 - 30 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 294 32 = 6406039791000833372615693532645145195961793 := by
      have h := Nat.choose_succ_right_eq 294 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((294 - 31 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 294 33 = 50860073492188434655312475925849334586120902 := by
      have h := Nat.choose_succ_right_eq 294 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((294 - 32 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 294 34 = 390425858278270042501075182842549303734633983 := by
      have h := Nat.choose_succ_right_eq 294 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((294 - 33 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 294 35 = 2900306375781434601436558501116080542028709588 := by
      have h := Nat.choose_succ_right_eq 294 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((294 - 34 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 294 36 = 20866093092427543382557462549696246121817660647 := by
      have h := Nat.choose_succ_right_eq 294 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((294 - 35 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 294 37 = 145498703185035302505400684805990040525106930998 := by
      have h := Nat.choose_succ_right_eq 294 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((294 - 36 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 294 38 = 984030703119844019575999368293143168814538980697 := by
      have h := Nat.choose_succ_right_eq 294 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((294 - 37 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 294 39 = 6459278461504617154139893289308837210680050745088 := by
      have h := Nat.choose_succ_right_eq 294 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((294 - 38 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 294 40 = 41177900192091934357641819719343837218085323499936 := by
      have h := Nat.choose_succ_right_eq 294 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((294 - 39 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 294 41 = 255102113385154910410756639236910601302284687048384 := by
      have h := Nat.choose_succ_right_eq 294 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((294 - 40 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 294 42 = 1536686540153433150807653088736628145939952995791456 := by
      have h := Nat.choose_succ_right_eq 294 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((294 - 41 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 294 43 = 9005697863224771023337873915386750994810887324173184 := by
      have h := Nat.choose_succ_right_eq 294 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((294 - 42 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 294 44 = 51373412810668580155859235290047147720398470871987936 := by
      have h := Nat.choose_succ_right_eq 294 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((294 - 43 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 294 45 = 285407848948158778643662418278039709557769282622155200 := by
      have h := Nat.choose_succ_right_eq 294 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((294 - 44 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 294 46 = 1544925095393294258310259611983301906084446768976448800 := by
      have h := Nat.choose_succ_right_eq 294 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((294 - 45 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 294 47 = 8151945184202914384275412420677848355509421249067219200 := by
      have h := Nat.choose_succ_right_eq 294 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((294 - 46 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 294 48 = 41948551260377496935750559748071427996058896844158398800 := by
      have h := Nat.choose_succ_right_eq 294 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((294 - 47 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 294 49 = 210598849184752331554992606082154516061846706605366655200 := by
      have h := Nat.choose_succ_right_eq 294 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((294 - 48 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 294 50 = 1031934361005286424619463769802557128703048862366296610480 := by
      have h := Nat.choose_succ_right_eq 294 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((294 - 49 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 294 51 = 4937097727162546815826454114349489007912625929752477901120 := by
      have h := Nat.choose_succ_right_eq 294 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((294 - 50 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 294 52 = 23071437455778824543189006726671650556207078864035617884080 := by
      have h := Nat.choose_succ_right_eq 294 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((294 - 51 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 294 53 = 105345054043367463008523389204802630841549303492389047697120 := by
      have h := Nat.choose_succ_right_eq 294 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((294 - 52 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 294 54 = 470151074526880714538039570339952482089136706327143712870480 := by
      have h := Nat.choose_succ_right_eq 294 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((294 - 53 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 294 55 = 2051568325208206754347809034210701740025323809427536201616640 := by
      have h := Nat.choose_succ_right_eq 294 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((294 - 54 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 294 56 = 8755800530799310969448684985292102069036649829521092003328160 := by
      have h := Nat.choose_succ_right_eq 294 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((294 - 55 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 294 57 = 36559307479477824749627842570167022674223204551333682399861440 := by
      have h := Nat.choose_succ_right_eq 294 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((294 - 56 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 294 58 = 149388894355797318373479287743613523686049991011484184978744160 := by
      have h := Nat.choose_succ_right_eq 294 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((294 - 57 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 294 59 = 597555577423189273493917150974454094744199964045936739914976640 := by
      have h := Nat.choose_succ_right_eq 294 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((294 - 58 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 294 60 = 2340426011574157987851175507983278537748116525846585564666991840 := by
      have h := Nat.choose_succ_right_eq 294 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((294 - 59 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 294 61 = 8978027650956606051756968342099789800541955197509852821837312960 := by
      have h := Nat.choose_succ_right_eq 294 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((294 - 60 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 294 62 = 33740007139885309839667316511439532637520573564835414636904740640 := by
      have h := Nat.choose_succ_right_eq 294 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((294 - 61 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 294 63 = 124248915181799871155600276677047167808012270905425653900982536960 := by
      have h := Nat.choose_succ_right_eq 294 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((294 - 62 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 294 64 = 448460928234308909952244748631217121307044290299270719548858844340 := by
      have h := Nat.choose_succ_right_eq 294 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((294 - 63 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 294 65 = 1586861746059862296754096802848922121548002873366650238403654372280 := by
      have h := Nat.choose_succ_right_eq 294 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((294 - 64 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 294 66 = 5505929391631946453889214664430350997492313000014589463552073503820 := by
      have h := Nat.choose_succ_right_eq 294 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((294 - 65 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 294 67 = 18736595541672892410249864828210746678033542746318304443132429236880 := by
      have h := Nat.choose_succ_right_eq 294 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((294 - 66 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 294 68 = 62547164528819802604804695823585874939906091226680222185162668187820 := by
      have h := Nat.choose_succ_right_eq 294 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((294 - 67 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 294 69 = 204864625848018483893997989219281271542301110394633771215170478412280 := by
      have h := Nat.choose_succ_right_eq 294 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((294 - 68 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 294 70 = 658493440225773698230707822490546944243110711982751407477333680610900 := by
      have h := Nat.choose_succ_right_eq 294 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((294 - 69 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 294 71 = 2077500431134835329629275383632148105781081682875159370069334428969600 := by
      have h := Nat.choose_succ_right_eq 294 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((294 - 70 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 294 72 = 6434480501987059423712894590971792049849739101127229715631410800836400 := by
      have h := Nat.choose_succ_right_eq 294 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((294 - 71 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 294 73 = 19567872211522290302250172591722436096803316170551301326988673942269600 := by
      have h := Nat.choose_succ_right_eq 294 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((294 - 72 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 294 74 = 58439185929005758875639028956360248343155849644484291800871580287048400 := by
      have h := Nat.choose_succ_right_eq 294 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((294 - 73 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 294 75 = 171421612058416892701874484938656728473257158957153922615889968842008640 := by
      have h := Nat.choose_succ_right_eq 294 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((294 - 74 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 294 76 = 493964908431490782917243581599550309679517339626535645432630304952630160 := by
      have h := Nat.choose_succ_right_eq 294 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((294 - 75 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 294 77 = 1398498052442402476311157153100025552079672468033568450705368915320433440 := by
      have h := Nat.choose_succ_right_eq 294 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((294 - 76 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 294 78 = 3890693299743606889224629515675712112837037507221594279526475059288898160 := by
      have h := Nat.choose_succ_right_eq 294 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((294 - 77 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 294 79 = 10637844971450874532563543992227263498389874703289422333895172314005088640 := by
      have h := Nat.choose_succ_right_eq 294 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((294 - 78 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 294 80 = 28589208360774225306264524479110770651922788265090322522343275593888675720 := by
      have h := Nat.choose_succ_right_eq 294 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((294 - 79 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 294 81 = 75531982582786224883217385660860554561870082576905296540511863914718229680 := by
      have h := Nat.choose_succ_right_eq 294 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((294 - 80 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 294 82 = 196198930367481291464942721289796318557052775474156441013768622119938816120 := by
      have h := Nat.choose_succ_right_eq 294 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((294 - 81 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 294 83 = 501134617324169081814070565222130355832472149403869463794204191438879867680 := by
      have h := Nat.choose_succ_right_eq 294 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((294 - 82 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 294 84 = 1258802431611900907890105824546065536674424089574005438816393861828614905720 := by
      have h := Nat.choose_succ_right_eq 294 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((294 - 83 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 294 85 = 3109982478099990478316732037113808972960341868359307554722855423341283884720 := by
      have h := Nat.choose_succ_right_eq 294 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((294 - 84 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 294 86 = 7557980673522069883351127857637047387775714540547619522524148645096841068680 := by
      have h := Nat.choose_succ_right_eq 294 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((294 - 85 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 294 87 = 18069654943592994663644075797569032835141938211883963915919803657243022325120 := by
      have h := Nat.choose_succ_right_eq 294 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((294 - 86 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 294 88 = 42504756515042612447435496478372611328117968293863415120402265421014836605680 := by
      have h := Nat.choose_succ_right_eq 294 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((294 - 87 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 294 89 = 98381795978637956900805755893761325096542713129616443986549063783472543154720 := by
      have h := Nat.choose_succ_right_eq 294 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((294 - 88 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 294 90 = 224091868618008679607390888424678573831013957684126344636028423062354126074640 := by
      have h := Nat.choose_succ_right_eq 294 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((294 - 89 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 294 91 = 502359793385426050987997156468510209467327993050129387975272508843079579332160 := by
      have h := Nat.choose_succ_right_eq 294 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((294 - 90 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 294 92 = 1108467804970016177723515464816386657846386767273655062597612166251577767439440 := by
      have h := Nat.choose_succ_right_eq 294 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((294 - 91 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 294 93 = 2407639748429497504302689504224839837472797064400842178975458683686222677664160 := by
      have h := Nat.choose_succ_right_eq 294 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((294 - 92 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 294 94 = 5148250951429031897498304152650987312042895850474141255043268036392880406494640 := by
      have h := Nat.choose_succ_right_eq 294 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((294 - 93 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 294 95 = 10838423055640067152628008742423131183248201790471876326406880076616590329462400 := by
      have h := Nat.choose_succ_right_eq 294 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((294 - 94 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 294 96 = 22467147792420555868468476455647949015274918294832326968280928492153140370448100 := by
      have h := Nat.choose_succ_right_eq 294 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((294 - 95 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 294 97 = 45860775906178041875842869466167978402313750746152584945563132386044554570605400 := by
      have h := Nat.choose_succ_right_eq 294 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((294 - 96 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 294 98 = 92189518913439533158582094743215221890365396908082237084448337551538543371523100 := by
      have h := Nat.choose_succ_right_eq 294 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((294 - 97 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 294 98 = 68784447 * 1340266919837845511189209600583329860751303225685338970369978224169462951 + 3 :=
      hc98.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 68784447 * 1340266919837845511189209600583329860751303225685338970369978224169462951 := by
      have hle : 3 ≤ Nat.choose 294 98 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 294 98 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 68784447 * 1340266919837845511189209600583329860751303225685338970369978224169462951 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 22928149, 1340266919837845511189209600583329860751303225685338970369978224169462951] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        all_goals first | exact prime_witness_1 | exact prime_witness_21 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 115 hq h5
    rw [mul_comm q 115] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (115 * q)) (115 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨115 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 115) 115) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 345 0 = 1 := Nat.choose_zero_right 345
    have hc1 : Nat.choose 345 1 = 345 := by
      have h := Nat.choose_succ_right_eq 345 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((345 - 0 : ℕ) = 345) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 345 2 = 59340 := by
      have h := Nat.choose_succ_right_eq 345 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((345 - 1 : ℕ) = 344) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 345 3 = 6784540 := by
      have h := Nat.choose_succ_right_eq 345 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((345 - 2 : ℕ) = 343) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 345 4 = 580078170 := by
      have h := Nat.choose_succ_right_eq 345 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((345 - 3 : ℕ) = 342) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 345 5 = 39561331194 := by
      have h := Nat.choose_succ_right_eq 345 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((345 - 4 : ℕ) = 341) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 345 6 = 2241808767660 := by
      have h := Nat.choose_succ_right_eq 345 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((345 - 5 : ℕ) = 340) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 345 7 = 108567596033820 := by
      have h := Nat.choose_succ_right_eq 345 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((345 - 6 : ℕ) = 339) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 345 8 = 4586980932428895 := by
      have h := Nat.choose_succ_right_eq 345 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((345 - 7 : ℕ) = 338) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 345 9 = 171756952692059735 := by
      have h := Nat.choose_succ_right_eq 345 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((345 - 8 : ℕ) = 337) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 345 10 = 5771033610453207096 := by
      have h := Nat.choose_succ_right_eq 345 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((345 - 9 : ℕ) = 336) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 345 11 = 175754205409256761560 := by
      have h := Nat.choose_succ_right_eq 345 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((345 - 10 : ℕ) = 335) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 345 12 = 4891825383890979863420 := by
      have h := Nat.choose_succ_right_eq 345 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((345 - 11 : ℕ) = 334) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 345 13 = 125305988679668945732220 := by
      have h := Nat.choose_succ_right_eq 345 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((345 - 12 : ℕ) = 333) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 345 14 = 2971542017260720713078360 := by
      have h := Nat.choose_succ_right_eq 345 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((345 - 13 : ℕ) = 332) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 345 15 = 65572027180886570401929144 := by
      have h := Nat.choose_succ_right_eq 345 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((345 - 14 : ℕ) = 331) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 345 16 = 1352423060605785514539788595 := by
      have h := Nat.choose_succ_right_eq 345 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((345 - 15 : ℕ) = 330) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 345 17 = 26173363937606084369622967515 := by
      have h := Nat.choose_succ_right_eq 345 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((345 - 16 : ℕ) = 329) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 345 18 = 476936853974155315179796296940 := by
      have h := Nat.choose_succ_right_eq 345 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((345 - 17 : ℕ) = 328) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 345 19 = 8208334276292041477041757321020 := by
      have h := Nat.choose_succ_right_eq 345 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((345 - 18 : ℕ) = 327) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 345 20 = 133795848703560276075780644332626 := by
      have h := Nat.choose_succ_right_eq 345 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((345 - 19 : ℕ) = 326) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 345 21 = 2070650039459861415458509971814450 := by
      have h := Nat.choose_succ_right_eq 345 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((345 - 20 : ℕ) = 325) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 345 22 = 30495027853863413573116237766721900 := by
      have h := Nat.choose_succ_right_eq 345 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((345 - 21 : ℕ) = 324) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 345 23 = 428256260730342721048545426028311900 := by
      have h := Nat.choose_succ_right_eq 345 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((345 - 22 : ℕ) = 323) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 345 24 = 5745771498132098174067984465879851325 := by
      have h := Nat.choose_succ_right_eq 345 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((345 - 23 : ℕ) = 322) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 345 25 = 73775706036016140555032920541897291013 := by
      have h := Nat.choose_succ_right_eq 345 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((345 - 24 : ℕ) = 321) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 345 26 = 908008689674044806831174406669505120160 := by
      have h := Nat.choose_succ_right_eq 345 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((345 - 25 : ℕ) = 320) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 345 27 = 10727954518741492347375727249169338271520 := by
      have h := Nat.choose_succ_right_eq 345 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((345 - 26 : ℕ) = 319) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 345 28 = 121838912034278377373767188044137484655120 := by
      have h := Nat.choose_succ_right_eq 345 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((345 - 27 : ℕ) = 318) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 345 29 = 1331825348788491228533937883103158021919760 := by
      have h := Nat.choose_succ_right_eq 345 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((345 - 28 : ℕ) = 317) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 345 30 = 14028560340572107607224145702019931164221472 := by
      have h := Nat.choose_succ_right_eq 345 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((345 - 29 : ℕ) = 316) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 345 31 = 142548274428393996654051803101170268281605280 := by
      have h := Nat.choose_succ_right_eq 345 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((345 - 30 : ℕ) = 315) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 345 32 = 1398754942828616092167883317930233257513251810 := by
      have h := Nat.choose_succ_right_eq 345 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((345 - 31 : ℕ) = 314) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 345 33 = 13266978700162328389349923591277666957625691410 := by
      have h := Nat.choose_succ_right_eq 345 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((345 - 32 : ℕ) = 313) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 345 34 = 121744039836783719337564004719959767375859285880 := by
      have h := Nat.choose_succ_right_eq 345 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((345 - 33 : ℕ) = 312) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 345 35 = 1081782753978278191828068727654499647254063940248 := by
      have h := Nat.choose_succ_right_eq 345 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((345 - 34 : ℕ) = 311) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 345 36 = 9315351492590728874075036265913746962465550596580 := by
      have h := Nat.choose_succ_right_eq 345 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((345 - 35 : ℕ) = 310) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 345 37 = 77795773275960411407815843409928319227077165793060 := by
      have h := Nat.choose_succ_right_eq 345 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((345 - 36 : ℕ) = 309) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 345 38 = 630555214973573860884402099217313745314204396427960 := by
      have h := Nat.choose_succ_right_eq 345 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((345 - 37 : ℕ) = 308) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 345 39 = 4963601307612491674141319088710649225934891018035480 := by
      have h := Nat.choose_succ_right_eq 345 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((345 - 38 : ℕ) = 307) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 345 40 = 37971550003235561307181091028636466578401916287971422 := by
      have h := Nat.choose_succ_right_eq 345 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((345 - 39 : ℕ) = 306) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 345 41 = 282471286609435273138786164969124934302745962630031310 := by
      have h := Nat.choose_succ_right_eq 345 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((345 - 40 : ℕ) = 305) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 345 42 = 2044554074506388643671214146443190000667494586655464720 := by
      have h := Nat.choose_succ_right_eq 345 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((345 - 41 : ℕ) = 304) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 345 43 = 14406974059893854861218090380750850469819787436200135120 := by
      have h := Nat.choose_succ_right_eq 345 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((345 - 42 : ℕ) = 303) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 345 44 = 98884231047453276547451438522426291861035813766646381960 := by
      have h := Nat.choose_succ_right_eq 345 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((345 - 43 : ℕ) = 302) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 345 45 = 661425634339631916461841844338895863337150665416901354888 := by
      have h := Nat.choose_succ_right_eq 345 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((345 - 44 : ℕ) = 301) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 345 46 = 4313645441345425542142446810905842586981417383153704488400 := by
      have h := Nat.choose_succ_right_eq 345 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((345 - 45 : ℕ) = 300) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 345 47 = 27442127382176217810650885031081849649094548884318247702800 := by
      have h := Nat.choose_succ_right_eq 345 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((345 - 46 : ℕ) = 299) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 345 48 = 170369874164344018907790911234633149904795324323475787821550 := by
      have h := Nat.choose_succ_right_eq 345 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((345 - 47 : ℕ) = 298) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 345 49 = 1032650053608370890114569400748694806565800231103516509857150 := by
      have h := Nat.choose_succ_right_eq 345 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((345 - 48 : ℕ) = 297) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 345 50 = 6113288317361555669478250852432273254869537368132817738354328 := by
      have h := Nat.choose_succ_right_eq 345 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((345 - 49 : ℕ) = 296) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 345 51 = 35361177521993312205805568656225894317382618109787867310088760 := by
      have h := Nat.choose_succ_right_eq 345 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((345 - 50 : ℕ) = 295) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 345 52 = 199926657528192957471285330479431017871355571620723711330117220 := by
      have h := Nat.choose_succ_right_eq 345 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((345 - 51 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 345 53 = 1105254918033217670548803808122137513892588348771170706032534820 := by
      have h := Nat.choose_succ_right_eq 345 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((345 - 52 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 345 54 = 5976563630846288144449087258734521371419181441503367521509262360 := by
      have h := Nat.choose_succ_right_eq 345 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((345 - 53 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 345 55 = 31621454846841270000630625314395376710599669081408726341076279032 := by
      have h := Nat.choose_succ_right_eq 345 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((345 - 54 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 345 56 = 163753962599713719646122881092404629394176857743009475694859302130 := by
      have h := Nat.choose_succ_right_eq 345 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((345 - 55 : ℕ) = 290) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 345 57 = 830261319145916929433851098872016454296791436626837517119549795010 := by
      have h := Nat.choose_succ_right_eq 345 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((345 - 56 : ℕ) = 289) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 345 58 = 4122676895069380615119812353019667910990964374974641464317764499360 := by
      have h := Nat.choose_succ_right_eq 345 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((345 - 57 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 345 59 = 20054377438727326043040443140960079499227233485046137292528786632480 := by
      have h := Nat.choose_succ_right_eq 345 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((345 - 58 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 345 60 = 95592532457933587471826112305243045612983146278719921094387216281488 := by
      have h := Nat.choose_succ_right_eq 345 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((345 - 59 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 345 61 = 446620848369033974253613803393348655732790109662871762490169780987280 := by
      have h := Nat.choose_succ_right_eq 345 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((345 - 60 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 345 62 = 2045811628012994333677843873608242229485683728133154524954971254844960 := by
      have h := Nat.choose_succ_right_eq 345 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((345 - 61 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 345 63 = 9189915725836149149695711368748135729276960239074329056543759763827360 := by
      have h := Nat.choose_succ_right_eq 345 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((345 - 62 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 345 64 = 40493066166965532190846728218546473057126606053421262405395941459364305 := by
      have h := Nat.choose_succ_right_eq 345 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((345 - 63 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 345 65 = 175054639891035608394275855837100906600808866169405765167942454616636457 := by
      have h := Nat.choose_succ_right_eq 345 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((345 - 64 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 345 66 = 742656048022575308339352115672549300730704280718691124954907383222094060 := by
      have h := Nat.choose_succ_right_eq 345 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((345 - 65 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 345 67 = 3092552796989530015323570750337929177669649168962907818842077013715884220 := by
      have h := Nat.choose_succ_right_eq 345 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((345 - 66 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 345 68 = 12643083493574843297940480420499181049884742190760123141736726614897291370 := by
      have h := Nat.choose_succ_right_eq 345 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((345 - 67 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 345 69 = 50755567068409153529413232992438741316203965026674697250160482207631155210 := by
      have h := Nat.choose_succ_right_eq 345 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((345 - 68 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 345 70 = 200121950155441805344543604370187037189604204962317377729204186990088554828 := by
      have h := Nat.choose_succ_right_eq 345 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((345 - 69 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 345 71 = 775120229475302767179570298616921622917481075558271533458185231299638768700 := by
      have h := Nat.choose_succ_right_eq 345 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((345 - 70 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 345 72 = 2949763095503235530655586969736618398324858537541200002326982685779180869775 := by
      have h := Nat.choose_succ_right_eq 345 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((345 - 71 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 345 73 = 11031305822909360272177743051206805790995703845873254803222825660516662704775 := by
      have h := Nat.choose_succ_right_eq 345 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((345 - 72 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 345 74 = 40547502484207378297734406890922313177713938460507098736170386211628814266200 := by
      have h := Nat.choose_succ_right_eq 345 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((345 - 73 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 345 75 = 146511642309602660249146990232532624948806364303965650100028995511352115548536 := by
      have h := Nat.choose_succ_right_eq 345 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((345 - 74 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 345 76 = 520501887152535766674601149510313272844443662658825335881681957737698305238220 := by
      have h := Nat.choose_succ_right_eq 345 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((345 - 75 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 345 77 = 1818376722649767808252827392445120394742277211106805394184057748460270702715340 := by
      have h := Nat.choose_succ_right_eq 345 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((345 - 76 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 345 78 = 6247755918847920161689201809939644433217055033033639046683685597273750619586040 := by
      have h := Nat.choose_succ_right_eq 345 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((345 - 77 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 345 79 = 21115833295346768141405277003213734983151312579999767410943595626229005258600920 := by
      have h := Nat.choose_succ_right_eq 345 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((345 - 78 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 345 80 = 70210145707028004070172546035685668818978114328499226641387455457211442484848059 := by
      have h := Nat.choose_succ_right_eq 345 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((345 - 79 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 345 81 = 229699859411881741711058329622922249839866670333978951357625625878531262450428835 := by
      have h := Nat.choose_succ_right_eq 345 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((345 - 80 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 345 82 = 739521498594350973313651207566481389728351231319151745834306893072344552279429420 := by
      have h := Nat.choose_succ_right_eq 345 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((345 - 81 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 345 83 = 2343303061811015734716750211927525367452486431770324206679791721422007436740842620 := by
      have h := Nat.choose_succ_right_eq 345 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((345 - 82 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 345 84 = 7308873835648644315426054232440614836577993394331249311310778940625785100310723410 := by
      have h := Nat.choose_succ_right_eq 345 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((345 - 83 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 345 85 = 22442542012991719603837648878435299674668897363770071414730744747097998955071750706 := by
      have h := Nat.choose_succ_right_eq 345 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((345 - 84 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 345 86 = 67849545620672640662764984981316022272254805983490913579418530630761392189751804460 := by
      have h := Nat.choose_succ_right_eq 345 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((345 - 85 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 345 87 = 201988877192577171628231392070814365155333272985335018587004591188128742266042728220 := by
      have h := Nat.choose_succ_right_eq 345 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((345 - 86 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 345 88 = 592194662678237616819132944934887570569045277616095849948263460528831994370897998645 := by
      have h := Nat.choose_succ_right_eq 345 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((345 - 87 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 345 89 = 1710045261891090646320417605036697816137580183677939701535996734336065421947424557885 := by
      have h := Nat.choose_succ_right_eq 345 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((345 - 88 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 345 90 = 4864128744934657838422521187659940454791339189128361817702390711000363866872674297984 := by
      have h := Nat.choose_succ_right_eq 345 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((345 - 89 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 345 91 = 13630250878663052184590581350036096878810895529975079818836369574781239407170680725120 := by
      have h := Nat.choose_succ_right_eq 345 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((345 - 90 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 345 92 = 37631344817178426683543561553360528339325733311018155152004759478200378363275575045440 := by
      have h := Nat.choose_succ_right_eq 345 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((345 - 91 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 345 93 = 102373443427377870440177645946238856665047425028898852187711872558975222859233553618240 := by
      have h := Nat.choose_succ_right_eq 345 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((345 - 92 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 345 94 = 274447954720204503733242199770767998719063309651941603737270126434699533622626122465920 := by
      have h := Nat.choose_succ_right_eq 345 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((345 - 93 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 345 95 = 725120385629171899337303075183818607141946218133024658295313702474837715150306913041536 := by
      have h := Nat.choose_succ_right_eq 345 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((345 - 94 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 345 96 = 1888334337575968487857560091624527622765484943054751714310712766861556549870590919379000 := by
      have h := Nat.choose_succ_right_eq 345 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((345 - 95 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 345 97 = 4847373711921816015221984152726880186274286090934362648075953391221933823894609679643000 := by
      have h := Nat.choose_succ_right_eq 345 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((345 - 96 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 345 98 = 12266823270985820120153592549757819246898193372976754456355473887990199880876155107668000 := by
      have h := Nat.choose_succ_right_eq 345 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((345 - 97 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc99 : Nat.choose 345 99 = 30605104524580783532100377371617993474584381445709680310301030811450296672488993046404000 := by
      have h := Nat.choose_succ_right_eq 345 98
      rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
        show ((345 - 98 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc100 : Nat.choose 345 100 = 75288557130468727488966928334180263947477578356445813563340535796167729814322922894153840 := by
      have h := Nat.choose_succ_right_eq 345 99
      rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
        show ((345 - 99 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc101 : Nat.choose 345 101 = 182630658385790477572246509325486778882495115815140834881370606634268255490189268406610800 := by
      have h := Nat.choose_succ_right_eq 345 100
      rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
        show ((345 - 100 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc102 : Nat.choose 345 102 = 436881182805224279682628904660968373013027531949944742265239490380014258231433151874637600 := by
      have h := Nat.choose_succ_right_eq 345 101
      rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
        show ((345 - 101 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc103 : Nat.choose 345 103 = 1030700266229800970513386639151604996525880487998413323984982487013043347089691804908125600 := by
      have h := Nat.choose_succ_right_eq 345 102
      rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
        show ((345 - 102 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc104 : Nat.choose 345 104 = 2398360234880883027540765064179696241915991135534769465426593864011120096112552084497753800 := by
      have h := Nat.choose_succ_right_eq 345 103
      rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
        show ((345 - 103 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc105 : Nat.choose 345 105 = 5504807777202788663212613147307683755254798701560756582550563059301713744410714784418653960 := by
      have h := Nat.choose_succ_right_eq 345 104
      rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
        show ((345 - 104 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc106 : Nat.choose 345 106 = 12463715721968578105387048635413623596803317814854543205774859756909540553382750455287518400 := by
      have h := Nat.choose_succ_right_eq 345 105
      rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
        show ((345 - 105 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc107 : Nat.choose 345 107 = 27839514556546637076518734802465944295663485586450802113833565251414768151948386530969316800 := by
      have h := Nat.choose_succ_right_eq 345 106
      rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
        show ((345 - 106 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc108 : Nat.choose 345 108 = 61350041337574996520476471138767543910813977496067508361966560461451063149664036984913864800 := by
      have h := Nat.choose_succ_right_eq 345 107
      rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
        show ((345 - 107 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc109 : Nat.choose 345 109 = 133394126578030038305990125320072549604246905197871554878771328709760568499728227205730146400 := by
      have h := Nat.choose_succ_right_eq 345 108
      rw [hc108, show ((108 + 1 : ℕ) = 109) from rfl,
        show ((345 - 108 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc110 : Nat.choose 345 110 = 286191035203773536729215177959428379150929723879069881376273032504577219690326014732293768640 := by
      have h := Nat.choose_succ_right_eq 345 109
      rw [hc109, show ((109 + 1 : ℕ) = 110) from rfl,
        show ((345 - 109 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc111 : Nat.choose 345 111 = 605899939395376406588878980364555577481698064068301100211028492239420239884924445604405726400 := by
      have h := Nat.choose_succ_right_eq 345 110
      rw [hc110, show ((110 + 1 : ℕ) = 111) from rfl,
        show ((345 - 110 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc112 : Nat.choose 345 112 = 1265898087665339992337479298261660760095690598142700512940898814143074429759574288137776249800 := by
      have h := Nat.choose_succ_right_eq 345 111
      rw [hc111, show ((111 + 1 : ℕ) = 112) from rfl,
        show ((345 - 111 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc113 : Nat.choose 345 113 = 2610214640938267417828607756592627938958370879356187783320614368985277364017529284390282001800 := by
      have h := Nat.choose_succ_right_eq 345 112
      rw [hc112, show ((112 + 1 : ℕ) = 113) from rfl,
        show ((345 - 112 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc114 : Nat.choose 345 114 = 5312015760505947727510850873065698963494228456233645313424408189513897793439182403320573898400 := by
      have h := Nat.choose_succ_right_eq 345 113
      rw [hc113, show ((113 + 1 : ℕ) = 114) from rfl,
        show ((345 - 113 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc115 : Nat.choose 345 115 = 10670222962407599348304404797201534439714493681651931020878593841545307741603922914496109308960 := by
      have h := Nat.choose_succ_right_eq 345 114
      rw [hc114, show ((114 + 1 : ℕ) = 115) from rfl,
        show ((345 - 114 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 345 115 = 57 * 187196894077326304356217628021079551573938485643016333699624453360443995466735489728001917701 + 3 :=
      hc115.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 57 * 187196894077326304356217628021079551573938485643016333699624453360443995466735489728001917701 := by
      have hle : 3 ≤ Nat.choose 345 115 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 345 115 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 57 * 187196894077326304356217628021079551573938485643016333699624453360443995466735489728001917701 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 19, 187196894077326304356217628021079551573938485643016333699624453360443995466735489728001917701] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        all_goals first | exact prime_witness_43 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
