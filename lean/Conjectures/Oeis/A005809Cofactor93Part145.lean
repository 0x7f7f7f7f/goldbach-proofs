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

private theorem prime_witness_0 : Nat.Prime 440281 := by
  apply lucas_of_factor_list (19 : ZMod 440281) (l := [2, 2, 2, 3, 3, 5, 1223])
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

private theorem prime_witness_1 : Nat.Prime 2641687 := by
  apply lucas_of_factor_list (3 : ZMod 2641687) (l := [2, 3, 440281])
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

private theorem prime_witness_2 : Nat.Prime 10566749 := by
  apply lucas_of_factor_list (2 : ZMod 10566749) (l := [2, 2, 2641687])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_1 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_3 : Nat.Prime 59999 := by
  apply lucas_of_factor_list (7 : ZMod 59999) (l := [2, 131, 229])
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

private theorem prime_witness_4 : Nat.Prime 4127 := by
  apply lucas_of_factor_list (5 : ZMod 4127) (l := [2, 2063])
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

private theorem prime_witness_5 : Nat.Prime 24763 := by
  apply lucas_of_factor_list (2 : ZMod 24763) (l := [2, 3, 4127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_6 : Nat.Prime 13314173633 := by
  apply lucas_of_factor_list (3 : ZMod 13314173633) (l := [2, 2, 2, 2, 2, 2, 31, 271, 24763])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_5 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_7 : Nat.Prime 960368356892844858337 := by
  apply lucas_of_factor_list (5 : ZMod 960368356892844858337) (l := [2, 2, 2, 2, 2, 3, 7, 1789, 59999, 13314173633])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_3 | exact prime_witness_6 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_8 : Nat.Prime 3841473427571379433349 := by
  apply lucas_of_factor_list (2 : ZMod 3841473427571379433349) (l := [2, 2, 960368356892844858337])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_9 : Nat.Prime 50857 := by
  apply lucas_of_factor_list (19 : ZMod 50857) (l := [2, 2, 2, 3, 13, 163])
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

private theorem prime_witness_10 : Nat.Prime 10357 := by
  apply lucas_of_factor_list (2 : ZMod 10357) (l := [2, 2, 3, 863])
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

private theorem prime_witness_11 : Nat.Prime 62143 := by
  apply lucas_of_factor_list (3 : ZMod 62143) (l := [2, 3, 10357])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_12 : Nat.Prime 372859 := by
  apply lucas_of_factor_list (2 : ZMod 372859) (l := [2, 3, 62143])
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

private theorem prime_witness_13 : Nat.Prime 7577 := by
  apply lucas_of_factor_list (3 : ZMod 7577) (l := [2, 2, 2, 947])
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

private theorem prime_witness_14 : Nat.Prime 559000753 := by
  apply lucas_of_factor_list (5 : ZMod 559000753) (l := [2, 2, 2, 2, 3, 29, 53, 7577])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_13 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_15 : Nat.Prime 4027 := by
  apply lucas_of_factor_list (3 : ZMod 4027) (l := [2, 3, 11, 61])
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

private theorem prime_witness_16 : Nat.Prime 156361 := by
  apply lucas_of_factor_list (17 : ZMod 156361) (l := [2, 2, 2, 3, 5, 1303])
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

private theorem prime_witness_17 : Nat.Prime 2409833 := by
  apply lucas_of_factor_list (3 : ZMod 2409833) (l := [2, 2, 2, 227, 1327])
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

private theorem prime_witness_18 : Nat.Prime 14458999 := by
  apply lucas_of_factor_list (7 : ZMod 14458999) (l := [2, 3, 2409833])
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

private theorem prime_witness_19 : Nat.Prime 491634165935191663 := by
  apply lucas_of_factor_list (3 : ZMod 491634165935191663) (l := [2, 3, 3, 3, 4027, 156361, 14458999])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_15 | exact prime_witness_16 | exact prime_witness_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_20 : Nat.Prime 33759092337858813292158319287732363251447 := by
  apply lucas_of_factor_list (5 : ZMod 33759092337858813292158319287732363251447) (l := [2, 41, 79, 50857, 372859, 559000753, 491634165935191663])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_9 | exact prime_witness_12 | exact prime_witness_14 | exact prime_witness_19 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_21 : Nat.Prime 399688110269134246617865680667344195449106702195601506474191101247 := by
  apply lucas_of_factor_list (5 : ZMod 399688110269134246617865680667344195449106702195601506474191101247) (l := [2, 23, 67, 3841473427571379433349, 33759092337858813292158319287732363251447])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_8 | exact prime_witness_20 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_22 : Nat.Prime 36217 := by
  apply lucas_of_factor_list (19 : ZMod 36217) (l := [2, 2, 2, 3, 3, 503])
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

private theorem prime_witness_23 : Nat.Prime 579473 := by
  apply lucas_of_factor_list (3 : ZMod 579473) (l := [2, 2, 2, 2, 36217])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_22 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_24 : Nat.Prime 89358154489 := by
  apply lucas_of_factor_list (11 : ZMod 89358154489) (l := [2, 2, 2, 3, 3, 29, 43, 491, 2027])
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

private theorem prime_witness_25 : Nat.Prime 13033 := by
  apply lucas_of_factor_list (5 : ZMod 13033) (l := [2, 2, 2, 3, 3, 181])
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

private theorem prime_witness_26 : Nat.Prime 13723 := by
  apply lucas_of_factor_list (2 : ZMod 13723) (l := [2, 3, 2287])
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

private theorem prime_witness_27 : Nat.Prime 4217 := by
  apply lucas_of_factor_list (3 : ZMod 4217) (l := [2, 2, 2, 17, 31])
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

private theorem prime_witness_28 : Nat.Prime 32887 := by
  apply lucas_of_factor_list (3 : ZMod 32887) (l := [2, 3, 3, 3, 3, 7, 29])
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

private theorem prime_witness_29 : Nat.Prime 7498237 := by
  apply lucas_of_factor_list (2 : ZMod 7498237) (l := [2, 2, 3, 19, 32887])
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

private theorem prime_witness_30 : Nat.Prime 4453952779 := by
  apply lucas_of_factor_list (10 : ZMod 4453952779) (l := [2, 3, 3, 3, 11, 7498237])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_29 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_31 : Nat.Prime 225387826428517 := by
  apply lucas_of_factor_list (2 : ZMod 225387826428517) (l := [2, 2, 3, 4217, 4453952779])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_27 | exact prime_witness_30 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_32 : Nat.Prime 102367 := by
  apply lucas_of_factor_list (3 : ZMod 102367) (l := [2, 3, 3, 11, 11, 47])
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

private theorem prime_witness_33 : Nat.Prime 72719 := by
  apply lucas_of_factor_list (11 : ZMod 72719) (l := [2, 103, 353])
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

private theorem prime_witness_34 : Nat.Prime 1454381 := by
  apply lucas_of_factor_list (2 : ZMod 1454381) (l := [2, 2, 5, 72719])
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

private theorem prime_witness_35 : Nat.Prime 37693 := by
  apply lucas_of_factor_list (2 : ZMod 37693) (l := [2, 2, 3, 3, 3, 349])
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

private theorem prime_witness_36 : Nat.Prime 20957309 := by
  apply lucas_of_factor_list (2 : ZMod 20957309) (l := [2, 2, 139, 37693])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_35 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_37 : Nat.Prime 58155672135550933 := by
  apply lucas_of_factor_list (2 : ZMod 58155672135550933) (l := [2, 2, 3, 3, 53, 1454381, 20957309])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_34 | exact prime_witness_36 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_38 : Nat.Prime 392912631506996195655127 := by
  apply lucas_of_factor_list (5 : ZMod 392912631506996195655127) (l := [2, 3, 11, 102367, 58155672135550933])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_32 | exact prime_witness_37 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_39 : Nat.Prime 5441 := by
  apply lucas_of_factor_list (3 : ZMod 5441) (l := [2, 2, 2, 2, 2, 2, 5, 17])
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

private theorem prime_witness_40 : Nat.Prime 10883 := by
  apply lucas_of_factor_list (2 : ZMod 10883) (l := [2, 5441])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_39 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_41 : Nat.Prime 23291 := by
  apply lucas_of_factor_list (6 : ZMod 23291) (l := [2, 5, 17, 137])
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

private theorem prime_witness_42 : Nat.Prime 5791 := by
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

private theorem prime_witness_43 : Nat.Prime 42017 := by
  apply lucas_of_factor_list (3 : ZMod 42017) (l := [2, 2, 2, 2, 2, 13, 101])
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

private theorem prime_witness_44 : Nat.Prime 20335097 := by
  apply lucas_of_factor_list (3 : ZMod 20335097) (l := [2, 2, 2, 1523, 1669])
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

private theorem prime_witness_45 : Nat.Prime 45753968251 := by
  apply lucas_of_factor_list (2 : ZMod 45753968251) (l := [2, 3, 3, 5, 5, 5, 20335097])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_44 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_46 : Nat.Prime 6533026110687287 := by
  apply lucas_of_factor_list (5 : ZMod 6533026110687287) (l := [2, 7, 7, 31, 47, 45753968251])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_45 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_47 : Nat.Prime 528439149125929597668241691 := by
  apply lucas_of_factor_list (2 : ZMod 528439149125929597668241691) (l := [2, 5, 11, 11, 37, 43, 42017, 6533026110687287])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_43 | exact prime_witness_46 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_48 : Nat.Prime 46551627204692585261072333466822173 := by
  apply lucas_of_factor_list (2 : ZMod 46551627204692585261072333466822173) (l := [2, 2, 3803, 5791, 528439149125929597668241691])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_42 | exact prime_witness_47 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_49 : Nat.Prime 15953218829842562171705653889094207735018334889 := by
  apply lucas_of_factor_list (3 : ZMod 15953218829842562171705653889094207735018334889) (l := [2, 2, 2, 13, 13, 10883, 23291, 46551627204692585261072333466822173])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_40 | exact prime_witness_41 | exact prime_witness_48 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_50 : Nat.Prime 4924447918684490692922615895565890849334917996028651280204023005145268212621064129458231343 := by
  apply lucas_of_factor_list (5 : ZMod 4924447918684490692922615895565890849334917996028651280204023005145268212621064129458231343) (l := [2, 127, 13723, 225387826428517, 392912631506996195655127, 15953218829842562171705653889094207735018334889])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_26 | exact prime_witness_31 | exact prime_witness_38 | exact prime_witness_49 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_51 : Nat.Prime 513442637793719737606883623735282043515055889937931297079192254608466244920722630393833032746553 := by
  apply lucas_of_factor_list (3 : ZMod 513442637793719737606883623735282043515055889937931297079192254608466244920722630393833032746553) (l := [2, 2, 2, 13033, 4924447918684490692922615895565890849334917996028651280204023005145268212621064129458231343])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_25 | exact prime_witness_50 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor93Part145 : ∀ m q : ℕ, (m = 93 ∨ m = 145) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 93 hq h5
    rw [mul_comm q 93] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (93 * q)) (93 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨93 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 93) 93) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 279 0 = 1 := Nat.choose_zero_right 279
    have hc1 : Nat.choose 279 1 = 279 := by
      have h := Nat.choose_succ_right_eq 279 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((279 - 0 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 279 2 = 38781 := by
      have h := Nat.choose_succ_right_eq 279 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((279 - 1 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 279 3 = 3580779 := by
      have h := Nat.choose_succ_right_eq 279 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((279 - 2 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 279 4 = 247073751 := by
      have h := Nat.choose_succ_right_eq 279 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((279 - 3 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 279 5 = 13589056305 := by
      have h := Nat.choose_succ_right_eq 279 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((279 - 4 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 279 6 = 620566904595 := by
      have h := Nat.choose_succ_right_eq 279 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((279 - 5 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 279 7 = 24202109279205 := by
      have h := Nat.choose_succ_right_eq 279 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((279 - 6 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 279 8 = 822871715492970 := by
      have h := Nat.choose_succ_right_eq 279 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((279 - 7 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 279 9 = 24777581655399430 := by
      have h := Nat.choose_succ_right_eq 279 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((279 - 8 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 279 10 = 668994704695784610 := by
      have h := Nat.choose_succ_right_eq 279 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((279 - 9 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 279 11 = 16359961414833278190 := by
      have h := Nat.choose_succ_right_eq 279 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((279 - 10 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 279 12 = 365372471597943212910 := by
      have h := Nat.choose_succ_right_eq 279 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((279 - 11 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 279 13 = 7504188455126987526690 := by
      have h := Nat.choose_succ_right_eq 279 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((279 - 12 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 279 14 = 142579580647412763007110 := by
      have h := Nat.choose_succ_right_eq 279 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((279 - 13 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 279 15 = 2518905924770958813125610 := by
      have h := Nat.choose_succ_right_eq 279 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((279 - 14 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 279 16 = 41561947758720820416572565 := by
      have h := Nat.choose_succ_right_eq 279 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((279 - 15 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 279 17 = 642987780031975045268152035 := by
      have h := Nat.choose_succ_right_eq 279 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((279 - 16 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 279 18 = 9359044353798747881125324065 := by
      have h := Nat.choose_succ_right_eq 279 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((279 - 17 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 279 19 = 128563714544288062998616293735 := by
      have h := Nat.choose_succ_right_eq 279 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((279 - 18 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 279 20 = 1671328289075744818982011818555 := by
      have h := Nat.choose_succ_right_eq 279 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((279 - 19 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 279 21 = 20613048898600852767444812428845 := by
      have h := Nat.choose_succ_right_eq 279 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((279 - 20 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 279 22 = 241734846174500909727307345756455 := by
      have h := Nat.choose_succ_right_eq 279 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((279 - 21 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 279 23 = 2701124150732466686952955993887345 := by
      have h := Nat.choose_succ_right_eq 279 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((279 - 22 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 279 24 = 28811990941146311327498197268131680 := by
      have h := Nat.choose_succ_right_eq 279 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((279 - 23 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 279 25 = 293882307599692375540481612134943136 := by
      have h := Nat.choose_succ_right_eq 279 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((279 - 24 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 279 26 = 2871004081935456284126243441625982944 := by
      have h := Nat.choose_succ_right_eq 279 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((279 - 25 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 279 27 = 26902371582580386662368132990050877216 := by
      have h := Nat.choose_succ_right_eq 279 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((279 - 26 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 279 28 = 242121344243223479961313196910457894944 := by
      have h := Nat.choose_succ_right_eq 279 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((279 - 27 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 279 29 = 2095601979484451498975503876707756263136 := by
      have h := Nat.choose_succ_right_eq 279 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((279 - 28 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 279 30 = 17463349829037095824795865639231302192800 := by
      have h := Nat.choose_succ_right_eq 279 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((279 - 29 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 279 31 = 140270132497749576141102275618341749871200 := by
      have h := Nat.choose_succ_right_eq 279 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((279 - 30 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 279 32 = 1087093526857559215093542636042148561501800 := by
      have h := Nat.choose_succ_right_eq 279 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((279 - 31 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 279 33 = 8136730337388397761457728215224566505786200 := by
      have h := Nat.choose_succ_right_eq 279 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((279 - 32 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 279 34 = 58871637146986642627017680616036569424217800 := by
      have h := Nat.choose_succ_right_eq 279 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((279 - 33 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 279 35 = 412101460028906498389123764312255985969524600 := by
      have h := Nat.choose_succ_right_eq 279 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((279 - 34 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 279 36 = 2793132117973699600192949958116401682682333400 := by
      have h := Nat.choose_succ_right_eq 279 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((279 - 35 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 279 37 = 18344083909935378455321265941142854294373162600 := by
      have h := Nat.choose_succ_right_eq 279 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((279 - 36 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 279 38 = 116822850163272673320730167309383440506271193400 := by
      have h := Nat.choose_succ_right_eq 279 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((279 - 37 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 279 39 = 721905304855095237699896674911831004154137374600 := by
      have h := Nat.choose_succ_right_eq 279 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((279 - 38 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 279 40 = 4331431829130571426199380049470986024924824247600 := by
      have h := Nat.choose_succ_right_eq 279 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((279 - 39 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 279 41 = 25249078223468452947845166629843064877000804760400 := by
      have h := Nat.choose_succ_right_eq 279 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((279 - 40 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 279 42 = 143078109932987900037789277569110700969671226975600 := by
      have h := Nat.choose_succ_right_eq 279 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((279 - 41 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 279 43 = 788593303584142611836187413578586886739815832400400 := by
      have h := Nat.choose_succ_right_eq 279 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((279 - 42 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 279 44 = 4229727719224037645303187036466966028877194010147600 := by
      have h := Nat.choose_succ_right_eq 279 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((279 - 43 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 279 45 = 22088578089281085481027754523771933706358679830770800 := by
      have h := Nat.choose_succ_right_eq 279 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((279 - 44 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 279 46 = 112363636367212478316532490403535488854085458269573200 := by
      have h := Nat.choose_succ_right_eq 279 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((279 - 45 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 279 47 = 557036750501287392505363197106888700063870463336394800 := by
      have h := Nat.choose_succ_right_eq 279 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((279 - 46 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 279 48 = 2692344294089555730442588786016628716975373906125908200 := by
      have h := Nat.choose_succ_right_eq 279 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((279 - 47 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 279 49 = 12692480243565048443515061419792678237169619843164995800 := by
      have h := Nat.choose_succ_right_eq 279 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((279 - 48 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 279 50 = 58385409120399222840169282531046319890980251278558980680 := by
      have h := Nat.choose_succ_right_eq 279 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((279 - 49 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 279 51 = 262161935070027882948995405874698181471264265544902089720 := by
      have h := Nat.choose_succ_right_eq 279 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((279 - 50 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 279 52 = 1149479253768583794468672164219830487989389472004570701080 := by
      have h := Nat.choose_succ_right_eq 279 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((279 - 51 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 279 53 = 4923241332178651346120539269394368316482856795189387719720 := by
      have h := Nat.choose_succ_right_eq 279 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((279 - 52 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 279 54 = 20604676686525466744874849534872726657872696957644474530680 := by
      have h := Nat.choose_succ_right_eq 279 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((279 - 53 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 279 55 = 84291859172149636683578929915388427236751942099454668534600 := by
      have h := Nat.choose_succ_right_eq 279 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((279 - 54 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 279 56 = 337167436688598546734315719661553708947007768397818674138400 := by
      have h := Nat.choose_succ_right_eq 279 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((279 - 55 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 279 57 = 1319093655816797823188638692710990826231276006187957268997600 := by
      have h := Nat.choose_succ_right_eq 279 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((279 - 56 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 279 58 = 5048944682609122702549617065204137300402470230581491615818400 := by
      have h := Nat.choose_succ_right_eq 279 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((279 - 57 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 279 59 = 18912148726383324021414667312035836328626202050144231306709600 := by
      have h := Nat.choose_succ_right_eq 279 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((279 - 58 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 279 60 = 69344545330072188078520446810798066538296074183862181457935200 := by
      have h := Nat.choose_succ_right_eq 279 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((279 - 59 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 279 61 = 248958285693209986708130784451881583145685905676488815398160800 := by
      have h := Nat.choose_succ_right_eq 279 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((279 - 60 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 279 62 = 875369456147093179070524371137261050415476248991525189625791200 := by
      have h := Nat.choose_succ_right_eq 279 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((279 - 61 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 279 63 = 3015161460062209839020695056139454729208862635415253430933280800 := by
      have h := Nat.choose_succ_right_eq 279 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((279 - 62 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 279 64 = 10176169927709958206694845814470659711079911394526480329399822700 := by
      have h := Nat.choose_succ_right_eq 279 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((279 - 63 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 279 65 = 33659638991656015606759874617095259044341245381895281089553259700 := by
      have h := Nat.choose_succ_right_eq 279 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((279 - 64 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 279 66 = 109138829457793747573433532849369476295288280480690759896430266300 := by
      have h := Nat.choose_succ_right_eq 279 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((279 - 65 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 279 67 = 346963741410598033330467798461428335088006026005778087431935025700 := by
      have h := Nat.choose_succ_right_eq 279 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((279 - 66 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 279 68 = 1081710487927158574500870195203276574097901139900366978464268021300 := by
      have h := Nat.choose_succ_right_eq 279 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((279 - 67 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 279 69 = 3307839318154064626372226249099874741081987543753296122550152934700 := by
      have h := Nat.choose_succ_right_eq 279 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((279 - 68 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 279 70 = 9923517954462193879116678747299624223245962631259888367650458804100 := by
      have h := Nat.choose_succ_right_eq 279 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((279 - 69 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 279 71 = 29211482429332373531484307861769316375470509717370657307590787183900 := by
      have h := Nat.choose_succ_right_eq 279 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((279 - 70 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 279 72 = 84388727018071301313176889378444691751359250294626343333040051864600 := by
      have h := Nat.choose_succ_right_eq 279 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((279 - 71 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 279 73 = 239294061544393963997638576730658235514128285082022644793688914191400 := by
      have h := Nat.choose_succ_right_eq 279 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((279 - 72 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 279 74 = 666142928083042656533966848736697250215005766579684659831079950316600 := by
      have h := Nat.choose_succ_right_eq 279 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((279 - 73 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 279 75 = 1820790670093649927859509386546972483921015761984471403538285197532040 := by
      have h := Nat.choose_succ_right_eq 279 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((279 - 74 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 279 76 = 4887385482882955069517630458626084035787989676905686398971186582849160 := by
      have h := Nat.choose_succ_right_eq 279 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((279 - 75 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 279 77 = 12884925363964154274182843936377857912531972784569536870014946445693240 := by
      have h := Nat.choose_succ_right_eq 279 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((279 - 76 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 279 78 = 33368652865650758504935057373696503824762288493372390355679733102949160 := by
      have h := Nat.choose_succ_right_eq 279 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((279 - 77 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 279 79 = 84899990202478512145467677621683509731357215027441145082172485489782040 := by
      have h := Nat.choose_succ_right_eq 279 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((279 - 78 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 279 80 = 212249975506196280363669194054208774328393037568602862705431213724455100 := by
      have h := Nat.choose_succ_right_eq 279 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((279 - 79 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 279 81 = 521453643527568639411977402676389457917903882421629255288651994211932900 := by
      have h := Nat.choose_succ_right_eq 279 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((279 - 80 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 279 82 = 1259119773395836470775262508901525764240792301457104787160403595780033100 := by
      have h := Nat.choose_succ_right_eq 279 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((279 - 81 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 279 83 = 2988513197096141984852129087392778018740193775747586061091560341791162900 := by
      have h := Nat.choose_succ_right_eq 279 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((279 - 82 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 279 84 = 6973197459890997964654967870583148710393785476744367475880307464179380100 := by
      have h := Nat.choose_succ_right_eq 279 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((279 - 83 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 279 85 = 15997335349161701213031985114867223512079860799590019503490117123705636700 := by
      have h := Nat.choose_succ_right_eq 279 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((279 - 84 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 279 86 = 36087012299271744596839594328886527457482476687447253298570729325568529300 := by
      have h := Nat.choose_succ_right_eq 279 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((279 - 85 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 279 87 = 80055096250108582841264847189368963210277218398589883754300583446376162700 := by
      have h := Nat.choose_succ_right_eq 279 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((279 - 86 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 279 88 = 174665664545691453471850575685895919731513931051468837282110363883002536800 := by
      have h := Nat.choose_succ_right_eq 279 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((279 - 87 : ℕ) = 192) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 279 89 = 374844291328394018124982696134900232232799559896972448549248084288241399200 := by
      have h := Nat.choose_succ_right_eq 279 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((279 - 88 : ℕ) = 191) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 279 90 = 791337948359942927152741247395900490269243515338052946937301511275176287200 := by
      have h := Nat.choose_succ_right_eq 279 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((279 - 89 : ℕ) = 190) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 279 91 = 1643548046593727617932616436899177941328428839548263812869780061879212288800 := by
      have h := Nat.choose_succ_right_eq 279 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((279 - 90 : ℕ) = 189) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 279 92 = 3358554703908921654036216197141798401845050237337756487168680996014042503200 := by
      have h := Nat.choose_succ_right_eq 279 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((279 - 91 : ℕ) = 188) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 279 93 = 6753222899257724186072821815758239797258326821313553366672509099512106968800 := by
      have h := Nat.choose_succ_right_eq 279 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((279 - 92 : ℕ) = 187) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 279 93 = 16896231651 * 399688110269134246617865680667344195449106702195601506474191101247 + 3 :=
      hc93.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 16896231651 * 399688110269134246617865680667344195449106702195601506474191101247 := by
      have hle : 3 ≤ Nat.choose 279 93 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 279 93 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 16896231651 * 399688110269134246617865680667344195449106702195601506474191101247 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 13, 41, 10566749, 399688110269134246617865680667344195449106702195601506474191101247] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_2 | exact prime_witness_21 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 145 hq h5
    rw [mul_comm q 145] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (145 * q)) (145 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨145 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 145) 145) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 435 0 = 1 := Nat.choose_zero_right 435
    have hc1 : Nat.choose 435 1 = 435 := by
      have h := Nat.choose_succ_right_eq 435 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((435 - 0 : ℕ) = 435) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 435 2 = 94395 := by
      have h := Nat.choose_succ_right_eq 435 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((435 - 1 : ℕ) = 434) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 435 3 = 13624345 := by
      have h := Nat.choose_succ_right_eq 435 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((435 - 2 : ℕ) = 433) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 435 4 = 1471429260 := by
      have h := Nat.choose_succ_right_eq 435 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((435 - 3 : ℕ) = 432) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 435 5 = 126837202212 := by
      have h := Nat.choose_succ_right_eq 435 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((435 - 4 : ℕ) = 431) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 435 6 = 9089999491860 := by
      have h := Nat.choose_succ_right_eq 435 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((435 - 5 : ℕ) = 430) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 435 7 = 557087111715420 := by
      have h := Nat.choose_succ_right_eq 435 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((435 - 6 : ℕ) = 429) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 435 8 = 29804160476774970 := by
      have h := Nat.choose_succ_right_eq 435 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((435 - 7 : ℕ) = 428) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 435 9 = 1414041835953656910 := by
      have h := Nat.choose_succ_right_eq 435 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((435 - 8 : ℕ) = 427) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 435 10 = 60238182211625784366 := by
      have h := Nat.choose_succ_right_eq 435 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((435 - 9 : ℕ) = 426) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 435 11 = 2327384312721905305050 := by
      have h := Nat.choose_succ_right_eq 435 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((435 - 10 : ℕ) = 425) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 435 12 = 82234245716173987445100 := by
      have h := Nat.choose_succ_right_eq 435 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((435 - 11 : ℕ) = 424) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 435 13 = 2675775841380122822252100 := by
      have h := Nat.choose_succ_right_eq 435 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((435 - 12 : ℕ) = 423) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 435 14 = 80655528933029416499313300 := by
      have h := Nat.choose_succ_right_eq 435 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((435 - 13 : ℕ) = 422) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 435 15 = 2263731845387025623080726620 := by
      have h := Nat.choose_succ_right_eq 435 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((435 - 14 : ℕ) = 421) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 435 16 = 59422960941409422605869073775 := by
      have h := Nat.choose_succ_right_eq 435 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((435 - 15 : ℕ) = 420) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 435 17 = 1464601213791208710109361288925 := by
      have h := Nat.choose_succ_right_eq 435 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((435 - 16 : ℕ) = 419) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 435 18 = 34011294853595846712539612153925 := by
      have h := Nat.choose_succ_right_eq 435 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((435 - 17 : ℕ) = 418) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 435 19 = 746458418628919372585737803588775 := by
      have h := Nat.choose_succ_right_eq 435 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((435 - 18 : ℕ) = 417) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 435 20 = 15526335107481522949783346314646520 := by
      have h := Nat.choose_succ_right_eq 435 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((435 - 19 : ℕ) = 416) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 435 21 = 306829955695468191626670891456109800 := by
      have h := Nat.choose_succ_right_eq 435 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((435 - 20 : ℕ) = 415) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 435 22 = 5773981893541992333338261321037702600 := by
      have h := Nat.choose_succ_right_eq 435 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((435 - 21 : ℕ) = 414) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 435 23 = 103680631392732297116030518503850920600 := by
      have h := Nat.choose_succ_right_eq 435 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((435 - 22 : ℕ) = 413) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 435 24 = 1779850838908571100491857234316107470300 := by
      have h := Nat.choose_succ_right_eq 435 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((435 - 23 : ℕ) = 412) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 435 25 = 29260747791656908892086132932156806811732 := by
      have h := Nat.choose_succ_right_eq 435 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((435 - 24 : ℕ) = 411) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 435 26 = 461419484406897409452127480853241953569620 := by
      have h := Nat.choose_succ_right_eq 435 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((435 - 25 : ℕ) = 410) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 435 27 = 6989650708237816313552597765517628111480540 := by
      have h := Nat.choose_succ_right_eq 435 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((435 - 26 : ℕ) = 409) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 435 28 = 101849196034322466283194996011828295338716440 := by
      have h := Nat.choose_succ_right_eq 435 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((435 - 27 : ℕ) = 408) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 435 29 = 1429400785723077371629667702648762627684744520 := by
      have h := Nat.choose_succ_right_eq 435 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((435 - 28 : ℕ) = 407) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 435 30 = 19344557300118980429388169575846587561333542504 := by
      have h := Nat.choose_succ_right_eq 435 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((435 - 29 : ℕ) = 406) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 435 31 = 252727280856393131416200279942511869752905958520 := by
      have h := Nat.choose_succ_right_eq 435 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((435 - 30 : ℕ) = 405) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 435 32 = 3190681920811963284129528534274212355630437726315 := by
      have h := Nat.choose_succ_right_eq 435 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((435 - 31 : ℕ) = 404) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 435 33 = 38964994366279430409218181797348714524820194051665 := by
      have h := Nat.choose_succ_right_eq 435 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((435 - 32 : ℕ) = 403) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 435 34 = 460703756918950912485462031839240683499344647316745 := by
      have h := Nat.choose_succ_right_eq 435 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((435 - 33 : ℕ) = 402) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 435 35 = 5278348757842837597333436421929586116663920102114707 := by
      have h := Nat.choose_succ_right_eq 435 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((435 - 34 : ℕ) = 401) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 435 36 = 58648319531587084414815960243662067962932445579052300 := by
      have h := Nat.choose_succ_right_eq 435 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((435 - 35 : ℕ) = 400) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 435 37 = 632450797110898558959772111816788246411082318541672100 := by
      have h := Nat.choose_succ_right_eq 435 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((435 - 36 : ℕ) = 399) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 435 38 = 6624089927635200696473402644817940054516072704725934100 := by
      have h := Nat.choose_succ_right_eq 435 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((435 - 37 : ℕ) = 398) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 435 39 = 67429838494132684012818996153659543631868740096825534300 := by
      have h := Nat.choose_succ_right_eq 435 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((435 - 38 : ℕ) = 397) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 435 40 = 667555401091913571726908061921229481955500526958572789570 := by
      have h := Nat.choose_succ_right_eq 435 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((435 - 39 : ℕ) = 396) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 435 41 = 6431326425153801483710455718509405984693236784113079314150 := by
      have h := Nat.choose_succ_right_eq 435 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((435 - 40 : ℕ) = 395) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 435 42 = 60331966940728518680521894121254903761169887927156029756550 := by
      have h := Nat.choose_succ_right_eq 435 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((435 - 41 : ℕ) = 394) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 435 43 = 551406116458286228870816381154725050654413161752844644054050 := by
      have h := Nat.choose_succ_right_eq 435 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((435 - 42 : ℕ) = 393) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 435 44 = 4912527219355640948121818668469368633102953622888979556117900 := by
      have h := Nat.choose_succ_right_eq 435 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((435 - 43 : ℕ) = 392) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 435 45 = 42684403172623458015902913319367180789850108145546466809824420 := by
      have h := Nat.choose_succ_right_eq 435 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((435 - 44 : ℕ) = 391) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 435 46 = 361889505159198883178307308577243489305250916886154827300685300 := by
      have h := Nat.choose_succ_right_eq 435 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((435 - 45 : ℕ) = 390) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 435 47 = 2995213138445284373539607298649951432760480992951366549360991100 := by
      have h := Nat.choose_succ_right_eq 435 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((435 - 46 : ℕ) = 389) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 435 48 = 24211306202432715352778492330753774081480554693023546274001344725 := by
      have h := Nat.choose_succ_right_eq 435 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((435 - 47 : ℕ) = 388) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 435 49 = 191219908170233894725005643510238991214958666657145151184459600175 := by
      have h := Nat.choose_succ_right_eq 435 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((435 - 48 : ℕ) = 387) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 435 50 = 1476217691074205667277043567899045012179480906593160567144028113351 := by
      have h := Nat.choose_succ_right_eq 435 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((435 - 49 : ℕ) = 386) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 435 51 = 11143996295364101605914936738061418229198042138007192516675506345885 := by
      have h := Nat.choose_succ_right_eq 435 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((435 - 50 : ℕ) = 385) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 435 52 = 82294126488842596474448763604145857692539388096053113969296046861920 := by
      have h := Nat.choose_succ_right_eq 435 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((435 - 51 : ℕ) = 384) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 435 53 = 594691517834466310371959933214865348985709163033742314155478980153120 := by
      have h := Nat.choose_succ_right_eq 435 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((435 - 52 : ℕ) = 383) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 435 54 = 4206891848384557973372012860890343765047053708868325259396166118860960 := by
      have h := Nat.choose_succ_right_eq 435 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((435 - 53 : ℕ) = 382) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 435 55 = 29142287167900301597358852727258563172416862965069671342362532568836832 := by
      have h := Nat.choose_succ_right_eq 435 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((435 - 54 : ℕ) = 381) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 435 56 = 197751234353609189410649357792111678669971570120115626966031471002821360 := by
      have h := Nat.choose_succ_right_eq 435 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((435 - 55 : ℕ) = 380) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 435 57 = 1314872242456454083976072045670356600279284650447786361756595219474899920 := by
      have h := Nat.choose_succ_right_eq 435 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((435 - 56 : ℕ) = 379) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 435 58 = 8569339787043786961085435056265427498371889618435573185241258499336416720 := by
      have h := Nat.choose_succ_right_eq 435 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((435 - 57 : ℕ) = 378) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 435 59 = 54756628808737418378461169766306206218410209934749340522643295834742866160 := by
      have h := Nat.choose_succ_right_eq 435 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((435 - 58 : ℕ) = 377) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 435 60 = 343141540534754488505023330535518892302037315591095867275231320564388627936 := by
      have h := Nat.choose_succ_right_eq 435 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((435 - 59 : ℕ) = 376) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 435 61 = 2109476683615293986711208999193763682184655628633786069314946642813864516000 := by
      have h := Nat.choose_succ_right_eq 435 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((435 - 60 : ℕ) = 375) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 435 62 = 12724907736647095984354712349975284147371954921113483708448226522780408532000 := by
      have h := Nat.choose_succ_right_eq 435 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((435 - 61 : ℕ) = 374) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 435 63 = 75339533107450266701020757246679063285233955326592530527796642745985593372000 := by
      have h := Nat.choose_succ_right_eq 435 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((435 - 62 : ℕ) = 373) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 435 64 = 437911036187054675199683151496322055345422365335819083692817985961041261474750 := by
      have h := Nat.choose_succ_right_eq 435 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((435 - 63 : ℕ) = 372) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 435 65 = 2499461452698419761524345372386699731279256885224444308462084196793020123186650 := by
      have h := Nat.choose_succ_right_eq 435 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((435 - 64 : ℕ) = 371) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 435 66 = 14012132386339625935818299814895134857171591629288551426226835648688143114834250 := by
      have h := Nat.choose_succ_right_eq 435 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((435 - 65 : ℕ) = 370) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 435 67 = 77171296277004805527118695995467235258153989719514559347428393348745146408564750 := by
      have h := Nat.choose_succ_right_eq 435 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((435 - 66 : ℕ) = 369) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 435 68 = 417632897499084829911465884210763861397068650246784674115494834593209027622821000 := by
      have h := Nat.choose_succ_right_eq 435 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((435 - 67 : ℕ) = 368) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 435 69 = 2221322802640059892427651876889135320764118762906811237686762381097213233877903000 := by
      have h := Nat.choose_succ_right_eq 435 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((435 - 68 : ℕ) = 367) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 435 70 = 11614344939518027437550294099163193248566678103198470185619357592594000622847321400 := by
      have h := Nat.choose_succ_right_eq 435 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((435 - 69 : ℕ) = 366) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 435 71 = 59707547928508169221209258397106556841223063488273825602127683398546622920271441000 := by
      have h := Nat.choose_succ_right_eq 435 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((435 - 70 : ℕ) = 365) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 435 72 = 301854825638569077729446806340927592919516598746273229432978843848207926985816729500 := by
      have h := Nat.choose_succ_right_eq 435 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((435 - 71 : ℕ) = 364) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 435 73 = 1501004132969870893366975215092557756572390758149276469646182470094513390354129764500 := by
      have h := Nat.choose_succ_right_eq 435 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((435 - 72 : ℕ) = 363) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 435 74 = 7342749947771530586470878754912241998367641276351865973134027759110997936597229388500 := by
      have h := Nat.choose_succ_right_eq 435 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((435 - 73 : ℕ) = 362) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 435 75 = 35343103081940300556213163073644258152142913343506981550685120280520936734821330789980 := by
      have h := Nat.choose_succ_right_eq 435 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((435 - 74 : ℕ) = 361) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 435 76 = 167414698809190897371536035611999117562782221100822544187455832907730752954416830057800 := by
      have h := Nat.choose_succ_right_eq 435 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((435 - 75 : ℕ) = 360) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 435 77 = 780543855487006911121836841359840041623880745132406407315540831349030393644618727152600 := by
      have h := Nat.choose_succ_right_eq 435 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((435 - 76 : ℕ) = 359) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 435 78 = 3582496157235236848482276784702855575658324445607711459217482277217344627240685952828600 := by
      have h := Nat.choose_succ_right_eq 435 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((435 - 77 : ℕ) = 358) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 435 79 = 16189254786493412087445225470112904310253440849138645454944824974260658631961074495693800 := by
      have h := Nat.choose_succ_right_eq 435 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((435 - 78 : ℕ) = 357) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 435 80 = 72042183799895683789131253342002424180627811778666972274504471135459930912226781505837410 := by
      have h := Nat.choose_succ_right_eq 435 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((435 - 79 : ℕ) = 356) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 435 81 = 315740435172382317841254258474208155359541644215145372314186262383805870047413672031756550 := by
      have h := Nat.choose_succ_right_eq 435 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((435 - 80 : ℕ) = 355) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 435 82 = 1363074561597845616046390335364264475576557829904408070722218742486186317033956584137095350 := by
      have h := Nat.choose_succ_right_eq 435 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((435 - 81 : ℕ) = 354) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 435 83 = 5797172533060716897161154076910666986488251975376578903192086940935226143529959930125236850 := by
      have h := Nat.choose_succ_right_eq 435 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((435 - 82 : ℕ) = 353) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 435 84 = 24292913471873480330961026608006604514807913039673283022900173847728566696696974945286706800 := by
      have h := Nat.choose_succ_right_eq 435 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((435 - 83 : ℕ) = 352) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 435 85 = 100315442689736371719615533404827272761147970316768498129858364947679140124007508303478048080 := by
      have h := Nat.choose_succ_right_eq 435 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((435 - 84 : ℕ) = 351) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 435 86 = 408260522574508489556574845252204017051183600126383422621516601531252314458170091932759498000 := by
      have h := Nat.choose_succ_right_eq 435 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((435 - 85 : ℕ) = 350) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 435 87 = 1637734739982798423623501390724358643113368694759859936723095332579391468343693817063598446000 := by
      have h := Nat.choose_succ_right_eq 435 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((435 - 86 : ℕ) = 349) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 435 88 = 6476496471750157402511119136046327361402867111095809749768604269745775352086425549296957491000 := by
      have h := Nat.choose_succ_right_eq 435 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((435 - 87 : ℕ) = 348) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 435 89 = 25251059277497804704172565620315456116930279635396022282805681815750382552516737815798249993000 := by
      have h := Nat.choose_succ_right_eq 435 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((435 - 88 : ℕ) = 347) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 435 90 = 97076294555713782529374530051434975738420852820522485665008510091662581813008792047402161084200 := by
      have h := Nat.choose_succ_right_eq 435 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((435 - 89 : ℕ) = 346) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 435 91 = 368036501337596208490485855689506226700606529923958874224482812984874623357011354465425775539000 := by
      have h := Nat.choose_succ_right_eq 435 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((435 - 90 : ℕ) = 345) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 435 92 = 1376136483262316257833990590839023282445746155367846225361109648552139896030564194957678986798000 := by
      have h := Nat.choose_succ_right_eq 435 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((435 - 91 : ℕ) = 344) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 435 93 = 5075428104935209424054395404922419202998827218184637153751189348961118111166489450220256908298000 := by
      have h := Nat.choose_succ_right_eq 435 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((435 - 92 : ℕ) = 343) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 435 94 = 18465919275402570457729821579611354972612754347012190495562837844092578659775950978460934708914000 := by
      have h := Nat.choose_succ_right_eq 435 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((435 - 93 : ℕ) = 342) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 435 95 = 66282931293813437116693359564710232059588939287696389041967660050900729715616834564791355113049200 := by
      have h := Nat.choose_succ_right_eq 435 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((435 - 94 : ℕ) = 341) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 435 96 = 234752048332255923121622315125015405211044159977258044523635462680273417742809622416969382692049250 := by
      have h := Nat.choose_succ_right_eq 435 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((435 - 95 : ℕ) = 340) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 435 97 = 820422107058090288022989328117321880067463610642169866943427029367141119740334659787140419923759750 := by
      have h := Nat.choose_succ_right_eq 435 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((435 - 96 : ℕ) = 339) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 435 98 = 2829619103935046095426228499016885667987782657112789949253860570674425494614623622531157774839089750 := by
      have h := Nat.choose_succ_right_eq 435 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((435 - 97 : ℕ) = 338) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc99 : Nat.choose 435 99 = 9632137757839500345036757617865560304160431873202123362611626387043246380657860210030304748694679250 := by
      have h := Nat.choose_succ_right_eq 435 98
      rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
        show ((435 - 98 : ℕ) = 337) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc100 : Nat.choose 435 100 = 32363982866340721159323505596028282621979051093959134498375064660465307839010410305701823955614122280 := by
      have h := Nat.choose_succ_right_eq 435 99
      rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
        show ((435 - 99 : ℕ) = 336) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc101 : Nat.choose 435 101 = 107345883764595461271023508660093808696663189272042673831244026349068100258103836162476346783472583800 := by
      have h := Nat.choose_succ_right_eq 435 100
      rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
        show ((435 - 100 : ℕ) = 335) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc102 : Nat.choose 435 102 = 351505148797792981024724038161483648085152011930022088819955929417536720453006679198697057114508264600 := by
      have h := Nat.choose_succ_right_eq 435 101
      rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
        show ((435 - 101 : ℕ) = 334) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc103 : Nat.choose 435 103 = 1136419558734612259041098103958971405945200193909683063854808975689706096221856545370544854554672350600 := by
      have h := Nat.choose_succ_right_eq 435 102
      rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
        show ((435 - 102 : ℕ) = 333) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc104 : Nat.choose 435 104 = 3627800899037416057708120870330562565132754465173219011536505576240215614862080510221354728001454042300 := by
      have h := Nat.choose_succ_right_eq 435 103
      rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
        show ((435 - 103 : ℕ) = 332) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc105 : Nat.choose 435 105 = 11436210453156044905727504838851582943418492647355576122081746149862013033517606179840651571128393219060 := by
      have h := Nat.choose_succ_right_eq 435 104
      rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
        show ((435 - 104 : ℕ) = 331) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc106 : Nat.choose 435 106 = 35603296693787686970661099970009645012529269562522076606480907825042116047743490937239764325211035493300 := by
      have h := Nat.choose_succ_right_eq 435 105
      rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
        show ((435 - 105 : ℕ) = 330) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc107 : Nat.choose 435 107 = 109471818806132233769602821403113768309552613888502459846095501630269683922501014190204508999947950255100 := by
      have h := Nat.choose_succ_right_eq 435 106
      rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
        show ((435 - 106 : ℕ) = 329) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc108 : Nat.choose 435 108 = 332469968226031228485460420557604777829011642179896359532586338284522743764632709762843323629471552626600 := by
      have h := Nat.choose_succ_right_eq 435 107
      rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
        show ((435 - 107 : ℕ) = 328) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc109 : Nat.choose 435 109 = 997409904678093685456381261672814333487034926539689078597759014853568231293898129288529970888414657879800 := by
      have h := Nat.choose_succ_right_eq 435 108
      rw [hc108, show ((108 + 1 : ℕ) = 109) from rfl,
        show ((435 - 108 : ℕ) = 327) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc110 : Nat.choose 435 110 = 2955960262955077649625275375503067933788848964108533087480631262202393121834643546800552459178392531534680 := by
      have h := Nat.choose_succ_right_eq 435 109
      rw [hc109, show ((109 + 1 : ℕ) = 110) from rfl,
        show ((435 - 109 : ℕ) = 326) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc111 : Nat.choose 435 111 = 8654838607751353478632563036382856562895278498515975256136983425367367248614947321713329272369167322061000 := by
      have h := Nat.choose_succ_right_eq 435 110
      rw [hc110, show ((110 + 1 : ℕ) = 111) from rfl,
        show ((435 - 110 : ℕ) = 325) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc112 : Nat.choose 435 112 = 25037211686709272563187057355250406485518484227849785562396273480527026683493240466384988252210805467390750 := by
      have h := Nat.choose_succ_right_eq 435 111
      rw [hc111, show ((111 + 1 : ℕ) = 112) from rfl,
        show ((435 - 111 : ℕ) = 324) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc113 : Nat.choose 435 113 = 71566543139885796795658579873857356591349295624738767581008817116904686891755014784445585889062744831568250 := by
      have h := Nat.choose_succ_right_eq 435 112
      rw [hc112, show ((112 + 1 : ℕ) = 113) from rfl,
        show ((435 - 112 : ℕ) = 323) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc114 : Nat.choose 435 114 = 202144095535466899721070725608614638793109413957595466325305606242485168238115041759574374177878981015482250 := by
      have h := Nat.choose_succ_right_eq 435 113
      rw [hc113, show ((113 + 1 : ℕ) = 114) from rfl,
        show ((435 - 113 : ℕ) = 322) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc115 : Nat.choose 435 115 = 564245692755520650525771329742306948283374972872940388612374779163806426125521116563681514009557851356259150 := by
      have h := Nat.choose_succ_right_eq 435 114
      rw [hc114, show ((114 + 1 : ℕ) = 115) from rfl,
        show ((435 - 114 : ℕ) = 321) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc116 : Nat.choose 435 116 = 1556539842084194898002127806185674340092068890683973485827240770107052210001437562934293831750504417534508000 := by
      have h := Nat.choose_succ_right_eq 435 115
      rw [hc115, show ((115 + 1 : ℕ) = 116) from rfl,
        show ((435 - 115 : ℕ) = 320) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc117 : Nat.choose 435 117 = 4243899227562890362928878377548975337515982701950320871614442783454270555474004979282390874601802642679556000 := by
      have h := Nat.choose_succ_right_eq 435 116
      rw [hc116, show ((116 + 1 : ℕ) = 117) from rfl,
        show ((435 - 116 : ℕ) = 319) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc118 : Nat.choose 435 118 = 11436948765805077418740536644581136926526122874747474891299939026597102005429945622133900831554010511627956000 := by
      have h := Nat.choose_succ_right_eq 435 117
      rw [hc117, show ((117 + 1 : ℕ) = 118) from rfl,
        show ((435 - 117 : ℕ) = 318) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc119 : Nat.choose 435 119 = 30466493771094197829754202658253952989149419758781088575983871188498162485052880354760055156324549009966908000 := by
      have h := Nat.choose_succ_right_eq 435 118
      rw [hc118, show ((118 + 1 : ℕ) = 119) from rfl,
        show ((435 - 118 : ℕ) = 317) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc120 : Nat.choose 435 120 = 80228433597214720951686067000068742871426805364790199916757527463045161210639251600868145244987979059579524400 := by
      have h := Nat.choose_succ_right_eq 435 119
      rw [hc119, show ((119 + 1 : ℕ) = 120) from rfl,
        show ((435 - 119 : ℕ) = 316) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc121 : Nat.choose 435 121 = 208859145315063116527116620702658297557846642065362917138666290502968808110341853341103022745216639700558266000 := by
      have h := Nat.choose_succ_right_eq 435 120
      rw [hc120, show ((120 + 1 : ℕ) = 121) from rfl,
        show ((435 - 120 : ℕ) = 315) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc122 : Nat.choose 435 122 = 537555505155162447455037859841268077321015127938720950668370616540427915956125753681199583131131351360453242000 := by
      have h := Nat.choose_succ_right_eq 435 121
      rw [hc121, show ((121 + 1 : ℕ) = 122) from rfl,
        show ((435 - 121 : ℕ) = 314) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc123 : Nat.choose 435 123 = 1367925797671267041084771139270869172369737683291216728123577259976861282067214316278174548943448072974161502000 := by
      have h := Nat.choose_succ_right_eq 435 122
      rw [hc122, show ((122 + 1 : ℕ) = 123) from rfl,
        show ((435 - 122 : ℕ) = 313) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc124 : Nat.choose 435 124 = 3441877813495446103374585447197670820801275461184351767536742783167586451652990860312826284438353215870470876000 := by
      have h := Nat.choose_succ_right_eq 435 123
      rw [hc123, show ((123 + 1 : ℕ) = 124) from rfl,
        show ((435 - 123 : ℕ) = 312) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc125 : Nat.choose 435 125 = 8563391999976669905195968592627805002153573347426667197631416044520955091712641260458311795682622801085731539488 := by
      have h := Nat.choose_succ_right_eq 435 124
      rw [hc124, show ((124 + 1 : ℕ) = 125) from rfl,
        show ((435 - 124 : ℕ) = 311) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc126 : Nat.choose 435 126 = 21068662857085457703259922727893805957679426489700530406870944236519810146277133259857751243346135462988704581280 := by
      have h := Nat.choose_succ_right_eq 435 125
      rw [hc125, show ((125 + 1 : ℕ) = 126) from rfl,
        show ((435 - 125 : ℕ) = 310) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc127 : Nat.choose 435 127 = 51261549786137058506356819865505401897031045553680818076560013929800167993697906907842875072393353213098501697760 := by
      have h := Nat.choose_succ_right_eq 435 126
      rw [hc126, show ((126 + 1 : ℕ) = 127) from rfl,
        show ((435 - 126 : ℕ) = 309) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc128 : Nat.choose 435 128 = 123348104172892297030921097801372373314730953363544468496722533518581654234835588496996918142946506169018269710235 := by
      have h := Nat.choose_succ_right_eq 435 127
      rw [hc127, show ((127 + 1 : ℕ) = 128) from rfl,
        show ((435 - 127 : ℕ) = 308) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc129 : Nat.choose 435 129 = 293549364194402598360409124224971462074592268857427533554215641784531533721662989678899642402206026309214021713505 := by
      have h := Nat.choose_succ_right_eq 435 128
      rw [hc128, show ((128 + 1 : ℕ) = 129) from rfl,
        show ((435 - 128 : ℕ) = 307) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc130 : Nat.choose 435 130 = 690970041872978423832963015483394364575578725156714040519922972200512687067914421859563773654423415773996081879481 := by
      have h := Nat.choose_succ_right_eq 435 129
      rw [hc129, show ((129 + 1 : ℕ) = 130) from rfl,
        show ((435 - 129 : ℕ) = 306) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc131 : Nat.choose 435 131 = 1608747044055407780679799387194162451874439016586242613424248141382873050043617547077610312706863677947090114299555 := by
      have h := Nat.choose_succ_right_eq 435 130
      rw [hc130, show ((130 + 1 : ℕ) = 131) from rfl,
        show ((435 - 130 : ℕ) = 305) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc132 : Nat.choose 435 132 = 3704993192370030040353477376568374131589617129107710261219480568033283387979240411451466174718837561332692384447460 := by
      have h := Nat.choose_succ_right_eq 435 131
      rw [hc131, show ((131 + 1 : ℕ) = 132) from rfl,
        show ((435 - 131 : ℕ) = 304) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc133 : Nat.choose 435 133 = 8440698776602399264865440940603138059185368346764182023680470767775074184644434922329280082254193842735381898402860 := by
      have h := Nat.choose_succ_right_eq 435 132
      rw [hc132, show ((132 + 1 : ℕ) = 133) from rfl,
        show ((435 - 132 : ℕ) = 303) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc134 : Nat.choose 435 134 = 19023067392044213268577337045239908163238665975543156501130613222896062714646413033906287946572884630642427860579580 := by
      have h := Nat.choose_succ_right_eq 435 133
      rw [hc133, show ((133 + 1 : ℕ) = 134) from rfl,
        show ((435 - 133 : ℕ) = 302) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc135 : Nat.choose 435 135 = 42414394703743023658087247782349721163961766360285111902520848741420110200804224616339204977173616843136079896551508 := by
      have h := Nat.choose_succ_right_eq 435 134
      rw [hc134, show ((134 + 1 : ℕ) = 135) from rfl,
        show ((435 - 134 : ℕ) = 301) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc136 : Nat.choose 435 136 = 93561164787668434539898340696359679038150955206511276255560695753132596031185789594865893332000625389270764477687150 := by
      have h := Nat.choose_succ_right_eq 435 135
      rw [hc135, show ((135 + 1 : ℕ) = 136) from rfl,
        show ((435 - 135 : ℕ) = 300) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc137 : Nat.choose 435 137 = 204195534828561035966639444293514919944577632166035559127099620658296687688500372911422643111446620375123785246923050 := by
      have h := Nat.choose_succ_right_eq 435 136
      rw [hc136, show ((136 + 1 : ℕ) = 137) from rfl,
        show ((435 - 136 : ℕ) = 299) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc138 : Nat.choose 435 138 = 440943981006602816797525756517880044518000973807815917535331064899800093704152979185535852516022412114397739156399050 := by
      have h := Nat.choose_succ_right_eq 435 137
      rw [hc137, show ((137 + 1 : ℕ) = 138) from rfl,
        show ((435 - 137 : ℕ) = 298) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc139 : Nat.choose 435 139 = 942160880280295227258022659610146569941340210222455593582685800541299480792326869194993871922724146748029701650723150 := by
      have h := Nat.choose_succ_right_eq 435 138
      rw [hc138, show ((138 + 1 : ℕ) = 139) from rfl,
        show ((435 - 138 : ℕ) = 297) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc140 : Nat.choose 435 140 = 1991997289735481337631247908890024176447405015898906112146249978287318902246633952012272757779473910267262797775814660 := by
      have h := Nat.choose_succ_right_eq 435 139
      rw [hc139, show ((139 + 1 : ℕ) = 140) from rfl,
        show ((435 - 139 : ℕ) = 296) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc141 : Nat.choose 435 141 = 4167653904056503507810057681720263347886414749575725553781161302090489901863524935061138039325849670417322874779186700 := by
      have h := Nat.choose_succ_right_eq 435 140
      rw [hc140, show ((140 + 1 : ℕ) = 141) from rfl,
        show ((435 - 140 : ℕ) = 295) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc142 : Nat.choose 435 142 = 8628804561919803037296879988913784678018351664614530371913108611370450923576593879633623827899998613399245952007611900 := by
      have h := Nat.choose_succ_right_eq 435 141
      rw [hc141, show ((141 + 1 : ℕ) = 142) from rfl,
        show ((435 - 141 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc143 : Nat.choose 435 143 = 17679998158339176852643257599662509864750888375748653139654131630290504339915678368759802668354542613468385062505106900 := by
      have h := Nat.choose_succ_right_eq 435 142
      rw [hc142, show ((142 + 1 : ℕ) = 143) from rfl,
        show ((435 - 142 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc144 : Nat.choose 435 144 = 35851107376632219728971050132648978336855968095268102199854211361422411578162347803318488744163378077310891932302022325 := by
      have h := Nat.choose_succ_right_eq 435 143
      rw [hc143, show ((143 + 1 : ℕ) = 144) from rfl,
        show ((435 - 143 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc145 : Nat.choose 435 145 = 71949463769655006490555693714488639282931632522227708552810865559820150132725815246659863617596848417223927946895782735 := by
      have h := Nat.choose_succ_right_eq 435 144
      rw [hc144, show ((144 + 1 : ℕ) = 145) from rfl,
        show ((435 - 144 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 435 145 = 140131454759628591164844 * 513442637793719737606883623735282043515055889937931297079192254608466244920722630393833032746553 + 3 :=
      hc145.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 140131454759628591164844 * 513442637793719737606883623735282043515055889937931297079192254608466244920722630393833032746553 := by
      have hle : 3 ≤ Nat.choose 435 145 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 435 145 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 140131454759628591164844 * 513442637793719737606883623735282043515055889937931297079192254608466244920722630393833032746553 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [2, 2, 3, 109, 2069, 579473, 89358154489, 513442637793719737606883623735282043515055889937931297079192254608466244920722630393833032746553] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_23 | exact prime_witness_24 | exact prime_witness_51 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
