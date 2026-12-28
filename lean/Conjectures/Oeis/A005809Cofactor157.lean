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

private theorem cert_0 : Nat.Prime 5419 := by
  apply lucas_of_factor_list (3 : ZMod 5419) (l := [2, 3, 3, 7, 43])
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

private theorem cert_1 : Nat.Prime 12277 := by
  apply lucas_of_factor_list (2 : ZMod 12277) (l := [2, 2, 3, 3, 11, 31])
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

private theorem cert_2 : Nat.Prime 2138239 := by
  apply lucas_of_factor_list (3 : ZMod 2138239) (l := [2, 3, 3, 3, 3, 67, 197])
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

private theorem cert_3 : Nat.Prime 564495097 := by
  apply lucas_of_factor_list (5 : ZMod 564495097) (l := [2, 2, 2, 3, 11, 2138239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_2 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_4 : Nat.Prime 16333 := by
  apply lucas_of_factor_list (2 : ZMod 16333) (l := [2, 2, 3, 1361])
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

private theorem cert_5 : Nat.Prime 195997 := by
  apply lucas_of_factor_list (2 : ZMod 195997) (l := [2, 2, 3, 16333])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_6 : Nat.Prime 1126590757 := by
  apply lucas_of_factor_list (2 : ZMod 1126590757) (l := [2, 2, 3, 479, 195997])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_5 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_7 : Nat.Prime 269201 := by
  apply lucas_of_factor_list (6 : ZMod 269201) (l := [2, 2, 2, 2, 5, 5, 673])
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

private theorem cert_8 : Nat.Prime 327473 := by
  apply lucas_of_factor_list (3 : ZMod 327473) (l := [2, 2, 2, 2, 97, 211])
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

private theorem cert_9 : Nat.Prime 25367 := by
  apply lucas_of_factor_list (5 : ZMod 25367) (l := [2, 11, 1153])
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

private theorem cert_10 : Nat.Prime 48871 := by
  apply lucas_of_factor_list (3 : ZMod 48871) (l := [2, 3, 3, 3, 5, 181])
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

private theorem cert_11 : Nat.Prime 140590626767743 := by
  apply lucas_of_factor_list (3 : ZMod 140590626767743) (l := [2, 3, 41, 461, 25367, 48871])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_9 | exact cert_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_12 : Nat.Prime 178037 := by
  apply lucas_of_factor_list (2 : ZMod 178037) (l := [2, 2, 47, 947])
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

private theorem cert_13 : Nat.Prime 3560741 := by
  apply lucas_of_factor_list (2 : ZMod 3560741) (l := [2, 2, 5, 178037])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_12 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_14 : Nat.Prime 532235089 := by
  apply lucas_of_factor_list (17 : ZMod 532235089) (l := [2, 2, 2, 2, 3, 3, 7, 11, 23, 2087])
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

private theorem cert_15 : Nat.Prime 10903 := by
  apply lucas_of_factor_list (3 : ZMod 10903) (l := [2, 3, 23, 79])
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

private theorem cert_16 : Nat.Prime 47209991 := by
  apply lucas_of_factor_list (11 : ZMod 47209991) (l := [2, 5, 433, 10903])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_17 : Nat.Prime 2823063041819 := by
  apply lucas_of_factor_list (2 : ZMod 2823063041819) (l := [2, 29, 1031, 47209991])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_16 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_18 : Nat.Prime 64201579227240275383877354773 := by
  apply lucas_of_factor_list (2 : ZMod 64201579227240275383877354773) (l := [2, 2, 3, 3560741, 532235089, 2823063041819])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_13 | exact cert_14 | exact cert_17 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_19 : Nat.Prime 10657 := by
  apply lucas_of_factor_list (7 : ZMod 10657) (l := [2, 2, 2, 2, 2, 3, 3, 37])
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

private theorem cert_20 : Nat.Prime 1937077 := by
  apply lucas_of_factor_list (2 : ZMod 1937077) (l := [2, 2, 3, 337, 479])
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

private theorem cert_21 : Nat.Prime 9283 := by
  apply lucas_of_factor_list (2 : ZMod 9283) (l := [2, 3, 7, 13, 17])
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

private theorem cert_22 : Nat.Prime 54305551 := by
  apply lucas_of_factor_list (3 : ZMod 54305551) (l := [2, 3, 3, 5, 5, 13, 9283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_21 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_23 : Nat.Prime 8161 := by
  apply lucas_of_factor_list (7 : ZMod 8161) (l := [2, 2, 2, 2, 2, 3, 5, 17])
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

private theorem cert_24 : Nat.Prime 760490947 := by
  apply lucas_of_factor_list (2 : ZMod 760490947) (l := [2, 3, 3, 31, 167, 8161])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_23 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_25 : Nat.Prime 1055371311699251 := by
  apply lucas_of_factor_list (2 : ZMod 1055371311699251) (l := [2, 5, 5, 5, 7, 13, 61, 760490947])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_24 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_26 : Nat.Prime 1031625370645570293161419 := by
  apply lucas_of_factor_list (7 : ZMod 1031625370645570293161419) (l := [2, 3, 3, 54305551, 1055371311699251])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_22 | exact cert_25 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_27 : Nat.Prime 53879602823904080288718438584701781231 := by
  apply lucas_of_factor_list (11 : ZMod 53879602823904080288718438584701781231) (l := [2, 5, 11, 23, 10657, 1937077, 1031625370645570293161419])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_19 | exact cert_20 | exact cert_26 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_28 : Nat.Prime 74083649617105282622053812174420146704801118700234355426555984640323619715066186964094538242497 := by
  apply lucas_of_factor_list (5 : ZMod 74083649617105282622053812174420146704801118700234355426555984640323619715066186964094538242497) (l := [2, 2, 2, 2, 2, 2, 3, 3, 3, 269201, 327473, 140590626767743, 64201579227240275383877354773, 53879602823904080288718438584701781231])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_7 | exact cert_8 | exact cert_11 | exact cert_18 | exact cert_27 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor157 : ∀ m q : ℕ, (m = 157) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl
  have hdesc := A005809JacobsthalDescent q 157 hq h5
  rw [mul_comm q 157] at hdesc
  have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (157 * q)) (157 * q)) 3 :=
    Nat.ModEq.of_dvd ⟨157 ^ 3, by ring⟩ hmod
  have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 157) 157) 3 :=
    hdesc.symm.trans hmodq
  have hc0 : Nat.choose 471 0 = 1 := Nat.choose_zero_right 471
  have hc1 : Nat.choose 471 1 = 471 := by
    have h := Nat.choose_succ_right_eq 471 0
    rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
      show ((471 - 0 : ℕ) = 471) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc2 : Nat.choose 471 2 = 110685 := by
    have h := Nat.choose_succ_right_eq 471 1
    rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
      show ((471 - 1 : ℕ) = 470) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc3 : Nat.choose 471 3 = 17303755 := by
    have h := Nat.choose_succ_right_eq 471 2
    rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
      show ((471 - 2 : ℕ) = 469) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc4 : Nat.choose 471 4 = 2024539335 := by
    have h := Nat.choose_succ_right_eq 471 3
    rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
      show ((471 - 3 : ℕ) = 468) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc5 : Nat.choose 471 5 = 189091973889 := by
    have h := Nat.choose_succ_right_eq 471 4
    rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
      show ((471 - 4 : ℕ) = 467) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc6 : Nat.choose 471 6 = 14686143305379 := by
    have h := Nat.choose_succ_right_eq 471 5
    rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
      show ((471 - 5 : ℕ) = 466) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc7 : Nat.choose 471 7 = 975579519571605 := by
    have h := Nat.choose_succ_right_eq 471 6
    rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
      show ((471 - 6 : ℕ) = 465) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc8 : Nat.choose 471 8 = 56583612135153090 := by
    have h := Nat.choose_succ_right_eq 471 7
    rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
      show ((471 - 7 : ℕ) = 464) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc9 : Nat.choose 471 9 = 2910912490952875630 := by
    have h := Nat.choose_succ_right_eq 471 8
    rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
      show ((471 - 8 : ℕ) = 463) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc10 : Nat.choose 471 10 = 134484157082022854106 := by
    have h := Nat.choose_succ_right_eq 471 9
    rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
      show ((471 - 9 : ℕ) = 462) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc11 : Nat.choose 471 11 = 5636108764982957794806 := by
    have h := Nat.choose_succ_right_eq 471 10
    rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
      show ((471 - 10 : ℕ) = 461) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc12 : Nat.choose 471 12 = 216050835991013382134230 := by
    have h := Nat.choose_succ_right_eq 471 11
    rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
      show ((471 - 11 : ℕ) = 460) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc13 : Nat.choose 471 13 = 7628256439990395569200890 := by
    have h := Nat.choose_succ_right_eq 471 12
    rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
      show ((471 - 12 : ℕ) = 459) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc14 : Nat.choose 471 14 = 249552960679685797906714830 := by
    have h := Nat.choose_succ_right_eq 471 13
    rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
      show ((471 - 13 : ℕ) = 458) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc15 : Nat.choose 471 15 = 7603046868707760642891245154 := by
    have h := Nat.choose_succ_right_eq 471 14
    rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
      show ((471 - 14 : ℕ) = 457) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc16 : Nat.choose 471 16 = 216686835758171178322400486889 := by
    have h := Nat.choose_succ_right_eq 471 15
    rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
      show ((471 - 15 : ℕ) = 456) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc17 : Nat.choose 471 17 = 5799559427645169772746601266735 := by
    have h := Nat.choose_succ_right_eq 471 16
    rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
      show ((471 - 16 : ℕ) = 455) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc18 : Nat.choose 471 18 = 146277776675050393157053165283205 := by
    have h := Nat.choose_succ_right_eq 471 17
    rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
      show ((471 - 17 : ℕ) = 454) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc19 : Nat.choose 471 19 = 3487570149147254110533951782804835 := by
    have h := Nat.choose_succ_right_eq 471 18
    rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
      show ((471 - 18 : ℕ) = 453) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc20 : Nat.choose 471 20 = 78819085370727942898067310291389271 := by
    have h := Nat.choose_succ_right_eq 471 19
    rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
      show ((471 - 19 : ℕ) = 452) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc21 : Nat.choose 471 21 = 1692733690580871535572778901972217201 := by
    have h := Nat.choose_succ_right_eq 471 20
    rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
      show ((471 - 20 : ℕ) = 451) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc22 : Nat.choose 471 22 = 34624098216426917773079568449431715475 := by
    have h := Nat.choose_succ_right_eq 471 21
    rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
      show ((471 - 21 : ℕ) = 450) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc23 : Nat.choose 471 23 = 675922613007638525222292444947601749925 := by
    have h := Nat.choose_succ_right_eq 471 22
    rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
      show ((471 - 22 : ℕ) = 449) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc24 : Nat.choose 471 24 = 12617222109475919137482792305688565998600 := by
    have h := Nat.choose_succ_right_eq 471 23
    rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
      show ((471 - 23 : ℕ) = 448) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc25 : Nat.choose 471 25 = 225595931317429434178192326425711560054968 := by
    have h := Nat.choose_succ_right_eq 471 24
    rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
      show ((471 - 24 : ℕ) = 447) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc26 : Nat.choose 471 26 = 3869837898752827986287452984071821376327528 := by
    have h := Nat.choose_succ_right_eq 471 25
    rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
      show ((471 - 25 : ℕ) = 446) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc27 : Nat.choose 471 27 = 63780661664629942736959873255998537498731480 := by
    have h := Nat.choose_succ_right_eq 471 26
    rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
      show ((471 - 26 : ℕ) = 445) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc28 : Nat.choose 471 28 = 1011379063539131949114649418773691094622742040 := by
    have h := Nat.choose_succ_right_eq 471 27
    rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
      show ((471 - 27 : ℕ) = 444) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc29 : Nat.choose 471 29 = 15449687074063291498544472155749832928202576680 := by
    have h := Nat.choose_succ_right_eq 471 28
    rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
      show ((471 - 28 : ℕ) = 443) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc30 : Nat.choose 471 30 = 227625389557865828078555223094714205142184629752 := by
    have h := Nat.choose_succ_right_eq 471 29
    rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
      show ((471 - 29 : ℕ) = 442) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc31 : Nat.choose 471 31 = 3238154735323188070407833980153837563474303926472 := by
    have h := Nat.choose_succ_right_eq 471 30
    rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
      show ((471 - 30 : ℕ) = 441) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc32 : Nat.choose 471 32 = 44524627610693835968107717227115266497771678988990 := by
    have h := Nat.choose_succ_right_eq 471 31
    rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
      show ((471 - 31 : ℕ) = 440) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc33 : Nat.choose 471 33 = 592312470336199817878766298869806120985508093217170 := by
    have h := Nat.choose_succ_right_eq 471 32
    rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
      show ((471 - 32 : ℕ) = 439) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc34 : Nat.choose 471 34 = 7630378294331044712673518791322796499754486612621190 := by
    have h := Nat.choose_succ_right_eq 471 33
    rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
      show ((471 - 33 : ℕ) = 438) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc35 : Nat.choose 471 35 = 95270723274933329698237934623087487725506018563298858 := by
    have h := Nat.choose_succ_right_eq 471 34
    rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
      show ((471 - 34 : ℕ) = 437) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc36 : Nat.choose 471 36 = 1153834315218636993011992763768504018008906224822175058 := by
    have h := Nat.choose_succ_right_eq 471 35
    rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
      show ((471 - 35 : ℕ) = 436) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc37 : Nat.choose 471 37 = 13565349381624515998924779790251331022537140751287733790 := by
    have h := Nat.choose_succ_right_eq 471 36
    rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
      show ((471 - 36 : ℕ) = 435) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc38 : Nat.choose 471 38 = 154930569253290524829825116551817833257397870685759906970 := by
    have h := Nat.choose_succ_right_eq 471 37
    rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
      show ((471 - 37 : ℕ) = 434) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc39 : Nat.choose 471 39 = 1720126576581405057726007063254797994883417384793180505590 := by
    have h := Nat.choose_succ_right_eq 471 38
    rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
      show ((471 - 38 : ℕ) = 433) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc40 : Nat.choose 471 40 = 18577367027079174623440876283151818344740907755766349460372 := by
    have h := Nat.choose_succ_right_eq 471 39
    rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
      show ((471 - 39 : ℕ) = 432) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc41 : Nat.choose 471 41 = 195288907040759128358610187269230090404471493725251137010252 := by
    have h := Nat.choose_succ_right_eq 471 40
    rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
      show ((471 - 40 : ℕ) = 431) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc42 : Nat.choose 471 42 = 1999386429226819647481009060137355687474351007187094974152580 := by
    have h := Nat.choose_succ_right_eq 471 41
    rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
      show ((471 - 41 : ℕ) = 430) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc43 : Nat.choose 471 43 = 19947366933448968110915183413928502091313874001936366137475740 := by
    have h := Nat.choose_succ_right_eq 471 42
    rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
      show ((471 - 42 : ℕ) = 429) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc44 : Nat.choose 471 44 = 194033478352639962533447693208213611251871319837017379700900380 := by
    have h := Nat.choose_succ_right_eq 471 43
    rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
      show ((471 - 43 : ℕ) = 428) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc45 : Nat.choose 471 45 = 1841162116812828088928492555553493600101090079342364914050765828 := by
    have h := Nat.choose_succ_right_eq 471 44
    rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
      show ((471 - 44 : ℕ) = 427) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc46 : Nat.choose 471 46 = 17050762212223147084424735405778005948762268995648857682296222668 := by
    have h := Nat.choose_succ_right_eq 471 45
    rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
      show ((471 - 45 : ℕ) = 426) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc47 : Nat.choose 471 47 = 154182424259464627891074735052247926132424772832994989680338183700 := by
    have h := Nat.choose_succ_right_eq 471 46
    rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
      show ((471 - 46 : ℕ) = 425) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc48 : Nat.choose 471 48 = 1361944747625270879704493492961523347503085493358122408842987289350 := by
    have h := Nat.choose_succ_right_eq 471 47
    rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
      show ((471 - 47 : ℕ) = 424) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc49 : Nat.choose 471 49 = 11757196494805909839081647908627028081506227830418077121236400477450 := by
    have h := Nat.choose_succ_right_eq 471 48
    rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
      show ((471 - 48 : ℕ) = 423) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc50 : Nat.choose 471 50 = 99230738416161879041849108348812117007912562888728570903235220029678 := by
    have h := Nat.choose_succ_right_eq 471 49
    rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
      show ((471 - 49 : ℕ) = 422) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc51 : Nat.choose 471 51 = 819140017121650021110166168918625514908454685806955457848275051617538 := by
    have h := Nat.choose_succ_right_eq 471 50
    rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
      show ((471 - 50 : ℕ) = 421) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc52 : Nat.choose 471 52 = 6616130907521019401274419056650436851183672462286947928774529263064730 := by
    have h := Nat.choose_succ_right_eq 471 51
    rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
      show ((471 - 51 : ℕ) = 420) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc53 : Nat.choose 471 53 = 52304883967005794889320407259179868691433184182985494002953353985360790 := by
    have h := Nat.choose_succ_right_eq 471 52
    rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
      show ((471 - 52 : ℕ) = 419) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc54 : Nat.choose 471 54 = 404878546263118930809924633969207131722575388675702527652490777145940930 := by
    have h := Nat.choose_succ_right_eq 471 53
    rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
      show ((471 - 53 : ℕ) = 418) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc55 : Nat.choose 471 55 = 3069715523485828984504337679366534071423889765050326436928884619451952142 := by
    have h := Nat.choose_succ_right_eq 471 54
    rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
      show ((471 - 54 : ℕ) = 417) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc56 : Nat.choose 471 56 = 22803601031609015313460794189579967387720323968945282102900285744500215912 := by
    have h := Nat.choose_succ_right_eq 471 55
    rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
      show ((471 - 55 : ℕ) = 416) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc57 : Nat.choose 471 57 = 166026218037153357106775957696064674840419902580917404784274010245045431640 := by
    have h := Nat.choose_succ_right_eq 471 56
    rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
      show ((471 - 56 : ℕ) = 415) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc58 : Nat.choose 471 58 = 1185083694265198100727676663554668541102307580491375958287748969680151874120 := by
    have h := Nat.choose_succ_right_eq 471 57
    rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
      show ((471 - 57 : ℕ) = 414) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc59 : Nat.choose 471 59 = 8295585859856386705093736644882679787716153063439631708014242787761063118840 := by
    have h := Nat.choose_succ_right_eq 471 58
    rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
      show ((471 - 58 : ℕ) = 413) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc60 : Nat.choose 471 60 = 56963022904347188708310324961527734542317584368952137728364467142625966749368 := by
    have h := Nat.choose_succ_right_eq 471 59
    rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
      show ((471 - 59 : ℕ) = 412) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc61 : Nat.choose 471 61 = 383800039568634337034681041953899981916270937305562764038652393370807743180168 := by
    have h := Nat.choose_succ_right_eq 471 60
    rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
      show ((471 - 60 : ℕ) = 411) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc62 : Nat.choose 471 62 = 2538032519728065777164826245179016009446307811214205375094314214226309269417240 := by
    have h := Nat.choose_succ_right_eq 471 61
    rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
      show ((471 - 61 : ℕ) = 410) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc63 : Nat.choose 471 63 = 16477068262996490521593871972670119807357776107723968228786897041564452241137320 := by
    have h := Nat.choose_succ_right_eq 471 62
    rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
      show ((471 - 62 : ℕ) = 409) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc64 : Nat.choose 471 64 = 105041310176602627075160933825772013771905822686740297458516468639973383037250415 := by
    have h := Nat.choose_succ_right_eq 471 63
    rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
      show ((471 - 63 : ℕ) = 408) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc65 : Nat.choose 471 65 = 657720203721188757224469231801372455464087228207743093317172349791833336864014137 := by
    have h := Nat.choose_succ_right_eq 471 64
    rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
      show ((471 - 64 : ℕ) = 407) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc66 : Nat.choose 471 66 = 4045975798648524779289916789566018438157869918974904483132908697204308102527117267 := by
    have h := Nat.choose_succ_right_eq 471 65
    rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
      show ((471 - 65 : ℕ) = 406) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc67 : Nat.choose 471 67 = 24457017887353022919588302981705036827670706226639347995057134662205145992887798405 := by
    have h := Nat.choose_succ_right_eq 471 66
    rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
      show ((471 - 66 : ℕ) = 405) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc68 : Nat.choose 471 68 = 145303459213097371463436388303071101152631842875916126323574741228395279134215743465 := by
    have h := Nat.choose_succ_right_eq 471 67
    rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
      show ((471 - 67 : ℕ) = 404) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc69 : Nat.choose 471 69 = 848656435693887546373403833132429764703052647521655056643487256739757934653462965455 := by
    have h := Nat.choose_succ_right_eq 471 68
    rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
      show ((471 - 68 : ℕ) = 403) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc70 : Nat.choose 471 70 = 4873712673556325623458690584560525220151816632910076182438312531562609853295601601613 := by
    have h := Nat.choose_succ_right_eq 471 69
    rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
      show ((471 - 69 : ℕ) = 402) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc71 : Nat.choose 471 71 = 27526180029522346126858238371954515680012372814041416185320610213473331706641355524603 := by
    have h := Nat.choose_succ_right_eq 471 70
    rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
      show ((471 - 70 : ℕ) = 401) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc72 : Nat.choose 471 72 = 152923222386235256260323546510858420444513182300230089918447834519296287259118641803350 := by
    have h := Nat.choose_succ_right_eq 471 71
    rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
      show ((471 - 71 : ℕ) = 400) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc73 : Nat.choose 471 73 = 835840626467231058189987603531952188456996708736874053115899807852044090635456686021050 := by
    have h := Nat.choose_succ_right_eq 471 72
    rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
      show ((471 - 72 : ℕ) = 399) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc74 : Nat.choose 471 74 = 4495467153161594069724527921698877986566009325368592880272001669258291190174483257248350 := by
    have h := Nat.choose_succ_right_eq 471 73
    rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
      show ((471 - 73 : ℕ) = 398) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc75 : Nat.choose 471 75 = 23796006130735371275741834465526060808889409362284418312906462169273888033323598041701266 := by
    have h := Nat.choose_succ_right_eq 471 74
    rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
      show ((471 - 74 : ℕ) = 397) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc76 : Nat.choose 471 76 = 123989716154884302963075874320372632635792185624534600683038934460953416594686116112022386 := by
    have h := Nat.choose_succ_right_eq 471 75
    rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
      show ((471 - 75 : ℕ) = 396) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc77 : Nat.choose 471 77 = 636051141314016878836558056578534933651141731450534639867537391065929864349363842392842110 := by
    have h := Nat.choose_succ_right_eq 471 76
    rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
      show ((471 - 76 : ℕ) = 395) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc78 : Nat.choose 471 78 = 3212873713816957054635947106306958511007049258865521129587304257435594442995504537215125530 := by
    have h := Nat.choose_succ_right_eq 471 77
    rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
      show ((471 - 77 : ℕ) = 394) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc79 : Nat.choose 471 79 = 15983029994051444588252243199729553099060384287774048150984943964204919191104218773741067510 := by
    have h := Nat.choose_succ_right_eq 471 78
    rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
      show ((471 - 78 : ℕ) = 393) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc80 : Nat.choose 471 80 = 78316846970852078482435991678674810185395883010092835939826225424604104036410671991331230799 := by
    have h := Nat.choose_succ_right_eq 471 79
    rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
      show ((471 - 79 : ℕ) = 392) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc81 : Nat.choose 471 81 = 378047989698804477612746577115578404722096176011682701882371038778027218249834231464327299289 := by
    have h := Nat.choose_succ_right_eq 471 80
    rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
      show ((471 - 80 : ℕ) = 391) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc82 : Nat.choose 471 82 = 1798033121738216417914282500915555827336798885909222606513715916139397745334577442330337155155 := by
    have h := Nat.choose_succ_right_eq 471 81
    rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
      show ((471 - 81 : ℕ) = 390) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc83 : Nat.choose 471 83 = 8426926317544170922513926419953629118482105621911898722094403510581032806447597892367483775365 := by
    have h := Nat.choose_succ_right_eq 471 82
    rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
      show ((471 - 82 : ℕ) = 389) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc84 : Nat.choose 471 84 = 38924373942942122832564326796928667832988773586926389335388435263160008677400809312364091724305 := by
    have h := Nat.choose_succ_right_eq 471 83
    rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
      show ((471 - 83 : ℕ) = 388) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc85 : Nat.choose 471 85 = 177220384893160018072969346710722287663137122095770737327003817021681451272401331810410629380071 := by
    have h := Nat.choose_succ_right_eq 471 84
    rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
      show ((471 - 84 : ℕ) = 387) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc86 : Nat.choose 471 86 = 795431029869299616001932184073707012069429408476366332653761318260105118501708303242075615589621 := by
    have h := Nat.choose_succ_right_eq 471 85
    rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
      show ((471 - 85 : ℕ) = 386) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc87 : Nat.choose 471 87 = 3520010879306670714491309090441117237318739336360931472088483994599315754289168928140219678183955 := by
    have h := Nat.choose_succ_right_eq 471 86
    rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
      show ((471 - 86 : ℕ) = 385) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc88 : Nat.choose 471 88 = 15360047473338199481416621485561238853754498922302246423658839249160650564170918959157322232075440 := by
    have h := Nat.choose_succ_right_eq 471 87
    rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
      show ((471 - 87 : ℕ) = 384) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc89 : Nat.choose 471 89 = 66099979576275622487444562123257915516718798733053487418666690252005945686263617543339937245897680 := by
    have h := Nat.choose_succ_right_eq 471 88
    rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
      show ((471 - 88 : ℕ) = 383) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc90 : Nat.choose 471 90 = 280557691090414308780042474789828041415406456844738135488118618625180791690585576683953955865921264 := by
    have h := Nat.choose_succ_right_eq 471 89
    rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
      show ((471 - 89 : ℕ) = 382) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc91 : Nat.choose 471 91 = 1174642640719207160936221790054115206365602857778519006823881249408723974001242908973477551482593424 := by
    have h := Nat.choose_succ_right_eq 471 90
    rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
      show ((471 - 90 : ℕ) = 381) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc92 : Nat.choose 471 92 = 4851784820361942621258307393701780200205750934302578506446466030166468588266003319673059451775929360 := by
    have h := Nat.choose_succ_right_eq 471 91
    rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
      show ((471 - 91 : ℕ) = 380) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc93 : Nat.choose 471 93 = 19772327386206196273730091421644889202989028001082551117668931456269802096266830732861177765839540080 := by
    have h := Nat.choose_succ_right_eq 471 92
    rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
      show ((471 - 92 : ℕ) = 379) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc94 : Nat.choose 471 94 = 79509997361552576504999729333848597007764389195842599175306979685850906302009170393846012717950490960 := by
    have h := Nat.choose_succ_right_eq 471 93
    rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
      show ((471 - 93 : ℕ) = 378) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc95 : Nat.choose 471 95 = 315529147424266540446156820619588642862391312914027998832534014121745175535341655141894176785971948336 := by
    have h := Nat.choose_succ_right_eq 471 94
    rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
      show ((471 - 94 : ℕ) = 377) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc96 : Nat.choose 471 96 = 1235822494078377283414114214093388851211032642246609662094091555310168604180088149305752192411723464316 := by
    have h := Nat.choose_succ_right_eq 471 95
    rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
      show ((471 - 95 : ℕ) = 376) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc97 : Nat.choose 471 97 = 4777664281230840013198895157577534218599352998376068281291591064343435325438485113295433733550477310500 := by
    have h := Nat.choose_succ_right_eq 471 96
    rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
      show ((471 - 96 : ℕ) = 375) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc98 : Nat.choose 471 98 = 18233126950819736376901906009530589773022020626455607522480153653718824609326463595637675677019168511500 := by
    have h := Nat.choose_succ_right_eq 471 97
    rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
      show ((471 - 97 : ℕ) = 374) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc99 : Nat.choose 471 99 = 68696528814704663319034453955100100861992057511797389958435326392294157366452231526998515429577271260500 := by
    have h := Nat.choose_succ_right_eq 471 98
    rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
      show ((471 - 98 : ℕ) = 373) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc100 : Nat.choose 471 100 = 255551087190701347546808168712972375206610453943886290645379414179334265403202301280434477398027449089060 := by
    have h := Nat.choose_succ_right_eq 471 99
    rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
      show ((471 - 99 : ℕ) = 372) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc101 : Nat.choose 471 101 = 938707458888615840988770599925868823778737410031503107222136263965673390738495581931100902125427560515260 := by
    have h := Nat.choose_succ_right_eq 471 100
    rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
      show ((471 - 100 : ℕ) = 371) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc102 : Nat.choose 471 102 = 3405115292046939815351422764436975145079733742271138722276376643797050535031797699161836605749099974418100 := by
    have h := Nat.choose_succ_right_eq 471 101
    rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
      show ((471 - 101 : ℕ) = 370) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc103 : Nat.choose 471 103 = 12198908182187580503540533981332464354703123795126700859417310500593316965308090786317647645839008646216300 := by
    have h := Nat.choose_succ_right_eq 471 102
    rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
      show ((471 - 102 : ℕ) = 369) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc104 : Nat.choose 471 104 = 43165367413894515627912658703176412332026438044294479964092021771330198492628628936200907054507261363534600 := by
    have h := Nat.choose_succ_right_eq 471 103
    rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
      show ((471 - 103 : ℕ) = 368) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc105 : Nat.choose 471 105 = 150873236579993211766132816610149936436701931069105468064969257048363646159949588757959360847658713527782840 := by
    have h := Nat.choose_succ_right_eq 471 104
    rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
      show ((471 - 104 : ℕ) = 367) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc106 : Nat.choose 471 106 = 520939665927146372701930291314291289960687799729175484073384415846236740514542919673708736511727256143099240 := by
    have h := Nat.choose_succ_right_eq 471 105
    rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
      show ((471 - 105 : ℕ) = 366) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc107 : Nat.choose 471 107 = 1777037178162695570431818283455292718090196700010738800811077680223144021381384725989754101184864004600291800 := by
    have h := Nat.choose_succ_right_eq 471 106
    rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
      show ((471 - 106 : ℕ) = 365) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc108 : Nat.choose 471 108 = 5989273452326122107751683844238208790600292581517675217548446996307633553544667039446949007697134237726909400 := by
    have h := Nat.choose_succ_right_eq 471 107
    rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
      show ((471 - 107 : ℕ) = 364) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc109 : Nat.choose 471 109 = 19945929020131947936824415004206144871448680798999230311652167519813495228777193902011398988936327782521725800 := by
    have h := Nat.choose_succ_right_eq 471 108
    rw [hc108, show ((108 + 1 : ℕ) = 109) from rfl,
      show ((471 - 108 : ℕ) = 363) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc110 : Nat.choose 471 110 = 65640239138979683210276711195660222213312931356706557934709860383386229752884947204801149399954096884298770360 := by
    have h := Nat.choose_succ_right_eq 471 109
    rw [hc109, show ((109 + 1 : ℕ) = 110) from rfl,
      show ((471 - 109 : ℕ) = 362) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc111 : Nat.choose 471 111 = 213478615578123113864053087762462524495549263241180787517389726111733594061184377846245179580030891668755460360 := by
    have h := Nat.choose_succ_right_eq 471 110
    rw [hc110, show ((110 + 1 : ℕ) = 111) from rfl,
      show ((471 - 110 : ℕ) = 361) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc112 : Nat.choose 471 112 = 686181264358252865991599210665058114449979774703795388448752691073429409482378357362930934364385008935285408300 := by
    have h := Nat.choose_succ_right_eq 471 111
    rw [hc111, show ((111 + 1 : ℕ) = 112) from rfl,
      show ((471 - 111 : ℕ) = 360) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc113 : Nat.choose 471 113 = 2179991804465599813194549704679255425553475567421792428788515186684612017736051595515860225104550603608561606900 := by
    have h := Nat.choose_succ_right_eq 471 112
    rw [hc112, show ((112 + 1 : ℕ) = 113) from rfl,
      show ((471 - 112 : ℕ) = 359) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc114 : Nat.choose 471 114 = 6845939175427059062488147318203275810071440816991242890406038919588518441662337466619982110416044877998816274300 := by
    have h := Nat.choose_succ_right_eq 471 113
    rw [hc113, show ((113 + 1 : ℕ) = 114) from rfl,
      show ((471 - 113 : ℕ) = 358) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc115 : Nat.choose 471 115 = 21252176396760522480941466022596256210395690188398901842390920819940009423247430222463770551465461056048499216740 := by
    have h := Nat.choose_succ_right_eq 471 114
    rw [hc114, show ((114 + 1 : ℕ) = 115) from rfl,
      show ((471 - 114 : ℕ) = 357) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc116 : Nat.choose 471 116 = 65222196527989189682889326759002303542248842302327664274923860447402097885138665165492261347600897723735049320340 := by
    have h := Nat.choose_succ_right_eq 471 115
    rw [hc115, show ((115 + 1 : ℕ) = 116) from rfl,
      show ((471 - 115 : ℕ) = 356) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc117 : Nat.choose 471 117 = 197896408268685148183125735037998442371780675361763425791435644947245681617301078066237203234173664033555064177100 := by
    have h := Nat.choose_succ_right_eq 471 116
    rw [hc116, show ((116 + 1 : ℕ) = 117) from rfl,
      show ((471 - 116 : ℕ) = 355) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc118 : Nat.choose 471 118 = 593689224806055444549377205113995327115342026085290277374306934841737044851903234198711609702520992100665192531300 := by
    have h := Nat.choose_succ_right_eq 471 117
    rw [hc117, show ((117 + 1 : ℕ) = 118) from rfl,
      show ((471 - 117 : ℕ) = 354) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc119 : Nat.choose 471 119 = 1761111734088551024587648347943196222451392732841239226160759226883472074224553291362564690966301766483485823223100 := by
    have h := Nat.choose_succ_right_eq 471 118
    rw [hc118, show ((118 + 1 : ℕ) = 119) from rfl,
      show ((471 - 118 : ℕ) = 353) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc120 : Nat.choose 471 120 = 5165927753326416338790435153966708919190752016334301730071560398858184751058689654663523093501151848351558414787760 := by
    have h := Nat.choose_succ_right_eq 471 119
    rw [hc119, show ((119 + 1 : ℕ) = 120) from rfl,
      show ((471 - 119 : ℕ) = 352) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc121 : Nat.choose 471 121 = 14985459846426215991036716851589378765586396344903635597149733057844816922492562551957823188585985940259479368516560 := by
    have h := Nat.choose_succ_right_eq 471 120
    rw [hc120, show ((120 + 1 : ℕ) = 121) from rfl,
      show ((471 - 120 : ℕ) = 351) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc122 : Nat.choose 471 122 = 42991073329911275384121728672592480065206874759969446385265627624964638712068826993321623901681107205662440811318000 := by
    have h := Nat.choose_succ_right_eq 471 121
    rw [hc121, show ((121 + 1 : ℕ) = 122) from rfl,
      show ((471 - 121 : ℕ) = 350) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc123 : Nat.choose 471 123 = 121982801562105976496410433388087606038676417001864526735428488139127308215544883094871924729160214754277982464634000 := by
    have h := Nat.choose_succ_right_eq 471 122
    rw [hc122, show ((122 + 1 : ℕ) = 123) from rfl,
      show ((471 - 122 : ℕ) = 349) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc124 : Nat.choose 471 124 = 342338830190426450167345409831084571785962847714910123418783176390454058540400155782382498433449634955554337884618000 := by
    have h := Nat.choose_succ_right_eq 471 123
    rw [hc123, show ((123 + 1 : ℕ) = 124) from rfl,
      show ((471 - 123 : ℕ) = 348) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc125 : Nat.choose 471 125 = 950332592608623825664550857691090771277832865256590502610542097659900466508150832451893815651256186636618841967699568 := by
    have h := Nat.choose_succ_right_eq 471 124
    rw [hc124, show ((124 + 1 : ℕ) = 125) from rfl,
      show ((471 - 124 : ℕ) = 347) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc126 : Nat.choose 471 126 = 2609643468591935267301068228262836562397858503006192967486091791986710804855715778002819525518528893462461264450984528 := by
    have h := Nat.choose_succ_right_eq 471 125
    rw [hc125, show ((125 + 1 : ℕ) = 126) from rfl,
      show ((471 - 125 : ℕ) = 346) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc127 : Nat.choose 471 127 = 7089188950111950135581642037406918220687095933363280108525209986105631713978125538669076663810176915311410521540076080 := by
    have h := Nat.choose_succ_right_eq 471 126
    rw [hc126, show ((126 + 1 : ℕ) = 127) from rfl,
      show ((471 - 126 : ℕ) = 345) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc128 : Nat.choose 471 128 = 19052195303425865989375662975531092718096570320913815291661501837658885231316212385173143533989850459899415776638954465 := by
    have h := Nat.choose_succ_right_eq 471 127
    rw [hc127, show ((127 + 1 : ℕ) = 128) from rfl,
      show ((471 - 127 : ℕ) = 344) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc129 : Nat.choose 471 129 = 50658162706008310343843817058970269785326539690491772442169729692379826622802022078406110326810222540662787685171793655 := by
    have h := Nat.choose_succ_right_eq 471 128
    rw [hc128, show ((128 + 1 : ℕ) = 129) from rfl,
      show ((471 - 128 : ℕ) = 343) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc130 : Nat.choose 471 130 = 133269935734268016443035272570521786666012896724216816732477288883030005423063781160114536398223816222359026064067334077 := by
    have h := Nat.choose_succ_right_eq 471 129
    rw [hc129, show ((129 + 1 : ℕ) = 130) from rfl,
      show ((471 - 129 : ℕ) = 342) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc131 : Nat.choose 471 131 = 346908764010575523718129984324793353077178609030213240502097370298574288925685109737397381006063521616980365556083671147 := by
    have h := Nat.choose_succ_right_eq 471 130
    rw [hc130, show ((130 + 1 : ℕ) = 131) from rfl,
      show ((471 - 130 : ℕ) = 341) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc132 : Nat.choose 471 132 = 893552876996936955031546929321437424592732780835397740687220499253903471475249525081175072288345434467979729462639759015 := by
    have h := Nat.choose_succ_right_eq 471 131
    rw [hc131, show ((131 + 1 : ℕ) = 132) from rfl,
      show ((471 - 131 : ℕ) = 340) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc133 : Nat.choose 471 133 = 2277552069939561110945070744661408172458168516565412286413291347722355464888042022575325936133451896877031039758156979745 := by
    have h := Nat.choose_succ_right_eq 471 132
    rw [hc132, show ((132 + 1 : ℕ) = 133) from rfl,
      show ((471 - 132 : ℕ) = 339) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc134 : Nat.choose 471 134 = 5744870146563967578353984415638477330528813123873950394087257280075792142777300027092986316515721948839078294315351187715 := by
    have h := Nat.choose_succ_right_eq 471 133
    rw [hc133, show ((133 + 1 : ℕ) = 134) from rfl,
      show ((471 - 133 : ℕ) = 338) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc135 : Nat.choose 471 135 = 14340898069570793140039205541260495262134889057374231724499301506559570015673704512076565841968876272287180630994617409333 := by
    have h := Nat.choose_succ_right_eq 471 134
    rw [hc134, show ((134 + 1 : ℕ) = 135) from rfl,
      show ((471 - 134 : ℕ) = 337) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc136 : Nat.choose 471 136 = 35430454054233724228332154866643576529980314141748101907586509604441290626958564088659750903687811966827152147163172423058 := by
    have h := Nat.choose_succ_right_eq 471 135
    rw [hc135, show ((135 + 1 : ℕ) = 136) from rfl,
      show ((471 - 135 : ℕ) = 336) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc137 : Nat.choose 471 137 = 86636511738454727127673517374639402463820476186026380576945114726188557372489919486868733961572386926183182257661771983390 := by
    have h := Nat.choose_succ_right_eq 471 136
    rw [hc136, show ((136 + 1 : ℕ) = 137) from rfl,
      show ((471 - 136 : ℕ) = 335) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc138 : Nat.choose 471 138 = 209685470439448397540890976834272176977652456856034863135504842888021580887040819627638819878008530676414368652601680017770 := by
    have h := Nat.choose_succ_right_eq 471 137
    rw [hc137, show ((137 + 1 : ℕ) = 138) from rfl,
      show ((471 - 137 : ℕ) = 334) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc139 : Nat.choose 471 139 = 502340011916088607058393491264839100241426389446472010245490019292886233348090596661897316686164321692417156556232801769190 := by
    have h := Nat.choose_succ_right_eq 471 138
    rw [hc138, show ((138 + 1 : ℕ) = 139) from rfl,
      show ((471 - 138 : ℕ) = 333) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc140 : Nat.choose 471 140 = 1191263456829581553881333136428047009143954009258776481439304902894558781939757700655356493855761105727732114119066358481222 := by
    have h := Nat.choose_succ_right_eq 471 139
    rw [hc139, show ((139 + 1 : ℕ) = 140) from rfl,
      show ((471 - 139 : ℕ) = 332) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc141 : Nat.choose 471 141 = 2796512086599939676132774951472933049834388489820248335861063282681552885262835453311510634512460468055881771442630955016202 := by
    have h := Nat.choose_succ_right_eq 471 140
    rw [hc140, show ((140 + 1 : ℕ) = 141) from rfl,
      show ((471 - 140 : ℕ) = 331) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc142 : Nat.choose 471 142 = 6498936539281549951576167140746957087643297194652689794606696361161355296737575349245059925275436299003105525183578979967230 := by
    have h := Nat.choose_succ_right_eq 471 141
    rw [hc141, show ((141 + 1 : ℕ) = 142) from rfl,
      show ((471 - 141 : ℕ) = 330) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc143 : Nat.choose 471 143 = 14952098751214195343136776148991250921920592846438705891088133586168432815571064964347025981927402394209942082415367023840690 := by
    have h := Nat.choose_succ_right_eq 471 142
    rw [hc142, show ((142 + 1 : ℕ) = 143) from rfl,
      show ((471 - 142 : ℕ) = 329) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc144 : Nat.choose 471 144 = 34057558266654556059367101228257849322152461483554830085256304279605874746578536863234892514390194342367090298835002665414905 := by
    have h := Nat.choose_succ_right_eq 471 143
    rw [hc143, show ((143 + 1 : ℕ) = 144) from rfl,
      show ((471 - 143 : ℕ) = 328) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc145 : Nat.choose 471 145 = 76805665884110619526986497252691839505819689000844340950888355168490489945732286581226274842797196896234748467027902562694303 := by
    have h := Nat.choose_succ_right_eq 471 144
    rw [hc144, show ((144 + 1 : ℕ) = 145) from rfl,
      show ((471 - 144 : ℕ) = 327) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc146 : Nat.choose 471 146 = 171497582727534670998613685646421504649980949412844213356093176609095203577457023462190175333917028686113205481171892023550293 := by
    have h := Nat.choose_succ_right_eq 471 145
    rw [hc145, show ((145 + 1 : ℕ) = 146) from rfl,
      show ((471 - 145 : ℕ) = 326) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc147 : Nat.choose 471 147 = 379161322356794340643193522687666591913223187477376662181838655768407763011384575681712972677027444374059808036604523181318675 := by
    have h := Nat.choose_succ_right_eq 471 146
    rw [hc146, show ((146 + 1 : ℕ) = 147) from rfl,
      show ((471 - 146 : ℕ) = 325) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc148 : Nat.choose 471 148 = 830055867862171394381045279397324160674894005018040800992673813979487264970868935951858129374033053899968768944999091288832775 := by
    have h := Nat.choose_succ_right_eq 471 147
    rw [hc147, show ((147 + 1 : ℕ) = 148) from rfl,
      show ((471 - 147 : ℕ) = 324) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc149 : Nat.choose 471 149 = 1799382854493163492517299498290843650322085661884746165910292898760901923393225948405705877770554875232818203820367157626127425 := by
    have h := Nat.choose_succ_right_eq 471 148
    rw [hc148, show ((148 + 1 : ℕ) = 149) from rfl,
      show ((471 - 148 : ℕ) = 323) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc150 : Nat.choose 471 150 = 3862675194311990963937136256331011036024743887512588436154095422673402795550791702577581950947457798833116410867721498370753539 := by
    have h := Nat.choose_succ_right_eq 471 149
    rw [hc149, show ((149 + 1 : ℕ) = 150) from rfl,
      show ((471 - 149 : ℕ) = 322) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc151 : Nat.choose 471 151 = 8211382366716219201482256544915592997112203893321462834473275699855379452793404877664925869232675188247883231049924509781535669 := by
    have h := Nat.choose_succ_right_eq 471 150
    rw [hc150, show ((150 + 1 : ℕ) = 151) from rfl,
      show ((471 - 150 : ℕ) = 321) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc152 : Nat.choose 471 152 = 17287120772034145687331066410348616836025692406992553335733211999695535690091378689820896566805631975258701539052472652171654040 := by
    have h := Nat.choose_succ_right_eq 471 151
    rw [hc151, show ((151 + 1 : ℕ) = 152) from rfl,
      show ((471 - 151 : ℕ) = 320) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc153 : Nat.choose 471 153 = 36043081871103872380775229966674567128707162600200160222868592339234482909406207856554679770006513726192979025867573699625866920 := by
    have h := Nat.choose_succ_right_eq 471 152
    rw [hc152, show ((152 + 1 : ℕ) = 153) from rfl,
      show ((471 - 152 : ℕ) = 319) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc154 : Nat.choose 471 154 = 74426623603967736474587812528587742512525179914699032148520859505691984189553078560937585499104359512528359287181093743383283640 := by
    have h := Nat.choose_succ_right_eq 471 153
    rw [hc153, show ((153 + 1 : ℕ) = 154) from rfl,
      show ((471 - 153 : ℕ) = 318) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc155 : Nat.choose 471 155 = 152214449564243693306092494010079447590132142148126407684394273956802316052182747766562674859458593325622515445396172365500005896 := by
    have h := Nat.choose_succ_right_eq 471 154
    rw [hc154, show ((154 + 1 : ℕ) = 155) from rfl,
      show ((471 - 154 : ℕ) = 317) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc156 : Nat.choose 471 156 = 308331833732698763363623257097340419477447159735948364283773016476599563285190694193806443946082791608312274876571733766012832456 := by
    have h := Nat.choose_succ_right_eq 471 155
    rw [hc155, show ((155 + 1 : ℕ) = 156) from rfl,
      show ((471 - 155 : ℕ) = 316) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc157 : Nat.choose 471 157 = 618627564495542104837842840673007847996151944693144807320945861083623327610414450134070253777172479978460933669554752460471606520 := by
    have h := Nat.choose_succ_right_eq 471 156
    rw [hc156, show ((156 + 1 : ℕ) = 157) from rfl,
      show ((471 - 156 : ℕ) = 315) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hchoose : Nat.choose 471 157 - 3 = 8350392666841649203340419532228661 * 74083649617105282622053812174420146704801118700234355426555984640323619715066186964094538242497 := by
    rw [hc157]
  have hdvd : q ^ 3 ∣ 8350392666841649203340419532228661 * 74083649617105282622053812174420146704801118700234355426555984640323619715066186964094538242497 := by
    have hle : 3 ≤ Nat.choose 471 157 := by
      rw [hc157]
      norm_num
    have hdvd0 : q ^ 3 ∣ Nat.choose 471 157 - 3 :=
      (Nat.modEq_iff_dvd' hle).mp hC.symm
    rw [hchoose] at hdvd0
    exact hdvd0
  have hqdvd : q ∣ 8350392666841649203340419532228661 * 74083649617105282622053812174420146704801118700234355426555984640323619715066186964094538242497 :=
    dvd_trans (dvd_pow_self q (by norm_num)) hdvd
  have hmem : q ∈ [3, 17, 157, 157, 157, 5419, 12277, 564495097, 1126590757, 74083649617105282622053812174420146704801118700234355426555984640323619715066186964094538242497] := by
    apply prime_mem_of_dvd_prod hq
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact cert_0 | exact cert_1 | exact cert_3 | exact cert_6 | exact cert_28 | norm_num
    · convert hqdvd using 2
      norm_num [List.prod_cons, List.prod_nil]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · norm_num at hdvd
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
