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

private theorem cert_0 : Nat.Prime 90947 := by
  apply lucas_of_factor_list (2 : ZMod 90947) (l := [2, 37, 1229])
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

private theorem cert_1 : Nat.Prime 4019 := by
  apply lucas_of_factor_list (2 : ZMod 4019) (l := [2, 7, 7, 41])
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

private theorem cert_2 : Nat.Prime 8039 := by
  apply lucas_of_factor_list (11 : ZMod 8039) (l := [2, 4019])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact cert_1 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_3 : Nat.Prime 18451891 := by
  apply lucas_of_factor_list (3 : ZMod 18451891) (l := [2, 3, 3, 5, 61, 3361])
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

private theorem cert_4 : Nat.Prime 12928533296014523683 := by
  apply lucas_of_factor_list (2 : ZMod 12928533296014523683) (l := [2, 3, 3, 11, 29, 43, 353, 8039, 18451891])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_2 | exact cert_3 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_5 : Nat.Prime 6823938444302385890361061 := by
  apply lucas_of_factor_list (17 : ZMod 6823938444302385890361061) (l := [2, 2, 3, 5, 19, 463, 12928533296014523683])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_6 : Nat.Prime 23537 := by
  apply lucas_of_factor_list (3 : ZMod 23537) (l := [2, 2, 2, 2, 1471])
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

private theorem cert_7 : Nat.Prime 6673 := by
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

private theorem cert_8 : Nat.Prime 40118077 := by
  apply lucas_of_factor_list (2 : ZMod 40118077) (l := [2, 2, 3, 3, 167, 6673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_9 : Nat.Prime 21579513618301 := by
  apply lucas_of_factor_list (10 : ZMod 21579513618301) (l := [2, 2, 3, 5, 5, 11, 163, 40118077])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_8 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_10 : Nat.Prime 10357357363504275618095711 := by
  apply lucas_of_factor_list (13 : ZMod 10357357363504275618095711) (l := [2, 5, 1427, 1429, 23537, 21579513618301])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_6 | exact cert_9 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_11 : Nat.Prime 89513 := by
  apply lucas_of_factor_list (3 : ZMod 89513) (l := [2, 2, 2, 67, 167])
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

private theorem cert_12 : Nat.Prime 1223633 := by
  apply lucas_of_factor_list (3 : ZMod 1223633) (l := [2, 2, 2, 2, 31, 2467])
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

private theorem cert_13 : Nat.Prime 2447267 := by
  apply lucas_of_factor_list (2 : ZMod 2447267) (l := [2, 1223633])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact cert_12 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_14 : Nat.Prime 63179 := by
  apply lucas_of_factor_list (2 : ZMod 63179) (l := [2, 31, 1019])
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

private theorem cert_15 : Nat.Prime 10589 := by
  apply lucas_of_factor_list (2 : ZMod 10589) (l := [2, 2, 2647])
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

private theorem cert_16 : Nat.Prime 13033195337 := by
  apply lucas_of_factor_list (5 : ZMod 13033195337) (l := [2, 2, 2, 7, 31, 709, 10589])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_17 : Nat.Prime 239847015014624963441 := by
  apply lucas_of_factor_list (3 : ZMod 239847015014624963441) (l := [2, 2, 2, 2, 5, 11, 331, 63179, 13033195337])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_14 | exact cert_16 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_18 : Nat.Prime 42978879436388873524456002362970599 := by
  apply lucas_of_factor_list (13 : ZMod 42978879436388873524456002362970599) (l := [2, 409, 89513, 2447267, 239847015014624963441])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_11 | exact cert_13 | exact cert_17 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_19 : Nat.Prime 3315192672754638046867227199214282118548679759938800632766024172115960581884205639024734357 := by
  apply lucas_of_factor_list (2 : ZMod 3315192672754638046867227199214282118548679759938800632766024172115960581884205639024734357) (l := [2, 2, 3, 90947, 6823938444302385890361061, 10357357363504275618095711, 42978879436388873524456002362970599])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_0 | exact cert_5 | exact cert_10 | exact cert_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor119 : ∀ m q : ℕ, (m = 119) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl
  have hdesc := A005809JacobsthalDescent q 119 hq h5
  rw [mul_comm q 119] at hdesc
  have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (119 * q)) (119 * q)) 3 :=
    Nat.ModEq.of_dvd ⟨119 ^ 3, by ring⟩ hmod
  have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 119) 119) 3 :=
    hdesc.symm.trans hmodq
  have hc0 : Nat.choose 357 0 = 1 := Nat.choose_zero_right 357
  have hc1 : Nat.choose 357 1 = 357 := by
    have h := Nat.choose_succ_right_eq 357 0
    rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
      show ((357 - 0 : ℕ) = 357) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc2 : Nat.choose 357 2 = 63546 := by
    have h := Nat.choose_succ_right_eq 357 1
    rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
      show ((357 - 1 : ℕ) = 356) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc3 : Nat.choose 357 3 = 7519610 := by
    have h := Nat.choose_succ_right_eq 357 2
    rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
      show ((357 - 2 : ℕ) = 355) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc4 : Nat.choose 357 4 = 665485485 := by
    have h := Nat.choose_succ_right_eq 357 3
    rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
      show ((357 - 3 : ℕ) = 354) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc5 : Nat.choose 357 5 = 46983275241 := by
    have h := Nat.choose_succ_right_eq 357 4
    rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
      show ((357 - 4 : ℕ) = 353) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc6 : Nat.choose 357 6 = 2756352147472 := by
    have h := Nat.choose_succ_right_eq 357 5
    rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
      show ((357 - 5 : ℕ) = 352) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc7 : Nat.choose 357 7 = 138211371966096 := by
    have h := Nat.choose_succ_right_eq 357 6
    rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
      show ((357 - 6 : ℕ) = 351) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc8 : Nat.choose 357 8 = 6046747523516700 := by
    have h := Nat.choose_succ_right_eq 357 7
    rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
      show ((357 - 7 : ℕ) = 350) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc9 : Nat.choose 357 9 = 234479431745258700 := by
    have h := Nat.choose_succ_right_eq 357 8
    rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
      show ((357 - 8 : ℕ) = 349) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc10 : Nat.choose 357 10 = 8159884224735002760 := by
    have h := Nat.choose_succ_right_eq 357 9
    rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
      show ((357 - 9 : ℕ) = 348) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc11 : Nat.choose 357 11 = 257407256907549632520 := by
    have h := Nat.choose_succ_right_eq 357 10
    rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
      show ((357 - 10 : ℕ) = 347) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc12 : Nat.choose 357 12 = 7421909240834347737660 := by
    have h := Nat.choose_succ_right_eq 357 11
    rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
      show ((357 - 11 : ℕ) = 346) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc13 : Nat.choose 357 13 = 196966052929834613037900 := by
    have h := Nat.choose_succ_right_eq 357 12
    rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
      show ((357 - 12 : ℕ) = 345) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc14 : Nat.choose 357 14 = 4839737300561650491788400 := by
    have h := Nat.choose_succ_right_eq 357 13
    rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
      show ((357 - 13 : ℕ) = 344) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc15 : Nat.choose 357 15 = 110668659606176407912228080 := by
    have h := Nat.choose_succ_right_eq 357 14
    rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
      show ((357 - 14 : ℕ) = 343) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc16 : Nat.choose 357 16 = 2365542599082020719123875210 := by
    have h := Nat.choose_succ_right_eq 357 15
    rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
      show ((357 - 15 : ℕ) = 342) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc17 : Nat.choose 357 17 = 47450001546292297954190673330 := by
    have h := Nat.choose_succ_right_eq 357 16
    rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
      show ((357 - 16 : ℕ) = 341) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc18 : Nat.choose 357 18 = 896277806985521183579157162900 := by
    have h := Nat.choose_succ_right_eq 357 17
    rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
      show ((357 - 17 : ℕ) = 340) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc19 : Nat.choose 357 19 = 15991482977267983222807067274900 := by
    have h := Nat.choose_succ_right_eq 357 18
    rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
      show ((357 - 18 : ℕ) = 339) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc20 : Nat.choose 357 20 = 270256062315828916465439436945810 := by
    have h := Nat.choose_succ_right_eq 357 19
    rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
      show ((357 - 19 : ℕ) = 338) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc21 : Nat.choose 357 21 = 4336966333354016421373956678606570 := by
    have h := Nat.choose_succ_right_eq 357 20
    rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
      show ((357 - 20 : ℕ) = 337) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc22 : Nat.choose 357 22 = 66237304000315887162802247455082160 := by
    have h := Nat.choose_succ_right_eq 357 21
    rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
      show ((357 - 21 : ℕ) = 336) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc23 : Nat.choose 357 23 = 964760732178514008675597952063153200 := by
    have h := Nat.choose_succ_right_eq 357 22
    rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
      show ((357 - 22 : ℕ) = 335) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc24 : Nat.choose 357 24 = 13426253522817653287402071499545548700 := by
    have h := Nat.choose_succ_right_eq 357 23
    rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
      show ((357 - 23 : ℕ) = 334) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc25 : Nat.choose 357 25 = 178837696923931141788195592373946708684 := by
    have h := Nat.choose_succ_right_eq 357 24
    rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
      show ((357 - 24 : ℕ) = 333) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc26 : Nat.choose 357 26 = 2283619822259428425910805256467319510888 := by
    have h := Nat.choose_succ_right_eq 357 25
    rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
      show ((357 - 25 : ℕ) = 332) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc27 : Nat.choose 357 27 = 27995487450661881813943575551506768818664 := by
    have h := Nat.choose_succ_right_eq 357 26
    rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
      show ((357 - 26 : ℕ) = 331) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc28 : Nat.choose 357 28 = 329946816382800749950049283285615489648540 := by
    have h := Nat.choose_succ_right_eq 357 27
    rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
      show ((357 - 27 : ℕ) = 330) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc29 : Nat.choose 357 29 = 3743189744480739542536766006929913658426540 := by
    have h := Nat.choose_succ_right_eq 357 28
    rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
      show ((357 - 28 : ℕ) = 329) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc30 : Nat.choose 357 30 = 40925541206322752331735308342433722665463504 := by
    have h := Nat.choose_succ_right_eq 357 29
    rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
      show ((357 - 29 : ℕ) = 328) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc31 : Nat.choose 357 31 = 431698450789275484273465994450833139084082768 := by
    have h := Nat.choose_succ_right_eq 357 30
    rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
      show ((357 - 30 : ℕ) = 327) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc32 : Nat.choose 357 32 = 4397927967415743996035934818467862604419093199 := by
    have h := Nat.choose_succ_right_eq 357 31
    rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
      show ((357 - 31 : ℕ) = 326) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc33 : Nat.choose 357 33 = 43312926951821721173081176242486525649581978475 := by
    have h := Nat.choose_succ_right_eq 357 32
    rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
      show ((357 - 32 : ℕ) = 325) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc34 : Nat.choose 357 34 = 412746715658536401767008855957812773837192971350 := by
    have h := Nat.choose_succ_right_eq 357 33
    rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
      show ((357 - 33 : ℕ) = 324) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc35 : Nat.choose 357 35 = 3809062547363064507735538870696386455697523707030 := by
    have h := Nat.choose_succ_right_eq 357 34
    rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
      show ((357 - 34 : ℕ) = 323) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc36 : Nat.choose 357 36 = 34069948340302965874745653232339901075961184268435 := by
    have h := Nat.choose_succ_right_eq 357 35
    rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
      show ((357 - 35 : ℕ) = 322) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc37 : Nat.choose 357 37 = 295579822087493298534955532096786709334690274328855 := by
    have h := Nat.choose_succ_right_eq 357 36
    rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
      show ((357 - 36 : ℕ) = 321) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc38 : Nat.choose 357 38 = 2489093238631522513978572901867677552292128625927200 := by
    have h := Nat.choose_succ_right_eq 357 37
    rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
      show ((357 - 37 : ℕ) = 320) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc39 : Nat.choose 357 39 = 20359506233934761075876019376815106132851000812071200 := by
    have h := Nat.choose_succ_right_eq 357 38
    rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
      show ((357 - 38 : ℕ) = 319) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc40 : Nat.choose 357 40 = 161858074559781350553214354045680093756165456455966040 := by
    have h := Nat.choose_succ_right_eq 357 39
    rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
      show ((357 - 39 : ℕ) = 318) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc41 : Nat.choose 357 41 = 1251439259401236295740706103231233895626937797476615480 := by
    have h := Nat.choose_succ_right_eq 357 40
    rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
      show ((357 - 40 : ℕ) = 317) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc42 : Nat.choose 357 42 = 9415590618352158796525312586215950262336008190538345040 := by
    have h := Nat.choose_succ_right_eq 357 41
    rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
      show ((357 - 41 : ℕ) = 316) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc43 : Nat.choose 357 43 = 68974675460021628393150545689721496107810292558594853200 := by
    have h := Nat.choose_succ_right_eq 357 42
    rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
      show ((357 - 42 : ℕ) = 315) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc44 : Nat.choose 357 44 = 492228365782881620805665257876648858587555269622699634200 := by
    have h := Nat.choose_succ_right_eq 357 43
    rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
      show ((357 - 43 : ℕ) = 314) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc45 : Nat.choose 357 45 = 3423721744223154384714960571453135394175662208708999677880 := by
    have h := Nat.choose_succ_right_eq 357 44
    rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
      show ((357 - 44 : ℕ) = 313) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc46 : Nat.choose 357 46 = 23221764873861394957197123875943005282234926285156693467360 := by
    have h := Nat.choose_succ_right_eq 357 45
    rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
      show ((357 - 45 : ℕ) = 312) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc47 : Nat.choose 357 47 = 153658912250444549610389479264218609420746001589015567411680 := by
    have h := Nat.choose_succ_right_eq 357 46
    rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
      show ((357 - 46 : ℕ) = 311) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc48 : Nat.choose 357 48 = 992380474950787716233765386914745185842317926929058872867100 := by
    have h := Nat.choose_succ_right_eq 357 47
    rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
      show ((357 - 47 : ℕ) = 310) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc49 : Nat.choose 357 49 = 6258072791016191924821091929727678825005637539205697790121100 := by
    have h := Nat.choose_succ_right_eq 357 48
    rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
      show ((357 - 48 : ℕ) = 309) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc50 : Nat.choose 357 50 = 38549728392659742256897926287122501562034727241507098387145976 := by
    have h := Nat.choose_succ_right_eq 357 49
    rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
      show ((357 - 49 : ℕ) = 308) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc51 : Nat.choose 357 51 = 232054247383265507311130654316600156461660024767503513820663032 := by
    have h := Nat.choose_succ_right_eq 357 50
    rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
      show ((357 - 50 : ℕ) = 307) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc52 : Nat.choose 357 52 = 1365549994216908562253961158093839382255153222670309139021593996 := by
    have h := Nat.choose_succ_right_eq 357 51
    rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
      show ((357 - 51 : ℕ) = 306) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc53 : Nat.choose 357 53 = 7858353740304851160140719872049453048826825149329137498143135260 := by
    have h := Nat.choose_succ_right_eq 357 52
    rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
      show ((357 - 52 : ℕ) = 305) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc54 : Nat.choose 357 54 = 44239621056531013938569978538945069015617682322149218508065057760 := by
    have h := Nat.choose_succ_right_eq 357 53
    rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
      show ((357 - 53 : ℕ) = 304) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc55 : Nat.choose 357 55 = 243720094184161767697940063587279198395130140792931149235340227296 := by
    have h := Nat.choose_succ_right_eq 357 54
    rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
      show ((357 - 54 : ℕ) = 303) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc56 : Nat.choose 357 56 = 1314347650778872390085319628631398534202308973561878697662013368632 := by
    have h := Nat.choose_succ_right_eq 357 55
    rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
      show ((357 - 55 : ℕ) = 302) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc57 : Nat.choose 357 57 = 6940677945341062972204933477509665943770087737581148912215193402776 := by
    have h := Nat.choose_succ_right_eq 357 56
    rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
      show ((357 - 56 : ℕ) = 301) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc58 : Nat.choose 357 58 = 35900058337971015373473793849187927295362522780592149545940655531600 := by
    have h := Nat.choose_succ_right_eq 357 57
    rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
      show ((357 - 57 : ℕ) = 300) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc59 : Nat.choose 357 59 = 181934193950056501638451938320460851886667700193170384987055186507600 := by
    have h := Nat.choose_succ_right_eq 357 58
    rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
      show ((357 - 58 : ℕ) = 299) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc60 : Nat.choose 357 60 = 903606496618613958137644626991622231037116244292746245435707426321080 := by
    have h := Nat.choose_succ_right_eq 357 59
    rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
      show ((357 - 59 : ℕ) = 298) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc61 : Nat.choose 357 61 = 4399526713044726976506236954369045944557762697622059588432870583891160 := by
    have h := Nat.choose_succ_right_eq 357 60
    rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
      show ((357 - 60 : ℕ) = 297) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc62 : Nat.choose 357 62 = 21004192049374825565255582878923187090146738040260155454453704723093280 := by
    have h := Nat.choose_succ_right_eq 357 61
    rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
      show ((357 - 61 : ℕ) = 296) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc63 : Nat.choose 357 63 = 98352962770882119710323761099719685580845836855186442207362585608135200 := by
    have h := Nat.choose_succ_right_eq 357 62
    rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
      show ((357 - 62 : ℕ) = 295) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc64 : Nat.choose 357 64 = 451808922728739737419299777551837305637010563053512718890071877637371075 := by
    have h := Nat.choose_succ_right_eq 357 63
    rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
      show ((357 - 63 : ℕ) = 294) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc65 : Nat.choose 357 65 = 2036615605531088354828535920349051239256062999610449640535247079196149615 := by
    have h := Nat.choose_succ_right_eq 357 64
    rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
      show ((357 - 64 : ℕ) = 293) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc66 : Nat.choose 357 66 = 9010481163864815145605037708210953967617733271003807500549881017049631630 := by
    have h := Nat.choose_succ_right_eq 357 65
    rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
      show ((357 - 65 : ℕ) = 292) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc67 : Nat.choose 357 67 = 39135074905741212050314417508796829919056125102419522129253960835245414990 := by
    have h := Nat.choose_succ_right_eq 357 66
    rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
      show ((357 - 66 : ℕ) = 291) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc68 : Nat.choose 357 68 = 166899584156837521979282074669868833478327592348553844374759538856193681575 := by
    have h := Nat.choose_succ_right_eq 357 67
    rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
      show ((357 - 67 : ℕ) = 290) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc69 : Nat.choose 357 69 = 699043185816319476116123472168001346017922814329450159772543575788985130075 := by
    have h := Nat.choose_succ_right_eq 357 68
    rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
      show ((357 - 68 : ℕ) = 289) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc70 : Nat.choose 357 70 = 2876063393072857273163479428348348395045168150384023514492750711817538820880 := by
    have h := Nat.choose_succ_right_eq 357 69
    rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
      show ((357 - 69 : ℕ) = 288) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc71 : Nat.choose 357 71 = 11625777377632535737998853463886985765886806467045278150132668370304699177360 := by
    have h := Nat.choose_succ_right_eq 357 70
    rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
      show ((357 - 70 : ℕ) = 287) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc72 : Nat.choose 357 72 = 46180171250040350292606556814884415681161481244096521540804766026488110621180 := by
    have h := Nat.choose_succ_right_eq 357 71
    rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
      show ((357 - 71 : ℕ) = 286) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc73 : Nat.choose 357 73 = 180292449400842463471135187564959705056589344583116556700402168733549472973100 := by
    have h := Nat.choose_succ_right_eq 357 72
    rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
      show ((357 - 72 : ℕ) = 285) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc74 : Nat.choose 357 74 = 691933184187017021970302611735791300487450998129798677066408323247676355734600 := by
    have h := Nat.choose_succ_right_eq 357 73
    rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
      show ((357 - 73 : ℕ) = 284) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc75 : Nat.choose 357 75 = 2610894548332344229567941854949719173839315099609773674797247406387898782305224 := by
    have h := Nat.choose_succ_right_eq 357 74
    rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
      show ((357 - 74 : ℕ) = 283) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc76 : Nat.choose 357 76 = 9687792929338435167607363198629221145035353395920476003852944323702466534343068 := by
    have h := Nat.choose_succ_right_eq 357 75
    rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
      show ((357 - 75 : ℕ) = 282) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc77 : Nat.choose 357 77 = 35354153417455847819450247517075469373440705250047451390684121492992118131823404 := by
    have h := Nat.choose_succ_right_eq 357 76
    rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
      show ((357 - 76 : ℕ) = 281) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc78 : Nat.choose 357 78 = 126912345601123556274949606471552966981582018846324184479378897667151193293725040 := by
    have h := Nat.choose_succ_right_eq 357 77
    rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
      show ((357 - 77 : ℕ) = 280) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc79 : Nat.choose 357 79 = 448209423072322432920391648171687060605840294406638575566414081634622568720877040 := by
    have h := Nat.choose_succ_right_eq 357 78
    rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
      show ((357 - 78 : ℕ) = 279) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc80 : Nat.choose 357 80 = 1557527745176320454398360977396612535605295023063069050093288933680313426305047714 := by
    have h := Nat.choose_succ_right_eq 357 79
    rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
      show ((357 - 79 : ℕ) = 278) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc81 : Nat.choose 357 81 = 5326360313751120566275876428874835461267490387511976875010383143573417519586397738 := by
    have h := Nat.choose_succ_right_eq 357 80
    rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
      show ((357 - 80 : ℕ) = 277) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc82 : Nat.choose 357 82 = 17927749348723283857221242614261641308656431060406166067108118873491015065924948484 := by
    have h := Nat.choose_succ_right_eq 357 81
    rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
      show ((357 - 81 : ℕ) = 276) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc83 : Nat.choose 357 83 = 59399169528902446514889659264119895902174922188092718897044972171205170399148925700 := by
    have h := Nat.choose_succ_right_eq 357 82
    rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
      show ((357 - 82 : ℕ) = 275) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc84 : Nat.choose 357 84 = 193754433939515123155711507599629184252332484280207202116551456844169246301985781450 := by
    have h := Nat.choose_succ_right_eq 357 83
    rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
      show ((357 - 83 : ℕ) = 274) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc85 : Nat.choose 357 85 = 622293652535148572017755783231750203539844331864665484444924090805390638122848451010 := by
    have h := Nat.choose_succ_right_eq 357 84
    rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
      show ((357 - 84 : ℕ) = 273) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc86 : Nat.choose 357 86 = 1968184575460004785916622942314372736777182072874290834523480845337979692667613705520 := by
    have h := Nat.choose_succ_right_eq 357 85
    rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
      show ((357 - 85 : ℕ) = 272) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc87 : Nat.choose 357 87 = 6130781838501853988314997900772356455938118870677388691446704702144741341527854186160 := by
    have h := Nat.choose_succ_right_eq 357 86
    rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
      show ((357 - 86 : ℕ) = 271) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc88 : Nat.choose 357 88 = 18810353368130688373239198104642457307991955625941988030575116699762274570596825343900 := by
    have h := Nat.choose_succ_right_eq 357 87
    rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
      show ((357 - 87 : ℕ) = 270) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc89 : Nat.choose 357 89 = 56853764674462417667430834720773269841009393970543761575558498789169122016747708061900 := by
    have h := Nat.choose_succ_right_eq 357 88
    rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
      show ((357 - 88 : ℕ) = 269) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc90 : Nat.choose 357 90 = 169297877030621421498571818946302625748783528712285867802774196394414718894315397339880 := by
    have h := Nat.choose_succ_right_eq 357 89
    rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
      show ((357 - 89 : ℕ) = 268) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc91 : Nat.choose 357 91 = 496731133705229885056249183062228583240936287540443150586161653157238790602002319667560 := by
    have h := Nat.choose_succ_right_eq 357 90
    rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
      show ((357 - 90 : ℕ) = 267) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc92 : Nat.choose 357 92 = 1436200886582512493749590029288617425457489700932150848433902171085059981523180619908380 := by
    have h := Nat.choose_succ_right_eq 357 91
    rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
      show ((357 - 91 : ℕ) = 266) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc93 : Nat.choose 357 93 = 4092400375745868933802595244747135674690696459645376073494452422984310700039170583609900 := by
    have h := Nat.choose_succ_right_eq 357 92
    rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
      show ((357 - 92 : ℕ) = 265) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc94 : Nat.choose 357 94 = 11493549991456482963020054729928125724663232610067864717048249358168702391599372702904400 := by
    have h := Nat.choose_succ_right_eq 357 93
    rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
      show ((357 - 93 : ℕ) = 264) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc95 : Nat.choose 357 95 = 31818985765821631781834467304958916479857159752082614953512521907351249778848789693303760 := by
    have h := Nat.choose_succ_right_eq 357 94
    rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
      show ((357 - 94 : ℕ) = 263) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc96 : Nat.choose 357 96 = 86839315319221536737923233686450376226276831823392136643961257705479452521441488537974845 := by
    have h := Nat.choose_succ_right_eq 357 95
    rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
      show ((357 - 95 : ℕ) = 262) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc97 : Nat.choose 357 97 = 233660425755843516377298597857356166959363434081498429526534930527114815547383799055787985 := by
    have h := Nat.choose_succ_right_eq 357 96
    rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
      show ((357 - 96 : ℕ) = 261) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc98 : Nat.choose 357 98 = 619915415270605247531608524927679626626882580216220323233664101398467877982854977086784450 := by
    have h := Nat.choose_succ_right_eq 357 97
    rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
      show ((357 - 97 : ℕ) = 260) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc99 : Nat.choose 357 99 = 1621798914697846051623097050063323467640026144202030946641606083456597781793529687530072450 := by
    have h := Nat.choose_succ_right_eq 357 98
    rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
      show ((357 - 98 : ℕ) = 259) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc100 : Nat.choose 357 100 = 4184241199920442813187590389163374546511267452041239842335343695318022277027306593827586921 := by
    have h := Nat.choose_succ_right_eq 357 99
    rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
      show ((357 - 99 : ℕ) = 258) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc101 : Nat.choose 357 101 = 10647029587916374287021888415989972855974215199748501380991914155413185397980374204095938997 := by
    have h := Nat.choose_succ_right_eq 357 100
    rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
      show ((357 - 100 : ℕ) = 257) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc102 : Nat.choose 357 102 = 26721956612809723700760817985229735795386265599368787779744411997899759430225252904397650816 := by
    have h := Nat.choose_succ_right_eq 357 101
    rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
      show ((357 - 101 : ℕ) = 256) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc103 : Nat.choose 357 103 = 66156300352101743142660277536248375027412599299408163920726456888004258783567373695353407360 := by
    have h := Nat.choose_succ_right_eq 357 102
    rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
      show ((357 - 102 : ℕ) = 255) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc104 : Nat.choose 357 104 = 161574041244556180367651062444298915932334617519708400344851154322625785875251085755959283360 := by
    have h := Nat.choose_succ_right_eq 357 103
    rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
      show ((357 - 103 : ℕ) = 254) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc105 : Nat.choose 357 105 = 389316499379740129838244940937215483151244364118916431307117543272612607870843092345311416096 := by
    have h := Nat.choose_succ_right_eq 357 104
    rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
      show ((357 - 104 : ℕ) = 253) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc106 : Nat.choose 357 106 = 925544885317872761502242689775266997680316790169499440465977555704701671542004332745457328832 := by
    have h := Nat.choose_succ_right_eq 357 105
    rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
      show ((357 - 105 : ℕ) = 252) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc107 : Nat.choose 357 107 = 2171138002007346384458531917136373985212705741425648220158508097961496444458346612328128874176 := by
    have h := Nat.choose_succ_right_eq 357 106
    rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
      show ((357 - 106 : ℕ) = 251) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc108 : Nat.choose 357 108 = 5025782412054042556616972030408273113918300327374185694811361337873834362172098639648446468000 := by
    have h := Nat.choose_succ_right_eq 357 107
    rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
      show ((357 - 107 : ℕ) = 250) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc109 : Nat.choose 357 109 = 11480915785334464188969046197905137663905108087304332458789256634225548221842684048371221748000 := by
    have h := Nat.choose_succ_right_eq 357 108
    rw [hc108, show ((108 + 1 : ℕ) = 109) from rfl,
      show ((357 - 108 : ℕ) = 249) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc110 : Nat.choose 357 110 = 25884246497844973807857485973458855824076970960467949543452142229890326900154414945418754486400 := by
    have h := Nat.choose_succ_right_eq 357 109
    rw [hc109, show ((109 + 1 : ℕ) = 110) from rfl,
      show ((357 - 109 : ℕ) = 248) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc111 : Nat.choose 357 111 = 57598278242952329103971162481480517013937043488608860695789902079125322021064328752418309532800 := by
    have h := Nat.choose_succ_right_eq 357 110
    rw [hc110, show ((110 + 1 : ℕ) = 111) from rfl,
      show ((357 - 110 : ℕ) = 247) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc112 : Nat.choose 357 112 = 126510503997913151424793803307537564155611720519623033313967106352364546581980579224061644152400 := by
    have h := Nat.choose_succ_right_eq 357 111
    rw [hc111, show ((111 + 1 : ℕ) = 112) from rfl,
      show ((357 - 111 : ℕ) = 246) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc113 : Nat.choose 357 113 = 274292685659192230965260900976519497505529836524846399663026027047162070022878246990222148826000 := by
    have h := Nat.choose_succ_right_eq 357 112
    rw [hc112, show ((112 + 1 : ℕ) = 113) from rfl,
      show ((357 - 112 : ℕ) = 245) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc114 : Nat.choose 357 114 = 587082590358271090837926840686585591152186667649671241384020619293925834084055195312405300996000 := by
    have h := Nat.choose_succ_right_eq 357 113
    rw [hc113, show ((113 + 1 : ℕ) = 114) from rfl,
      show ((357 - 113 : ℕ) = 244) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc115 : Nat.choose 357 115 = 1240531038757042391944488889450785205652011828164087927446234873812382414629786195312299896887200 := by
    have h := Nat.choose_succ_right_eq 357 114
    rw [hc114, show ((114 + 1 : ℕ) = 115) from rfl,
      show ((357 - 114 : ℕ) = 243) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc116 : Nat.choose 357 116 = 2588004408441416024573847510750776032480921227721631710706800340194797796038002235048073922816400 := by
    have h := Nat.choose_succ_right_eq 357 115
    rw [hc115, show ((115 + 1 : ℕ) = 116) from rfl,
      show ((357 - 115 : ℕ) = 242) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc117 : Nat.choose 357 117 = 5330846687473344118993993590520829263486342016076181557951614375956805716625286655099024063237200 := by
    have h := Nat.choose_succ_right_eq 357 116
    rw [hc116, show ((116 + 1 : ℕ) = 117) from rfl,
      show ((357 - 116 : ℕ) = 241) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc118 : Nat.choose 357 118 = 10842400042318666004733546285805076468107814269985454016172775001946045525339566078167506569296000 := by
    have h := Nat.choose_succ_right_eq 357 117
    rw [hc117, show ((117 + 1 : ℕ) = 118) from rfl,
      show ((357 - 117 : ℕ) = 240) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc119 : Nat.choose 357 119 = 21775912690034967858246366069810195595611492525432970671136917861051301517278624308252387143376000 := by
    have h := Nat.choose_succ_right_eq 357 118
    rw [hc118, show ((118 + 1 : ℕ) = 119) from rfl,
      show ((357 - 118 : ℕ) = 239) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hchoose : Nat.choose 357 119 - 3 = 6568521 * 3315192672754638046867227199214282118548679759938800632766024172115960581884205639024734357 := by
    rw [hc119]
  have hdvd : q ^ 3 ∣ 6568521 * 3315192672754638046867227199214282118548679759938800632766024172115960581884205639024734357 := by
    have hle : 3 ≤ Nat.choose 357 119 := by
      rw [hc119]
      norm_num
    have hdvd0 : q ^ 3 ∣ Nat.choose 357 119 - 3 :=
      (Nat.modEq_iff_dvd' hle).mp hC.symm
    rw [hchoose] at hdvd0
    exact hdvd0
  have hqdvd : q ∣ 6568521 * 3315192672754638046867227199214282118548679759938800632766024172115960581884205639024734357 :=
    dvd_trans (dvd_pow_self q (by norm_num)) hdvd
  have hmem : q ∈ [3, 563, 3889, 3315192672754638046867227199214282118548679759938800632766024172115960581884205639024734357] := by
    apply prime_mem_of_dvd_prod hq
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals first | exact cert_19 | norm_num
    · convert hqdvd using 2
      norm_num [List.prod_cons, List.prod_nil]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · omega
  · norm_num at hdvd
  · norm_num at hdvd
  · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
