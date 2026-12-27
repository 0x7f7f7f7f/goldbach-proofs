import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

namespace Conjectures.Oeis

private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : Nat.Prime q) :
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
    rcases (hq.dvd_mul.mp hdvd) with h | h
    · have hr : Nat.Prime r := hl r (by simp)
      have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
      simp [hqr]
    · exact List.mem_cons_of_mem r
        (ih (fun s hs => hl s (List.mem_cons_of_mem r hs)) h)

private theorem prime_of_factor_list {p : ℕ} (a : ZMod p) {l : List ℕ}
    (hl : ∀ q ∈ l, Nat.Prime q) (hprod : p - 1 = l.prod)
    (hpow : a ^ (p - 1) = 1)
    (hmin : ∀ q ∈ l, a ^ ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a hpow
  intro q hq hdvd
  rw [hprod] at hdvd
  exact hmin q (mem_of_prime_dvd_prod hq hl hdvd)

private theorem prime_14149 : Nat.Prime 14149 := by
  apply prime_of_factor_list (6 : ZMod 14149) (l := [2, 2, 3, 3, 3, 131])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_56597 : Nat.Prime 56597 := by
  apply prime_of_factor_list (2 : ZMod 56597) (l := [2, 2, 14149])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_14149 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_7867 : Nat.Prime 7867 := by
  apply prime_of_factor_list (3 : ZMod 7867) (l := [2, 3, 3, 19, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_31469 : Nat.Prime 31469 := by
  apply prime_of_factor_list (2 : ZMod 31469) (l := [2, 2, 7867])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_7867 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_62939 : Nat.Prime 62939 := by
  apply prime_of_factor_list (2 : ZMod 62939) (l := [2, 31469])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_31469 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_58441007 : Nat.Prime 58441007 := by
  apply prime_of_factor_list (5 : ZMod 58441007) (l := [2, 13, 617, 3643])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_14083 : Nat.Prime 14083 := by
  apply prime_of_factor_list (3 : ZMod 14083) (l := [2, 3, 2347])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_268759973 : Nat.Prime 268759973 := by
  apply prime_of_factor_list (2 : ZMod 268759973) (l := [2, 2, 13, 367, 14083])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_14083 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_537519947 : Nat.Prime 537519947 := by
  apply prime_of_factor_list (2 : ZMod 537519947) (l := [2, 268759973])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_268759973 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_5417 : Nat.Prime 5417 := by
  apply prime_of_factor_list (3 : ZMod 5417) (l := [2, 2, 2, 677])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_32503 : Nat.Prime 32503 := by
  apply prime_of_factor_list (3 : ZMod 32503) (l := [2, 3, 5417])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_5417 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_1365127 : Nat.Prime 1365127 := by
  apply prime_of_factor_list (5 : ZMod 1365127) (l := [2, 3, 7, 32503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_32503 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_49144573 : Nat.Prime 49144573 := by
  apply prime_of_factor_list (2 : ZMod 49144573) (l := [2, 2, 3, 3, 1365127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_1365127 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_57251953207811 : Nat.Prime 57251953207811 := by
  apply prime_of_factor_list (2 : ZMod 57251953207811) (l := [2, 5, 97, 1201, 49144573])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_49144573 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_4162519 : Nat.Prime 4162519 := by
  apply prime_of_factor_list (3 : ZMod 4162519) (l := [2, 3, 3, 17, 61, 223])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_79999 : Nat.Prime 79999 := by
  apply prime_of_factor_list (3 : ZMod 79999) (l := [2, 3, 67, 199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_580632743 : Nat.Prime 580632743 := by
  apply prime_of_factor_list (5 : ZMod 580632743) (l := [2, 19, 191, 79999])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_79999 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_6823 : Nat.Prime 6823 := by
  apply prime_of_factor_list (3 : ZMod 6823) (l := [2, 3, 3, 379])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_56179 : Nat.Prime 56179 := by
  apply prime_of_factor_list (3 : ZMod 56179) (l := [2, 3, 3, 3121])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_1533237269 : Nat.Prime 1533237269 := by
  apply prime_of_factor_list (2 : ZMod 1533237269) (l := [2, 2, 6823, 56179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_6823 | exact prime_56179 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_6871 : Nat.Prime 6871 := by
  apply prime_of_factor_list (3 : ZMod 6871) (l := [2, 3, 5, 229])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_9976693 : Nat.Prime 9976693 := by
  apply prime_of_factor_list (2 : ZMod 9976693) (l := [2, 2, 3, 11, 11, 6871])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_6871 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_279487077703 : Nat.Prime 279487077703 := by
  apply prime_of_factor_list (3 : ZMod 279487077703) (l := [2, 3, 7, 23, 29, 9976693])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_9976693 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor51Part53 : ∀ n : ℕ, ((∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 51 ∧ n = 51 * q) ∨ (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 53 ∧ n = 53 * q)) → ¬ Nat.ModEq (n ^ 3) (Nat.choose (3 * n) n) 3 := by
  intro n hn hmod
  rcases hn with hbranch | hbranch
  · obtain ⟨q, hq, h5, hne, rfl⟩ := hbranch
    have hdesc := A005809JacobsthalDescent q 51 hq h5
    rw [mul_comm q 51] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (51 * q)) (51 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨51 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 51) 51) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 153 0 = 1 := Nat.choose_zero_right 153
    have hc1 : Nat.choose 153 1 = 153 := by
      have h := Nat.choose_succ_right_eq 153 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl, show ((153 - 0 : ℕ) = 153) from rfl] at h
      have hmul : Nat.choose 153 1 * 1 = 153 * 1 :=
        h.trans (by norm_num : 1 * 153 = 153 * 1)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc2 : Nat.choose 153 2 = 11628 := by
      have h := Nat.choose_succ_right_eq 153 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl, show ((153 - 1 : ℕ) = 152) from rfl] at h
      have hmul : Nat.choose 153 2 * 2 = 11628 * 2 :=
        h.trans (by norm_num : 153 * 152 = 11628 * 2)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc3 : Nat.choose 153 3 = 585276 := by
      have h := Nat.choose_succ_right_eq 153 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl, show ((153 - 2 : ℕ) = 151) from rfl] at h
      have hmul : Nat.choose 153 3 * 3 = 585276 * 3 :=
        h.trans (by norm_num : 11628 * 151 = 585276 * 3)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc4 : Nat.choose 153 4 = 21947850 := by
      have h := Nat.choose_succ_right_eq 153 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl, show ((153 - 3 : ℕ) = 150) from rfl] at h
      have hmul : Nat.choose 153 4 * 4 = 21947850 * 4 :=
        h.trans (by norm_num : 585276 * 150 = 21947850 * 4)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc5 : Nat.choose 153 5 = 654045930 := by
      have h := Nat.choose_succ_right_eq 153 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl, show ((153 - 4 : ℕ) = 149) from rfl] at h
      have hmul : Nat.choose 153 5 * 5 = 654045930 * 5 :=
        h.trans (by norm_num : 21947850 * 149 = 654045930 * 5)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc6 : Nat.choose 153 6 = 16133132940 := by
      have h := Nat.choose_succ_right_eq 153 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl, show ((153 - 5 : ℕ) = 148) from rfl] at h
      have hmul : Nat.choose 153 6 * 6 = 16133132940 * 6 :=
        h.trans (by norm_num : 654045930 * 148 = 16133132940 * 6)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc7 : Nat.choose 153 7 = 338795791740 := by
      have h := Nat.choose_succ_right_eq 153 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl, show ((153 - 6 : ℕ) = 147) from rfl] at h
      have hmul : Nat.choose 153 7 * 7 = 338795791740 * 7 :=
        h.trans (by norm_num : 16133132940 * 147 = 338795791740 * 7)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc8 : Nat.choose 153 8 = 6183023199255 := by
      have h := Nat.choose_succ_right_eq 153 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl, show ((153 - 7 : ℕ) = 146) from rfl] at h
      have hmul : Nat.choose 153 8 * 8 = 6183023199255 * 8 :=
        h.trans (by norm_num : 338795791740 * 146 = 6183023199255 * 8)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc9 : Nat.choose 153 9 = 99615373765775 := by
      have h := Nat.choose_succ_right_eq 153 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl, show ((153 - 8 : ℕ) = 145) from rfl] at h
      have hmul : Nat.choose 153 9 * 9 = 99615373765775 * 9 :=
        h.trans (by norm_num : 6183023199255 * 145 = 99615373765775 * 9)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc10 : Nat.choose 153 10 = 1434461382227160 := by
      have h := Nat.choose_succ_right_eq 153 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl, show ((153 - 9 : ℕ) = 144) from rfl] at h
      have hmul : Nat.choose 153 10 * 10 = 1434461382227160 * 10 :=
        h.trans (by norm_num : 99615373765775 * 144 = 1434461382227160 * 10)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc11 : Nat.choose 153 11 = 18647997968953080 := by
      have h := Nat.choose_succ_right_eq 153 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl, show ((153 - 10 : ℕ) = 143) from rfl] at h
      have hmul : Nat.choose 153 11 * 11 = 18647997968953080 * 11 :=
        h.trans (by norm_num : 1434461382227160 * 143 = 18647997968953080 * 11)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc12 : Nat.choose 153 12 = 220667975965944780 := by
      have h := Nat.choose_succ_right_eq 153 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl, show ((153 - 11 : ℕ) = 142) from rfl] at h
      have hmul : Nat.choose 153 12 * 12 = 220667975965944780 * 12 :=
        h.trans (by norm_num : 18647997968953080 * 142 = 220667975965944780 * 12)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc13 : Nat.choose 153 13 = 2393398816246016460 := by
      have h := Nat.choose_succ_right_eq 153 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl, show ((153 - 12 : ℕ) = 141) from rfl] at h
      have hmul : Nat.choose 153 13 * 13 = 2393398816246016460 * 13 :=
        h.trans (by norm_num : 220667975965944780 * 141 = 2393398816246016460 * 13)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc14 : Nat.choose 153 14 = 23933988162460164600 := by
      have h := Nat.choose_succ_right_eq 153 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl, show ((153 - 13 : ℕ) = 140) from rfl] at h
      have hmul : Nat.choose 153 14 * 14 = 23933988162460164600 * 14 :=
        h.trans (by norm_num : 2393398816246016460 * 140 = 23933988162460164600 * 14)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc15 : Nat.choose 153 15 = 221788290305464191960 := by
      have h := Nat.choose_succ_right_eq 153 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl, show ((153 - 14 : ℕ) = 139) from rfl] at h
      have hmul : Nat.choose 153 15 * 15 = 221788290305464191960 * 15 :=
        h.trans (by norm_num : 23933988162460164600 * 139 = 221788290305464191960 * 15)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc16 : Nat.choose 153 16 = 1912924003884628655655 := by
      have h := Nat.choose_succ_right_eq 153 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl, show ((153 - 15 : ℕ) = 138) from rfl] at h
      have hmul : Nat.choose 153 16 * 16 = 1912924003884628655655 * 16 :=
        h.trans (by norm_num : 221788290305464191960 * 138 = 1912924003884628655655 * 16)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc17 : Nat.choose 153 17 = 15415916972482007401455 := by
      have h := Nat.choose_succ_right_eq 153 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl, show ((153 - 16 : ℕ) = 137) from rfl] at h
      have hmul : Nat.choose 153 17 * 17 = 15415916972482007401455 * 17 :=
        h.trans (by norm_num : 1912924003884628655655 * 137 = 15415916972482007401455 * 17)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc18 : Nat.choose 153 18 = 116475817125419611477660 := by
      have h := Nat.choose_succ_right_eq 153 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl, show ((153 - 17 : ℕ) = 136) from rfl] at h
      have hmul : Nat.choose 153 18 * 18 = 116475817125419611477660 * 18 :=
        h.trans (by norm_num : 15415916972482007401455 * 136 = 116475817125419611477660 * 18)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc19 : Nat.choose 153 19 = 827591332206928818393900 := by
      have h := Nat.choose_succ_right_eq 153 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl, show ((153 - 18 : ℕ) = 135) from rfl] at h
      have hmul : Nat.choose 153 19 * 19 = 827591332206928818393900 * 19 :=
        h.trans (by norm_num : 116475817125419611477660 * 135 = 827591332206928818393900 * 19)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc20 : Nat.choose 153 20 = 5544861925786423083239130 := by
      have h := Nat.choose_succ_right_eq 153 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl, show ((153 - 19 : ℕ) = 134) from rfl] at h
      have hmul : Nat.choose 153 20 * 20 = 5544861925786423083239130 * 20 :=
        h.trans (by norm_num : 827591332206928818393900 * 134 = 5544861925786423083239130 * 20)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc21 : Nat.choose 153 21 = 35117458863314012860514490 := by
      have h := Nat.choose_succ_right_eq 153 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl, show ((153 - 20 : ℕ) = 133) from rfl] at h
      have hmul : Nat.choose 153 21 * 21 = 35117458863314012860514490 * 21 :=
        h.trans (by norm_num : 5544861925786423083239130 * 133 = 35117458863314012860514490 * 21)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc22 : Nat.choose 153 22 = 210704753179884077163086940 := by
      have h := Nat.choose_succ_right_eq 153 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl, show ((153 - 21 : ℕ) = 132) from rfl] at h
      have hmul : Nat.choose 153 22 * 22 = 210704753179884077163086940 * 22 :=
        h.trans (by norm_num : 35117458863314012860514490 * 132 = 210704753179884077163086940 * 22)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc23 : Nat.choose 153 23 = 1200100985502818004711495180 := by
      have h := Nat.choose_succ_right_eq 153 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl, show ((153 - 22 : ℕ) = 131) from rfl] at h
      have hmul : Nat.choose 153 23 * 23 = 1200100985502818004711495180 * 23 :=
        h.trans (by norm_num : 210704753179884077163086940 * 131 = 1200100985502818004711495180 * 23)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc24 : Nat.choose 153 24 = 6500547004806930858853932225 := by
      have h := Nat.choose_succ_right_eq 153 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl, show ((153 - 23 : ℕ) = 130) from rfl] at h
      have hmul : Nat.choose 153 24 * 24 = 6500547004806930858853932225 * 24 :=
        h.trans (by norm_num : 1200100985502818004711495180 * 130 = 6500547004806930858853932225 * 24)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc25 : Nat.choose 153 25 = 33542822544803763231686290281 := by
      have h := Nat.choose_succ_right_eq 153 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl, show ((153 - 24 : ℕ) = 129) from rfl] at h
      have hmul : Nat.choose 153 25 * 25 = 33542822544803763231686290281 * 25 :=
        h.trans (by norm_num : 6500547004806930858853932225 * 129 = 33542822544803763231686290281 * 25)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc26 : Nat.choose 153 26 = 165133895605187757448301736768 := by
      have h := Nat.choose_succ_right_eq 153 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl, show ((153 - 25 : ℕ) = 128) from rfl] at h
      have hmul : Nat.choose 153 26 * 26 = 165133895605187757448301736768 * 26 :=
        h.trans (by norm_num : 33542822544803763231686290281 * 128 = 165133895605187757448301736768 * 26)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc27 : Nat.choose 153 27 = 776740916365142414664234095168 := by
      have h := Nat.choose_succ_right_eq 153 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl, show ((153 - 26 : ℕ) = 127) from rfl] at h
      have hmul : Nat.choose 153 27 * 27 = 776740916365142414664234095168 * 27 :=
        h.trans (by norm_num : 165133895605187757448301736768 * 127 = 776740916365142414664234095168 * 27)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc28 : Nat.choose 153 28 = 3495334123643140865989053428256 := by
      have h := Nat.choose_succ_right_eq 153 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl, show ((153 - 27 : ℕ) = 126) from rfl] at h
      have hmul : Nat.choose 153 28 * 28 = 3495334123643140865989053428256 * 28 :=
        h.trans (by norm_num : 776740916365142414664234095168 * 126 = 3495334123643140865989053428256 * 28)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc29 : Nat.choose 153 29 = 15066095360530779594780402708000 := by
      have h := Nat.choose_succ_right_eq 153 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl, show ((153 - 28 : ℕ) = 125) from rfl] at h
      have hmul : Nat.choose 153 29 * 29 = 15066095360530779594780402708000 * 29 :=
        h.trans (by norm_num : 3495334123643140865989053428256 * 125 = 15066095360530779594780402708000 * 29)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc30 : Nat.choose 153 30 = 62273194156860555658425664526400 := by
      have h := Nat.choose_succ_right_eq 153 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl, show ((153 - 29 : ℕ) = 124) from rfl] at h
      have hmul : Nat.choose 153 30 * 30 = 62273194156860555658425664526400 * 30 :=
        h.trans (by norm_num : 15066095360530779594780402708000 * 124 = 62273194156860555658425664526400 * 30)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc31 : Nat.choose 153 31 = 247083963912704785354398604411200 := by
      have h := Nat.choose_succ_right_eq 153 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl, show ((153 - 30 : ℕ) = 123) from rfl] at h
      have hmul : Nat.choose 153 31 * 31 = 247083963912704785354398604411200 * 31 :=
        h.trans (by norm_num : 62273194156860555658425664526400 * 123 = 247083963912704785354398604411200 * 31)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc32 : Nat.choose 153 32 = 942007612417186994163644679317700 := by
      have h := Nat.choose_succ_right_eq 153 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl, show ((153 - 31 : ℕ) = 122) from rfl] at h
      have hmul : Nat.choose 153 32 * 32 = 942007612417186994163644679317700 * 32 :=
        h.trans (by norm_num : 247083963912704785354398604411200 * 122 = 942007612417186994163644679317700 * 32)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc33 : Nat.choose 153 33 = 3454027912196352311933363824164900 := by
      have h := Nat.choose_succ_right_eq 153 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl, show ((153 - 32 : ℕ) = 121) from rfl] at h
      have hmul : Nat.choose 153 33 * 33 = 3454027912196352311933363824164900 * 33 :=
        h.trans (by norm_num : 942007612417186994163644679317700 * 121 = 3454027912196352311933363824164900 * 33)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc34 : Nat.choose 153 34 = 12190686748928302277411872320582000 := by
      have h := Nat.choose_succ_right_eq 153 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl, show ((153 - 33 : ℕ) = 120) from rfl] at h
      have hmul : Nat.choose 153 34 * 34 = 12190686748928302277411872320582000 * 34 :=
        h.trans (by norm_num : 3454027912196352311933363824164900 * 120 = 12190686748928302277411872320582000 * 34)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc35 : Nat.choose 153 35 = 41448334946356227743200365889978800 := by
      have h := Nat.choose_succ_right_eq 153 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl, show ((153 - 34 : ℕ) = 119) from rfl] at h
      have hmul : Nat.choose 153 35 * 35 = 41448334946356227743200365889978800 * 35 :=
        h.trans (by norm_num : 12190686748928302277411872320582000 * 119 = 41448334946356227743200365889978800 * 35)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc36 : Nat.choose 153 36 = 135858431213056524269378977083819400 := by
      have h := Nat.choose_succ_right_eq 153 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl, show ((153 - 35 : ℕ) = 118) from rfl] at h
      have hmul : Nat.choose 153 36 * 36 = 135858431213056524269378977083819400 * 36 :=
        h.trans (by norm_num : 41448334946356227743200365889978800 * 118 = 135858431213056524269378977083819400 * 36)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc37 : Nat.choose 153 37 = 429606390592638198365333522129915400 := by
      have h := Nat.choose_succ_right_eq 153 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl, show ((153 - 36 : ℕ) = 117) from rfl] at h
      have hmul : Nat.choose 153 37 * 37 = 429606390592638198365333522129915400 * 37 :=
        h.trans (by norm_num : 135858431213056524269378977083819400 * 117 = 429606390592638198365333522129915400 * 37)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc38 : Nat.choose 153 38 = 1311430034440685026588912857028162800 := by
      have h := Nat.choose_succ_right_eq 153 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl, show ((153 - 37 : ℕ) = 116) from rfl] at h
      have hmul : Nat.choose 153 38 * 38 = 1311430034440685026588912857028162800 * 38 :=
        h.trans (by norm_num : 429606390592638198365333522129915400 * 116 = 1311430034440685026588912857028162800 * 38)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc39 : Nat.choose 153 39 = 3867037281043045591223717398929198000 := by
      have h := Nat.choose_succ_right_eq 153 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl, show ((153 - 38 : ℕ) = 115) from rfl] at h
      have hmul : Nat.choose 153 39 * 39 = 3867037281043045591223717398929198000 * 39 :=
        h.trans (by norm_num : 1311430034440685026588912857028162800 * 115 = 3867037281043045591223717398929198000 * 39)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc40 : Nat.choose 153 40 = 11021056250972679934987594586948214300 := by
      have h := Nat.choose_succ_right_eq 153 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl, show ((153 - 39 : ℕ) = 114) from rfl] at h
      have hmul : Nat.choose 153 40 * 40 = 11021056250972679934987594586948214300 * 40 :=
        h.trans (by norm_num : 3867037281043045591223717398929198000 * 114 = 11021056250972679934987594586948214300 * 40)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc41 : Nat.choose 153 41 = 30375106252680800796429224105491419900 := by
      have h := Nat.choose_succ_right_eq 153 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl, show ((153 - 40 : ℕ) = 113) from rfl] at h
      have hmul : Nat.choose 153 41 * 41 = 30375106252680800796429224105491419900 * 41 :=
        h.trans (by norm_num : 11021056250972679934987594586948214300 * 113 = 30375106252680800796429224105491419900 * 41)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc42 : Nat.choose 153 42 = 81000283340482135457144597614643786400 := by
      have h := Nat.choose_succ_right_eq 153 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl, show ((153 - 41 : ℕ) = 112) from rfl] at h
      have hmul : Nat.choose 153 42 * 42 = 81000283340482135457144597614643786400 * 42 :=
        h.trans (by norm_num : 30375106252680800796429224105491419900 * 112 = 81000283340482135457144597614643786400 * 42)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc43 : Nat.choose 153 43 = 209093754669616675249838379888964192800 := by
      have h := Nat.choose_succ_right_eq 153 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl, show ((153 - 42 : ℕ) = 111) from rfl] at h
      have hmul : Nat.choose 153 43 * 43 = 209093754669616675249838379888964192800 * 43 :=
        h.trans (by norm_num : 81000283340482135457144597614643786400 * 111 = 209093754669616675249838379888964192800 * 43)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc44 : Nat.choose 153 44 = 522734386674041688124595949722410482000 := by
      have h := Nat.choose_succ_right_eq 153 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl, show ((153 - 43 : ℕ) = 110) from rfl] at h
      have hmul : Nat.choose 153 44 * 44 = 522734386674041688124595949722410482000 * 44 :=
        h.trans (by norm_num : 209093754669616675249838379888964192800 * 110 = 522734386674041688124595949722410482000 * 44)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc45 : Nat.choose 153 45 = 1266178847721567644568465744883172056400 := by
      have h := Nat.choose_succ_right_eq 153 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl, show ((153 - 44 : ℕ) = 109) from rfl] at h
      have hmul : Nat.choose 153 45 * 45 = 1266178847721567644568465744883172056400 * 45 :=
        h.trans (by norm_num : 522734386674041688124595949722410482000 * 109 = 1266178847721567644568465744883172056400 * 45)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc46 : Nat.choose 153 46 = 2972767729433245774204223922769186567200 := by
      have h := Nat.choose_succ_right_eq 153 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl, show ((153 - 45 : ℕ) = 108) from rfl] at h
      have hmul : Nat.choose 153 46 * 46 = 2972767729433245774204223922769186567200 * 46 :=
        h.trans (by norm_num : 1266178847721567644568465744883172056400 * 108 = 2972767729433245774204223922769186567200 * 46)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc47 : Nat.choose 153 47 = 6767790362752282932762807653963892823200 := by
      have h := Nat.choose_succ_right_eq 153 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl, show ((153 - 46 : ℕ) = 107) from rfl] at h
      have hmul : Nat.choose 153 47 * 47 = 6767790362752282932762807653963892823200 * 47 :=
        h.trans (by norm_num : 2972767729433245774204223922769186567200 * 107 = 6767790362752282932762807653963892823200 * 47)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc48 : Nat.choose 153 48 = 14945537051077958143184533569170263317900 := by
      have h := Nat.choose_succ_right_eq 153 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl, show ((153 - 47 : ℕ) = 106) from rfl] at h
      have hmul : Nat.choose 153 48 * 48 = 14945537051077958143184533569170263317900 * 48 :=
        h.trans (by norm_num : 6767790362752282932762807653963892823200 * 106 = 14945537051077958143184533569170263317900 * 48)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc49 : Nat.choose 153 49 = 32026150823738481735395429076793421395500 := by
      have h := Nat.choose_succ_right_eq 153 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl, show ((153 - 48 : ℕ) = 105) from rfl] at h
      have hmul : Nat.choose 153 49 * 49 = 32026150823738481735395429076793421395500 * 49 :=
        h.trans (by norm_num : 14945537051077958143184533569170263317900 * 105 = 32026150823738481735395429076793421395500 * 49)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc50 : Nat.choose 153 50 = 66614393713376042009622492479730316502640 := by
      have h := Nat.choose_succ_right_eq 153 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl, show ((153 - 49 : ℕ) = 104) from rfl] at h
      have hmul : Nat.choose 153 50 * 50 = 66614393713376042009622492479730316502640 * 50 :=
        h.trans (by norm_num : 32026150823738481735395429076793421395500 * 104 = 66614393713376042009622492479730316502640 * 50)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc51 : Nat.choose 153 51 = 134534952009367300529237582851220050975920 := by
      have h := Nat.choose_succ_right_eq 153 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl, show ((153 - 50 : ℕ) = 103) from rfl] at h
      have hmul : Nat.choose 153 51 * 51 = 134534952009367300529237582851220050975920 * 51 :=
        h.trans (by norm_num : 66614393713376042009622492479730316502640 * 103 = 134534952009367300529237582851220050975920 * 51)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hchoose : Nat.choose 153 51 = 3 * 7 * 56597 * 62939 * 58441007 * 537519947 * 57251953207811 + 3 :=
      hc51.trans (by norm_num : 134534952009367300529237582851220050975920 = 3 * 7 * 56597 * 62939 * 58441007 * 537519947 * 57251953207811 + 3)
    have hdvd : q ^ 3 ∣ 3 * 7 * 56597 * 62939 * 58441007 * 537519947 * 57251953207811 := by
      have hle : 3 ≤ Nat.choose 153 51 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 153 51 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 3 * 7 * 56597 * 62939 * 58441007 * 537519947 * 57251953207811 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 7, 56597, 62939, 58441007, 537519947, 57251953207811] := by
      apply mem_of_prime_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_56597 | exact prime_62939 | exact prime_58441007 | exact prime_537519947 | exact prime_57251953207811 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | exact hne rfl | norm_num at hdvd
  · obtain ⟨q, hq, h5, hne, rfl⟩ := hbranch
    have hdesc := A005809JacobsthalDescent q 53 hq h5
    rw [mul_comm q 53] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (53 * q)) (53 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨53 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 53) 53) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 159 0 = 1 := Nat.choose_zero_right 159
    have hc1 : Nat.choose 159 1 = 159 := by
      have h := Nat.choose_succ_right_eq 159 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl, show ((159 - 0 : ℕ) = 159) from rfl] at h
      have hmul : Nat.choose 159 1 * 1 = 159 * 1 :=
        h.trans (by norm_num : 1 * 159 = 159 * 1)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc2 : Nat.choose 159 2 = 12561 := by
      have h := Nat.choose_succ_right_eq 159 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl, show ((159 - 1 : ℕ) = 158) from rfl] at h
      have hmul : Nat.choose 159 2 * 2 = 12561 * 2 :=
        h.trans (by norm_num : 159 * 158 = 12561 * 2)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc3 : Nat.choose 159 3 = 657359 := by
      have h := Nat.choose_succ_right_eq 159 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl, show ((159 - 2 : ℕ) = 157) from rfl] at h
      have hmul : Nat.choose 159 3 * 3 = 657359 * 3 :=
        h.trans (by norm_num : 12561 * 157 = 657359 * 3)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc4 : Nat.choose 159 4 = 25637001 := by
      have h := Nat.choose_succ_right_eq 159 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl, show ((159 - 3 : ℕ) = 156) from rfl] at h
      have hmul : Nat.choose 159 4 * 4 = 25637001 * 4 :=
        h.trans (by norm_num : 657359 * 156 = 25637001 * 4)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc5 : Nat.choose 159 5 = 794747031 := by
      have h := Nat.choose_succ_right_eq 159 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl, show ((159 - 4 : ℕ) = 155) from rfl] at h
      have hmul : Nat.choose 159 5 * 5 = 794747031 * 5 :=
        h.trans (by norm_num : 25637001 * 155 = 794747031 * 5)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc6 : Nat.choose 159 6 = 20398507129 := by
      have h := Nat.choose_succ_right_eq 159 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl, show ((159 - 5 : ℕ) = 154) from rfl] at h
      have hmul : Nat.choose 159 6 * 6 = 20398507129 * 6 :=
        h.trans (by norm_num : 794747031 * 154 = 20398507129 * 6)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc7 : Nat.choose 159 7 = 445853084391 := by
      have h := Nat.choose_succ_right_eq 159 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl, show ((159 - 6 : ℕ) = 153) from rfl] at h
      have hmul : Nat.choose 159 7 * 7 = 445853084391 * 7 :=
        h.trans (by norm_num : 20398507129 * 153 = 445853084391 * 7)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc8 : Nat.choose 159 8 = 8471208603429 := by
      have h := Nat.choose_succ_right_eq 159 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl, show ((159 - 7 : ℕ) = 152) from rfl] at h
      have hmul : Nat.choose 159 8 * 8 = 8471208603429 * 8 :=
        h.trans (by norm_num : 445853084391 * 152 = 8471208603429 * 8)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc9 : Nat.choose 159 9 = 142128055457531 := by
      have h := Nat.choose_succ_right_eq 159 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl, show ((159 - 8 : ℕ) = 151) from rfl] at h
      have hmul : Nat.choose 159 9 * 9 = 142128055457531 * 9 :=
        h.trans (by norm_num : 8471208603429 * 151 = 142128055457531 * 9)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc10 : Nat.choose 159 10 = 2131920831862965 := by
      have h := Nat.choose_succ_right_eq 159 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl, show ((159 - 9 : ℕ) = 150) from rfl] at h
      have hmul : Nat.choose 159 10 * 10 = 2131920831862965 * 10 :=
        h.trans (by norm_num : 142128055457531 * 150 = 2131920831862965 * 10)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc11 : Nat.choose 159 11 = 28877836722507435 := by
      have h := Nat.choose_succ_right_eq 159 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl, show ((159 - 10 : ℕ) = 149) from rfl] at h
      have hmul : Nat.choose 159 11 * 11 = 28877836722507435 * 11 :=
        h.trans (by norm_num : 2131920831862965 * 149 = 28877836722507435 * 11)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc12 : Nat.choose 159 12 = 356159986244258365 := by
      have h := Nat.choose_succ_right_eq 159 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl, show ((159 - 11 : ℕ) = 148) from rfl] at h
      have hmul : Nat.choose 159 12 * 12 = 356159986244258365 * 12 :=
        h.trans (by norm_num : 28877836722507435 * 148 = 356159986244258365 * 12)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc13 : Nat.choose 159 13 = 4027347536761998435 := by
      have h := Nat.choose_succ_right_eq 159 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl, show ((159 - 12 : ℕ) = 147) from rfl] at h
      have hmul : Nat.choose 159 13 * 13 = 4027347536761998435 * 13 :=
        h.trans (by norm_num : 356159986244258365 * 147 = 4027347536761998435 * 13)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc14 : Nat.choose 159 14 = 41999481454803697965 := by
      have h := Nat.choose_succ_right_eq 159 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl, show ((159 - 13 : ℕ) = 146) from rfl] at h
      have hmul : Nat.choose 159 14 * 14 = 41999481454803697965 * 14 :=
        h.trans (by norm_num : 4027347536761998435 * 146 = 41999481454803697965 * 14)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc15 : Nat.choose 159 15 = 405994987396435746995 := by
      have h := Nat.choose_succ_right_eq 159 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl, show ((159 - 14 : ℕ) = 145) from rfl] at h
      have hmul : Nat.choose 159 15 * 15 = 405994987396435746995 * 15 :=
        h.trans (by norm_num : 41999481454803697965 * 145 = 405994987396435746995 * 15)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc16 : Nat.choose 159 16 = 3653954886567921722955 := by
      have h := Nat.choose_succ_right_eq 159 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl, show ((159 - 15 : ℕ) = 144) from rfl] at h
      have hmul : Nat.choose 159 16 * 16 = 3653954886567921722955 * 16 :=
        h.trans (by norm_num : 405994987396435746995 * 144 = 3653954886567921722955 * 16)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc17 : Nat.choose 159 17 = 30736208751718400375445 := by
      have h := Nat.choose_succ_right_eq 159 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl, show ((159 - 16 : ℕ) = 143) from rfl] at h
      have hmul : Nat.choose 159 17 * 17 = 30736208751718400375445 * 17 :=
        h.trans (by norm_num : 3653954886567921722955 * 143 = 30736208751718400375445 * 17)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc18 : Nat.choose 159 18 = 242474535708000714072955 := by
      have h := Nat.choose_succ_right_eq 159 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl, show ((159 - 17 : ℕ) = 142) from rfl] at h
      have hmul : Nat.choose 159 18 * 18 = 242474535708000714072955 * 18 :=
        h.trans (by norm_num : 30736208751718400375445 * 142 = 242474535708000714072955 * 18)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc19 : Nat.choose 159 19 = 1799416291306742141278245 := by
      have h := Nat.choose_succ_right_eq 159 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl, show ((159 - 18 : ℕ) = 141) from rfl] at h
      have hmul : Nat.choose 159 19 * 19 = 1799416291306742141278245 * 19 :=
        h.trans (by norm_num : 242474535708000714072955 * 141 = 1799416291306742141278245 * 19)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc20 : Nat.choose 159 20 = 12595914039147194988947715 := by
      have h := Nat.choose_succ_right_eq 159 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl, show ((159 - 19 : ℕ) = 140) from rfl] at h
      have hmul : Nat.choose 159 20 * 20 = 12595914039147194988947715 * 20 :=
        h.trans (by norm_num : 1799416291306742141278245 * 140 = 12595914039147194988947715 * 20)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc21 : Nat.choose 159 21 = 83372954830545719212558685 := by
      have h := Nat.choose_succ_right_eq 159 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl, show ((159 - 20 : ℕ) = 139) from rfl] at h
      have hmul : Nat.choose 159 21 * 21 = 83372954830545719212558685 * 21 :=
        h.trans (by norm_num : 12595914039147194988947715 * 139 = 83372954830545719212558685 * 21)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc22 : Nat.choose 159 22 = 522975807573423147787868115 := by
      have h := Nat.choose_succ_right_eq 159 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl, show ((159 - 21 : ℕ) = 138) from rfl] at h
      have hmul : Nat.choose 159 22 * 22 = 522975807573423147787868115 * 22 :=
        h.trans (by norm_num : 83372954830545719212558685 * 138 = 522975807573423147787868115 * 22)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc23 : Nat.choose 159 23 = 3115116766850390054214692685 := by
      have h := Nat.choose_succ_right_eq 159 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl, show ((159 - 22 : ℕ) = 137) from rfl] at h
      have hmul : Nat.choose 159 23 * 23 = 3115116766850390054214692685 * 23 :=
        h.trans (by norm_num : 522975807573423147787868115 * 137 = 3115116766850390054214692685 * 23)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc24 : Nat.choose 159 24 = 17652328345485543640549925215 := by
      have h := Nat.choose_succ_right_eq 159 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl, show ((159 - 23 : ℕ) = 136) from rfl] at h
      have hmul : Nat.choose 159 24 * 24 = 17652328345485543640549925215 * 24 :=
        h.trans (by norm_num : 3115116766850390054214692685 * 136 = 17652328345485543640549925215 * 24)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc25 : Nat.choose 159 25 = 95322573065621935658969596161 := by
      have h := Nat.choose_succ_right_eq 159 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl, show ((159 - 24 : ℕ) = 135) from rfl] at h
      have hmul : Nat.choose 159 25 * 25 = 95322573065621935658969596161 * 25 :=
        h.trans (by norm_num : 17652328345485543640549925215 * 135 = 95322573065621935658969596161 * 25)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc26 : Nat.choose 159 26 = 491277876568974591473150995599 := by
      have h := Nat.choose_succ_right_eq 159 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl, show ((159 - 25 : ℕ) = 134) from rfl] at h
      have hmul : Nat.choose 159 26 * 26 = 491277876568974591473150995599 * 26 :=
        h.trans (by norm_num : 95322573065621935658969596161 * 134 = 491277876568974591473150995599 * 26)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc27 : Nat.choose 159 27 = 2419998429024948913552928978321 := by
      have h := Nat.choose_succ_right_eq 159 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl, show ((159 - 26 : ℕ) = 133) from rfl] at h
      have hmul : Nat.choose 159 27 * 27 = 2419998429024948913552928978321 * 27 :=
        h.trans (by norm_num : 491277876568974591473150995599 * 133 = 2419998429024948913552928978321 * 27)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc28 : Nat.choose 159 28 = 11408564022546187735320950897799 := by
      have h := Nat.choose_succ_right_eq 159 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl, show ((159 - 27 : ℕ) = 132) from rfl] at h
      have hmul : Nat.choose 159 28 * 28 = 11408564022546187735320950897799 * 28 :=
        h.trans (by norm_num : 2419998429024948913552928978321 * 132 = 11408564022546187735320950897799 * 28)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc29 : Nat.choose 159 29 = 51535237481156917011277398883161 := by
      have h := Nat.choose_succ_right_eq 159 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl, show ((159 - 28 : ℕ) = 131) from rfl] at h
      have hmul : Nat.choose 159 29 * 29 = 51535237481156917011277398883161 * 29 :=
        h.trans (by norm_num : 11408564022546187735320950897799 * 131 = 51535237481156917011277398883161 * 29)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc30 : Nat.choose 159 30 = 223319362418346640382202061827031 := by
      have h := Nat.choose_succ_right_eq 159 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl, show ((159 - 29 : ℕ) = 130) from rfl] at h
      have hmul : Nat.choose 159 30 * 30 = 223319362418346640382202061827031 * 30 :=
        h.trans (by norm_num : 51535237481156917011277398883161 * 130 = 223319362418346640382202061827031 * 30)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc31 : Nat.choose 159 31 = 929296701676345697074324708893129 := by
      have h := Nat.choose_succ_right_eq 159 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl, show ((159 - 30 : ℕ) = 129) from rfl] at h
      have hmul : Nat.choose 159 31 * 31 = 929296701676345697074324708893129 * 31 :=
        h.trans (by norm_num : 223319362418346640382202061827031 * 129 = 929296701676345697074324708893129 * 31)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc32 : Nat.choose 159 32 = 3717186806705382788297298835572516 := by
      have h := Nat.choose_succ_right_eq 159 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl, show ((159 - 31 : ℕ) = 128) from rfl] at h
      have hmul : Nat.choose 159 32 * 32 = 3717186806705382788297298835572516 * 32 :=
        h.trans (by norm_num : 929296701676345697074324708893129 * 128 = 3717186806705382788297298835572516 * 32)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc33 : Nat.choose 159 33 = 14305537104593442851932028852051804 := by
      have h := Nat.choose_succ_right_eq 159 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl, show ((159 - 32 : ℕ) = 127) from rfl] at h
      have hmul : Nat.choose 159 33 * 33 = 14305537104593442851932028852051804 * 33 :=
        h.trans (by norm_num : 3717186806705382788297298835572516 * 127 = 14305537104593442851932028852051804 * 33)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc34 : Nat.choose 159 34 = 53014637505258052921865753981133156 := by
      have h := Nat.choose_succ_right_eq 159 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl, show ((159 - 33 : ℕ) = 126) from rfl] at h
      have hmul : Nat.choose 159 34 * 34 = 53014637505258052921865753981133156 * 34 :=
        h.trans (by norm_num : 14305537104593442851932028852051804 * 126 = 53014637505258052921865753981133156 * 34)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc35 : Nat.choose 159 35 = 189337991090207331863806264218332700 := by
      have h := Nat.choose_succ_right_eq 159 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl, show ((159 - 34 : ℕ) = 125) from rfl] at h
      have hmul : Nat.choose 159 35 * 35 = 189337991090207331863806264218332700 * 35 :=
        h.trans (by norm_num : 53014637505258052921865753981133156 * 125 = 189337991090207331863806264218332700 * 35)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc36 : Nat.choose 159 36 = 652164191532936365308666021196479300 := by
      have h := Nat.choose_succ_right_eq 159 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl, show ((159 - 35 : ℕ) = 124) from rfl] at h
      have hmul : Nat.choose 159 36 * 36 = 652164191532936365308666021196479300 * 36 :=
        h.trans (by norm_num : 189337991090207331863806264218332700 * 124 = 652164191532936365308666021196479300 * 36)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc37 : Nat.choose 159 37 = 2168005285366247917107187043436944700 := by
      have h := Nat.choose_succ_right_eq 159 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl, show ((159 - 36 : ℕ) = 123) from rfl] at h
      have hmul : Nat.choose 159 37 * 37 = 2168005285366247917107187043436944700 * 37 :=
        h.trans (by norm_num : 652164191532936365308666021196479300 * 123 = 2168005285366247917107187043436944700 * 37)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc38 : Nat.choose 159 38 = 6960438021439006470712547876297559300 := by
      have h := Nat.choose_succ_right_eq 159 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl, show ((159 - 37 : ℕ) = 122) from rfl] at h
      have hmul : Nat.choose 159 38 * 38 = 6960438021439006470712547876297559300 * 38 :=
        h.trans (by norm_num : 2168005285366247917107187043436944700 * 122 = 6960438021439006470712547876297559300 * 38)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc39 : Nat.choose 159 39 = 21595205143438968793749187000820632700 := by
      have h := Nat.choose_succ_right_eq 159 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl, show ((159 - 38 : ℕ) = 121) from rfl] at h
      have hmul : Nat.choose 159 39 * 39 = 21595205143438968793749187000820632700 * 39 :=
        h.trans (by norm_num : 6960438021439006470712547876297559300 * 121 = 21595205143438968793749187000820632700 * 39)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc40 : Nat.choose 159 40 = 64785615430316906381247561002461898100 := by
      have h := Nat.choose_succ_right_eq 159 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl, show ((159 - 39 : ℕ) = 120) from rfl] at h
      have hmul : Nat.choose 159 40 * 40 = 64785615430316906381247561002461898100 * 40 :=
        h.trans (by norm_num : 21595205143438968793749187000820632700 * 120 = 64785615430316906381247561002461898100 * 40)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc41 : Nat.choose 159 41 = 188036298444090533155328286812023557900 := by
      have h := Nat.choose_succ_right_eq 159 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl, show ((159 - 40 : ℕ) = 119) from rfl] at h
      have hmul : Nat.choose 159 41 * 41 = 188036298444090533155328286812023557900 * 41 :=
        h.trans (by norm_num : 64785615430316906381247561002461898100 * 119 = 188036298444090533155328286812023557900 * 41)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc42 : Nat.choose 159 42 = 528292457533397212198303281995685234100 := by
      have h := Nat.choose_succ_right_eq 159 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl, show ((159 - 41 : ℕ) = 118) from rfl] at h
      have hmul : Nat.choose 159 42 * 42 = 528292457533397212198303281995685234100 * 42 :=
        h.trans (by norm_num : 188036298444090533155328286812023557900 * 118 = 528292457533397212198303281995685234100 * 42)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc43 : Nat.choose 159 43 = 1437446919335057530865150790546399357900 := by
      have h := Nat.choose_succ_right_eq 159 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl, show ((159 - 42 : ℕ) = 117) from rfl] at h
      have hmul : Nat.choose 159 43 * 43 = 1437446919335057530865150790546399357900 * 43 :=
        h.trans (by norm_num : 528292457533397212198303281995685234100 * 117 = 1437446919335057530865150790546399357900 * 43)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc44 : Nat.choose 159 44 = 3789632787337878945008124811440507398100 := by
      have h := Nat.choose_succ_right_eq 159 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl, show ((159 - 43 : ℕ) = 116) from rfl] at h
      have hmul : Nat.choose 159 44 * 44 = 3789632787337878945008124811440507398100 * 44 :=
        h.trans (by norm_num : 1437446919335057530865150790546399357900 * 116 = 3789632787337878945008124811440507398100 * 44)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc45 : Nat.choose 159 45 = 9684617123196801748354096740347963350700 := by
      have h := Nat.choose_succ_right_eq 159 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl, show ((159 - 44 : ℕ) = 115) from rfl] at h
      have hmul : Nat.choose 159 45 * 45 = 9684617123196801748354096740347963350700 * 45 :=
        h.trans (by norm_num : 3789632787337878945008124811440507398100 * 115 = 9684617123196801748354096740347963350700 * 45)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc46 : Nat.choose 159 46 = 24001007653139899985051457139123213521300 := by
      have h := Nat.choose_succ_right_eq 159 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl, show ((159 - 45 : ℕ) = 114) from rfl] at h
      have hmul : Nat.choose 159 46 * 46 = 24001007653139899985051457139123213521300 * 46 :=
        h.trans (by norm_num : 9684617123196801748354096740347963350700 * 114 = 24001007653139899985051457139123213521300 * 46)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc47 : Nat.choose 159 47 = 57704550314995929751293928866402619742700 := by
      have h := Nat.choose_succ_right_eq 159 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl, show ((159 - 46 : ℕ) = 113) from rfl] at h
      have hmul : Nat.choose 159 47 * 47 = 57704550314995929751293928866402619742700 * 47 :=
        h.trans (by norm_num : 24001007653139899985051457139123213521300 * 113 = 57704550314995929751293928866402619742700 * 47)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc48 : Nat.choose 159 48 = 134643950734990502753019167354939446066300 := by
      have h := Nat.choose_succ_right_eq 159 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl, show ((159 - 47 : ℕ) = 112) from rfl] at h
      have hmul : Nat.choose 159 48 * 48 = 134643950734990502753019167354939446066300 * 48 :=
        h.trans (by norm_num : 57704550314995929751293928866402619742700 * 112 = 134643950734990502753019167354939446066300 * 48)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc49 : Nat.choose 159 49 = 305009765950692771542553624008128132925700 := by
      have h := Nat.choose_succ_right_eq 159 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl, show ((159 - 48 : ℕ) = 111) from rfl] at h
      have hmul : Nat.choose 159 49 * 49 = 305009765950692771542553624008128132925700 * 49 :=
        h.trans (by norm_num : 134643950734990502753019167354939446066300 * 111 = 305009765950692771542553624008128132925700 * 49)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc50 : Nat.choose 159 50 = 671021485091524097393617972817881892436540 := by
      have h := Nat.choose_succ_right_eq 159 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl, show ((159 - 49 : ℕ) = 110) from rfl] at h
      have hmul : Nat.choose 159 50 * 50 = 671021485091524097393617972817881892436540 * 50 :=
        h.trans (by norm_num : 305009765950692771542553624008128132925700 * 110 = 671021485091524097393617972817881892436540 * 50)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc51 : Nat.choose 159 51 = 1434143958332865227762830569355865221089860 := by
      have h := Nat.choose_succ_right_eq 159 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl, show ((159 - 50 : ℕ) = 109) from rfl] at h
      have hmul : Nat.choose 159 51 * 51 = 1434143958332865227762830569355865221089860 * 51 :=
        h.trans (by norm_num : 671021485091524097393617972817881892436540 * 109 = 1434143958332865227762830569355865221089860 * 51)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc52 : Nat.choose 159 52 = 2978606682691335473045878874816027766878940 := by
      have h := Nat.choose_succ_right_eq 159 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl, show ((159 - 51 : ℕ) = 108) from rfl] at h
      have hmul : Nat.choose 159 52 * 52 = 2978606682691335473045878874816027766878940 * 52 :=
        h.trans (by norm_num : 1434143958332865227762830569355865221089860 * 108 = 2978606682691335473045878874816027766878940 * 52)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hc53 : Nat.choose 159 53 = 6013413491471186709734132822741791906717860 := by
      have h := Nat.choose_succ_right_eq 159 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl, show ((159 - 52 : ℕ) = 107) from rfl] at h
      have hmul : Nat.choose 159 53 * 53 = 6013413491471186709734132822741791906717860 * 53 :=
        h.trans (by norm_num : 2978606682691335473045878874816027766878940 * 107 = 6013413491471186709734132822741791906717860 * 53)
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hchoose : Nat.choose 159 53 = 3 * 13 * 53 ^ 3 * 4162519 * 580632743 * 1533237269 * 279487077703 + 3 :=
      hc53.trans (by norm_num : 6013413491471186709734132822741791906717860 = 3 * 13 * 53 ^ 3 * 4162519 * 580632743 * 1533237269 * 279487077703 + 3)
    have hdvd : q ^ 3 ∣ 3 * 13 * 53 ^ 3 * 4162519 * 580632743 * 1533237269 * 279487077703 := by
      have hle : 3 ≤ Nat.choose 159 53 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 159 53 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 3 * 13 * 53 ^ 3 * 4162519 * 580632743 * 1533237269 * 279487077703 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 13, 53, 53, 53, 4162519, 580632743, 1533237269, 279487077703] := by
      apply mem_of_prime_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact prime_4162519 | exact prime_580632743 | exact prime_1533237269 | exact prime_279487077703 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | exact hne rfl | norm_num at hdvd

end Conjectures.Oeis
