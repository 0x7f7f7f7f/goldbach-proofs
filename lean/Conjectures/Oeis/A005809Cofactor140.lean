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

private theorem cert_0 : Nat.Prime 4783 := by
  apply lucas_of_factor_list (6 : ZMod 4783) (l := [2, 3, 797])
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

private theorem cert_1 : Nat.Prime 8011 := by
  apply lucas_of_factor_list (14 : ZMod 8011) (l := [2, 3, 3, 5, 89])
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

private theorem cert_2 : Nat.Prime 21997 := by
  apply lucas_of_factor_list (7 : ZMod 21997) (l := [2, 2, 3, 3, 13, 47])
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

private theorem cert_3 : Nat.Prime 182089 := by
  apply lucas_of_factor_list (7 : ZMod 182089) (l := [2, 2, 2, 3, 3, 3, 3, 281])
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

private theorem cert_4 : Nat.Prime 778913 := by
  apply lucas_of_factor_list (3 : ZMod 778913) (l := [2, 2, 2, 2, 2, 101, 241])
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

private theorem cert_5 : Nat.Prime 41982971 := by
  apply lucas_of_factor_list (2 : ZMod 41982971) (l := [2, 5, 19, 79, 2797])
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

private theorem cert_6 : Nat.Prime 83965943 := by
  apply lucas_of_factor_list (5 : ZMod 83965943) (l := [2, 41982971])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact cert_5 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_7 : Nat.Prime 21831145181 := by
  apply lucas_of_factor_list (2 : ZMod 21831145181) (l := [2, 2, 5, 13, 83965943])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_6 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_8 : Nat.Prime 43662290363 := by
  apply lucas_of_factor_list (2 : ZMod 43662290363) (l := [2, 21831145181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact cert_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_9 : Nat.Prime 71171 := by
  apply lucas_of_factor_list (2 : ZMod 71171) (l := [2, 5, 11, 647])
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

private theorem cert_10 : Nat.Prime 569369 := by
  apply lucas_of_factor_list (3 : ZMod 569369) (l := [2, 2, 2, 71171])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_9 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_11 : Nat.Prime 417916847 := by
  apply lucas_of_factor_list (5 : ZMod 417916847) (l := [2, 367, 569369])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact cert_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_12 : Nat.Prime 9803 := by
  apply lucas_of_factor_list (2 : ZMod 9803) (l := [2, 13, 13, 29])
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

private theorem cert_13 : Nat.Prime 411727 := by
  apply lucas_of_factor_list (6 : ZMod 411727) (l := [2, 3, 7, 9803])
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

private theorem cert_14 : Nat.Prime 1528613 := by
  apply lucas_of_factor_list (2 : ZMod 1528613) (l := [2, 2, 401, 953])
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

private theorem cert_15 : Nat.Prime 3057227 := by
  apply lucas_of_factor_list (2 : ZMod 3057227) (l := [2, 1528613])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact cert_14 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_16 : Nat.Prime 493427217203369 := by
  apply lucas_of_factor_list (3 : ZMod 493427217203369) (l := [2, 2, 2, 7, 7, 411727, 3057227])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_13 | exact cert_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_17 : Nat.Prime 1447605058800065234407951861 := by
  apply lucas_of_factor_list (6 : ZMod 1447605058800065234407951861) (l := [2, 2, 3, 3, 3, 5, 13, 417916847, 493427217203369])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_11 | exact cert_16 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_18 : Nat.Prime 6301 := by
  apply lucas_of_factor_list (10 : ZMod 6301) (l := [2, 2, 3, 3, 5, 5, 7])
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

private theorem cert_19 : Nat.Prime 651157943 := by
  apply lucas_of_factor_list (5 : ZMod 651157943) (l := [2, 163, 317, 6301])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_20 : Nat.Prime 21929 := by
  apply lucas_of_factor_list (3 : ZMod 21929) (l := [2, 2, 2, 2741])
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

private theorem cert_21 : Nat.Prime 6568568803 := by
  apply lucas_of_factor_list (11 : ZMod 6568568803) (l := [2, 3, 3, 3, 3, 43, 43, 21929])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_20 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_22 : Nat.Prime 100153 := by
  apply lucas_of_factor_list (5 : ZMod 100153) (l := [2, 2, 2, 3, 3, 13, 107])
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

private theorem cert_23 : Nat.Prime 6217 := by
  apply lucas_of_factor_list (5 : ZMod 6217) (l := [2, 2, 2, 3, 7, 37])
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

private theorem cert_24 : Nat.Prime 108139 := by
  apply lucas_of_factor_list (2 : ZMod 108139) (l := [2, 3, 67, 269])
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

private theorem cert_25 : Nat.Prime 16022257484617 := by
  apply lucas_of_factor_list (5 : ZMod 16022257484617) (l := [2, 2, 2, 3, 3, 331, 6217, 108139])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_23 | exact cert_24 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_26 : Nat.Prime 96133544907703 := by
  apply lucas_of_factor_list (3 : ZMod 96133544907703) (l := [2, 3, 16022257484617])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact cert_25 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_27 : Nat.Prime 5270902303399484484481669 := by
  apply lucas_of_factor_list (2 : ZMod 5270902303399484484481669) (l := [2, 2, 3, 3, 3, 37, 137, 100153, 96133544907703])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_22 | exact cert_26 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_28 : Nat.Prime 66055606255595282581430254585560577582372288931 := by
  apply lucas_of_factor_list (2 : ZMod 66055606255595282581430254585560577582372288931) (l := [2, 5, 293, 651157943, 6568568803, 5270902303399484484481669])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_19 | exact cert_21 | exact cert_27 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_29 : Nat.Prime 18949114928975881887018230609113281532465142158678622292179513391205068478285910177539571220863393 := by
  apply lucas_of_factor_list (3 : ZMod 18949114928975881887018230609113281532465142158678622292179513391205068478285910177539571220863393) (l := [2, 2, 2, 2, 2, 182089, 778913, 43662290363, 1447605058800065234407951861, 66055606255595282581430254585560577582372288931])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_3 | exact cert_4 | exact cert_8 | exact cert_17 | exact cert_28 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_30 : Nat.Prime 37898229857951763774036461218226563064930284317357244584359026782410136956571820355079142441726787 := by
  apply lucas_of_factor_list (2 : ZMod 37898229857951763774036461218226563064930284317357244584359026782410136956571820355079142441726787) (l := [2, 18949114928975881887018230609113281532465142158678622292179513391205068478285910177539571220863393])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact cert_29 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor140 : ∀ m q : ℕ, (m = 140) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl
  have hdesc := A005809JacobsthalDescent q 140 hq h5
  rw [mul_comm q 140] at hdesc
  have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (140 * q)) (140 * q)) 3 :=
    Nat.ModEq.of_dvd ⟨140 ^ 3, by ring⟩ hmod
  have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 140) 140) 3 :=
    hdesc.symm.trans hmodq
  have hc0 : Nat.choose 420 0 = 1 := Nat.choose_zero_right 420
  have hc1 : Nat.choose 420 1 = 420 := by
    have h := Nat.choose_succ_right_eq 420 0
    rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
      show ((420 - 0 : ℕ) = 420) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc2 : Nat.choose 420 2 = 87990 := by
    have h := Nat.choose_succ_right_eq 420 1
    rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
      show ((420 - 1 : ℕ) = 419) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc3 : Nat.choose 420 3 = 12259940 := by
    have h := Nat.choose_succ_right_eq 420 2
    rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
      show ((420 - 2 : ℕ) = 418) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc4 : Nat.choose 420 4 = 1278098745 := by
    have h := Nat.choose_succ_right_eq 420 3
    rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
      show ((420 - 3 : ℕ) = 417) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc5 : Nat.choose 420 5 = 106337815584 := by
    have h := Nat.choose_succ_right_eq 420 4
    rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
      show ((420 - 4 : ℕ) = 416) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc6 : Nat.choose 420 6 = 7355032244560 := by
    have h := Nat.choose_succ_right_eq 420 5
    rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
      show ((420 - 5 : ℕ) = 415) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc7 : Nat.choose 420 7 = 434997621321120 := by
    have h := Nat.choose_succ_right_eq 420 6
    rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
      show ((420 - 6 : ℕ) = 414) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc8 : Nat.choose 420 8 = 22456752200702820 := by
    have h := Nat.choose_succ_right_eq 420 7
    rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
      show ((420 - 7 : ℕ) = 413) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc9 : Nat.choose 420 9 = 1028020211854395760 := by
    have h := Nat.choose_succ_right_eq 420 8
    rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
      show ((420 - 8 : ℕ) = 412) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc10 : Nat.choose 420 10 = 42251630707215665736 := by
    have h := Nat.choose_succ_right_eq 420 9
    rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
      show ((420 - 9 : ℕ) = 411) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc11 : Nat.choose 420 11 = 1574833508178038450160 := by
    have h := Nat.choose_succ_right_eq 420 10
    rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
      show ((420 - 10 : ℕ) = 410) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc12 : Nat.choose 420 12 = 53675575403734810509620 := by
    have h := Nat.choose_succ_right_eq 420 11
    rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
      show ((420 - 11 : ℕ) = 409) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc13 : Nat.choose 420 13 = 1684587289594138668301920 := by
    have h := Nat.choose_succ_right_eq 420 12
    rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
      show ((420 - 12 : ℕ) = 408) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc14 : Nat.choose 420 14 = 48973359061772459857062960 := by
    have h := Nat.choose_succ_right_eq 420 13
    rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
      show ((420 - 13 : ℕ) = 407) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc15 : Nat.choose 420 15 = 1325545585271974580131170784 := by
    have h := Nat.choose_succ_right_eq 420 14
    rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
      show ((420 - 14 : ℕ) = 406) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc16 : Nat.choose 420 16 = 33552872627196856559570260470 := by
    have h := Nat.choose_succ_right_eq 420 15
    rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
      show ((420 - 15 : ℕ) = 405) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc17 : Nat.choose 420 17 = 797374149493384120592140307640 := by
    have h := Nat.choose_succ_right_eq 420 16
    rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
      show ((420 - 16 : ℕ) = 404) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc18 : Nat.choose 420 18 = 17852321235879655588812919109940 := by
    have h := Nat.choose_succ_right_eq 420 17
    rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
      show ((420 - 17 : ℕ) = 403) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc19 : Nat.choose 420 19 = 377717533517032712984357551694520 := by
    have h := Nat.choose_succ_right_eq 420 18
    rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
      show ((420 - 18 : ℕ) = 402) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc20 : Nat.choose 420 20 = 7573236547016505895336368911475126 := by
    have h := Nat.choose_succ_right_eq 420 19
    rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
      show ((420 - 19 : ℕ) = 401) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc21 : Nat.choose 420 21 = 144252124705076302768311788790002400 := by
    have h := Nat.choose_succ_right_eq 420 20
    rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
      show ((420 - 20 : ℕ) = 400) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc22 : Nat.choose 420 22 = 2616208988969338400207109260327770800 := by
    have h := Nat.choose_succ_right_eq 420 21
    rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
      show ((420 - 21 : ℕ) = 399) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc23 : Nat.choose 420 23 = 45271790330860725360105629809150120800 := by
    have h := Nat.choose_succ_right_eq 420 22
    rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
      show ((420 - 22 : ℕ) = 398) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc24 : Nat.choose 420 24 = 748870865056321165331747293093024914900 := by
    have h := Nat.choose_succ_right_eq 420 23
    rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
      show ((420 - 23 : ℕ) = 397) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc25 : Nat.choose 420 25 = 11862114502492127258854877122593514652016 := by
    have h := Nat.choose_succ_right_eq 420 24
    rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
      show ((420 - 24 : ℕ) = 396) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc26 : Nat.choose 420 26 = 180212893403245779509526017824016857213320 := by
    have h := Nat.choose_succ_right_eq 420 25
    rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
      show ((420 - 25 : ℕ) = 395) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc27 : Nat.choose 420 27 = 2629773333365882856546416704543060805261040 := by
    have h := Nat.choose_succ_right_eq 420 26
    rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
      show ((420 - 26 : ℕ) = 394) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc28 : Nat.choose 420 28 = 36910747143313998665097920174479389159556740 := by
    have h := Nat.choose_succ_right_eq 420 27
    rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
      show ((420 - 27 : ℕ) = 393) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc29 : Nat.choose 420 29 = 498931478626865085404082231323997260363663520 := by
    have h := Nat.choose_succ_right_eq 420 28
    rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
      show ((420 - 28 : ℕ) = 392) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc30 : Nat.choose 420 30 = 6502740271436808279766538414922764293406414544 := by
    have h := Nat.choose_succ_right_eq 420 29
    rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
      show ((420 - 29 : ℕ) = 391) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc31 : Nat.choose 420 31 = 81808667930979200938998386510318647562209731360 := by
    have h := Nat.choose_succ_right_eq 420 30
    rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
      show ((420 - 30 : ℕ) = 390) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc32 : Nat.choose 420 32 = 994486619535965911414699136016061059428112046845 := by
    have h := Nat.choose_succ_right_eq 420 31
    rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
      show ((420 - 31 : ℕ) = 389) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc33 : Nat.choose 420 33 = 11692751769089538594815250447703990638124468914420 := by
    have h := Nat.choose_succ_right_eq 420 32
    rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
      show ((420 - 32 : ℕ) = 388) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc34 : Nat.choose 420 34 = 133091027489342689299808880095924834616299102055310 := by
    have h := Nat.choose_succ_right_eq 420 33
    rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
      show ((420 - 33 : ℕ) = 387) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc35 : Nat.choose 420 35 = 1467803903168179373420749363343628176054041525524276 := by
    have h := Nat.choose_succ_right_eq 420 34
    rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
      show ((420 - 34 : ℕ) = 386) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc36 : Nat.choose 420 36 = 15697347297770807187971902913536023549466832981301285 := by
    have h := Nat.choose_succ_right_eq 420 35
    rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
      show ((420 - 35 : ℕ) = 385) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc37 : Nat.choose 420 37 = 162913009793080809734627316724265757918790915265397120 := by
    have h := Nat.choose_succ_right_eq 420 36
    rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
      show ((420 - 36 : ℕ) = 384) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc38 : Nat.choose 420 38 = 1641991651335525003377954271194573296918340014385449920 := by
    have h := Nat.choose_succ_right_eq 420 37
    rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
      show ((420 - 37 : ℕ) = 383) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc39 : Nat.choose 420 39 = 16083097713081296186932782861444282036482202192185688960 := by
    have h := Nat.choose_succ_right_eq 420 38
    rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
      show ((420 - 38 : ℕ) = 382) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc40 : Nat.choose 420 40 = 153191505717099346180534756755256786397492975880568687344 := by
    have h := Nat.choose_succ_right_eq 420 39
    rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
      show ((420 - 39 : ℕ) = 381) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc41 : Nat.choose 420 41 = 1419823711524335403624468477243843386123105630112587833920 := by
    have h := Nat.choose_succ_right_eq 420 40
    rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
      show ((420 - 40 : ℕ) = 380) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc42 : Nat.choose 420 42 = 12812218730183883761277941735128967698587072233635018787040 := by
    have h := Nat.choose_succ_right_eq 420 41
    rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
      show ((420 - 41 : ℕ) = 379) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc43 : Nat.choose 420 43 = 112628341395569954924722371532063948606184030332884583755840 := by
    have h := Nat.choose_succ_right_eq 420 42
    rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
      show ((420 - 42 : ℕ) = 378) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc44 : Nat.choose 420 44 = 965020106957497113786825774263366105102985896261306547180720 := by
    have h := Nat.choose_succ_right_eq 420 43
    rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
      show ((420 - 43 : ℕ) = 377) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc45 : Nat.choose 420 45 = 8063279115911531439641033136067236789304948822094472483110016 := by
    have h := Nat.choose_succ_right_eq 420 44
    rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
      show ((420 - 44 : ℕ) = 376) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc46 : Nat.choose 420 46 = 65733253662322267170986683174461169478029474093161460460136000 := by
    have h := Nat.choose_succ_right_eq 420 45
    rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
      show ((420 - 45 : ℕ) = 375) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc47 : Nat.choose 420 47 = 523068869568266551530830202281882497548574964060476302384912000 := by
    have h := Nat.choose_succ_right_eq 420 46
    rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
      show ((420 - 46 : ℕ) = 374) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc48 : Nat.choose 420 48 = 4064681007270071327520826363565461908033717949886617933116087000 := by
    have h := Nat.choose_succ_right_eq 420 47
    rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
      show ((420 - 47 : ℕ) = 373) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc49 : Nat.choose 420 49 = 30858394585805439466076477698905139383439654639955548390187436000 := by
    have h := Nat.choose_succ_right_eq 420 48
    rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
      show ((420 - 48 : ℕ) = 372) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc50 : Nat.choose 420 50 = 228969287826676360838287464525876134225122237428470169055190775120 := by
    have h := Nat.choose_succ_right_eq 420 49
    rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
      show ((420 - 49 : ℕ) = 371) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc51 : Nat.choose 420 51 = 1661149735213142225689536507344591562025396624481058089223933074400 := by
    have h := Nat.choose_succ_right_eq 420 50
    rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
      show ((420 - 50 : ℕ) = 370) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc52 : Nat.choose 420 52 = 11787774082570182332296903292502967045910987585259816056223678931800 := by
    have h := Nat.choose_succ_right_eq 420 51
    rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
      show ((420 - 51 : ℕ) = 369) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc53 : Nat.choose 420 53 = 81847186082751454684627554936624374960287611912747402050760638620800 := by
    have h := Nat.choose_succ_right_eq 420 52
    rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
      show ((420 - 52 : ℕ) = 368) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc54 : Nat.choose 420 54 = 556257727636477479060339123365576770563436177258857343567206562478400 := by
    have h := Nat.choose_succ_right_eq 420 53
    rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
      show ((420 - 53 : ℕ) = 367) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc55 : Nat.choose 420 55 = 3701642332999104678837893075487292691385775288668032504465410943038080 := by
    have h := Nat.choose_succ_right_eq 420 54
    rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
      show ((420 - 54 : ℕ) = 366) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc56 : Nat.choose 420 56 = 24126775920440592995996981652729675577782285363639854716604910610873200 := by
    have h := Nat.choose_succ_right_eq 420 55
    rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
      show ((420 - 55 : ℕ) = 365) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc57 : Nat.choose 420 57 = 154072744474392558781454409150764945794960559164296616084985744953646400 := by
    have h := Nat.choose_succ_right_eq 420 56
    rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
      show ((420 - 56 : ℕ) = 364) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc58 : Nat.choose 420 58 = 964282866279387910994275008995304746958115223735166752393962507209890400 := by
    have h := Nat.choose_succ_right_eq 420 57
    rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
      show ((420 - 57 : ℕ) = 363) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc59 : Nat.choose 420 59 = 5916447416832854640337755139937293532183690016815768887569736061186107200 := by
    have h := Nat.choose_succ_right_eq 420 58
    rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
      show ((420 - 58 : ℕ) = 362) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc60 : Nat.choose 420 60 = 35597291957944342086032160091956049418638534934508209473544578634803078320 := by
    have h := Nat.choose_succ_right_eq 420 59
    rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
      show ((420 - 59 : ℕ) = 361) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc61 : Nat.choose 420 61 = 210082378768196117229042256280396357224752009449556646073377841123428003200 := by
    have h := Nat.choose_succ_right_eq 420 60
    rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
      show ((420 - 60 : ℕ) = 360) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc62 : Nat.choose 420 62 = 1216444741577135582019776935559069229736870506328884450650687821988881502400 := by
    have h := Nat.choose_succ_right_eq 420 61
    rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
      show ((420 - 61 : ℕ) = 359) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc63 : Nat.choose 420 63 = 6912495515628802196239367348097568003901581607392708465602321274159040918400 := by
    have h := Nat.choose_succ_right_eq 420 62
    rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
      show ((420 - 62 : ℕ) = 358) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc64 : Nat.choose 420 64 = 38558764048116912250897720988606746521763509903737451909687948357418400122950 := by
    have h := Nat.choose_succ_right_eq 420 63
    rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
      show ((420 - 63 : ℕ) = 357) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc65 : Nat.choose 420 65 = 211183384632763396327993671876061565565350915780469736613060147926783852981080 := by
    have h := Nat.choose_succ_right_eq 420 64
    rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
      show ((420 - 64 : ℕ) = 356) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc66 : Nat.choose 420 66 = 1135910629464106146915723538121240239025751137910102371176308371424367694064900 := by
    have h := Nat.choose_succ_right_eq 420 65
    rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
      show ((420 - 65 : ℕ) = 355) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc67 : Nat.choose 420 67 = 6001677057168560835942778096939090218136058251047406558155420350510838264163800 := by
    have h := Nat.choose_succ_right_eq 420 66
    rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
      show ((420 - 66 : ℕ) = 354) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc68 : Nat.choose 420 68 = 31155764723242676104232362767933806573559243567937272279836226231328322165438550 := by
    have h := Nat.choose_succ_right_eq 420 67
    rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
      show ((420 - 67 : ℕ) = 353) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc69 : Nat.choose 420 69 = 158939553370745246212895531801633332085403677332085794818874661354022744959918400 := by
    have h := Nat.choose_succ_right_eq 420 68
    rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
      show ((420 - 68 : ℕ) = 352) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc70 : Nat.choose 420 70 = 796968331901879734581804738033904279456809867765173056877500087646599764013305120 := by
    have h := Nat.choose_succ_right_eq 420 69
    rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
      show ((420 - 69 : ℕ) = 351) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc71 : Nat.choose 420 71 = 3928717129093773339487769835378401377603992305884655914184859586990280526826152000 := by
    have h := Nat.choose_succ_right_eq 420 70
    rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
      show ((420 - 70 : ℕ) = 350) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc72 : Nat.choose 420 72 = 19043364972968429103905995452042528899774907149357568250701611053605665331421209000 := by
    have h := Nat.choose_succ_right_eq 420 71
    rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
      show ((420 - 71 : ℕ) = 349) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc73 : Nat.choose 420 73 = 90782068638260456550127211196038356946872160109266215770467954063763993634720284000 := by
    have h := Nat.choose_succ_right_eq 420 72
    rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
      show ((420 - 72 : ℕ) = 348) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc74 : Nat.choose 420 74 = 425694294830761870579650571419260944061684318350207795572329460271974402584431602000 := by
    have h := Nat.choose_succ_right_eq 420 73
    rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
      show ((420 - 73 : ℕ) = 347) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc75 : Nat.choose 420 75 = 1963869680152581429607454636147523821937903655322291963573679910054708577256177790560 := by
    have h := Nat.choose_succ_right_eq 420 74
    rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
      show ((420 - 74 : ℕ) = 346) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc76 : Nat.choose 420 76 = 8914934732271586752823313808827575244323378435344614834643678539064137620439228128200 := by
    have h := Nat.choose_succ_right_eq 420 75
    rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
      show ((420 - 75 : ℕ) = 345) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc77 : Nat.choose 420 77 = 39827760362356179778847012340736180312301846516344772767758771655039783654949278910400 := by
    have h := Nat.choose_succ_right_eq 420 76
    rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
      show ((420 - 76 : ℕ) = 344) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc78 : Nat.choose 420 78 = 175140023131899611078775964524006536501532478911618680247964854842033920431379521362400 := by
    have h := Nat.choose_succ_right_eq 420 77
    rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
      show ((420 - 77 : ℕ) = 343) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc79 : Nat.choose 420 79 = 758201112798856544163814935027977664348406427693336565124101017164248111234579700075200 := by
    have h := Nat.choose_succ_right_eq 420 78
    rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
      show ((420 - 78 : ℕ) = 342) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc80 : Nat.choose 420 80 = 3231832243305126019498261160556754794285082398042847108841480585662607574137395971570540 := by
    have h := Nat.choose_succ_right_eq 420 79
    rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
      show ((420 - 79 : ℕ) = 341) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc81 : Nat.choose 420 81 = 13565715589182010452214923389991316420455901423883555765507449371917118212428575683135600 := by
    have h := Nat.choose_succ_right_eq 420 80
    rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
      show ((420 - 80 : ℕ) = 340) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc82 : Nat.choose 420 82 = 56082653472350018820742183283012881299201836374347870786671040696096378951381550690036200 := by
    have h := Nat.choose_succ_right_eq 420 81
    rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
      show ((420 - 81 : ℕ) = 339) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc83 : Nat.choose 420 83 = 228384781610292847727841662044076552760605068608790124408371225967235856452614025701593200 := by
    have h := Nat.choose_succ_right_eq 420 82
    rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
      show ((420 - 82 : ℕ) = 338) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc84 : Nat.choose 420 84 = 916257992888912972431936191772069027146713191918598475305013132749505757434891984064725100 := by
    have h := Nat.choose_succ_right_eq 420 83
    rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
      show ((420 - 83 : ℕ) = 337) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc85 : Nat.choose 420 85 = 3621913948360879514554477181593119919074066264525283384735110736515693347036749489949972160 := by
    have h := Nat.choose_succ_right_eq 420 84
    rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
      show ((420 - 84 : ℕ) = 336) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc86 : Nat.choose 420 86 = 14108618287219705085764533207368548521974560449022906207979791822473921758805942780619077600 := by
    have h := Nat.choose_succ_right_eq 420 85
    rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
      show ((420 - 85 : ℕ) = 335) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc87 : Nat.choose 420 87 = 54164120780820476995923610244380404670569002183605180154772993893175745602772240100307723200 := by
    have h := Nat.choose_succ_right_eq 420 86
    rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
      show ((420 - 86 : ℕ) = 334) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc88 : Nat.choose 420 88 = 204961957045604759541392752402030394946584974172051420358402351891221855519581317652300816200 := by
    have h := Nat.choose_succ_right_eq 420 87
    rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
      show ((420 - 87 : ℕ) = 333) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc89 : Nat.choose 420 89 = 764577188080233485030813413454765068789507993540686197292017762111074786882033679332178325600 := by
    have h := Nat.choose_succ_right_eq 420 88
    rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
      show ((420 - 88 : ℕ) = 332) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc90 : Nat.choose 420 90 = 2811944991717303150502213776150302641881412731799634792262865325097397271755034976210566953040 := by
    have h := Nat.choose_succ_right_eq 420 89
    rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
      show ((420 - 89 : ℕ) = 331) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc91 : Nat.choose 420 91 = 10197163156777033402920115891534064525504024192240433862052148981122429666803972990653704335200 := by
    have h := Nat.choose_succ_right_eq 420 90
    rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
      show ((420 - 90 : ℕ) = 330) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc92 : Nat.choose 420 92 = 36465942158474391190877370959942469879248086513555464571903880595535645221505512107881181807400 := by
    have h := Nat.choose_succ_right_eq 420 91
    rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
      show ((420 - 91 : ℕ) = 329) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc93 : Nat.choose 420 93 = 128611064816984949576427716933990646455842713725227875049295406831566576695202236251451910030400 := by
    have h := Nat.choose_succ_right_eq 420 92
    rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
      show ((420 - 92 : ℕ) = 328) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc94 : Nat.choose 420 94 = 447402321225043388420126206781010014798516674342016118522548915254492240205650332491752921063200 := by
    have h := Nat.choose_succ_right_eq 420 93
    rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
      show ((420 - 93 : ℕ) = 327) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc95 : Nat.choose 420 95 = 1535296386519622574999590983269571208677015114057865838298431014452257582179389562024331076490560 := by
    have h := Nat.choose_succ_right_eq 420 94
    rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
      show ((420 - 94 : ℕ) = 326) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc96 : Nat.choose 420 96 = 5197617975196638925779865307943860862708644917383399973406146663510247023003141746436537498535750 := by
    have h := Nat.choose_succ_right_eq 420 95
    rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
      show ((420 - 95 : ℕ) = 325) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc97 : Nat.choose 420 97 = 17361115710966092906728622265709390922861865497239397849315376484302268406732143565416888139439000 := by
    have h := Nat.choose_succ_right_eq 420 96
    rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
      show ((420 - 96 : ℕ) = 324) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc98 : Nat.choose 420 98 = 57220820149408653151768826447185033347799821996003321482947618412547272401780432363567906826926500 := by
    have h := Nat.choose_succ_right_eq 420 97
    rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
      show ((420 - 97 : ℕ) = 323) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc99 : Nat.choose 420 99 = 186112162506157437523934970868622027656480229118313833510193263927679007205790901222917838366367000 := by
    have h := Nat.choose_succ_right_eq 420 98
    rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
      show ((420 - 98 : ℕ) = 322) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc100 : Nat.choose 420 100 = 597420041644765374451831256488276708777301535469787405567720377207849613130588792925566261156038070 := by
    have h := Nat.choose_succ_right_eq 420 99
    rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
      show ((420 - 99 : ℕ) = 321) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc101 : Nat.choose 420 101 = 1892815973527969503213722792834144027809272191587445245363074462440711645562261522140407956137942400 := by
    have h := Nat.choose_succ_right_eq 420 100
    rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
      show ((420 - 100 : ℕ) = 320) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc102 : Nat.choose 420 102 = 5919689172111983054168407557981293577168214010945049345792360328613598185630994368262648411843172800 := by
    have h := Nat.choose_succ_right_eq 420 101
    rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
      show ((420 - 101 : ℕ) = 319) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc103 : Nat.choose 420 103 = 18276321910015637002189840810078168519800893742529375650116219266981788573113167078713807718117756800 := by
    have h := Nat.choose_succ_right_eq 420 102
    rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
      show ((420 - 102 : ℕ) = 318) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc104 : Nat.choose 420 104 = 55707635052643816631674803238411340584393108811363577702758091419550259400739172730310356217724316400 := by
    have h := Nat.choose_succ_right_eq 420 103
    rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
      show ((420 - 103 : ℕ) = 317) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc105 : Nat.choose 420 105 = 167653454063194724339135598317504605949221165565627529086395779891217923529843605550267357760008418880 := by
    have h := Nat.choose_succ_right_eq 420 104
    rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
      show ((420 - 104 : ℕ) = 316) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc106 : Nat.choose 420 106 = 498215453112323944970072768585037272396270444841251619454855383638996659546233356116360544286817471200 := by
    have h := Nat.choose_succ_right_eq 420 105
    rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
      show ((420 - 105 : ℕ) = 315) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc107 : Nat.choose 420 107 = 1462052825021212324491615414352352369461952520375261761764715798716307954182404428229319728094025102400 := by
    have h := Nat.choose_succ_right_eq 420 106
    rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
      show ((420 - 106 : ℕ) = 314) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc108 : Nat.choose 420 108 = 4237245687329994977461811339743391589273992026643119735484778194427818422769375796627565508272498676400 := by
    have h := Nat.choose_succ_right_eq 420 107
    rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
      show ((420 - 107 : ℕ) = 313) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc109 : Nat.choose 420 109 = 12128629857311545256587937045870992439022802865253700527259181620747516953248121546310095766798344835200 := by
    have h := Nat.choose_succ_right_eq 420 108
    rw [hc108, show ((108 + 1 : ℕ) = 109) from rfl,
      show ((420 - 108 : ℕ) = 312) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc110 : Nat.choose 420 110 = 34290944414762641589080440193326169532146288100853644217978231673204343386001507280931270758857138579520 := by
    have h := Nat.choose_succ_right_eq 420 109
    rw [hc109, show ((109 + 1 : ℕ) = 110) from rfl,
      show ((420 - 109 : ℕ) = 311) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc111 : Nat.choose 420 111 = 95767502419607377410945373512892905900588732533915582951110376744985103150094299613411657074285702339200 := by
    have h := Nat.choose_succ_right_eq 420 110
    rw [hc110, show ((110 + 1 : ℕ) = 111) from rfl,
      show ((420 - 110 : ℕ) = 310) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc112 : Nat.choose 420 112 = 264215698639809639464126075138249177886445699580177813677617021555360686369456594469144661035306089489400 := by
    have h := Nat.choose_succ_right_eq 420 111
    rw [hc111, show ((111 + 1 : ℕ) = 112) from rfl,
      show ((420 - 111 : ℕ) = 309) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc113 : Nat.choose 420 113 = 720163143195233353583635673828148201672790048413228023121292412734965410635333018553066863706851996130400 := by
    have h := Nat.choose_succ_right_eq 420 112
    rw [hc112, show ((112 + 1 : ℕ) = 113) from rfl,
      show ((420 - 112 : ℕ) = 308) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc114 : Nat.choose 420 114 = 1939386710183654732896282033905627174680232849674219325423129567628371763728484532419223922438627743965200 := by
    have h := Nat.choose_succ_right_eq 420 113
    rw [hc113, show ((113 + 1 : ℕ) = 114) from rfl,
      show ((420 - 113 : ℕ) = 307) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc115 : Nat.choose 420 115 = 5160455072314768245793585238044538395236097843480966205038936066906797910442750147132891480575826866550880 := by
    have h := Nat.choose_succ_right_eq 420 114
    rw [hc114, show ((114 + 1 : ℕ) = 115) from rfl,
      show ((420 - 114 : ℕ) = 306) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc116 : Nat.choose 420 116 = 13568437905655209611784857737961932849543188295359437004628237072470460023146886162720102599789889606017400 := by
    have h := Nat.choose_succ_right_eq 420 115
    rw [hc115, show ((115 + 1 : ℕ) = 116) from rfl,
      show ((420 - 115 : ℕ) = 305) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc117 : Nat.choose 420 117 = 35254744643753707025492279934533569113342984972557853413734906581461708094330370884332574276377149061788800 := by
    have h := Nat.choose_succ_right_eq 420 116
    rw [hc116, show ((116 + 1 : ℕ) = 117) from rfl,
      show ((420 - 116 : ℕ) = 304) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc118 : Nat.choose 420 118 = 90527013788621807023086108645454842723245122429534149020014209272736419937136460830108220387646408184084800 := by
    have h := Nat.choose_succ_right_eq 420 117
    rw [hc117, show ((117 + 1 : ℕ) = 118) from rfl,
      show ((420 - 117 : ℕ) = 303) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc119 : Nat.choose 420 119 = 229740824908939375806487435385944222709411991375792546252473035297196628748026984627669601319909372030198400 := by
    have h := Nat.choose_succ_right_eq 420 118
    rw [hc118, show ((118 + 1 : ℕ) = 119) from rfl,
      show ((420 - 118 : ℕ) = 302) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc120 : Nat.choose 420 120 = 576266569146589600981272650426410091962775078367612970183286530203801543776301019774404583310772674842414320 := by
    have h := Nat.choose_succ_right_eq 420 119
    rw [hc119, show ((119 + 1 : ℕ) = 120) from rfl,
      show ((420 - 119 : ℕ) = 301) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc121 : Nat.choose 420 121 = 1428760088793197357804808224197710971808533252151106537644512058356532753164382693655548553663072747543176000 := by
    have h := Nat.choose_succ_right_eq 420 120
    rw [hc120, show ((120 + 1 : ℕ) = 121) from rfl,
      show ((420 - 120 : ℕ) = 300) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc122 : Nat.choose 420 122 = 3501633332370213196587193926517340824350421658960498809473025454496748304886478896745975553649661897667292000 := by
    have h := Nat.choose_succ_right_eq 420 121
    rw [hc121, show ((121 + 1 : ℕ) = 122) from rfl,
      show ((420 - 121 : ℕ) = 299) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc123 : Nat.choose 420 123 = 8483631975986370183601494228472907037857119141221371099373671426341715405334721229514639959248774353697992000 := by
    have h := Nat.choose_succ_right_eq 420 122
    rw [hc122, show ((122 + 1 : ℕ) = 123) from rfl,
      show ((420 - 122 : ℕ) = 298) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc124 : Nat.choose 420 124 = 20319666910225418907497127305293978953577132136635058197693390432447495769229130686821355386265209540712126000 := by
    have h := Nat.choose_succ_right_eq 420 123
    rw [hc123, show ((123 + 1 : ℕ) = 124) from rfl,
      show ((420 - 123 : ℕ) = 297) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc125 : Nat.choose 420 125 = 48116971243413791972953197458936142162070648899551817812137948544035669981534581466392969554676016192406314368 := by
    have h := Nat.choose_succ_right_eq 420 124
    rw [hc124, show ((124 + 1 : ℕ) = 125) from rfl,
      show ((420 - 124 : ℕ) = 296) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc126 : Nat.choose 420 126 = 112654813625452925650961851193540967760403503375934811544291228734051767020259535972904174751027180767935418560 := by
    have h := Nat.choose_succ_right_eq 420 125
    rw [hc125, show ((125 + 1 : ℕ) = 126) from rfl,
      show ((420 - 125 : ℕ) = 295) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc127 : Nat.choose 420 127 = 260791458314040631034510112211819248201249055059250666094658435022135586645325225008140373045684969651756008320 := by
    have h := Nat.choose_succ_right_eq 420 126
    rw [hc126, show ((126 + 1 : ℕ) = 127) from rfl,
      show ((420 - 126 : ℕ) = 294) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc128 : Nat.choose 420 128 = 596967947546983631977433303734867497835671665096565977857304073917857241305314772870196322674888250843472737795 := by
    have h := Nat.choose_succ_right_eq 420 127
    rw [hc127, show ((127 + 1 : ℕ) = 128) from rfl,
      show ((420 - 127 : ℕ) = 293) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc129 : Nat.choose 420 129 = 1351276284369916438274500191399855111379969970606180352979323950263676856287999330837963769155561001909256119660 := by
    have h := Nat.choose_succ_right_eq 420 128
    rw [hc128, show ((128 + 1 : ℕ) = 129) from rfl,
      show ((420 - 128 : ℕ) = 292) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc130 : Nat.choose 420 130 = 3024779990397274488752919659210444903165932780356911405515255919436384347536983117491134283263601935043027160162 := by
    have h := Nat.choose_succ_right_eq 420 129
    rw [hc129, show ((129 + 1 : ℕ) = 130) from rfl,
      show ((420 - 129 : ℕ) = 291) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc131 : Nat.choose 420 131 = 6696077841337477875865241993671977266550538216057284790835299363637797410578054229560526275927057718797541041580 := by
    have h := Nat.choose_succ_right_eq 420 130
    rw [hc130, show ((130 + 1 : ℕ) = 131) from rfl,
      show ((420 - 130 : ℕ) = 290) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc132 : Nat.choose 420 132 = 14660352243534326561553446486145465379038678366973903822359102394631238270129224790477212831385755157064313341035 := by
    have h := Nat.choose_succ_right_eq 420 131
    rw [hc131, show ((131 + 1 : ℕ) = 132) from rfl,
      show ((420 - 131 : ℕ) = 289) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc133 : Nat.choose 420 133 = 31745725158931474058100696150450331046339393757056272938642266839502230239076817591409302973226296881462573249760 := by
    have h := Nat.choose_succ_right_eq 420 132
    rw [hc132, show ((132 + 1 : ℕ) = 133) from rfl,
      show ((420 - 132 : ℕ) = 288) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc134 : Nat.choose 420 134 = 67992709855323381005036565635666007539547806031904106965599481962217463273246616781600522039671247798356406885680 := by
    have h := Nat.choose_succ_right_eq 420 133
    rw [hc133, show ((133 + 1 : ℕ) = 134) from rfl,
      show ((420 - 133 : ℕ) = 287) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc135 : Nat.choose 420 135 = 144043814952759162721781168680003541898597574260182034016010754379216255527026165922501846691451680520962461994848 := by
    have h := Nat.choose_succ_right_eq 420 134
    rw [hc134, show ((134 + 1 : ℕ) = 135) from rfl,
      show ((420 - 134 : ℕ) = 286) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc136 : Nat.choose 420 136 = 301856523981885010115497302013242716478678740177587350695316654397622300185312185940536958140174477562311041680380 := by
    have h := Nat.choose_succ_right_eq 420 135
    rw [hc135, show ((135 + 1 : ℕ) = 136) from rfl,
      show ((420 - 135 : ℕ) = 285) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc137 : Nat.choose 420 137 = 625746370882155787392709735560298769926604103725801515309999487948355717172471976694251796436566070275155736038160 := by
    have h := Nat.choose_succ_right_eq 420 136
    rw [hc136, show ((136 + 1 : ℕ) = 137) from rfl,
      show ((420 - 136 : ℕ) = 284) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc138 : Nat.choose 420 138 = 1283233499707609332116933733069308347023398270684071223425578660068004840288475140612125060808320274549775893469560 := by
    have h := Nat.choose_succ_right_eq 420 137
    rw [hc137, show ((137 + 1 : ℕ) = 138) from rfl,
      show ((420 - 137 : ℕ) = 283) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc139 : Nat.choose 420 139 = 2603394582140617493935074192270107581730923110308691259036066058555232841448561076637548684517599405921128071643280 := by
    have h := Nat.choose_succ_right_eq 420 138
    rw [hc138, show ((138 + 1 : ℕ) = 139) from rfl,
      show ((420 - 138 : ℕ) = 282) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc140 : Nat.choose 420 140 = 5225384839867953684255398914485001646188495671405301741350961160385860203193183303822508431067467379027407058084012 := by
    have h := Nat.choose_succ_right_eq 420 139
    rw [hc139, show ((139 + 1 : ℕ) = 140) from rfl,
      show ((420 - 139 : ℕ) = 281) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hchoose : Nat.choose 420 140 - 3 = 137879390658969507 * 37898229857951763774036461218226563064930284317357244584359026782410136956571820355079142441726787 := by
    rw [hc140]
  have hdvd : q ^ 3 ∣ 137879390658969507 * 37898229857951763774036461218226563064930284317357244584359026782410136956571820355079142441726787 := by
    have hle : 3 ≤ Nat.choose 420 140 := by
      rw [hc140]
      norm_num
    have hdvd0 : q ^ 3 ∣ Nat.choose 420 140 - 3 :=
      (Nat.modEq_iff_dvd' hle).mp hC.symm
    rw [hchoose] at hdvd0
    exact hdvd0
  have hqdvd : q ∣ 137879390658969507 * 37898229857951763774036461218226563064930284317357244584359026782410136956571820355079142441726787 :=
    dvd_trans (dvd_pow_self q (by norm_num)) hdvd
  have hmem : q ∈ [3, 31, 1759, 4783, 8011, 21997, 37898229857951763774036461218226563064930284317357244584359026782410136956571820355079142441726787] := by
    apply prime_mem_of_dvd_prod hq
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact cert_0 | exact cert_1 | exact cert_2 | exact cert_30 | norm_num
    · convert hqdvd using 2
      norm_num [List.prod_cons, List.prod_nil]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
