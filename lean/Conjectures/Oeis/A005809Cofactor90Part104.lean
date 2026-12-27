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

private theorem prime_witness_0 : Nat.Prime 885895867 := by
  apply lucas_of_factor_list (2 : ZMod 885895867) (l := [2, 3, 3, 3, 3, 3, 31, 127, 463])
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

private theorem prime_witness_1 : Nat.Prime 69257 := by
  apply lucas_of_factor_list (3 : ZMod 69257) (l := [2, 2, 2, 11, 787])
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

private theorem prime_witness_2 : Nat.Prime 880813 := by
  apply lucas_of_factor_list (7 : ZMod 880813) (l := [2, 2, 3, 3, 43, 569])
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

private theorem prime_witness_3 : Nat.Prime 1337447598713 := by
  apply lucas_of_factor_list (3 : ZMod 1337447598713) (l := [2, 2, 2, 59, 3217, 880813])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_2 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_4 : Nat.Prime 2674895197427 := by
  apply lucas_of_factor_list (2 : ZMod 2674895197427) (l := [2, 1337447598713])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_3 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_5 : Nat.Prime 120675221936721679 := by
  apply lucas_of_factor_list (3 : ZMod 120675221936721679) (l := [2, 3, 73, 103, 2674895197427])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_6 : Nat.Prime 200237 := by
  apply lucas_of_factor_list (2 : ZMod 200237) (l := [2, 2, 113, 443])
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

private theorem prime_witness_7 : Nat.Prime 69043719971 := by
  apply lucas_of_factor_list (6 : ZMod 69043719971) (l := [2, 5, 29, 29, 41, 200237])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_6 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_8 : Nat.Prime 6871061 := by
  apply lucas_of_factor_list (3 : ZMod 6871061) (l := [2, 2, 5, 7, 17, 2887])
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

private theorem prime_witness_9 : Nat.Prime 13742123 := by
  apply lucas_of_factor_list (2 : ZMod 13742123) (l := [2, 6871061])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact prime_witness_8 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_10 : Nat.Prime 82452739 := by
  apply lucas_of_factor_list (2 : ZMod 82452739) (l := [2, 3, 13742123])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_9 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_11 : Nat.Prime 10835279337469 := by
  apply lucas_of_factor_list (2 : ZMod 10835279337469) (l := [2, 2, 3, 47, 233, 82452739])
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

private theorem prime_witness_12 : Nat.Prime 43341117349877 := by
  apply lucas_of_factor_list (2 : ZMod 43341117349877) (l := [2, 2, 10835279337469])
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

private theorem prime_witness_13 : Nat.Prime 3380607153290407 := by
  apply lucas_of_factor_list (3 : ZMod 3380607153290407) (l := [2, 3, 13, 43341117349877])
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

private theorem prime_witness_14 : Nat.Prime 2685145115447531789037703738289 := by
  apply lucas_of_factor_list (3 : ZMod 2685145115447531789037703738289) (l := [2, 2, 2, 2, 719, 69043719971, 3380607153290407])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_7 | exact prime_witness_13 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_15 : Nat.Prime 16000946221948999677846596914095924919 := by
  apply lucas_of_factor_list (3 : ZMod 16000946221948999677846596914095924919) (l := [2, 3, 3, 3, 211, 523, 2685145115447531789037703738289])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_14 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_16 : Nat.Prime 7221396762662994990778952702193921288284778192076680662221879 := by
  apply lucas_of_factor_list (7 : ZMod 7221396762662994990778952702193921288284778192076680662221879) (l := [2, 3, 3, 3, 69257, 120675221936721679, 16000946221948999677846596914095924919])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_1 | exact prime_witness_5 | exact prime_witness_15 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_17 : Nat.Prime 26501 := by
  apply lucas_of_factor_list (2 : ZMod 26501) (l := [2, 2, 5, 5, 5, 53])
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

private theorem prime_witness_18 : Nat.Prime 193813 := by
  apply lucas_of_factor_list (5 : ZMod 193813) (l := [2, 2, 3, 31, 521])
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

private theorem prime_witness_19 : Nat.Prime 13130444603 := by
  apply lucas_of_factor_list (2 : ZMod 13130444603) (l := [2, 11, 101, 1601, 3691])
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

private theorem prime_witness_20 : Nat.Prime 398467 := by
  apply lucas_of_factor_list (3 : ZMod 398467) (l := [2, 3, 3, 3, 47, 157])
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

private theorem prime_witness_21 : Nat.Prime 128941 := by
  apply lucas_of_factor_list (2 : ZMod 128941) (l := [2, 2, 3, 5, 7, 307])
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

private theorem prime_witness_22 : Nat.Prime 3449084070121 := by
  apply lucas_of_factor_list (11 : ZMod 3449084070121) (l := [2, 2, 2, 3, 5, 13, 13, 1319, 128941])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_21 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_23 : Nat.Prime 13619 := by
  apply lucas_of_factor_list (2 : ZMod 13619) (l := [2, 11, 619])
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

private theorem prime_witness_24 : Nat.Prime 10404917 := by
  apply lucas_of_factor_list (2 : ZMod 10404917) (l := [2, 2, 191, 13619])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_23 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_25 : Nat.Prime 8839 := by
  apply lucas_of_factor_list (3 : ZMod 8839) (l := [2, 3, 3, 491])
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

private theorem prime_witness_26 : Nat.Prime 103867 := by
  apply lucas_of_factor_list (2 : ZMod 103867) (l := [2, 3, 7, 2473])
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

private theorem prime_witness_27 : Nat.Prime 56088181 := by
  apply lucas_of_factor_list (2 : ZMod 56088181) (l := [2, 2, 3, 3, 3, 5, 103867])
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

private theorem prime_witness_28 : Nat.Prime 6216873435511861 := by
  apply lucas_of_factor_list (13 : ZMod 6216873435511861) (l := [2, 2, 3, 5, 11, 19, 8839, 56088181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_25 | exact prime_witness_27 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_29 : Nat.Prime 5508149863863508847 := by
  apply lucas_of_factor_list (5 : ZMod 5508149863863508847) (l := [2, 443, 6216873435511861])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_witness_28 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_30 : Nat.Prime 1071166123409016010798685247096252817 := by
  apply lucas_of_factor_list (5 : ZMod 1071166123409016010798685247096252817) (l := [2, 2, 2, 2, 3, 3, 13, 23, 503, 863, 10404917, 5508149863863508847])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_24 | exact prime_witness_29 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_31 : Nat.Prime 8732812024147123008838356042046586143522705834499490571109 := by
  apply lucas_of_factor_list (2 : ZMod 8732812024147123008838356042046586143522705834499490571109) (l := [2, 2, 1483, 398467, 3449084070121, 1071166123409016010798685247096252817])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_20 | exact prime_witness_22 | exact prime_witness_30 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_32 : Nat.Prime 578660809659712979668724364393125007316453592418521593701940451645569111559939 := by
  apply lucas_of_factor_list (2 : ZMod 578660809659712979668724364393125007316453592418521593701940451645569111559939) (l := [2, 47, 277, 193813, 13130444603, 8732812024147123008838356042046586143522705834499490571109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_18 | exact prime_witness_19 | exact prime_witness_31 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_witness_33 : Nat.Prime 4629286477277703837349794915145000058531628739348172749615523613164552892479513 := by
  apply lucas_of_factor_list (3 : ZMod 4629286477277703837349794915145000058531628739348172749615523613164552892479513) (l := [2, 2, 2, 578660809659712979668724364393125007316453592418521593701940451645569111559939])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_witness_32 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor90Part104 : ∀ m q : ℕ, (m = 90 ∨ m = 104) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl | rfl
  · have hdesc := A005809JacobsthalDescent q 90 hq h5
    rw [mul_comm q 90] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (90 * q)) (90 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨90 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 90) 90) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 270 0 = 1 := Nat.choose_zero_right 270
    have hc1 : Nat.choose 270 1 = 270 := by
      have h := Nat.choose_succ_right_eq 270 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((270 - 0 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 270 2 = 36315 := by
      have h := Nat.choose_succ_right_eq 270 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((270 - 1 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 270 3 = 3244140 := by
      have h := Nat.choose_succ_right_eq 270 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((270 - 2 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 270 4 = 216546345 := by
      have h := Nat.choose_succ_right_eq 270 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((270 - 3 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 270 5 = 11520265554 := by
      have h := Nat.choose_succ_right_eq 270 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((270 - 4 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 270 6 = 508811728635 := by
      have h := Nat.choose_succ_right_eq 270 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((270 - 5 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 270 7 = 19189470908520 := by
      have h := Nat.choose_succ_right_eq 270 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((270 - 6 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 270 8 = 630853856117595 := by
      have h := Nat.choose_succ_right_eq 270 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((270 - 7 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 270 9 = 18364856700312210 := by
      have h := Nat.choose_succ_right_eq 270 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((270 - 8 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 270 10 = 479322759878148681 := by
      have h := Nat.choose_succ_right_eq 270 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((270 - 9 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 270 11 = 11329447051665332460 := by
      have h := Nat.choose_succ_right_eq 270 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((270 - 10 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 270 12 = 244527232198443425595 := by
      have h := Nat.choose_succ_right_eq 270 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((270 - 11 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 270 13 = 4852925069784492600270 := by
      have h := Nat.choose_succ_right_eq 270 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((270 - 12 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 270 14 = 89085838781043899876385 := by
      have h := Nat.choose_succ_right_eq 270 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((270 - 13 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 270 15 = 1520398315196482557890304 := by
      have h := Nat.choose_succ_right_eq 270 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((270 - 14 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 270 16 = 24231348148443940766376720 := by
      have h := Nat.choose_succ_right_eq 270 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((270 - 15 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 270 17 = 362044848806162409097628640 := by
      have h := Nat.choose_succ_right_eq 270 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((270 - 16 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 270 18 = 5088741485997727194538891440 := by
      have h := Nat.choose_succ_right_eq 270 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((270 - 17 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 270 19 = 67492781814285644895989507520 := by
      have h := Nat.choose_succ_right_eq 270 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((270 - 18 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 270 20 = 847034411769284843444668319376 := by
      have h := Nat.choose_succ_right_eq 270 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((270 - 19 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 270 21 = 10083742997253390993388908564000 := by
      have h := Nat.choose_succ_right_eq 270 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((270 - 20 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 270 22 = 114129636650731561697901737838000 := by
      have h := Nat.choose_succ_right_eq 270 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((270 - 21 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 270 23 = 1230615212581801187003462216688000 := by
      have h := Nat.choose_succ_right_eq 270 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((270 - 22 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 270 24 = 12665081562821037216243965313414000 := by
      have h := Nat.choose_succ_right_eq 270 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((270 - 23 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 270 25 = 124624402578159006207840618683993760 := by
      have h := Nat.choose_succ_right_eq 270 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((270 - 24 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 270 26 = 1174345331986498327727728906829941200 := by
      have h := Nat.choose_succ_right_eq 270 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((270 - 25 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 270 27 = 10612602259433540443169105676537246400 := by
      have h := Nat.choose_succ_right_eq 270 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((270 - 26 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 270 28 = 92102226751512511703217595692805388400 := by
      have h := Nat.choose_succ_right_eq 270 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((270 - 27 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 270 29 = 768577202547104408006160626126169103200 := by
      have h := Nat.choose_succ_right_eq 270 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((270 - 28 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 270 30 = 6174236860461738744316157029880225129040 := by
      have h := Nat.choose_succ_right_eq 270 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((270 - 29 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 270 31 = 47800543435832816085028312489395291321600 := by
      have h := Nat.choose_succ_right_eq 270 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((270 - 30 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 270 32 = 357010308786376345135055208905171082058200 := by
      have h := Nat.choose_succ_right_eq 270 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((270 - 31 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 270 33 = 2574801620944168792186155749073658106965200 := by
      have h := Nat.choose_succ_right_eq 270 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((270 - 32 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 270 34 = 17947881887169647169062320956778146216198600 := by
      have h := Nat.choose_succ_right_eq 270 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((270 - 33 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 270 35 = 121020003582058192339963078451418357343510560 := by
      have h := Nat.choose_succ_right_eq 270 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((270 - 34 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 270 36 = 789991690049546533330314539891203165992360600 := by
      have h := Nat.choose_succ_right_eq 270 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((270 - 35 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 270 37 = 4996163661394429427007935198230852455194929200 := by
      have h := Nat.choose_succ_right_eq 270 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((270 - 36 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 270 38 = 30634371923813212012969707925994437422642592200 := by
      have h := Nat.choose_succ_right_eq 270 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((270 - 37 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 270 39 = 182235238110888850948948006123864345693668753600 := by
      have h := Nat.choose_succ_right_eq 270 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((270 - 38 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 270 40 = 1052408500090383114230174735365316596380937052040 := by
      have h := Nat.choose_succ_right_eq 270 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((270 - 39 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 270 41 = 5903755000507027226169272905707873589454037121200 := by
      have h := Nat.choose_succ_right_eq 270 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((270 - 40 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 270 42 = 32189521312288315114113416557311977428213678589400 := by
      have h := Nat.choose_succ_right_eq 270 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((270 - 41 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 270 43 = 170679322307017112698089743606212345433319039962400 := by
      have h := Nat.choose_succ_right_eq 270 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((270 - 42 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 270 44 = 880550140083929195056053904513868236667350501624200 := by
      have h := Nat.choose_succ_right_eq 270 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((270 - 43 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 270 45 = 4422318481310399957392626276002982699707138074823760 := by
      have h := Nat.choose_succ_right_eq 270 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((270 - 44 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 270 46 = 21630905615105217182898715480449371900741436235551000 := by
      have h := Nat.choose_succ_right_eq 270 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((270 - 45 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 270 47 = 103091975697522737212113026970652325654597483335392000 := by
      have h := Nat.choose_succ_right_eq 270 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((270 - 46 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 270 48 = 478948137094741049964608437801155596270317474662342000 := by
      have h := Nat.choose_succ_right_eq 270 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((270 - 47 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 270 49 = 2169928294592500267186593330446051885143071007653876000 := by
      have h := Nat.choose_succ_right_eq 270 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((270 - 48 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 270 50 = 9591083062098851180964742520571549332332373853830131920 := by
      have h := Nat.choose_succ_right_eq 270 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((270 - 49 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 270 51 = 41373299483563671761024379500504722610061220545933902400 := by
      have h := Nat.choose_succ_right_eq 270 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((270 - 50 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 270 52 = 174245242055777771455083444434817966376988601914606242800 := by
      have h := Nat.choose_succ_right_eq 270 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((270 - 51 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 270 53 = 716706844682255739192607375222458805097802173912908696800 := by
      have h := Nat.choose_succ_right_eq 270 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((270 - 52 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 270 54 = 2880099727704620285273996304134695568633760587761133096400 := by
      have h := Nat.choose_succ_right_eq 270 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((270 - 53 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 270 55 = 11310937112439963302166967303510804414998041581025540887680 := by
      have h := Nat.choose_succ_right_eq 270 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((270 - 54 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 270 56 = 43425919270974859106533892325978981236153195355723058765200 := by
      have h := Nat.choose_succ_right_eq 270 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((270 - 55 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 270 57 = 163037661824361751733302683469464947097136558002188325890400 := by
      have h := Nat.choose_succ_right_eq 270 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((270 - 56 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 270 58 = 598741758079121605503335716879241960891208394042519196804400 := by
      have h := Nat.choose_succ_right_eq 270 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((270 - 57 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 270 59 = 2151411062928369158757748677599988062863325076898543554619200 := by
      have h := Nat.choose_succ_right_eq 270 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((270 - 58 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 270 60 = 7565795571298098208298082849559958021069359853759878167077520 := by
      have h := Nat.choose_succ_right_eq 270 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((270 - 59 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 270 61 = 26046181474960665962993399973894937449583042119501219919447200 := by
      have h := Nat.choose_succ_right_eq 270 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((270 - 60 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 270 62 = 87800837552689986875251945073290998821981545209286370373620400 := by
      have h := Nat.choose_succ_right_eq 270 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((270 - 61 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 270 63 = 289882130332690750318292136114992504047177165135421667265286400 := by
      have h := Nat.choose_succ_right_eq 270 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((270 - 62 : ℕ) = 208) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 270 64 = 937587515294796645560726127746928880277588643484879455061160700 := by
      have h := Nat.choose_succ_right_eq 270 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((270 - 63 : ℕ) = 207) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 270 65 = 2971431202318893984392455112551805374418204008582848734501524680 := by
      have h := Nat.choose_succ_right_eq 270 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((270 - 64 : ℕ) = 206) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 270 66 = 9229445401142019193946262092016971238723209420598242281406250900 := by
      have h := Nat.choose_succ_right_eq 270 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((270 - 65 : ℕ) = 205) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 270 67 = 28101594952730924112911006966738240786560219728388677991147390800 := by
      have h := Nat.choose_succ_right_eq 270 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((270 - 66 : ℕ) = 204) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 270 68 = 83891526108887905807660800209527395289290067718572082826513534300 := by
      have h := Nat.choose_succ_right_eq 270 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((270 - 67 : ℕ) = 203) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 270 69 = 245595482231816767726775096265572954325168024335529865666025129400 := by
      have h := Nat.choose_succ_right_eq 270 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((270 - 68 : ℕ) = 202) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 270 70 = 705209884694216718758311347848288054562268184163450042841015014420 := by
      have h := Nat.choose_succ_right_eq 270 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((270 - 69 : ℕ) = 201) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 270 71 = 1986506717448497799319186895347290294541600518770281810819760604000 := by
      have h := Nat.choose_succ_right_eq 270 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((270 - 70 : ℕ) = 200) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 270 72 = 5490483844059042528673863780195982897413590322712306671571282780500 := by
      have h := Nat.choose_succ_right_eq 270 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((270 - 71 : ℕ) = 199) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 270 73 = 14891997275666992064074315458613761831340971012288174259878273843000 := by
      have h := Nat.choose_succ_right_eq 270 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((270 - 72 : ℕ) = 198) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 270 74 = 39644911666302668062468110072255555145596909316496896340486756041500 := by
      have h := Nat.choose_succ_right_eq 270 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((270 - 73 : ℕ) = 197) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 270 75 = 103605369154604305869916660988827850780493256347111889103138722455120 := by
      have h := Nat.choose_succ_right_eq 270 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((270 - 74 : ℕ) = 196) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 270 76 = 265829565594050521639917748589755669765739276153773925988316458930900 := by
      have h := Nat.choose_succ_right_eq 270 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((270 - 75 : ℕ) = 195) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 270 77 = 669752412016179236339533028914449349799395059400417423918615493929800 := by
      have h := Nat.choose_succ_right_eq 270 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((270 - 76 : ℕ) = 194) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 270 78 = 1657207891270802469404229161288316980913887775183084138670420388826300 := by
      have h := Nat.choose_succ_right_eq 270 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((270 - 77 : ℕ) = 193) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 270 79 = 4027644495240431318045721505915909624499575352343698159806591324742400 := by
      have h := Nat.choose_succ_right_eq 270 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((270 - 78 : ℕ) = 192) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 270 80 = 9616001232386529771834160095374234228492736153720579356538236787822480 := by
      have h := Nat.choose_succ_right_eq 270 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((270 - 79 : ℕ) = 191) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 270 81 = 22556052273499267366030745902729685227328640360579136762250185057855200 := by
      have h := Nat.choose_succ_right_eq 270 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((270 - 80 : ℕ) = 190) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 270 82 = 51988949752333677221705011897755006194696500343286059122747377755300400 := by
      have h := Nat.choose_succ_right_eq 270 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((270 - 81 : ℕ) = 189) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 270 83 = 117758103053478690574464364298529411621722193548647941145500084554174400 := by
      have h := Nat.choose_succ_right_eq 270 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((270 - 82 : ℕ) = 188) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 270 84 = 262151967511910894493152810997916666348357740399966249931053759662269200 := by
      have h := Nat.choose_succ_right_eq 270 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((270 - 83 : ℕ) = 187) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 270 85 = 573650187731946192655604974654264705185818114286984970437364697613906720 := by
      have h := Nat.choose_succ_right_eq 270 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((270 - 84 : ℕ) = 186) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 270 86 = 1234014938725698205131243259430685703016004083059211855010610105332241200 := by
      have h := Nat.choose_succ_right_eq 270 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((270 - 85 : ℕ) = 185) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 270 87 = 2609870675006074364875273100405128383390169554975804383010945510127958400 := by
      have h := Nat.choose_succ_right_eq 270 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((270 - 86 : ℕ) = 184) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 270 88 = 5427344699160359190592897470160664706368193506370138660125034413107004400 := by
      have h := Nat.choose_succ_right_eq 270 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((270 - 87 : ℕ) = 183) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 270 89 = 11098615002777363738066374601901584006281024923138935237559059136915447200 := by
      have h := Nat.choose_succ_right_eq 270 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((270 - 88 : ℕ) = 182) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 270 90 = 22320547950030031517666820032713185612631839012090525311090996708685510480 := by
      have h := Nat.choose_succ_right_eq 270 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((270 - 89 : ℕ) = 181) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 270 90 = 3090890679963 * 7221396762662994990778952702193921288284778192076680662221879 + 3 :=
      hc90.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 3090890679963 * 7221396762662994990778952702193921288284778192076680662221879 := by
      have hle : 3 ≤ Nat.choose 270 90 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 270 90 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 3090890679963 * 7221396762662994990778952702193921288284778192076680662221879 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 1163, 885895867, 7221396762662994990778952702193921288284778192076680662221879] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_0 | exact prime_witness_16 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd
  · have hdesc := A005809JacobsthalDescent q 104 hq h5
    rw [mul_comm q 104] at hdesc
    have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (104 * q)) (104 * q)) 3 :=
      Nat.ModEq.of_dvd ⟨104 ^ 3, by ring⟩ hmod
    have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 104) 104) 3 :=
      hdesc.symm.trans hmodq
    have hc0 : Nat.choose 312 0 = 1 := Nat.choose_zero_right 312
    have hc1 : Nat.choose 312 1 = 312 := by
      have h := Nat.choose_succ_right_eq 312 0
      rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
        show ((312 - 0 : ℕ) = 312) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc2 : Nat.choose 312 2 = 48516 := by
      have h := Nat.choose_succ_right_eq 312 1
      rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
        show ((312 - 1 : ℕ) = 311) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc3 : Nat.choose 312 3 = 5013320 := by
      have h := Nat.choose_succ_right_eq 312 2
      rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
        show ((312 - 2 : ℕ) = 310) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc4 : Nat.choose 312 4 = 387278970 := by
      have h := Nat.choose_succ_right_eq 312 3
      rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
        show ((312 - 3 : ℕ) = 309) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc5 : Nat.choose 312 5 = 23856384552 := by
      have h := Nat.choose_succ_right_eq 312 4
      rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
        show ((312 - 4 : ℕ) = 308) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc6 : Nat.choose 312 6 = 1220651676244 := by
      have h := Nat.choose_succ_right_eq 312 5
      rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
        show ((312 - 5 : ℕ) = 307) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc7 : Nat.choose 312 7 = 53359916132952 := by
      have h := Nat.choose_succ_right_eq 312 6
      rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
        show ((312 - 6 : ℕ) = 306) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc8 : Nat.choose 312 8 = 2034346802568795 := by
      have h := Nat.choose_succ_right_eq 312 7
      rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
        show ((312 - 7 : ℕ) = 305) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc9 : Nat.choose 312 9 = 68715714220101520 := by
      have h := Nat.choose_succ_right_eq 312 8
      rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
        show ((312 - 8 : ℕ) = 304) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc10 : Nat.choose 312 10 = 2082086140869076056 := by
      have h := Nat.choose_succ_right_eq 312 9
      rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
        show ((312 - 9 : ℕ) = 303) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc11 : Nat.choose 312 11 = 57162728594769178992 := by
      have h := Nat.choose_succ_right_eq 312 10
      rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
        show ((312 - 10 : ℕ) = 302) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc12 : Nat.choose 312 12 = 1433831775585460239716 := by
      have h := Nat.choose_succ_right_eq 312 11
      rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
        show ((312 - 11 : ℕ) = 301) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc13 : Nat.choose 312 13 = 33088425590433697839600 := by
      have h := Nat.choose_succ_right_eq 312 12
      rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
        show ((312 - 12 : ℕ) = 300) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc14 : Nat.choose 312 14 = 706674232252833975288600 := by
      have h := Nat.choose_succ_right_eq 312 13
      rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
        show ((312 - 13 : ℕ) = 299) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc15 : Nat.choose 312 15 = 14039261414089634975733520 := by
      have h := Nat.choose_succ_right_eq 312 14
      rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
        show ((312 - 14 : ℕ) = 298) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc16 : Nat.choose 312 16 = 260603789999038849237053465 := by
      have h := Nat.choose_succ_right_eq 312 15
      rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
        show ((312 - 15 : ℕ) = 297) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc17 : Nat.choose 312 17 = 4537571872924441139656930920 := by
      have h := Nat.choose_succ_right_eq 312 16
      rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
        show ((312 - 16 : ℕ) = 296) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc18 : Nat.choose 312 18 = 74365761250706118677710812300 := by
      have h := Nat.choose_succ_right_eq 312 17
      rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
        show ((312 - 17 : ℕ) = 295) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc19 : Nat.choose 312 19 = 1150712305668820994276156779800 := by
      have h := Nat.choose_succ_right_eq 312 18
      rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
        show ((312 - 18 : ℕ) = 294) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc20 : Nat.choose 312 20 = 16857935278048227566145696824070 := by
      have h := Nat.choose_succ_right_eq 312 19
      rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
        show ((312 - 19 : ℕ) = 293) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc21 : Nat.choose 312 21 = 234405576247146783300692546315640 := by
      have h := Nat.choose_succ_right_eq 312 20
      rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
        show ((312 - 20 : ℕ) = 292) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc22 : Nat.choose 312 22 = 3100546485814532451840978680811420 := by
      have h := Nat.choose_succ_right_eq 312 21
      rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
        show ((312 - 21 : ℕ) = 291) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc23 : Nat.choose 312 23 = 39093846995052800479734079018926600 := by
      have h := Nat.choose_succ_right_eq 312 22
      rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
        show ((312 - 22 : ℕ) = 290) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc24 : Nat.choose 312 24 = 470755074232094139110131201519574475 := by
      have h := Nat.choose_succ_right_eq 312 23
      rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
        show ((312 - 23 : ℕ) = 289) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc25 : Nat.choose 312 25 = 5423098455153724482548711441505497952 := by
      have h := Nat.choose_succ_right_eq 312 24
      rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
        show ((312 - 24 : ℕ) = 288) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc26 : Nat.choose 312 26 = 59862663716504574095826160912002996624 := by
      have h := Nat.choose_succ_right_eq 312 25
      rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
        show ((312 - 25 : ℕ) = 287) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc27 : Nat.choose 312 27 = 634100808256307710792825260030846556832 := by
      have h := Nat.choose_succ_right_eq 312 26
      rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
        show ((312 - 26 : ℕ) = 286) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc28 : Nat.choose 312 28 = 6454240369751703484855542825313973882040 := by
      have h := Nat.choose_succ_right_eq 312 27
      rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
        show ((312 - 27 : ℕ) = 285) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc29 : Nat.choose 312 29 = 63207043621016682403412902151350640775840 := by
      have h := Nat.choose_succ_right_eq 312 28
      rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
        show ((312 - 28 : ℕ) = 284) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc30 : Nat.choose 312 30 = 596253111491590704005528376961074377985424 := by
      have h := Nat.choose_succ_right_eq 312 29
      rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
        show ((312 - 29 : ℕ) = 283) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc31 : Nat.choose 312 31 = 5423979917439631565469645235581386277157728 := by
      have h := Nat.choose_succ_right_eq 312 30
      rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
        show ((312 - 30 : ℕ) = 282) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc32 : Nat.choose 312 32 = 47629323650016764684280322224949048246291299 := by
      have h := Nat.choose_succ_right_eq 312 31
      rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
        show ((312 - 31 : ℕ) = 281) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc33 : Nat.choose 312 33 = 404127594606202851866620915848052530574592840 := by
      have h := Nat.choose_succ_right_eq 312 32
      rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
        show ((312 - 32 : ℕ) = 280) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc34 : Nat.choose 312 34 = 3316223496915605755023153985929607530303276540 := by
      have h := Nat.choose_succ_right_eq 312 33
      rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
        show ((312 - 33 : ℕ) = 279) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc35 : Nat.choose 312 35 = 26340289489786811425612480231098025526408882232 := by
      have h := Nat.choose_succ_right_eq 312 34
      rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
        show ((312 - 34 : ℕ) = 278) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc36 : Nat.choose 312 36 = 202673894129748521247073806222615363078201677174 := by
      have h := Nat.choose_succ_right_eq 312 35
      rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
        show ((312 - 35 : ℕ) = 277) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc37 : Nat.choose 312 37 = 1511837696751637617951145149120049735394153051352 := by
      have h := Nat.choose_succ_right_eq 312 36
      rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
        show ((312 - 36 : ℕ) = 276) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc38 : Nat.choose 312 38 = 10940930700176324866751708316000359927194528661100 := by
      have h := Nat.choose_succ_right_eq 312 37
      rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
        show ((312 - 37 : ℕ) = 275) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc39 : Nat.choose 312 39 = 76867051585854179833076104579079451796187201362600 := by
      have h := Nat.choose_succ_right_eq 312 38
      rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
        show ((312 - 38 : ℕ) = 274) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc40 : Nat.choose 312 40 = 524617627073454777360744413752217258508977649299745 := by
      have h := Nat.choose_succ_right_eq 312 39
      rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
        show ((312 - 39 : ℕ) = 273) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc41 : Nat.choose 312 41 = 3480390111316578035173719037575685227181510258769040 := by
      have h := Nat.choose_succ_right_eq 312 40
      rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
        show ((312 - 40 : ℕ) = 272) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc42 : Nat.choose 312 42 = 22456802861114110655525663313881207061099744764914520 := by
      have h := Nat.choose_succ_right_eq 312 41
      rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
        show ((312 - 41 : ℕ) = 271) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc43 : Nat.choose 312 43 = 141007831918623485511440211505765718755742583407602800 := by
      have h := Nat.choose_succ_right_eq 312 42
      rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
        show ((312 - 42 : ℕ) = 270) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc44 : Nat.choose 312 44 = 862070608775220854604032202160249507847608066741935300 := by
      have h := Nat.choose_succ_right_eq 312 43
      rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
        show ((312 - 43 : ℕ) = 269) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc45 : Nat.choose 312 45 = 5134109403372426422975125115087708180070199153040859120 := by
      have h := Nat.choose_succ_right_eq 312 44
      rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
        show ((312 - 44 : ℕ) = 268) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc46 : Nat.choose 312 46 = 29800156754357344672486052298443871393016155953519769240 := by
      have h := Nat.choose_succ_right_eq 312 45
      rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
        show ((312 - 45 : ℕ) = 267) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc47 : Nat.choose 312 47 = 168656206311894759210240210880554676394516967736941672720 := by
      have h := Nat.choose_succ_right_eq 312 46
      rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
        show ((312 - 46 : ℕ) = 266) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc48 : Nat.choose 312 48 = 931122805680252316473201164236395609261395759381032151475 := by
      have h := Nat.choose_succ_right_eq 312 47
      rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
        show ((312 - 47 : ℕ) = 265) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc49 : Nat.choose 312 49 = 5016661646930339011202553211396090629489968989318214040600 := by
      have h := Nat.choose_succ_right_eq 312 48
      rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
        show ((312 - 48 : ℕ) = 264) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc50 : Nat.choose 312 50 = 26387640262853583198925429891943436711117236883813805853556 := by
      have h := Nat.choose_succ_right_eq 312 49
      rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
        show ((312 - 49 : ℕ) = 263) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc51 : Nat.choose 312 51 = 135560034291522329374871816307630988594366981638416022228072 := by
      have h := Nat.choose_succ_right_eq 312 50
      rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
        show ((312 - 50 : ℕ) = 262) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc52 : Nat.choose 312 52 = 680407095193987076285414308774840154290957350146665034644746 := by
      have h := Nat.choose_succ_right_eq 312 51
      rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
        show ((312 - 51 : ℕ) = 261) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc53 : Nat.choose 312 53 = 3337846127366729053475617363801102643691488887511941679389320 := by
      have h := Nat.choose_succ_right_eq 312 52
      rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
        show ((312 - 52 : ℕ) = 260) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc54 : Nat.choose 312 54 = 16009299018295978237966386985638621939186955960473942499293220 := by
      have h := Nat.choose_succ_right_eq 312 53
      rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
        show ((312 - 53 : ℕ) = 259) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc55 : Nat.choose 312 55 = 75098166304006588825369597132632081096549720687314130269411832 := by
      have h := Nat.choose_succ_right_eq 312 54
      rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
        show ((312 - 54 : ℕ) = 258) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc56 : Nat.choose 312 56 = 344646941788030238002142615412257943603808539582852347843550729 := by
      have h := Nat.choose_succ_right_eq 312 55
      rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
        show ((312 - 55 : ℕ) = 257) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc57 : Nat.choose 312 57 = 1547888019258521770676289641149790062501315546196670193823666432 := by
      have h := Nat.choose_succ_right_eq 312 56
      rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
        show ((312 - 56 : ℕ) = 256) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc58 : Nat.choose 312 58 = 6805369739843500888318169974020628723066128694485360334914395520 := by
      have h := Nat.choose_succ_right_eq 312 57
      rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
        show ((312 - 57 : ℕ) = 255) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc59 : Nat.choose 312 59 = 29297693456275410603946019888156605011166045566089517374038245120 := by
      have h := Nat.choose_succ_right_eq 312 58
      rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
        show ((312 - 58 : ℕ) = 254) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc60 : Nat.choose 312 60 = 123538607407294648046639050528393684463750158803677464927194600256 := by
      have h := Nat.choose_succ_right_eq 312 59
      rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
        show ((312 - 59 : ℕ) = 253) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc61 : Nat.choose 312 61 = 510356214207184447668082634969757516145328524893880674781197364992 := by
      have h := Nat.choose_succ_right_eq 312 60
      rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
        show ((312 - 60 : ℕ) = 252) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc62 : Nat.choose 312 62 = 2066119512354891876849818409313050589556088060457484667259363526016 := by
      have h := Nat.choose_succ_right_eq 312 61
      rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
        show ((312 - 61 : ℕ) = 251) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc63 : Nat.choose 312 63 = 8198886953789253479562771465527978529984476430386843917695887008000 := by
      have h := Nat.choose_succ_right_eq 312 62
      rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
        show ((312 - 62 : ℕ) = 250) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc64 : Nat.choose 312 64 = 31898794554586314318923907733069791468220853611973814617285560390500 := by
      have h := Nat.choose_succ_right_eq 312 63
      rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
        show ((312 - 63 : ℕ) = 249) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc65 : Nat.choose 312 65 = 121706169992883168478355832581558588986442641473377015770566445797600 := by
      have h := Nat.choose_succ_right_eq 312 64
      rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
        show ((312 - 64 : ℕ) = 248) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc66 : Nat.choose 312 66 = 455476121033971857790210464358257143631080794604910952959544122909200 := by
      have h := Nat.choose_succ_right_eq 312 65
      rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
        show ((312 - 65 : ℕ) = 247) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc67 : Nat.choose 312 67 = 1672345160811299656961071257195988915421580230937434245194744093069600 := by
      have h := Nat.choose_succ_right_eq 312 66
      rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
        show ((312 - 66 : ℕ) = 246) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc68 : Nat.choose 312 68 = 6025361241158359058168565559014960062915987596759873383422239747089000 := by
      have h := Nat.choose_succ_right_eq 312 67
      rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
        show ((312 - 67 : ℕ) = 245) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc69 : Nat.choose 312 69 = 21307074533951298698451159368110873265963782226223320370362702873764000 := by
      have h := Nat.choose_succ_right_eq 312 68
      rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
        show ((312 - 68 : ℕ) = 244) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc70 : Nat.choose 312 70 = 73965987310716651196051881806442031480417129728175240714259097118923600 := by
      have h := Nat.choose_succ_right_eq 312 69
      rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
        show ((312 - 69 : ℕ) = 243) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc71 : Nat.choose 312 71 = 252109421537935628020345850664210867862830216819977581026066218349007200 := by
      have h := Nat.choose_succ_right_eq 312 70
      rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
        show ((312 - 70 : ℕ) = 242) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc72 : Nat.choose 312 72 = 843866258203367866012546527917705821596417809077980514267804980862649100 := by
      have h := Nat.choose_succ_right_eq 312 71
      rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
        show ((312 - 71 : ℕ) = 241) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc73 : Nat.choose 312 73 = 2774354821490524491000152968496567084700551701078292101702372539822408000 := by
      have h := Nat.choose_succ_right_eq 312 72
      rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
        show ((312 - 72 : ℕ) = 240) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc74 : Nat.choose 312 74 = 8960416247786964234446439992847020719505835899428538004146851851588588000 := by
      have h := Nat.choose_succ_right_eq 312 73
      rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
        show ((312 - 73 : ℕ) = 239) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc75 : Nat.choose 312 75 = 28434387559643966503976702910634545749898519254186560599826009875707785920 := by
      have h := Nat.choose_succ_right_eq 312 74
      rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
        show ((312 - 74 : ℕ) = 238) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc76 : Nat.choose 312 76 = 88670392784679211334769455129215622930604592937397563975773215007141385040 := by
      have h := Nat.choose_succ_right_eq 312 75
      rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
        show ((312 - 75 : ℕ) = 237) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc77 : Nat.choose 312 77 = 271768996067328491883189498837595935215879012119815910367304918723186582720 := by
      have h := Nat.choose_succ_right_eq 312 76
      rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
        show ((312 - 76 : ℕ) = 236) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc78 : Nat.choose 312 78 = 818791206100284558878840156754295445842712408309701781234828921794215986400 := by
      have h := Nat.choose_succ_right_eq 312 77
      rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
        show ((312 - 77 : ℕ) = 235) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc79 : Nat.choose 312 79 = 2425280281360336541489222742791204231989806373980635655809493262023373934400 := by
      have h := Nat.choose_succ_right_eq 312 78
      rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
        show ((312 - 78 : ℕ) = 234) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc80 : Nat.choose 312 80 = 7063628819461980177087361238379382325670311064218601347545149125643076583940 := by
      have h := Nat.choose_succ_right_eq 312 79
      rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
        show ((312 - 79 : ℕ) = 233) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc81 : Nat.choose 312 81 = 20231628223644190136842812435852058019203853912329821143586106137644367499680 := by
      have h := Nat.choose_succ_right_eq 312 80
      rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
        show ((312 - 80 : ℕ) = 232) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc82 : Nat.choose 312 82 = 56993977069046438068423044788802748810196222606685227855712079485315230395440 := by
      have h := Nat.choose_succ_right_eq 312 81
      rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
        show ((312 - 81 : ℕ) = 231) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc83 : Nat.choose 312 83 = 157935117179285310310087955438850990678857002404067498877274437127981963746400 := by
      have h := Nat.choose_succ_right_eq 312 82
      rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
        show ((312 - 82 : ℕ) = 230) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc84 : Nat.choose 312 84 = 430561212310194476916787402327343772207836351792041157653521977408427020213400 := by
      have h := Nat.choose_succ_right_eq 312 83
      rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
        show ((312 - 83 : ℕ) = 229) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc85 : Nat.choose 312 85 = 1154917134196756949847382679183933883098666920101004517000035421754368948337120 := by
      have h := Nat.choose_succ_right_eq 312 84
      rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
        show ((312 - 84 : ℕ) = 228) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc86 : Nat.choose 312 86 = 3048444063519346832736696141566895249574388265848000294872186520212113386889840 := by
      have h := Nat.choose_succ_right_eq 312 85
      rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
        show ((312 - 85 : ℕ) = 227) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc87 : Nat.choose 312 87 = 7918946647762900967798773884989865820733468368754575478633496018022271556748320 := by
      have h := Nat.choose_succ_right_eq 312 86
      rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
        show ((312 - 86 : ℕ) = 226) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc88 : Nat.choose 312 88 = 20247306769848326338121865046849088746193527079202039576051552318806944321231500 := by
      have h := Nat.choose_succ_right_eq 312 87
      rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
        show ((312 - 87 : ℕ) = 225) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc89 : Nat.choose 312 89 = 50959513667932866289205592926901077293790450176868054663320760892278151999504000 := by
      have h := Nat.choose_succ_right_eq 312 88
      rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
        show ((312 - 88 : ℕ) = 224) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc90 : Nat.choose 312 90 = 126266350532766990916587191363321558183503004327128624332450329766422532176548800 := by
      have h := Nat.choose_succ_right_eq 312 89
      rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
        show ((312 - 89 : ℕ) = 223) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc91 : Nat.choose 312 91 = 308034393607409582236069851457773471612501834732115984635208496792811012562569600 := by
      have h := Nat.choose_succ_right_eq 312 90
      rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
        show ((312 - 90 : ℕ) = 222) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc92 : Nat.choose 312 92 = 739952184643886061675776491001825404634379407345626441351968236860991671481824800 := by
      have h := Nat.choose_succ_right_eq 312 91
      rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
        show ((312 - 91 : ℕ) = 221) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc93 : Nat.choose 312 93 = 1750424522813493909340546537853780527092080318452019538682075399026001803505392000 := by
      have h := Nat.choose_succ_right_eq 312 92
      rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
        show ((312 - 92 : ℕ) = 220) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc94 : Nat.choose 312 94 = 4078116707405906022825315870106148249288995635542471052886962897730791435826392000 := by
      have h := Nat.choose_succ_right_eq 312 93
      rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
        show ((312 - 93 : ℕ) = 219) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc95 : Nat.choose 312 95 = 9358204654889342241851777470348845456263168932086933573993241175845395084317404800 := by
      have h := Nat.choose_succ_right_eq 312 94
      rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
        show ((312 - 94 : ℕ) = 218) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc96 : Nat.choose 312 96 = 21153441771989450692519121990267702750094871440238172766213888907900528471842467100 := by
      have h := Nat.choose_succ_right_eq 312 95
      rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
        show ((312 - 95 : ℕ) = 217) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc97 : Nat.choose 312 97 = 47104571368553828346228147937090966948664868361767477500022680454706331442453328800 := by
      have h := Nat.choose_succ_right_eq 312 96
      rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
        show ((312 - 96 : ℕ) = 216) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc98 : Nat.choose 312 98 = 103341661675908909126929100066066917285336190793673547576580370385325114899259854000 := by
      have h := Nat.choose_succ_right_eq 312 97
      rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
        show ((312 - 97 : ℕ) = 215) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc99 : Nat.choose 312 99 = 223385006046914207607705327415538588879413584139859991731193931944036106953955644000 := by
      have h := Nat.choose_succ_right_eq 312 98
      rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
        show ((312 - 98 : ℕ) = 214) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc100 : Nat.choose 312 100 = 475810062879927262204412347395097194313150934217901782387443075040796907811925521720 := by
      have h := Nat.choose_succ_right_eq 312 99
      rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
        show ((312 - 99 : ℕ) = 213) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc101 : Nat.choose 312 101 = 998730032975688906805301164829312922716712852021734434318197345630187568872556540640 := by
      have h := Nat.choose_succ_right_eq 312 100
      rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
        show ((312 - 100 : ℕ) = 212) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc102 : Nat.choose 312 102 = 2066000362332062346430573978225343398953200115456725153344506273803623304236366961520 := by
      have h := Nat.choose_succ_right_eq 312 101
      rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
        show ((312 - 101 : ℕ) = 211) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc103 : Nat.choose 312 103 = 4212233748444010609227383839100214696894874021804973613615012791250105765918806426400 := by
      have h := Nat.choose_succ_right_eq 312 102
      rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
        show ((312 - 102 : ℕ) = 210) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hc104 : Nat.choose 312 104 = 8464969744469213628158877138191777612029121832281148896591708397800693318048370606900 := by
      have h := Nat.choose_succ_right_eq 312 103
      rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
        show ((312 - 103 : ℕ) = 209) from rfl] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
    have hchoose : Nat.choose 312 104 = 1828569 * 4629286477277703837349794915145000058531628739348172749615523613164552892479513 + 3 :=
      hc104.trans (by norm_num)
    have hdvd : q ^ 3 ∣ 1828569 * 4629286477277703837349794915145000058531628739348172749615523613164552892479513 := by
      have hle : 3 ≤ Nat.choose 312 104 := by
        rw [hchoose]
        omega
      have hdvd0 : q ^ 3 ∣ Nat.choose 312 104 - 3 :=
        (Nat.modEq_iff_dvd' hle).mp hC.symm
      rw [hchoose, Nat.add_sub_cancel] at hdvd0
      exact hdvd0
    have hqdvd : q ∣ 1828569 * 4629286477277703837349794915145000058531628739348172749615523613164552892479513 :=
      dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    have hmem : q ∈ [3, 23, 26501, 4629286477277703837349794915145000058531628739348172749615523613164552892479513] := by
      apply prime_mem_of_dvd_prod hq
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals first | exact prime_witness_17 | exact prime_witness_33 | norm_num
      · convert hqdvd using 2
        norm_num [List.prod_cons, List.prod_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · omega
    · norm_num at hdvd
    · norm_num at hdvd
    · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
