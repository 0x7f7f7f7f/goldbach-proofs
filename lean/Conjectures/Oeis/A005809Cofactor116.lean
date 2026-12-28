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

private theorem cert_0 : Nat.Prime 1178521 := by
  apply lucas_of_factor_list (13 : ZMod 1178521) (l := [2, 2, 2, 3, 5, 7, 23, 61])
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

private theorem cert_1 : Nat.Prime 1457821 := by
  apply lucas_of_factor_list (11 : ZMod 1457821) (l := [2, 2, 3, 3, 5, 7, 13, 89])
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

private theorem cert_2 : Nat.Prime 7771177 := by
  apply lucas_of_factor_list (10 : ZMod 7771177) (l := [2, 2, 2, 3, 3, 7, 17, 907])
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

private theorem cert_3 : Nat.Prime 1744663693898819 := by
  apply lucas_of_factor_list (2 : ZMod 1744663693898819) (l := [2, 7, 11, 1457821, 7771177])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_1 | exact cert_2 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_4 : Nat.Prime 4793 := by
  apply lucas_of_factor_list (3 : ZMod 4793) (l := [2, 2, 2, 599])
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

private theorem cert_5 : Nat.Prime 9587 := by
  apply lucas_of_factor_list (2 : ZMod 9587) (l := [2, 4793])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals first | exact cert_4 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_6 : Nat.Prime 26029 := by
  apply lucas_of_factor_list (6 : ZMod 26029) (l := [2, 2, 3, 3, 3, 241])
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

private theorem cert_7 : Nat.Prime 15271 := by
  apply lucas_of_factor_list (11 : ZMod 15271) (l := [2, 3, 5, 509])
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

private theorem cert_8 : Nat.Prime 458221627 := by
  apply lucas_of_factor_list (3 : ZMod 458221627) (l := [2, 3, 3, 1667, 15271])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_7 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_9 : Nat.Prime 47708202916733 := by
  apply lucas_of_factor_list (2 : ZMod 47708202916733) (l := [2, 2, 26029, 458221627])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_6 | exact cert_8 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_10 : Nat.Prime 23018253743265337841 := by
  apply lucas_of_factor_list (6 : ZMod 23018253743265337841) (l := [2, 2, 2, 2, 5, 37, 163, 47708202916733])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_9 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_11 : Nat.Prime 1179608807520876004245563789 := by
  apply lucas_of_factor_list (2 : ZMod 1179608807520876004245563789) (l := [2, 2, 11, 23, 79, 641, 23018253743265337841])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_10 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_12 : Nat.Prime 4549 := by
  apply lucas_of_factor_list (6 : ZMod 4549) (l := [2, 2, 3, 379])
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

private theorem cert_13 : Nat.Prime 87187 := by
  apply lucas_of_factor_list (3 : ZMod 87187) (l := [2, 3, 11, 1321])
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

private theorem cert_14 : Nat.Prime 10288067 := by
  apply lucas_of_factor_list (2 : ZMod 10288067) (l := [2, 59, 87187])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact cert_13 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_15 : Nat.Prime 160338227898559 := by
  apply lucas_of_factor_list (6 : ZMod 160338227898559) (l := [2, 3, 571, 4549, 10288067])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_12 | exact cert_14 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_16 : Nat.Prime 353917 := by
  apply lucas_of_factor_list (14 : ZMod 353917) (l := [2, 2, 3, 3, 3, 29, 113])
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

private theorem cert_17 : Nat.Prime 53831 := by
  apply lucas_of_factor_list (7 : ZMod 53831) (l := [2, 5, 7, 769])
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

private theorem cert_18 : Nat.Prime 430649 := by
  apply lucas_of_factor_list (3 : ZMod 430649) (l := [2, 2, 2, 53831])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact cert_17 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_19 : Nat.Prime 175580930457217 := by
  apply lucas_of_factor_list (5 : ZMod 175580930457217) (l := [2, 2, 2, 2, 2, 2, 2, 3, 3, 353917, 430649])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_16 | exact cert_18 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_20 : Nat.Prime 36510256833691926801966043119855247 := by
  apply lucas_of_factor_list (3 : ZMod 36510256833691926801966043119855247) (l := [2, 3, 3, 109, 661, 160338227898559, 175580930457217])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_15 | exact cert_19 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem cert_21 : Nat.Prime 4507946071175623590328947228640986804625636988506144222618766404474679 := by
  apply lucas_of_factor_list (7 : ZMod 4507946071175623590328947228640986804625636988506144222618766404474679) (l := [2, 53, 103, 9587, 1179608807520876004245563789, 36510256833691926801966043119855247])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact cert_5 | exact cert_11 | exact cert_20 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor116 : ∀ m q : ℕ, (m = 116) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 := by
  intro m q hm hq h5 hne hmod
  rcases hm with rfl
  have hdesc := A005809JacobsthalDescent q 116 hq h5
  rw [mul_comm q 116] at hdesc
  have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (116 * q)) (116 * q)) 3 :=
    Nat.ModEq.of_dvd ⟨116 ^ 3, by ring⟩ hmod
  have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 116) 116) 3 :=
    hdesc.symm.trans hmodq
  have hc0 : Nat.choose 348 0 = 1 := Nat.choose_zero_right 348
  have hc1 : Nat.choose 348 1 = 348 := by
    have h := Nat.choose_succ_right_eq 348 0
    rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl,
      show ((348 - 0 : ℕ) = 348) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc2 : Nat.choose 348 2 = 60378 := by
    have h := Nat.choose_succ_right_eq 348 1
    rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl,
      show ((348 - 1 : ℕ) = 347) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc3 : Nat.choose 348 3 = 6963596 := by
    have h := Nat.choose_succ_right_eq 348 2
    rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl,
      show ((348 - 2 : ℕ) = 346) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc4 : Nat.choose 348 4 = 600610155 := by
    have h := Nat.choose_succ_right_eq 348 3
    rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl,
      show ((348 - 3 : ℕ) = 345) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc5 : Nat.choose 348 5 = 41321978664 := by
    have h := Nat.choose_succ_right_eq 348 4
    rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl,
      show ((348 - 4 : ℕ) = 344) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc6 : Nat.choose 348 6 = 2362239780292 := by
    have h := Nat.choose_succ_right_eq 348 5
    rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl,
      show ((348 - 5 : ℕ) = 343) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc7 : Nat.choose 348 7 = 115412286408552 := by
    have h := Nat.choose_succ_right_eq 348 6
    rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl,
      show ((348 - 6 : ℕ) = 342) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc8 : Nat.choose 348 8 = 4919448708164529 := by
    have h := Nat.choose_succ_right_eq 348 7
    rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl,
      show ((348 - 7 : ℕ) = 341) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc9 : Nat.choose 348 9 = 185845840086215540 := by
    have h := Nat.choose_succ_right_eq 348 8
    rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl,
      show ((348 - 8 : ℕ) = 340) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc10 : Nat.choose 348 10 = 6300173978922706806 := by
    have h := Nat.choose_succ_right_eq 348 9
    rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl,
      show ((348 - 9 : ℕ) = 339) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc11 : Nat.choose 348 11 = 193587164079624990948 := by
    have h := Nat.choose_succ_right_eq 348 10
    rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl,
      show ((348 - 10 : ℕ) = 338) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc12 : Nat.choose 348 12 = 5436572857902801829123 := by
    have h := Nat.choose_succ_right_eq 348 11
    rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl,
      show ((348 - 11 : ℕ) = 337) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc13 : Nat.choose 348 13 = 140514498481180108814256 := by
    have h := Nat.choose_succ_right_eq 348 12
    rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl,
      show ((348 - 12 : ℕ) = 336) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc14 : Nat.choose 348 14 = 3362311213656809746626840 := by
    have h := Nat.choose_succ_right_eq 348 13
    rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl,
      show ((348 - 13 : ℕ) = 335) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc15 : Nat.choose 348 15 = 74867463024091630358224304 := by
    have h := Nat.choose_succ_right_eq 348 14
    rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl,
      show ((348 - 14 : ℕ) = 334) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc16 : Nat.choose 348 16 = 1558179074188907056830543327 := by
    have h := Nat.choose_succ_right_eq 348 15
    rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl,
      show ((348 - 15 : ℕ) = 333) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc17 : Nat.choose 348 17 = 30430320742983361345161199092 := by
    have h := Nat.choose_succ_right_eq 348 16
    rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl,
      show ((348 - 16 : ℕ) = 332) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc18 : Nat.choose 348 18 = 559579786995971811402686494414 := by
    have h := Nat.choose_succ_right_eq 348 17
    rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl,
      show ((348 - 17 : ℕ) = 331) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc19 : Nat.choose 348 19 = 9719017353087931461204554902980 := by
    have h := Nat.choose_succ_right_eq 348 18
    rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl,
      show ((348 - 18 : ℕ) = 330) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc20 : Nat.choose 348 20 = 159877835458296472536814928154021 := by
    have h := Nat.choose_succ_right_eq 348 19
    rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl,
      show ((348 - 19 : ℕ) = 329) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc21 : Nat.choose 348 21 = 2497139525253392523432156973072328 := by
    have h := Nat.choose_succ_right_eq 348 20
    rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl,
      show ((348 - 20 : ℕ) = 328) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc22 : Nat.choose 348 22 = 37116573852629970689196151372484148 := by
    have h := Nat.choose_succ_right_eq 348 21
    rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl,
      show ((348 - 21 : ℕ) = 327) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc23 : Nat.choose 348 23 = 526087090259016106290345449888253576 := by
    have h := Nat.choose_succ_right_eq 348 22
    rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl,
      show ((348 - 22 : ℕ) = 326) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc24 : Nat.choose 348 24 = 7124096013924176439348427967236767175 := by
    have h := Nat.choose_succ_right_eq 348 23
    rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl,
      show ((348 - 23 : ℕ) = 325) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc25 : Nat.choose 348 25 = 92328284340457326653955626455388502588 := by
    have h := Nat.choose_succ_right_eq 348 24
    rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl,
      show ((348 - 24 : ℕ) = 324) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc26 : Nat.choose 348 26 = 1147001378537219865739525667118864859074 := by
    have h := Nat.choose_succ_right_eq 348 25
    rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl,
      show ((348 - 25 : ℕ) = 323) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc27 : Nat.choose 348 27 = 13679053477369807287708417215269425356364 := by
    have h := Nat.choose_succ_right_eq 348 26
    rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl,
      show ((348 - 26 : ℕ) = 322) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc28 : Nat.choose 348 28 = 156820577365561004976942925932195912121173 := by
    have h := Nat.choose_succ_right_eq 348 27
    rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl,
      show ((348 - 27 : ℕ) = 321) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc29 : Nat.choose 348 29 = 1730433957137224882504197803389747995819840 := by
    have h := Nat.choose_succ_right_eq 348 28
    rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl,
      show ((348 - 28 : ℕ) = 320) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc30 : Nat.choose 348 30 = 18400281077559157917294636642710987022217632 := by
    have h := Nat.choose_succ_right_eq 348 29
    rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl,
      show ((348 - 29 : ℕ) = 319) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc31 : Nat.choose 348 31 = 188751270408510071538699821044583673324684096 := by
    have h := Nat.choose_succ_right_eq 348 30
    rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl,
      show ((348 - 30 : ℕ) = 318) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc32 : Nat.choose 348 32 = 1869817272484302896180245102222907013872651826 := by
    have h := Nat.choose_succ_right_eq 348 31
    rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl,
      show ((348 - 31 : ℕ) = 317) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc33 : Nat.choose 348 33 = 17904916912273930763422953100073897466174484152 := by
    have h := Nat.choose_succ_right_eq 348 32
    rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl,
      show ((348 - 32 : ℕ) = 316) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc34 : Nat.choose 348 34 = 165883789040184946778771477250684638289557720820 := by
    have h := Nat.choose_succ_right_eq 348 33
    rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl,
      show ((348 - 33 : ℕ) = 315) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc35 : Nat.choose 348 35 = 1488214564531944951100978395906142183512032123928 := by
    have h := Nat.choose_succ_right_eq 348 34
    rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl,
      show ((348 - 34 : ℕ) = 314) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc36 : Nat.choose 348 36 = 12939198852736076935961284386628402873312945966374 := by
    have h := Nat.choose_succ_right_eq 348 35
    rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl,
      show ((348 - 35 : ℕ) = 313) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc37 : Nat.choose 348 37 = 109108920055504216324862722395353018823611868689424 := by
    have h := Nat.choose_succ_right_eq 348 36
    rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl,
      show ((348 - 36 : ℕ) = 312) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc38 : Nat.choose 348 38 = 892970372033205559921902806972494443530086609537128 := by
    have h := Nat.choose_succ_right_eq 348 37
    rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl,
      show ((348 - 37 : ℕ) = 311) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc39 : Nat.choose 348 39 = 7097969623853685219892047952858289166521201255295120 := by
    have h := Nat.choose_succ_right_eq 348 38
    rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl,
      show ((348 - 38 : ℕ) = 310) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc40 : Nat.choose 348 40 = 54831815344269718323666070435830283811376279697154802 := by
    have h := Nat.choose_succ_right_eq 348 39
    rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl,
      show ((348 - 39 : ℕ) = 309) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc41 : Nat.choose 348 41 = 411907295756953005943637797420383595461070588944479976 := by
    have h := Nat.choose_succ_right_eq 348 40
    rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl,
      show ((348 - 40 : ℕ) = 308) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc42 : Nat.choose 348 42 = 3010846185652013638683257233525184852536873114427508396 := by
    have h := Nat.choose_succ_right_eq 348 41
    rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl,
      show ((348 - 41 : ℕ) = 307) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc43 : Nat.choose 348 43 = 21426021693244562172955272406016431741308911000344594632 := by
    have h := Nat.choose_succ_right_eq 348 42
    rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl,
      show ((348 - 42 : ℕ) = 306) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc44 : Nat.choose 348 44 = 148521286737263442335258138268977538206800405797843212790 := by
    have h := Nat.choose_succ_right_eq 348 43
    rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl,
      show ((348 - 43 : ℕ) = 305) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc45 : Nat.choose 348 45 = 1003343803736179699331521645194870480330384963612096370848 := by
    have h := Nat.choose_succ_right_eq 348 44
    rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl,
      show ((348 - 44 : ℕ) = 304) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc46 : Nat.choose 348 46 = 6608982011566574976031544749870559903045796608140547834064 := by
    have h := Nat.choose_succ_right_eq 348 45
    rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl,
      show ((348 - 45 : ℕ) = 303) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc47 : Nat.choose 348 47 = 42466224840278843463011202435338491291911288843796711614624 := by
    have h := Nat.choose_succ_right_eq 348 46
    rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl,
      show ((348 - 46 : ℕ) = 302) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc48 : Nat.choose 348 48 = 266298618269248580882632748604935122476360373791308545750038 := by
    have h := Nat.choose_succ_right_eq 348 47
    rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl,
      show ((348 - 47 : ℕ) = 301) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc49 : Nat.choose 348 49 = 1630399703689277025812037236356745647814451268110052320918600 := by
    have h := Nat.choose_succ_right_eq 348 48
    rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl,
      show ((348 - 48 : ℕ) = 300) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc50 : Nat.choose 348 50 = 9749790228061876614355982673413338973930418583298112879093228 := by
    have h := Nat.choose_succ_right_eq 348 49
    rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl,
      show ((348 - 49 : ℕ) = 299) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc51 : Nat.choose 348 51 = 56969362509067435903491820327003431651593426231820345842544744 := by
    have h := Nat.choose_succ_right_eq 348 50
    rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl,
      show ((348 - 50 : ℕ) = 298) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc52 : Nat.choose 348 52 = 325382705099865931987251358406154215394677838285589282985303634 := by
    have h := Nat.choose_succ_right_eq 348 51
    rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl,
      show ((348 - 51 : ℕ) = 297) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc53 : Nat.choose 348 53 = 1817231711501138035249554756381540523713672455330838259691507088 := by
    have h := Nat.choose_succ_right_eq 348 52
    rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl,
      show ((348 - 52 : ℕ) = 296) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc54 : Nat.choose 348 54 = 9927469535052513340715160243195452861028395820788838640907307240 := by
    have h := Nat.choose_succ_right_eq 348 53
    rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl,
      show ((348 - 53 : ℕ) = 295) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc55 : Nat.choose 348 55 = 53066837151007980403095583845444784384406334023853064735031787792 := by
    have h := Nat.choose_succ_right_eq 348 54
    rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl,
      show ((348 - 54 : ℕ) = 294) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc56 : Nat.choose 348 56 = 277653272950809611751910822619916461154125997660516927988648461126 := by
    have h := Nat.choose_succ_right_eq 348 55
    rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl,
      show ((348 - 55 : ℕ) = 293) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc57 : Nat.choose 348 57 = 1422364135116428186518560705351150993982540198541595490748865800856 := by
    have h := Nat.choose_succ_right_eq 348 56
    rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl,
      show ((348 - 56 : ℕ) = 292) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc58 : Nat.choose 348 58 = 7136344195153113832360364918227326538774468927165591169102068069812 := by
    have h := Nat.choose_succ_right_eq 348 57
    rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl,
      show ((348 - 57 : ℕ) = 291) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc59 : Nat.choose 348 59 = 35076946043972932396347556377727537224484677777593583712535588817720 := by
    have h := Nat.choose_succ_right_eq 348 58
    rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl,
      show ((348 - 58 : ℕ) = 290) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc60 : Nat.choose 348 60 = 168953956778469624375740729886054304297934531295409094882046419472018 := by
    have h := Nat.choose_succ_right_eq 348 59
    rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl,
      show ((348 - 59 : ℕ) = 289) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc61 : Nat.choose 348 61 = 797684254954086095413333282084977698980412213329144579115235554228544 := by
    have h := Nat.choose_succ_right_eq 348 60
    rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl,
      show ((348 - 60 : ℕ) = 288) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc62 : Nat.choose 348 62 = 3692506147932624344897204063844977413022230729442975713001171033283744 := by
    have h := Nat.choose_succ_right_eq 348 61
    rw [hc61, show ((61 + 1 : ℕ) = 62) from rfl,
      show ((348 - 61 : ℕ) = 287) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc63 : Nat.choose 348 63 = 16762805687440167660961910512058151430545364898741127839973570087605568 := by
    have h := Nat.choose_succ_right_eq 348 62
    rw [hc62, show ((62 + 1 : ℕ) = 63) from rfl,
      show ((348 - 62 : ℕ) = 286) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc64 : Nat.choose 348 64 = 74646869076881996615221007749008955589147328064706584912382304296368545 := by
    have h := Nat.choose_succ_right_eq 348 63
    rw [hc63, show ((63 + 1 : ℕ) = 64) from rfl,
      show ((348 - 63 : ℕ) = 285) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc65 : Nat.choose 348 65 = 326149397197453646749581018472592975189505248775025694078716529541056412 := by
    have h := Nat.choose_succ_right_eq 348 64
    rw [hc64, show ((64 + 1 : ℕ) = 65) from rfl,
      show ((348 - 64 : ℕ) = 284) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc66 : Nat.choose 348 66 = 1398489081922414879244415579208239575433787657626246536731466331213923706 := by
    have h := Nat.choose_succ_right_eq 348 65
    rw [hc65, show ((65 + 1 : ℕ) = 66) from rfl,
      show ((348 - 65 : ℕ) = 283) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc67 : Nat.choose 348 67 = 5886177926897328297715301393085426272721315215680619751616022468691440076 := by
    have h := Nat.choose_succ_right_eq 348 66
    rw [hc66, show ((66 + 1 : ℕ) = 67) from rfl,
      show ((348 - 66 : ℕ) = 282) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc68 : Nat.choose 348 68 = 24323764668502194877323524874367717391686611405974325738295622260327862667 := by
    have h := Nat.choose_succ_right_eq 348 67
    rw [hc67, show ((67 + 1 : ℕ) = 68) from rfl,
      show ((348 - 67 : ℕ) = 281) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc69 : Nat.choose 348 69 = 98705131988124848777544738620622621299597843386562481256851800476692776040 := by
    have h := Nat.choose_succ_right_eq 348 68
    rw [hc68, show ((68 + 1 : ℕ) = 69) from rfl,
      show ((348 - 68 : ℕ) = 280) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc70 : Nat.choose 348 70 = 393410454638383325841928315359338733465539975783584746723737890471389778788 := by
    have h := Nat.choose_succ_right_eq 348 69
    rw [hc69, show ((69 + 1 : ℕ) = 70) from rfl,
      show ((348 - 69 : ℕ) = 279) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc71 : Nat.choose 348 71 = 1540395864640430487099381291125298139484790327716007881538015965507695190184 := by
    have h := Nat.choose_succ_right_eq 348 70
    rw [hc70, show ((70 + 1 : ℕ) = 71) from rfl,
      show ((348 - 70 : ℕ) = 278) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc72 : Nat.choose 348 72 = 5926245201463878401757341911690383119962318344129641433139311422855993995569 := by
    have h := Nat.choose_succ_right_eq 348 71
    rw [hc71, show ((71 + 1 : ℕ) = 72) from rfl,
      show ((348 - 71 : ℕ) = 277) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc73 : Nat.choose 348 73 = 22406077748000416971027758460637612891912326890133986788307533598743210175028 := by
    have h := Nat.choose_succ_right_eq 348 72
    rw [hc72, show ((72 + 1 : ℕ) = 73) from rfl,
      show ((348 - 72 : ℕ) = 276) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc74 : Nat.choose 348 74 = 83265829468920468473413967252369507368593106686308734686277996481815983758550 := by
    have h := Nat.choose_succ_right_eq 348 73
    rw [hc73, show ((73 + 1 : ℕ) = 74) from rfl,
      show ((348 - 73 : ℕ) = 275) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc75 : Nat.choose 348 75 = 304197830326456111489539027028656600253260149760647910720535613813567727331236 := by
    have h := Nat.choose_succ_right_eq 348 74
    rw [hc74, show ((74 + 1 : ℕ) = 75) from rfl,
      show ((348 - 74 : ℕ) = 274) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc76 : Nat.choose 348 76 = 1092710627356875242587423083931884893015000274798116837193502928567157757387203 := by
    have h := Nat.choose_succ_right_eq 348 75
    rw [hc75, show ((75 + 1 : ℕ) = 76) from rfl,
      show ((348 - 75 : ℕ) = 273) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc77 : Nat.choose 348 77 = 3859964813520390467321806218564580401299741230455685450865360994419050779341808 := by
    have h := Nat.choose_succ_right_eq 348 76
    rw [hc76, show ((76 + 1 : ℕ) = 77) from rfl,
      show ((348 - 76 : ℕ) = 272) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc78 : Nat.choose 348 78 = 13410903390564433546720634426038478060926024018634496886980933711379009758995256 := by
    have h := Nat.choose_succ_right_eq 348 77
    rw [hc77, show ((77 + 1 : ℕ) = 78) from rfl,
      show ((348 - 77 : ℕ) = 271) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc79 : Nat.choose 348 79 = 45834733106992367817905965759878342739873752975079926069428507621168767530743280 := by
    have h := Nat.choose_succ_right_eq 348 78
    rw [hc78, show ((78 + 1 : ℕ) = 79) from rfl,
      show ((348 - 78 : ℕ) = 270) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc80 : Nat.choose 348 80 = 154119290072261836787708809867590927462825494378706251408453356876179980822124279 := by
    have h := Nat.choose_succ_right_eq 348 79
    rw [hc79, show ((79 + 1 : ℕ) = 80) from rfl,
      show ((348 - 79 : ℕ) = 269) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc81 : Nat.choose 348 81 = 509925552337853978507481000549560105679472006092509572561302464726126356300361812 := by
    have h := Nat.choose_succ_right_eq 348 80
    rw [hc80, show ((80 + 1 : ℕ) = 81) from rfl,
      show ((348 - 80 : ℕ) = 268) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc82 : Nat.choose 348 82 = 1660367347246426978798749111545518880688036897886586047242289732705801672343861022 := by
    have h := Nat.choose_succ_right_eq 348 81
    rw [hc81, show ((81 + 1 : ℕ) = 82) from rfl,
      show ((348 - 81 : ℕ) = 267) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc83 : Nat.choose 348 83 = 5321177281536741883861051369531421954976118251058215524896976733731846323415265444 := by
    have h := Nat.choose_succ_right_eq 348 82
    rw [hc82, show ((82 + 1 : ℕ) = 83) from rfl,
      show ((348 - 82 : ℕ) = 266) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc84 : Nat.choose 348 84 = 16787047376276626181228316820545557357960373053933656120210700409987372329821968365 := by
    have h := Nat.choose_succ_right_eq 348 83
    rw [hc83, show ((83 + 1 : ℕ) = 84) from rfl,
      show ((348 - 83 : ℕ) = 265) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc85 : Nat.choose 348 85 = 52138594203965050727579713419106201676488688073393943714536763626313721118505878216 := by
    have h := Nat.choose_succ_right_eq 348 84
    rw [hc84, show ((84 + 1 : ℕ) = 85) from rfl,
      show ((348 - 84 : ℕ) = 264) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc86 : Nat.choose 348 86 = 159447096228404748155272844525871291173447964689565199964222893415354751792640069428 := by
    have h := Nat.choose_succ_right_eq 348 85
    rw [hc85, show ((85 + 1 : ℕ) = 86) from rfl,
      show ((348 - 85 : ℕ) = 263) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc87 : Nat.choose 348 87 = 480174013929218896743465347882508945832682376421449222880763196262332700800824117128 := by
    have h := Nat.choose_succ_right_eq 348 86
    rw [hc86, show ((86 + 1 : ℕ) = 87) from rfl,
      show ((348 - 86 : ℕ) = 262) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc88 : Nat.choose 348 88 = 1424152473130978773295959724969714032526478411886343717862263570732600396693353347391 := by
    have h := Nat.choose_succ_right_eq 348 87
    rw [hc87, show ((87 + 1 : ℕ) = 88) from rfl,
      show ((348 - 87 : ℕ) = 261) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc89 : Nat.choose 348 89 = 4160445427124207652325275601035119645582970641465723220721219420117709024047998542940 := by
    have h := Nat.choose_succ_right_eq 348 88
    rw [hc88, show ((88 + 1 : ℕ) = 89) from rfl,
      show ((348 - 88 : ℕ) = 260) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc90 : Nat.choose 348 90 = 11972837395835219799469404229645510980066548845995803490742175886783184858093684695794 := by
    have h := Nat.choose_succ_right_eq 348 89
    rw [hc89, show ((89 + 1 : ℕ) = 90) from rfl,
      show ((348 - 89 : ℕ) = 259) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc91 : Nat.choose 348 91 = 33944967561818535255638530673060899262166698926010080226499795371319359268001875291372 := by
    have h := Nat.choose_succ_right_eq 348 90
    rw [hc90, show ((90 + 1 : ℕ) = 91) from rfl,
      show ((348 - 90 : ℕ) = 258) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc92 : Nat.choose 348 92 = 94824528949862647398903286771485338156270017652006419763157037069881253607353064672637 := by
    have h := Nat.choose_succ_right_eq 348 91
    rw [hc91, show ((91 + 1 : ℕ) = 92) from rfl,
      show ((348 - 91 : ℕ) = 257) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc93 : Nat.choose 348 93 = 261022359259836964883002595844088672774248650741006918917937650428920440037444995227904 := by
    have h := Nat.choose_succ_right_eq 348 92
    rw [hc92, show ((92 + 1 : ℕ) = 93) from rfl,
      show ((348 - 92 : ℕ) = 256) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc94 : Nat.choose 348 94 = 708092570332536447288996403619602250610993680201667705575256392121007576697324189182080 := by
    have h := Nat.choose_succ_right_eq 348 93
    rw [hc93, show ((93 + 1 : ℕ) = 94) from rfl,
      show ((348 - 93 : ℕ) = 255) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc95 : Nat.choose 348 95 = 1893215924889097448541106173888199701633604155486564181222264458934062362959161516339456 := by
    have h := Nat.choose_succ_right_eq 348 94
    rw [hc94, show ((94 + 1 : ℕ) = 95) from rfl,
      show ((348 - 94 : ℕ) = 254) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc96 : Nat.choose 348 96 = 4989412802051475567509373562434526297013560951438549352596176126149143519048623579519608 := by
    have h := Nat.choose_succ_right_eq 348 95
    rw [hc95, show ((95 + 1 : ℕ) = 96) from rfl,
      show ((348 - 95 : ℕ) = 253) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc97 : Nat.choose 348 97 = 12962185836257441680539815852922686874715642884149633369631302925665816152579929299370528 := by
    have h := Nat.choose_succ_right_eq 348 96
    rw [hc96, show ((96 + 1 : ℕ) = 97) from rfl,
      show ((348 - 96 : ℕ) = 252) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc98 : Nat.choose 348 98 = 33199067805108345528729528357995861281159452693077122201810786064715508717322063817775536 := by
    have h := Nat.choose_succ_right_eq 348 97
    rw [hc97, show ((97 + 1 : ℕ) = 98) from rfl,
      show ((348 - 97 : ℕ) = 251) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc99 : Nat.choose 348 99 = 83836029810879660426084667570696619396867304780497783337906025415948254336671878327716000 := by
    have h := Nat.choose_succ_right_eq 348 98
    rw [hc98, show ((98 + 1 : ℕ) = 99) from rfl,
      show ((348 - 98 : ℕ) = 250) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc100 : Nat.choose 348 100 = 208751714229090354460950822251034582298199588903439480511386003285711153298312977036012840 := by
    have h := Nat.choose_succ_right_eq 348 99
    rw [hc99, show ((99 + 1 : ℕ) = 100) from rfl,
      show ((348 - 99 : ℕ) = 249) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc101 : Nat.choose 348 101 = 512578466621924830755602018992639370395579188594584070958650780345112534831501171335952320 := by
    have h := Nat.choose_succ_right_eq 348 100
    rw [hc100, show ((100 + 1 : ℕ) = 101) from rfl,
      show ((348 - 100 : ℕ) = 248) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc102 : Nat.choose 348 102 = 1241243933878582678398369595011587494977529995910414367909673948482772510817458718823335520 := by
    have h := Nat.choose_succ_right_eq 348 101
    rw [hc101, show ((101 + 1 : ℕ) = 102) from rfl,
      show ((348 - 101 : ℕ) = 247) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc103 : Nat.choose 348 103 = 2964524346933313969766979809445150716159926009650115868988153313852058618068881988646024640 := by
    have h := Nat.choose_succ_right_eq 348 102
    rw [hc102, show ((102 + 1 : ℕ) = 103) from rfl,
      show ((348 - 102 : ℕ) = 246) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc104 : Nat.choose 348 104 = 6983735240371749255701058204942903129415210311194984499058630402824561167566116223252654200 := by
    have h := Nat.choose_succ_right_eq 348 103
    rw [hc103, show ((103 + 1 : ℕ) = 104) from rfl,
      show ((348 - 103 : ℕ) = 245) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc105 : Nat.choose 348 105 = 16228870463340064937057697161962555843593441104110249693050531602754218332248879604510929760 := by
    have h := Nat.choose_succ_right_eq 348 104
    rw [hc104, show ((104 + 1 : ℕ) = 105) from rfl,
      show ((348 - 104 : ℕ) = 244) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc106 : Nat.choose 348 106 = 37203920024449394148160569909027368584841567814139534673691313013861085422042242866944867280 := by
    have h := Nat.choose_succ_right_eq 348 105
    rw [hc105, show ((105 + 1 : ℕ) = 106) from rfl,
      show ((348 - 105 : ℕ) = 243) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc107 : Nat.choose 348 107 = 84143445288941620409858485214809562593753826271231470944236427564059651141441334334585587680 := by
    have h := Nat.choose_succ_right_eq 348 106
    rw [hc106, show ((106 + 1 : ℕ) = 107) from rfl,
      show ((348 - 106 : ℕ) = 242) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc108 : Nat.choose 348 108 = 187764539950323430729406434599713931343469186401544300903342398545725703010068162728103024360 := by
    have h := Nat.choose_succ_right_eq 348 107
    rw [hc107, show ((107 + 1 : ℕ) = 108) from rfl,
      show ((348 - 107 : ℕ) = 241) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc109 : Nat.choose 348 109 = 413426509982363517202362791779186637820482612260281029511946565605267602957948248208667209600 := by
    have h := Nat.choose_succ_right_eq 348 108
    rw [hc108, show ((108 + 1 : ℕ) = 109) from rfl,
      show ((348 - 108 : ℕ) = 240) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc110 : Nat.choose 348 110 = 898263053507135278285133702138414603991775857547337873212320265269626882790451193835195119040 := by
    have h := Nat.choose_succ_right_eq 348 109
    rw [hc109, show ((109 + 1 : ℕ) = 110) from rfl,
      show ((348 - 109 : ℕ) = 239) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc111 : Nat.choose 348 111 = 1926005466078362128214971361341825907658041928795192917338128136343884667604751208403391336320 := by
    have h := Nat.choose_succ_right_eq 348 110
    rw [hc110, show ((110 + 1 : ℕ) = 111) from rfl,
      show ((348 - 110 : ℕ) = 238) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc112 : Nat.choose 348 112 = 4075565138040819860597751898553685179597820867182685012581574717084827376985053896353604881320 := by
    have h := Nat.choose_succ_right_eq 348 111
    rw [hc111, show ((111 + 1 : ℕ) = 112) from rfl,
      show ((348 - 111 : ℕ) = 237) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc113 : Nat.choose 348 113 = 8511799757324190151336897770430705330841466589868262504152669320637338592641351500349121699040 := by
    have h := Nat.choose_succ_right_eq 348 112
    rw [hc112, show ((112 + 1 : ℕ) = 113) from rfl,
      show ((348 - 112 : ℕ) = 236) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc114 : Nat.choose 348 114 = 17546253885712146364597991017993120638138110952798611302419976231138373414655417566509154379600 := by
    have h := Nat.choose_succ_right_eq 348 113
    rw [hc113, show ((113 + 1 : ℕ) = 114) from rfl,
      show ((348 - 113 : ℕ) = 235) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc115 : Nat.choose 348 115 = 35702812254405584776660259984438175907167982286564130824054560331185907643733632265766453259360 := by
    have h := Nat.choose_succ_right_eq 348 114
    rw [hc114, show ((114 + 1 : ℕ) = 115) from rfl,
      show ((348 - 114 : ℕ) = 234) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hc116 : Nat.choose 348 116 = 71713407373073286663464142899776680916983964420426228293144073768675142077499451016582617322680 := by
    have h := Nat.choose_succ_right_eq 348 115
    rw [hc115, show ((115 + 1 : ℕ) = 116) from rfl,
      show ((348 - 115 : ℕ) = 233) from rfl] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))
  have hchoose : Nat.choose 348 116 - 3 = 15908222112863742726050163 * 4507946071175623590328947228640986804625636988506144222618766404474679 := by
    rw [hc116]
  have hdvd : q ^ 3 ∣ 15908222112863742726050163 * 4507946071175623590328947228640986804625636988506144222618766404474679 := by
    have hle : 3 ≤ Nat.choose 348 116 := by
      rw [hc116]
      norm_num
    have hdvd0 : q ^ 3 ∣ Nat.choose 348 116 - 3 :=
      (Nat.modEq_iff_dvd' hle).mp hC.symm
    rw [hchoose] at hdvd0
    exact hdvd0
  have hqdvd : q ∣ 15908222112863742726050163 * 4507946071175623590328947228640986804625636988506144222618766404474679 :=
    dvd_trans (dvd_pow_self q (by norm_num)) hdvd
  have hmem : q ∈ [3, 2579, 1178521, 1744663693898819, 4507946071175623590328947228640986804625636988506144222618766404474679] := by
    apply prime_mem_of_dvd_prod hq
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact cert_0 | exact cert_3 | exact cert_21 | norm_num
    · convert hqdvd using 2
      norm_num [List.prod_cons, List.prod_nil]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · omega
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · exact cube_not_dvd_small_mul (by norm_num) (by norm_num) (by norm_num) hdvd

end Conjectures.Oeis
