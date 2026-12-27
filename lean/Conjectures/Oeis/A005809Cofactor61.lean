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

private theorem prime_162907 : Nat.Prime 162907 := by
  apply prime_of_factor_list (2 : ZMod 162907) (l := [2, 3, 19, 1429])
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

private theorem prime_87643967 : Nat.Prime 87643967 := by
  apply prime_of_factor_list (5 : ZMod 87643967) (l := [2, 269, 162907])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first | exact prime_162907 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_17977 : Nat.Prime 17977 := by
  apply prime_of_factor_list (5 : ZMod 17977) (l := [2, 2, 2, 3, 7, 107])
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

private theorem prime_12119 : Nat.Prime 12119 := by
  apply prime_of_factor_list (7 : ZMod 12119) (l := [2, 73, 83])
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

private theorem prime_96953 : Nat.Prime 96953 := by
  apply prime_of_factor_list (3 : ZMod 96953) (l := [2, 2, 2, 12119])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first | exact prime_12119 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_257747098946443 : Nat.Prime 257747098946443 := by
  apply prime_of_factor_list (5 : ZMod 257747098946443) (l := [2, 3, 7, 7, 503, 17977, 96953])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_17977 | exact prime_96953 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_19069 : Nat.Prime 19069 := by
  apply prime_of_factor_list (2 : ZMod 19069) (l := [2, 2, 3, 7, 227])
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

private theorem prime_211891 : Nat.Prime 211891 := by
  apply prime_of_factor_list (7 : ZMod 211891) (l := [2, 3, 5, 7, 1009])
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

private theorem prime_600203398114758127 : Nat.Prime 600203398114758127 := by
  apply prime_of_factor_list (5 : ZMod 600203398114758127) (l := [2, 3, 13, 23, 31, 2671, 19069, 211891])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_19069 | exact prime_211891 | norm_num
  · norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem A005809Cofactor61 : ∀ n : ℕ, (∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ≠ 61 ∧ n = 61 * q) → ¬ Nat.ModEq (n ^ 3) (Nat.choose (3 * n) n) 3 := by
  intro n hn hmod
  obtain ⟨q, hq, h5, hne, rfl⟩ := hn
  have hdesc := A005809JacobsthalDescent q 61 hq h5
  rw [mul_comm q 61] at hdesc
  have hmodq : Nat.ModEq (q ^ 3) (Nat.choose (3 * (61 * q)) (61 * q)) 3 :=
    Nat.ModEq.of_dvd ⟨61 ^ 3, by ring⟩ hmod
  have hC : Nat.ModEq (q ^ 3) (Nat.choose (3 * 61) 61) 3 :=
    hdesc.symm.trans hmodq
  have hc0 : Nat.choose 183 0 = 1 := Nat.choose_zero_right 183
  have hc1 : Nat.choose 183 1 = 183 := by
    have h := Nat.choose_succ_right_eq 183 0
    rw [hc0, show ((0 + 1 : ℕ) = 1) from rfl, show ((183 - 0 : ℕ) = 183) from rfl] at h
    have hmul : Nat.choose 183 1 * 1 = 183 * 1 :=
      h.trans (by norm_num : 1 * 183 = 183 * 1)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc2 : Nat.choose 183 2 = 16653 := by
    have h := Nat.choose_succ_right_eq 183 1
    rw [hc1, show ((1 + 1 : ℕ) = 2) from rfl, show ((183 - 1 : ℕ) = 182) from rfl] at h
    have hmul : Nat.choose 183 2 * 2 = 16653 * 2 :=
      h.trans (by norm_num : 183 * 182 = 16653 * 2)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc3 : Nat.choose 183 3 = 1004731 := by
    have h := Nat.choose_succ_right_eq 183 2
    rw [hc2, show ((2 + 1 : ℕ) = 3) from rfl, show ((183 - 2 : ℕ) = 181) from rfl] at h
    have hmul : Nat.choose 183 3 * 3 = 1004731 * 3 :=
      h.trans (by norm_num : 16653 * 181 = 1004731 * 3)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc4 : Nat.choose 183 4 = 45212895 := by
    have h := Nat.choose_succ_right_eq 183 3
    rw [hc3, show ((3 + 1 : ℕ) = 4) from rfl, show ((183 - 3 : ℕ) = 180) from rfl] at h
    have hmul : Nat.choose 183 4 * 4 = 45212895 * 4 :=
      h.trans (by norm_num : 1004731 * 180 = 45212895 * 4)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc5 : Nat.choose 183 5 = 1618621641 := by
    have h := Nat.choose_succ_right_eq 183 4
    rw [hc4, show ((4 + 1 : ℕ) = 5) from rfl, show ((183 - 4 : ℕ) = 179) from rfl] at h
    have hmul : Nat.choose 183 5 * 5 = 1618621641 * 5 :=
      h.trans (by norm_num : 45212895 * 179 = 1618621641 * 5)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc6 : Nat.choose 183 6 = 48019108683 := by
    have h := Nat.choose_succ_right_eq 183 5
    rw [hc5, show ((5 + 1 : ℕ) = 6) from rfl, show ((183 - 5 : ℕ) = 178) from rfl] at h
    have hmul : Nat.choose 183 6 * 6 = 48019108683 * 6 :=
      h.trans (by norm_num : 1618621641 * 178 = 48019108683 * 6)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc7 : Nat.choose 183 7 = 1214197462413 := by
    have h := Nat.choose_succ_right_eq 183 6
    rw [hc6, show ((6 + 1 : ℕ) = 7) from rfl, show ((183 - 6 : ℕ) = 177) from rfl] at h
    have hmul : Nat.choose 183 7 * 7 = 1214197462413 * 7 :=
      h.trans (by norm_num : 48019108683 * 177 = 1214197462413 * 7)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc8 : Nat.choose 183 8 = 26712344173086 := by
    have h := Nat.choose_succ_right_eq 183 7
    rw [hc7, show ((7 + 1 : ℕ) = 8) from rfl, show ((183 - 7 : ℕ) = 176) from rfl] at h
    have hmul : Nat.choose 183 8 * 8 = 26712344173086 * 8 :=
      h.trans (by norm_num : 1214197462413 * 176 = 26712344173086 * 8)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc9 : Nat.choose 183 9 = 519406692254450 := by
    have h := Nat.choose_succ_right_eq 183 8
    rw [hc8, show ((8 + 1 : ℕ) = 9) from rfl, show ((183 - 8 : ℕ) = 175) from rfl] at h
    have hmul : Nat.choose 183 9 * 9 = 519406692254450 * 9 :=
      h.trans (by norm_num : 26712344173086 * 175 = 519406692254450 * 9)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc10 : Nat.choose 183 10 = 9037676445227430 := by
    have h := Nat.choose_succ_right_eq 183 9
    rw [hc9, show ((9 + 1 : ℕ) = 10) from rfl, show ((183 - 9 : ℕ) = 174) from rfl] at h
    have hmul : Nat.choose 183 10 * 10 = 9037676445227430 * 10 :=
      h.trans (by norm_num : 519406692254450 * 174 = 9037676445227430 * 10)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc11 : Nat.choose 183 11 = 142138002274940490 := by
    have h := Nat.choose_succ_right_eq 183 10
    rw [hc10, show ((10 + 1 : ℕ) = 11) from rfl, show ((183 - 10 : ℕ) = 173) from rfl] at h
    have hmul : Nat.choose 183 11 * 11 = 142138002274940490 * 11 :=
      h.trans (by norm_num : 9037676445227430 * 173 = 142138002274940490 * 11)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc12 : Nat.choose 183 12 = 2037311365940813690 := by
    have h := Nat.choose_succ_right_eq 183 11
    rw [hc11, show ((11 + 1 : ℕ) = 12) from rfl, show ((183 - 11 : ℕ) = 172) from rfl] at h
    have hmul : Nat.choose 183 12 * 12 = 2037311365940813690 * 12 :=
      h.trans (by norm_num : 142138002274940490 * 172 = 2037311365940813690 * 12)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc13 : Nat.choose 183 13 = 26798480275067626230 := by
    have h := Nat.choose_succ_right_eq 183 12
    rw [hc12, show ((12 + 1 : ℕ) = 13) from rfl, show ((183 - 12 : ℕ) = 171) from rfl] at h
    have hmul : Nat.choose 183 13 * 13 = 26798480275067626230 * 13 :=
      h.trans (by norm_num : 2037311365940813690 * 171 = 26798480275067626230 * 13)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc14 : Nat.choose 183 14 = 325410117625821175650 := by
    have h := Nat.choose_succ_right_eq 183 13
    rw [hc13, show ((13 + 1 : ℕ) = 14) from rfl, show ((183 - 13 : ℕ) = 170) from rfl] at h
    have hmul : Nat.choose 183 14 * 14 = 325410117625821175650 * 14 :=
      h.trans (by norm_num : 26798480275067626230 * 170 = 325410117625821175650 * 14)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc15 : Nat.choose 183 15 = 3666287325250918578990 := by
    have h := Nat.choose_succ_right_eq 183 14
    rw [hc14, show ((14 + 1 : ℕ) = 15) from rfl, show ((183 - 14 : ℕ) = 169) from rfl] at h
    have hmul : Nat.choose 183 15 * 15 = 3666287325250918578990 * 15 :=
      h.trans (by norm_num : 325410117625821175650 * 169 = 3666287325250918578990 * 15)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc16 : Nat.choose 183 16 = 38496016915134645079395 := by
    have h := Nat.choose_succ_right_eq 183 15
    rw [hc15, show ((15 + 1 : ℕ) = 16) from rfl, show ((183 - 15 : ℕ) = 168) from rfl] at h
    have hmul : Nat.choose 183 16 * 16 = 38496016915134645079395 * 16 :=
      h.trans (by norm_num : 3666287325250918578990 * 168 = 38496016915134645079395 * 16)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc17 : Nat.choose 183 17 = 378166754401616807544645 := by
    have h := Nat.choose_succ_right_eq 183 16
    rw [hc16, show ((16 + 1 : ℕ) = 17) from rfl, show ((183 - 16 : ℕ) = 167) from rfl] at h
    have hmul : Nat.choose 183 17 * 17 = 378166754401616807544645 * 17 :=
      h.trans (by norm_num : 38496016915134645079395 * 167 = 378166754401616807544645 * 17)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc18 : Nat.choose 183 18 = 3487537846148243891800615 := by
    have h := Nat.choose_succ_right_eq 183 17
    rw [hc17, show ((17 + 1 : ℕ) = 18) from rfl, show ((183 - 17 : ℕ) = 166) from rfl] at h
    have hmul : Nat.choose 183 18 * 18 = 3487537846148243891800615 * 18 :=
      h.trans (by norm_num : 378166754401616807544645 * 166 = 3487537846148243891800615 * 18)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc19 : Nat.choose 183 19 = 30286512874445275902479025 := by
    have h := Nat.choose_succ_right_eq 183 18
    rw [hc18, show ((18 + 1 : ℕ) = 19) from rfl, show ((183 - 18 : ℕ) = 165) from rfl] at h
    have hmul : Nat.choose 183 19 * 19 = 30286512874445275902479025 * 19 :=
      h.trans (by norm_num : 3487537846148243891800615 * 165 = 30286512874445275902479025 * 19)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc20 : Nat.choose 183 20 = 248349405570451262400328005 := by
    have h := Nat.choose_succ_right_eq 183 19
    rw [hc19, show ((19 + 1 : ℕ) = 20) from rfl, show ((183 - 19 : ℕ) = 164) from rfl] at h
    have hmul : Nat.choose 183 20 * 20 = 248349405570451262400328005 * 20 :=
      h.trans (by norm_num : 30286512874445275902479025 * 164 = 248349405570451262400328005 * 20)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc21 : Nat.choose 183 21 = 1927664433713502655773974515 := by
    have h := Nat.choose_succ_right_eq 183 20
    rw [hc20, show ((20 + 1 : ℕ) = 21) from rfl, show ((183 - 20 : ℕ) = 163) from rfl] at h
    have hmul : Nat.choose 183 21 * 21 = 1927664433713502655773974515 * 21 :=
      h.trans (by norm_num : 248349405570451262400328005 * 163 = 1927664433713502655773974515 * 21)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc22 : Nat.choose 183 22 = 14194619920981246828881085065 := by
    have h := Nat.choose_succ_right_eq 183 21
    rw [hc21, show ((21 + 1 : ℕ) = 22) from rfl, show ((183 - 21 : ℕ) = 162) from rfl] at h
    have hmul : Nat.choose 183 22 * 22 = 14194619920981246828881085065 * 22 :=
      h.trans (by norm_num : 1927664433713502655773974515 * 162 = 14194619920981246828881085065 * 22)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc23 : Nat.choose 183 23 = 99362339446868727802167595455 := by
    have h := Nat.choose_succ_right_eq 183 22
    rw [hc22, show ((22 + 1 : ℕ) = 23) from rfl, show ((183 - 22 : ℕ) = 161) from rfl] at h
    have hmul : Nat.choose 183 23 * 23 = 99362339446868727802167595455 * 23 :=
      h.trans (by norm_num : 14194619920981246828881085065 * 161 = 99362339446868727802167595455 * 23)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc24 : Nat.choose 183 24 = 662415596312458185347783969700 := by
    have h := Nat.choose_succ_right_eq 183 23
    rw [hc23, show ((23 + 1 : ℕ) = 24) from rfl, show ((183 - 23 : ℕ) = 160) from rfl] at h
    have hmul : Nat.choose 183 24 * 24 = 662415596312458185347783969700 * 24 :=
      h.trans (by norm_num : 99362339446868727802167595455 * 160 = 662415596312458185347783969700 * 24)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc25 : Nat.choose 183 25 = 4212963192547234058811906047292 := by
    have h := Nat.choose_succ_right_eq 183 24
    rw [hc24, show ((24 + 1 : ℕ) = 25) from rfl, show ((183 - 24 : ℕ) = 159) from rfl] at h
    have hmul : Nat.choose 183 25 * 25 = 4212963192547234058811906047292 * 25 :=
      h.trans (by norm_num : 662415596312458185347783969700 * 159 = 4212963192547234058811906047292 * 25)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc26 : Nat.choose 183 26 = 25601853247017806972780044441236 := by
    have h := Nat.choose_succ_right_eq 183 25
    rw [hc25, show ((25 + 1 : ℕ) = 26) from rfl, show ((183 - 25 : ℕ) = 158) from rfl] at h
    have hmul : Nat.choose 183 26 * 26 = 25601853247017806972780044441236 * 26 :=
      h.trans (by norm_num : 4212963192547234058811906047292 * 158 = 25601853247017806972780044441236 * 26)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc27 : Nat.choose 183 27 = 148870035547473914619498776936076 := by
    have h := Nat.choose_succ_right_eq 183 26
    rw [hc26, show ((26 + 1 : ℕ) = 27) from rfl, show ((183 - 26 : ℕ) = 157) from rfl] at h
    have hmul : Nat.choose 183 27 * 27 = 148870035547473914619498776936076 * 27 :=
      h.trans (by norm_num : 25601853247017806972780044441236 * 157 = 148870035547473914619498776936076 * 27)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc28 : Nat.choose 183 28 = 829418769478783238594350328643852 := by
    have h := Nat.choose_succ_right_eq 183 27
    rw [hc27, show ((27 + 1 : ℕ) = 28) from rfl, show ((183 - 27 : ℕ) = 156) from rfl] at h
    have hmul : Nat.choose 183 28 * 28 = 829418769478783238594350328643852 * 28 :=
      h.trans (by norm_num : 148870035547473914619498776936076 * 156 = 829418769478783238594350328643852 * 28)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc29 : Nat.choose 183 29 = 4433100319627979378693941411717140 := by
    have h := Nat.choose_succ_right_eq 183 28
    rw [hc28, show ((28 + 1 : ℕ) = 29) from rfl, show ((183 - 28 : ℕ) = 155) from rfl] at h
    have hmul : Nat.choose 183 29 * 29 = 4433100319627979378693941411717140 * 29 :=
      h.trans (by norm_num : 829418769478783238594350328643852 * 155 = 4433100319627979378693941411717140 * 29)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc30 : Nat.choose 183 30 = 22756581640756960810628899246814652 := by
    have h := Nat.choose_succ_right_eq 183 29
    rw [hc29, show ((29 + 1 : ℕ) = 30) from rfl, show ((183 - 29 : ℕ) = 154) from rfl] at h
    have hmul : Nat.choose 183 30 * 30 = 22756581640756960810628899246814652 * 30 :=
      h.trans (by norm_num : 4433100319627979378693941411717140 * 154 = 22756581640756960810628899246814652 * 30)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc31 : Nat.choose 183 31 = 112314741646316613033103922089117476 := by
    have h := Nat.choose_succ_right_eq 183 30
    rw [hc30, show ((30 + 1 : ℕ) = 31) from rfl, show ((183 - 30 : ℕ) = 153) from rfl] at h
    have hmul : Nat.choose 183 31 * 31 = 112314741646316613033103922089117476 * 31 :=
      h.trans (by norm_num : 22756581640756960810628899246814652 * 153 = 112314741646316613033103922089117476 * 31)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc32 : Nat.choose 183 32 = 533495022820003911907243629923308011 := by
    have h := Nat.choose_succ_right_eq 183 31
    rw [hc31, show ((31 + 1 : ℕ) = 32) from rfl, show ((183 - 31 : ℕ) = 152) from rfl] at h
    have hmul : Nat.choose 183 32 * 32 = 533495022820003911907243629923308011 * 32 :=
      h.trans (by norm_num : 112314741646316613033103922089117476 * 152 = 533495022820003911907243629923308011 * 32)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc33 : Nat.choose 183 33 = 2441143892297593657514963276315742717 := by
    have h := Nat.choose_succ_right_eq 183 32
    rw [hc32, show ((32 + 1 : ℕ) = 33) from rfl, show ((183 - 32 : ℕ) = 151) from rfl] at h
    have hmul : Nat.choose 183 33 * 33 = 2441143892297593657514963276315742717 * 33 :=
      h.trans (by norm_num : 533495022820003911907243629923308011 * 151 = 2441143892297593657514963276315742717 * 33)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc34 : Nat.choose 183 34 = 10769752466018795547860132101392982575 := by
    have h := Nat.choose_succ_right_eq 183 33
    rw [hc33, show ((33 + 1 : ℕ) = 34) from rfl, show ((183 - 33 : ℕ) = 150) from rfl] at h
    have hmul : Nat.choose 183 34 * 34 = 10769752466018795547860132101392982575 * 34 :=
      h.trans (by norm_num : 2441143892297593657514963276315742717 * 150 = 10769752466018795547860132101392982575 * 34)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc35 : Nat.choose 183 35 = 45848374783908586760890276660215840105 := by
    have h := Nat.choose_succ_right_eq 183 34
    rw [hc34, show ((34 + 1 : ℕ) = 35) from rfl, show ((183 - 34 : ℕ) = 149) from rfl] at h
    have hmul : Nat.choose 183 35 * 35 = 45848374783908586760890276660215840105 * 35 :=
      h.trans (by norm_num : 10769752466018795547860132101392982575 * 149 = 45848374783908586760890276660215840105 * 35)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc36 : Nat.choose 183 36 = 188487763000513078905882248491998453765 := by
    have h := Nat.choose_succ_right_eq 183 35
    rw [hc35, show ((35 + 1 : ℕ) = 36) from rfl, show ((183 - 35 : ℕ) = 148) from rfl] at h
    have hmul : Nat.choose 183 36 * 36 = 188487763000513078905882248491998453765 * 36 :=
      h.trans (by norm_num : 45848374783908586760890276660215840105 * 148 = 188487763000513078905882248491998453765 * 36)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc37 : Nat.choose 183 37 = 748856788137173583761207852116858721715 := by
    have h := Nat.choose_succ_right_eq 183 36
    rw [hc36, show ((36 + 1 : ℕ) = 37) from rfl, show ((183 - 36 : ℕ) = 147) from rfl] at h
    have hmul : Nat.choose 183 37 * 37 = 748856788137173583761207852116858721715 * 37 :=
      h.trans (by norm_num : 188487763000513078905882248491998453765 * 147 = 748856788137173583761207852116858721715 * 37)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc38 : Nat.choose 183 38 = 2877186607053351137608851221291088772905 := by
    have h := Nat.choose_succ_right_eq 183 37
    rw [hc37, show ((37 + 1 : ℕ) = 38) from rfl, show ((183 - 37 : ℕ) = 146) from rfl] at h
    have hmul : Nat.choose 183 38 * 38 = 2877186607053351137608851221291088772905 * 38 :=
      h.trans (by norm_num : 748856788137173583761207852116858721715 * 146 = 2877186607053351137608851221291088772905 * 38)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc39 : Nat.choose 183 39 = 10697232256993228588545728899671996719775 := by
    have h := Nat.choose_succ_right_eq 183 38
    rw [hc38, show ((38 + 1 : ℕ) = 39) from rfl, show ((183 - 38 : ℕ) = 145) from rfl] at h
    have hmul : Nat.choose 183 39 * 39 = 10697232256993228588545728899671996719775 * 39 :=
      h.trans (by norm_num : 2877186607053351137608851221291088772905 * 145 = 10697232256993228588545728899671996719775 * 39)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc40 : Nat.choose 183 40 = 38510036125175622918764624038819188191190 := by
    have h := Nat.choose_succ_right_eq 183 39
    rw [hc39, show ((39 + 1 : ℕ) = 40) from rfl, show ((183 - 39 : ℕ) = 144) from rfl] at h
    have hmul : Nat.choose 183 40 * 40 = 38510036125175622918764624038819188191190 * 40 :=
      h.trans (by norm_num : 10697232256993228588545728899671996719775 * 144 = 38510036125175622918764624038819188191190 * 40)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc41 : Nat.choose 183 41 = 134315491851222294570325396037832778325370 := by
    have h := Nat.choose_succ_right_eq 183 40
    rw [hc40, show ((40 + 1 : ℕ) = 41) from rfl, show ((183 - 40 : ℕ) = 143) from rfl] at h
    have hmul : Nat.choose 183 41 * 41 = 134315491851222294570325396037832778325370 * 41 :=
      h.trans (by norm_num : 38510036125175622918764624038819188191190 * 143 = 134315491851222294570325396037832778325370 * 41)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc42 : Nat.choose 183 42 = 454114281973180138785385862794577488623870 := by
    have h := Nat.choose_succ_right_eq 183 41
    rw [hc41, show ((41 + 1 : ℕ) = 42) from rfl, show ((183 - 41 : ℕ) = 142) from rfl] at h
    have hmul : Nat.choose 183 42 * 42 = 454114281973180138785385862794577488623870 * 42 :=
      h.trans (by norm_num : 134315491851222294570325396037832778325370 * 142 = 454114281973180138785385862794577488623870 * 42)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc43 : Nat.choose 183 43 = 1489072412981823245784637364047335485952690 := by
    have h := Nat.choose_succ_right_eq 183 42
    rw [hc42, show ((42 + 1 : ℕ) = 43) from rfl, show ((183 - 42 : ℕ) = 141) from rfl] at h
    have hmul : Nat.choose 183 43 * 43 = 1489072412981823245784637364047335485952690 * 43 :=
      h.trans (by norm_num : 454114281973180138785385862794577488623870 * 141 = 1489072412981823245784637364047335485952690 * 43)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc44 : Nat.choose 183 44 = 4737957677669437600223846158332431091667650 := by
    have h := Nat.choose_succ_right_eq 183 43
    rw [hc43, show ((43 + 1 : ℕ) = 44) from rfl, show ((183 - 43 : ℕ) = 140) from rfl] at h
    have hmul : Nat.choose 183 44 * 44 = 4737957677669437600223846158332431091667650 * 44 :=
      h.trans (by norm_num : 1489072412981823245784637364047335485952690 * 140 = 4737957677669437600223846158332431091667650 * 44)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc45 : Nat.choose 183 45 = 14635024826578929476246991466849064927595630 := by
    have h := Nat.choose_succ_right_eq 183 44
    rw [hc44, show ((44 + 1 : ℕ) = 45) from rfl, show ((183 - 44 : ℕ) = 139) from rfl] at h
    have hmul : Nat.choose 183 45 * 45 = 14635024826578929476246991466849064927595630 * 45 :=
      h.trans (by norm_num : 4737957677669437600223846158332431091667650 * 139 = 14635024826578929476246991466849064927595630 * 45)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc46 : Nat.choose 183 46 = 43905074479736788428740974400547194782786890 := by
    have h := Nat.choose_succ_right_eq 183 45
    rw [hc45, show ((45 + 1 : ℕ) = 46) from rfl, show ((183 - 45 : ℕ) = 138) from rfl] at h
    have hmul : Nat.choose 183 46 * 46 = 43905074479736788428740974400547194782786890 * 46 :=
      h.trans (by norm_num : 14635024826578929476246991466849064927595630 * 138 = 43905074479736788428740974400547194782786890 * 46)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc47 : Nat.choose 183 47 = 127978621355828510951861989210105652877485190 := by
    have h := Nat.choose_succ_right_eq 183 46
    rw [hc46, show ((46 + 1 : ℕ) = 47) from rfl, show ((183 - 46 : ℕ) = 137) from rfl] at h
    have hmul : Nat.choose 183 47 * 47 = 127978621355828510951861989210105652877485190 * 47 :=
      h.trans (by norm_num : 43905074479736788428740974400547194782786890 * 137 = 127978621355828510951861989210105652877485190 * 47)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc48 : Nat.choose 183 48 = 362606093841514114363608969428632683152874705 := by
    have h := Nat.choose_succ_right_eq 183 47
    rw [hc47, show ((47 + 1 : ℕ) = 48) from rfl, show ((183 - 47 : ℕ) = 136) from rfl] at h
    have hmul : Nat.choose 183 48 * 48 = 362606093841514114363608969428632683152874705 * 48 :=
      h.trans (by norm_num : 127978621355828510951861989210105652877485190 * 136 = 362606093841514114363608969428632683152874705 * 48)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc49 : Nat.choose 183 49 = 999016789155191947736473691282967596441593575 := by
    have h := Nat.choose_succ_right_eq 183 48
    rw [hc48, show ((48 + 1 : ℕ) = 49) from rfl, show ((183 - 48 : ℕ) = 135) from rfl] at h
    have hmul : Nat.choose 183 49 * 49 = 999016789155191947736473691282967596441593575 * 49 :=
      h.trans (by norm_num : 362606093841514114363608969428632683152874705 * 135 = 999016789155191947736473691282967596441593575 * 49)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc50 : Nat.choose 183 50 = 2677364994935914419933749492638353158463470781 := by
    have h := Nat.choose_succ_right_eq 183 49
    rw [hc49, show ((49 + 1 : ℕ) = 50) from rfl, show ((183 - 49 : ℕ) = 134) from rfl] at h
    have hmul : Nat.choose 183 50 * 50 = 2677364994935914419933749492638353158463470781 * 50 :=
      h.trans (by norm_num : 999016789155191947736473691282967596441593575 * 134 = 2677364994935914419933749492638353158463470781 * 50)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc51 : Nat.choose 183 51 = 6982147927970129761788013382762764119130227723 := by
    have h := Nat.choose_succ_right_eq 183 50
    rw [hc50, show ((50 + 1 : ℕ) = 51) from rfl, show ((183 - 50 : ℕ) = 133) from rfl] at h
    have hmul : Nat.choose 183 51 * 51 = 6982147927970129761788013382762764119130227723 * 51 :=
      h.trans (by norm_num : 2677364994935914419933749492638353158463470781 * 133 = 6982147927970129761788013382762764119130227723 * 51)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc52 : Nat.choose 183 52 = 17723913971001098626077264740859324302407501143 := by
    have h := Nat.choose_succ_right_eq 183 51
    rw [hc51, show ((51 + 1 : ℕ) = 52) from rfl, show ((183 - 51 : ℕ) = 132) from rfl] at h
    have hmul : Nat.choose 183 52 * 52 = 17723913971001098626077264740859324302407501143 * 52 :=
      h.trans (by norm_num : 6982147927970129761788013382762764119130227723 * 132 = 17723913971001098626077264740859324302407501143 * 52)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc53 : Nat.choose 183 53 = 43808164720776300377662673227407009124818540561 := by
    have h := Nat.choose_succ_right_eq 183 52
    rw [hc52, show ((52 + 1 : ℕ) = 53) from rfl, show ((183 - 52 : ℕ) = 131) from rfl] at h
    have hmul : Nat.choose 183 53 * 53 = 43808164720776300377662673227407009124818540561 * 53 :=
      h.trans (by norm_num : 17723913971001098626077264740859324302407501143 * 131 = 43808164720776300377662673227407009124818540561 * 53)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc54 : Nat.choose 183 54 = 105464100253720723131410139251165021967155745795 := by
    have h := Nat.choose_succ_right_eq 183 53
    rw [hc53, show ((53 + 1 : ℕ) = 54) from rfl, show ((183 - 53 : ℕ) = 130) from rfl] at h
    have hmul : Nat.choose 183 54 * 54 = 105464100253720723131410139251165021967155745795 * 54 :=
      h.trans (by norm_num : 43808164720776300377662673227407009124818540561 * 130 = 105464100253720723131410139251165021967155745795 * 54)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc55 : Nat.choose 183 55 = 247361253322363150617307417516368869704783476501 := by
    have h := Nat.choose_succ_right_eq 183 54
    rw [hc54, show ((54 + 1 : ℕ) = 55) from rfl, show ((183 - 54 : ℕ) = 129) from rfl] at h
    have hmul : Nat.choose 183 55 * 55 = 247361253322363150617307417516368869704783476501 * 55 :=
      h.trans (by norm_num : 105464100253720723131410139251165021967155745795 * 129 = 247361253322363150617307417516368869704783476501 * 55)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc56 : Nat.choose 183 56 = 565397150451115772839559811465985987896647946288 := by
    have h := Nat.choose_succ_right_eq 183 55
    rw [hc55, show ((55 + 1 : ℕ) = 56) from rfl, show ((183 - 55 : ℕ) = 128) from rfl] at h
    have hmul : Nat.choose 183 56 * 56 = 565397150451115772839559811465985987896647946288 * 56 :=
      h.trans (by norm_num : 247361253322363150617307417516368869704783476501 * 128 = 565397150451115772839559811465985987896647946288 * 56)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc57 : Nat.choose 183 57 = 1259744528198100055274106948354038955489022617168 := by
    have h := Nat.choose_succ_right_eq 183 56
    rw [hc56, show ((56 + 1 : ℕ) = 57) from rfl, show ((183 - 56 : ℕ) = 127) from rfl] at h
    have hmul : Nat.choose 183 57 * 57 = 1259744528198100055274106948354038955489022617168 * 57 :=
      h.trans (by norm_num : 565397150451115772839559811465985987896647946288 * 127 = 1259744528198100055274106948354038955489022617168 * 57)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc58 : Nat.choose 183 58 = 2736686388844148395940301301596705317096842237296 := by
    have h := Nat.choose_succ_right_eq 183 57
    rw [hc57, show ((57 + 1 : ℕ) = 58) from rfl, show ((183 - 57 : ℕ) = 126) from rfl] at h
    have hmul : Nat.choose 183 58 * 58 = 2736686388844148395940301301596705317096842237296 * 58 :=
      h.trans (by norm_num : 1259744528198100055274106948354038955489022617168 * 126 = 2736686388844148395940301301596705317096842237296 * 58)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc59 : Nat.choose 183 59 = 5798064383144382194788773944060816349781445418000 := by
    have h := Nat.choose_succ_right_eq 183 58
    rw [hc58, show ((58 + 1 : ℕ) = 59) from rfl, show ((183 - 58 : ℕ) = 125) from rfl] at h
    have hmul : Nat.choose 183 59 * 59 = 5798064383144382194788773944060816349781445418000 * 59 :=
      h.trans (by norm_num : 2736686388844148395940301301596705317096842237296 * 125 = 5798064383144382194788773944060816349781445418000 * 59)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc60 : Nat.choose 183 60 = 11982666391831723202563466151059020456214987197200 := by
    have h := Nat.choose_succ_right_eq 183 59
    rw [hc59, show ((59 + 1 : ℕ) = 60) from rfl, show ((183 - 59 : ℕ) = 124) from rfl] at h
    have hmul : Nat.choose 183 60 * 60 = 11982666391831723202563466151059020456214987197200 * 60 :=
      h.trans (by norm_num : 5798064383144382194788773944060816349781445418000 * 124 = 11982666391831723202563466151059020456214987197200 * 60)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hc61 : Nat.choose 183 61 = 24161769937627900883857480927545237969089236479600 := by
    have h := Nat.choose_succ_right_eq 183 60
    rw [hc60, show ((60 + 1 : ℕ) = 61) from rfl, show ((183 - 60 : ℕ) = 123) from rfl] at h
    have hmul : Nat.choose 183 61 * 61 = 24161769937627900883857480927545237969089236479600 * 61 :=
      h.trans (by norm_num : 11982666391831723202563466151059020456214987197200 * 123 = 24161769937627900883857480927545237969089236479600 * 61)
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  have hchoose : Nat.choose 183 61 = 3 * 61 * 61 * 61 * 2617 * 87643967 * 257747098946443 * 600203398114758127 + 3 :=
    hc61.trans (by norm_num : 24161769937627900883857480927545237969089236479600 = 3 * 61 * 61 * 61 * 2617 * 87643967 * 257747098946443 * 600203398114758127 + 3)
  have hdvd : q ^ 3 ∣ 3 * 61 * 61 * 61 * 2617 * 87643967 * 257747098946443 * 600203398114758127 := by
    have hle : 3 ≤ Nat.choose 183 61 := by
      rw [hchoose]
      omega
    have hdvd0 : q ^ 3 ∣ Nat.choose 183 61 - 3 :=
      (Nat.modEq_iff_dvd' hle).mp hC.symm
    rw [hchoose, Nat.add_sub_cancel] at hdvd0
    exact hdvd0
  have hqdvd : q ∣ 3 * 61 * 61 * 61 * 2617 * 87643967 * 257747098946443 * 600203398114758127 :=
    dvd_trans (dvd_pow_self q (by norm_num)) hdvd
  have hmem : q ∈ [3, 61, 61, 61, 2617, 87643967, 257747098946443, 600203398114758127] := by
    apply mem_of_prime_dvd_prod hq
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact prime_87643967 | exact prime_257747098946443 | exact prime_600203398114758127 | norm_num
    · convert hqdvd using 2
      norm_num [List.prod_cons, List.prod_nil]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | omega | norm_num at hdvd

end Conjectures.Oeis
