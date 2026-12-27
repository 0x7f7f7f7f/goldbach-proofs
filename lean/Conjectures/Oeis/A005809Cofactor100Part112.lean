import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

open Mathlib.Tactic.Primality
namespace QuickLucasCert

theorem cert_1388269 : Nat.Prime 1388269 := by
  apply prime_of_lucasCheck (a := 14) (factorization := [(2,2),(3,2),(7,2),(787,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_12149351 : Nat.Prime 12149351 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,1),(5,2),(193,1),(1259,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

theorem cert_30203140793789 : Nat.Prime 30203140793789 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2),(757,1),(821,1),(12149351,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_12149351
  · decide +kernel

private theorem cert_11171 : Nat.Prime 11171 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1),(5,1),(1117,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_1708626793 : Nat.Prime 1708626793 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,3),(3,1),(11171,1),(6373,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_11171
    · norm_num
  · decide +kernel

theorem cert_197908300433153153 : Nat.Prime 197908300433153153 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,7),(19,1),(97,1),(491,1),(1708626793,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1708626793
  · decide +kernel

private theorem cert_82723 : Nat.Prime 82723 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1),(3,1),(17,1),(811,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_85711 : Nat.Prime 85711 := by
  apply prime_of_lucasCheck (a := 6) (factorization := [(2,1),(3,1),(5,1),(2857,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_1824823060910611 : Nat.Prime 1824823060910611 := by
  apply prime_of_lucasCheck (a := 15) (factorization := [(2,1),(3,1),(5,1),(23,1),(373,1),(82723,1),(85711,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_82723
    · exact cert_85711
  · decide +kernel

private theorem cert_51095045705497109 : Nat.Prime 51095045705497109 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,2),(7,1),(1824823060910611,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_1824823060910611
  · decide +kernel

theorem cert_191708611487025152969 : Nat.Prime 191708611487025152969 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,3),(7,1),(67,1),(51095045705497109,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_51095045705497109
  · decide +kernel

private theorem cert_539687 : Nat.Prime 539687 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,1),(7,2),(5507,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_58830200497 : Nat.Prime 58830200497 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,4),(3,2),(757,1),(539687,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_539687
  · decide +kernel

private theorem cert_11108249 : Nat.Prime 11108249 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,3),(149,1),(9319,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_15493 : Nat.Prime 15493 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,2),(3,1),(1291,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_92959 : Nat.Prime 92959 := by
  apply prime_of_lucasCheck (a := 6) (factorization := [(2,1),(3,1),(15493,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_15493
  · decide +kernel

private theorem cert_4901969 : Nat.Prime 4901969 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,4),(31,1),(9883,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_9803939 : Nat.Prime 9803939 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1),(4901969,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact cert_4901969
  · decide +kernel

private theorem cert_1058825413 : Nat.Prime 1058825413 := by
  apply prime_of_lucasCheck (a := 6) (factorization := [(2,2),(3,3),(9803939,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_9803939
  · decide +kernel

private theorem cert_2574268952885070319 : Nat.Prime 2574268952885070319 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1),(3,2),(1453,1),(92959,1),(1058825413,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_92959
    · exact cert_1058825413
  · decide +kernel

private theorem cert_10279153326423443334800611755847 : Nat.Prime 10279153326423443334800611755847 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1),(3,1),(181,1),(331,1),(11108249,1),(2574268952885070319,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_11108249
    · exact cert_2574268952885070319
  · decide +kernel

private theorem cert_25882908075934230317027940401222747 : Nat.Prime 25882908075934230317027940401222747 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1),(1259,1),(10279153326423443334800611755847,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_10279153326423443334800611755847
  · decide +kernel

theorem cert_155315060498368389553885219909399884656644736419 : Nat.Prime 155315060498368389553885219909399884656644736419 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1),(3,1),(17,1),(58830200497,1),(25882908075934230317027940401222747,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_58830200497
    · exact cert_25882908075934230317027940401222747
  · decide +kernel

private theorem cert_33529 : Nat.Prime 33529 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,3),(3,1),(11,1),(127,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_113161 : Nat.Prime 113161 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,3),(3,1),(5,1),(23,1),(41,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_3168509 : Nat.Prime 3168509 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2),(7,1),(113161,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_113161
  · decide +kernel

private theorem cert_709746017 : Nat.Prime 709746017 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,5),(7,1),(3168509,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert_3168509
  · decide +kernel

private theorem cert_1068113 : Nat.Prime 1068113 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,4),(241,1),(277,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_1052530697 : Nat.Prime 1052530697 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,3),(7,1),(71,1),(101,1),(2621,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_8287762522529018093 : Nat.Prime 8287762522529018093 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,2),(19,1),(97,1),(1068113,1),(1052530697,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1068113
    · exact cert_1052530697
  · decide +kernel

private theorem cert_512543 : Nat.Prime 512543 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,1),(251,1),(1021,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_22717 : Nat.Prime 22717 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2),(3,2),(631,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_261790709 : Nat.Prime 261790709 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2),(43,1),(67,1),(22717,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_22717
  · decide +kernel

private theorem cert_15269 : Nat.Prime 15269 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2),(11,1),(347,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem cert_1282597 : Nat.Prime 1282597 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2),(3,1),(7,1),(15269,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_15269
  · decide +kernel

private theorem cert_168469115951 : Nat.Prime 168469115951 := by
  apply prime_of_lucasCheck (a := 11) (factorization := [(2,1),(5,2),(37,1),(71,1),(1282597,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_1282597
  · decide +kernel

private theorem cert_82869991324832413035762865243 : Nat.Prime 82869991324832413035762865243 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1),(3,1),(13,1),(47,1),(512543,1),(261790709,1),(168469115951,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_512543
    · exact cert_261790709
    · exact cert_168469115951
  · decide +kernel

theorem cert_44030716015842638178618192620436022064399723084703896941499150059 : Nat.Prime 44030716015842638178618192620436022064399723084703896941499150059 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1),(3,1),(449,1),(33529,1),(709746017,1),(8287762522529018093,1),(82869991324832413035762865243,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert_33529
    · exact cert_709746017
    · exact cert_8287762522529018093
    · exact cert_82869991324832413035762865243
  · decide +kernel

end QuickLucasCert
open QuickLucasCert

private theorem no100 (q : ℕ) (hq : Nat.Prime q) (h5 : 5 ≤ q) (hne : q ≠ 100)
    (h : q^3 ∣ Nat.choose 300 100 - 3) : False := by
  have heq : Nat.choose 300 100 - 3 = 3 * 1493 * 30203140793789 * 197908300433153153 * 155315060498368389553885219909399884656644736419 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  rw [heq] at h
  have hd : q ∣ 3 * 1493 * 30203140793789 * 197908300433153153 * 155315060498368389553885219909399884656644736419 := (dvd_pow_self q (by decide : 3 ≠ 0)).trans h
  rcases hq.dvd_mul.mp hd with hd | hd
  · rcases hq.dvd_mul.mp hd with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
          omega
        · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1493)).mp hd
          subst q
          norm_num [Nat.dvd_iff_mod_eq_zero] at h
      · have he := (Nat.prime_dvd_prime_iff_eq hq cert_30203140793789).mp hd
        subst q
        norm_num [Nat.dvd_iff_mod_eq_zero] at h
    · have he := (Nat.prime_dvd_prime_iff_eq hq cert_197908300433153153).mp hd
      subst q
      norm_num [Nat.dvd_iff_mod_eq_zero] at h
  · have he := (Nat.prime_dvd_prime_iff_eq hq cert_155315060498368389553885219909399884656644736419).mp hd
    subst q
    norm_num [Nat.dvd_iff_mod_eq_zero] at h

private theorem no112 (q : ℕ) (hq : Nat.Prime q) (h5 : 5 ≤ q) (hne : q ≠ 112)
    (h : q^3 ∣ Nat.choose 336 112 - 3) : False := by
  have heq : Nat.choose 336 112 - 3 = 3 * 1388269 * 191708611487025152969 * 44030716015842638178618192620436022064399723084703896941499150059 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  rw [heq] at h
  have hd : q ∣ 3 * 1388269 * 191708611487025152969 * 44030716015842638178618192620436022064399723084703896941499150059 := (dvd_pow_self q (by decide : 3 ≠ 0)).trans h
  rcases hq.dvd_mul.mp hd with hd | hd
  · rcases hq.dvd_mul.mp hd with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
        omega
      · have he := (Nat.prime_dvd_prime_iff_eq hq cert_1388269).mp hd
        subst q
        norm_num [Nat.dvd_iff_mod_eq_zero] at h
    · have he := (Nat.prime_dvd_prime_iff_eq hq cert_191708611487025152969).mp hd
      subst q
      norm_num [Nat.dvd_iff_mod_eq_zero] at h
  · have he := (Nat.prime_dvd_prime_iff_eq hq cert_44030716015842638178618192620436022064399723084703896941499150059).mp hd
    subst q
    norm_num [Nat.dvd_iff_mod_eq_zero] at h
theorem Conjectures.Oeis.A005809Cofactor100Part112 : (∀ m q : ℕ, (m = 100 ∨ m = 112) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
  intro m q hm hq h5 hne h
  have hdvd : q^3 ∣ (m*q)^3 := pow_dvd_pow_of_dvd ⟨m, Nat.mul_comm m q⟩ 3
  have hh := h.of_dvd hdvd
  have hj := Conjectures.Oeis.A005809JacobsthalDescent q m hq h5
  rw [Nat.mul_comm q m] at hj
  have hc : Nat.ModEq (q^3) (Nat.choose (3*m) m) 3 := hj.symm.trans hh
  rcases hm with rfl | rfl
  · apply no100 q hq h5 hne
    apply (Nat.modEq_iff_dvd' (by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      decide +kernel : 3 ≤ Nat.choose 300 100)).mp
    exact hc.symm
  · apply no112 q hq h5 hne
    apply (Nat.modEq_iff_dvd' (by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      decide +kernel : 3 ≤ Nat.choose 336 112)).mp
    exact hc.symm

