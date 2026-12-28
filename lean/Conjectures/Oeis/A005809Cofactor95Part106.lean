import Mathlib
import Conjectures.Oeis.A005809JacobsthalDescent

/- The Jacobsthal descent is imported directly. For the finite arithmetic
   we follow the Lucas certificate approach of the Apache-2.0 Goldbach
   repository, Conjectures.Oeis.A005809Cofactor90Part104 and
   A005809Cofactor88Part97, revision 9bf907934dd30e448d8bb7d9c524c663a21836d3.
   The two binomial values and the witnesses below are checked in the proof. -/

namespace Cofactor95And106

private theorem prime_in_list {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hl : ∀ r ∈ l, Nat.Prime r) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl x (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h))

private theorem via_lucas {p : ℕ} (a : ZMod p) (l : List ℕ)
    (hl : ∀ r ∈ l, Nat.Prime r) (he : l.prod = p - 1)
    (ha : a ^ (p-1) = 1) (hb : ∀ r ∈ l, a ^ ((p-1)/r) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a ha
  intro r hr hd
  exact hb r (prime_in_list hr l hl (he.symm ▸ hd))

private theorem cert4517 : Nat.Prime 4517 := by
  apply via_lucas (2 : ZMod 4517) [2, 2, 1129]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert632381 : Nat.Prime 632381 := by
  apply via_lucas (3 : ZMod 632381) [2, 2, 5, 7, 4517]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert4517
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert46489 : Nat.Prime 46489 := by
  apply via_lucas (29 : ZMod 46489) [2, 2, 2, 3, 13, 149]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert47363 : Nat.Prime 47363 := by
  apply via_lucas (2 : ZMod 47363) [2, 7, 17, 199]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert30826019099 : Nat.Prime 30826019099 := by
  apply via_lucas (2 : ZMod 30826019099) [2, 7, 46489, 47363]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert46489
    · exact cert47363
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert6011 : Nat.Prime 6011 := by
  apply via_lucas (2 : ZMod 6011) [2, 5, 601]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert3719 : Nat.Prime 3719 := by
  apply via_lucas (7 : ZMod 3719) [2, 11, 13, 13]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert22051611257293023713 : Nat.Prime 22051611257293023713 := by
  apply via_lucas (3 : ZMod 22051611257293023713) [2, 2, 2, 2, 2, 3719, 6011, 30826019099]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert3719
    · exact cert6011
    · exact cert30826019099
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert8231 : Nat.Prime 8231 := by
  apply via_lucas (11 : ZMod 8231) [2, 5, 823]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert98773 : Nat.Prime 98773 := by
  apply via_lucas (2 : ZMod 98773) [2, 2, 3, 8231]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert8231
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert3555829 : Nat.Prime 3555829 := by
  apply via_lucas (2 : ZMod 3555829) [2, 2, 3, 3, 98773]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert98773
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert14223317 : Nat.Prime 14223317 := by
  apply via_lucas (2 : ZMod 14223317) [2, 2, 3555829]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert3555829
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert36809944397 : Nat.Prime 36809944397 := by
  apply via_lucas (2 : ZMod 36809944397) [2, 2, 647, 14223317]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert14223317
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert2029 : Nat.Prime 2029 := by
  apply via_lucas (2 : ZMod 2029) [2, 2, 3, 13, 13]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert109567 : Nat.Prime 109567 := by
  apply via_lucas (5 : ZMod 109567) [2, 3, 3, 3, 2029]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert2029
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert39882389 : Nat.Prime 39882389 := by
  apply via_lucas (2 : ZMod 39882389) [2, 2, 7, 13, 109567]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert109567
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert243699374570581055879 : Nat.Prime 243699374570581055879 := by
  apply via_lucas (7 : ZMod 243699374570581055879) [2, 83, 39882389, 36809944397]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert39882389
    · exact cert36809944397
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert7121 : Nat.Prime 7121 := by
  apply via_lucas (3 : ZMod 7121) [2, 2, 2, 2, 5, 89]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert14243 : Nat.Prime 14243 := by
  apply via_lucas (2 : ZMod 14243) [2, 7121]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · norm_num
    · exact cert7121
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert72069581 : Nat.Prime 72069581 := by
  apply via_lucas (2 : ZMod 72069581) [2, 2, 5, 11, 23, 14243]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert14243
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert319639 : Nat.Prime 319639 := by
  apply via_lucas (3 : ZMod 319639) [2, 3, 11, 29, 167]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert104841593 : Nat.Prime 104841593 := by
  apply via_lucas (3 : ZMod 104841593) [2, 2, 2, 41, 319639]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert319639
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert847539437813 : Nat.Prime 847539437813 := by
  apply via_lucas (2 : ZMod 847539437813) [2, 2, 43, 47, 104841593]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert104841593
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert1723812177027968160946698199 : Nat.Prime 1723812177027968160946698199 := by
  apply via_lucas (3 : ZMod 1723812177027968160946698199) [2, 3, 41, 89, 1289, 72069581, 847539437813]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert72069581
    · exact cert847539437813
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert17341 : Nat.Prime 17341 := by
  apply via_lucas (6 : ZMod 17341) [2, 2, 3, 5, 17, 17]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert2123049473953 : Nat.Prime 2123049473953 := by
  apply via_lucas (5 : ZMod 2123049473953) [2, 2, 2, 2, 2, 3, 11, 191, 607, 17341]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert17341
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert76029739 : Nat.Prime 76029739 := by
  apply via_lucas (2 : ZMod 76029739) [2, 3, 47, 359, 751]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert13933 : Nat.Prime 13933 := by
  apply via_lucas (2 : ZMod 13933) [2, 2, 3, 3, 3, 3, 43]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert2557 : Nat.Prime 2557 := by
  apply via_lucas (2 : ZMod 2557) [2, 2, 3, 3, 71]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert86939 : Nat.Prime 86939 := by
  apply via_lucas (2 : ZMod 86939) [2, 17, 2557]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert2557
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert103457411 : Nat.Prime 103457411 := by
  apply via_lucas (6 : ZMod 103457411) [2, 5, 7, 17, 86939]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert86939
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert14277122719 : Nat.Prime 14277122719 := by
  apply via_lucas (3 : ZMod 14277122719) [2, 3, 23, 103457411]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert103457411
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert241985203835420745138449 : Nat.Prime 241985203835420745138449 := by
  apply via_lucas (3 : ZMod 241985203835420745138449) [2, 2, 2, 2, 76029739, 13933, 14277122719]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert76029739
    · exact cert13933
    · exact cert14277122719
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert92551 : Nat.Prime 92551 := by
  apply via_lucas (7 : ZMod 92551) [2, 3, 5, 5, 617]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert2531 : Nat.Prime 2531 := by
  apply via_lucas (2 : ZMod 2531) [2, 5, 11, 23]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert104473975127 : Nat.Prime 104473975127 := by
  apply via_lucas (5 : ZMod 104473975127) [2, 223, 2531, 92551]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert2531
    · exact cert92551
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert1462635651779 : Nat.Prime 1462635651779 := by
  apply via_lucas (2 : ZMod 1462635651779) [2, 7, 104473975127]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert104473975127
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert9521 : Nat.Prime 9521 := by
  apply via_lucas (3 : ZMod 9521) [2, 2, 2, 2, 5, 7, 17]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert16963 : Nat.Prime 16963 := by
  apply via_lucas (2 : ZMod 16963) [2, 3, 11, 257]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert844011029 : Nat.Prime 844011029 := by
  apply via_lucas (2 : ZMod 844011029) [2, 2, 7, 1777, 16963]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert16963
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert177242316091 : Nat.Prime 177242316091 := by
  apply via_lucas (2 : ZMod 177242316091) [2, 3, 5, 7, 844011029]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert844011029
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert1401956286897479649054245447993 : Nat.Prime 1401956286897479649054245447993 := by
  apply via_lucas (3 : ZMod 1401956286897479649054245447993) [2, 2, 2, 71, 9521, 177242316091, 1462635651779]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert9521
    · exact cert177242316091
    · exact cert1462635651779
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert36450863459334470875410381647819 : Nat.Prime 36450863459334470875410381647819 := by
  apply via_lucas (2 : ZMod 36450863459334470875410381647819) [2, 13, 1401956286897479649054245447993]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert1401956286897479649054245447993
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert4219 : Nat.Prime 4219 := by
  apply via_lucas (2 : ZMod 4219) [2, 3, 19, 37]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert13517677 : Nat.Prime 13517677 := by
  apply via_lucas (2 : ZMod 13517677) [2, 2, 3, 3, 89, 4219]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert4219
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert405530311 : Nat.Prime 405530311 := by
  apply via_lucas (6 : ZMod 405530311) [2, 3, 5, 13517677]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact cert13517677
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert1709809987902637992541937032287165914990225819316930553950227144999 : Nat.Prime 1709809987902637992541937032287165914990225819316930553950227144999 := by
  apply via_lucas (11 : ZMod 1709809987902637992541937032287165914990225819316930553950227144999) [2, 239, 405530311, 241985203835420745138449, 36450863459334470875410381647819]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert405530311
    · exact cert241985203835420745138449
    · exact cert36450863459334470875410381647819
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert50820156735267932373860118951644846011545231799724829736909276768689832065954659 : Nat.Prime 50820156735267932373860118951644846011545231799724829736909276768689832065954659 := by
  apply via_lucas (2 : ZMod 50820156735267932373860118951644846011545231799724829736909276768689832065954659) [2, 7, 2123049473953, 1709809987902637992541937032287165914990225819316930553950227144999]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact cert2123049473953
    · exact cert1709809987902637992541937032287165914990225819316930553950227144999
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem cert5536754435993970696267312239543802683265829914116420750176791885395219823921628188733 : Nat.Prime 5536754435993970696267312239543802683265829914116420750176791885395219823921628188733 := by
  apply via_lucas (2 : ZMod 5536754435993970696267312239543802683265829914116420750176791885395219823921628188733) [2, 2, 3, 7, 1297, 50820156735267932373860118951644846011545231799724829736909276768689832065954659]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert50820156735267932373860118951644846011545231799724829736909276768689832065954659
  · norm_num [List.prod_cons, List.prod_nil]
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (reduce_mod_char; decide)

private theorem descend {m q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (h : Nat.ModEq ((m*q)^3) (Nat.choose (3*(m*q)) (m*q)) 3) :
    Nat.ModEq (q^3) (Nat.choose (3*m) m) 3 := by
  have hd := Conjectures.Oeis.A005809JacobsthalDescent q m hq h5
  rw [mul_comm q m] at hd
  exact hd.symm.trans (h.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left q m) 3))

private theorem exclude95 (q : ℕ) (hq : q.Prime)
    (h : Nat.ModEq (q^3) (Nat.choose (3*95) 95) 3) : False := by
  have hc : Nat.choose (3*95) 95 = 304444308718072327505745017452617348569392351209375012312685544486873273059200 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
    decide +kernel
  rw [hc] at h
  have h3 : q^3 ∣ 304444308718072327505745017452617348569392351209375012312685544486873273059197 :=
    (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 304444308718072327505745017452617348569392351209375012312685544486873273059200)).mp h.symm
  have hd : q ∣ 304444308718072327505745017452617348569392351209375012312685544486873273059197 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
  have hm : q ∈ [3, 17, 1019, 632381, 22051611257293023713, 243699374570581055879, 1723812177027968160946698199] := by
    apply prime_in_list hq
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact cert632381
      · exact cert22051611257293023713
      · exact cert243699374570581055879
      · exact cert1723812177027968160946698199
    · norm_num [List.prod_cons, List.prod_nil]
      exact hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num at h3

private theorem exclude106 (q : ℕ) (hq : q.Prime)
    (h : Nat.ModEq (q^3) (Nat.choose (3*106) 106) 3) : False := by
  have hc : Nat.choose (3*106) 106 = 382036056083583978042444544528522385145342264074033031762198640092270167850592345022580 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
    decide +kernel
  rw [hc] at h
  have h3 : q^3 ∣ 382036056083583978042444544528522385145342264074033031762198640092270167850592345022577 :=
    (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 382036056083583978042444544528522385145342264074033031762198640092270167850592345022580)).mp h.symm
  have hd : q ∣ 382036056083583978042444544528522385145342264074033031762198640092270167850592345022577 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
  have hm : q ∈ [3, 23, 5536754435993970696267312239543802683265829914116420750176791885395219823921628188733] := by
    apply prime_in_list hq
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact cert5536754435993970696267312239543802683265829914116420750176791885395219823921628188733
    · norm_num [List.prod_cons, List.prod_nil]
      exact hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals norm_num at h3

end Cofactor95And106

open Cofactor95And106

theorem Conjectures.Oeis.A005809Cofactor95Part106 : (∀ m q : ℕ, (m = 95 ∨ m = 106) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
  intro m q hm hq h5 _hne h
  have hb := descend hq h5 h
  rcases hm with rfl | rfl
  · exact exclude95 q hq hb
  · exact exclude106 q hq hb
