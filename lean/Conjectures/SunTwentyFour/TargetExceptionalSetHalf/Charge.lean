import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Pair

-- Adapted from allezgavin's Sun24ExceptionalSet11Part16.Averaging,
-- summing the unit dilations before bounding the three fees.
noncomputable section
open Finset S24
open scoped Classical
namespace HalfSun
def short (P L r u n i j : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 (Qmax P), if u.Coprime d then
    toll P L r d n * discrepancy d n (u*i) (u*j) else 0

private lemma expand_pair (Q : ℕ) (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (E : Finset ℕ)
    (hS : ∀ u ∈ S, 0 < u) (a b : ℕ → ℂ) :
    pair Q S B E a b =
      ∑ n ∈ E, ∑ z ∈ B, ∑ u ∈ S, ∑ d ∈ Icc 1 Q, (a n * b d) *
        (if u.Coprime d then discrepancy d n (u*z.1) (u*z.2) else 0) := by
  unfold pair
  simp_rw [pair_flat]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s:=B)]
  apply sum_congr rfl
  intro u hu
  have hi : Set.InjOn (fun z : ℕ × ℕ => (u*z.1,u*z.2)) B := by
    intro z _ y _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (hS u hu) (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left (hS u hu) (congrArg Prod.snd h))
  rw [zoom, sum_image hi]
  refine sum_congr rfl fun z _ => sum_congr rfl fun d _ => ?_
  by_cases h : u.Coprime d <;> simp [h]

private lemma charge_eq {P L r : ℕ} (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (E : Finset ℕ)
    (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4) (hS : ∀ u ∈ S, 0 < u)
    (he : ∀ n ∈ E, slab P n) :
    (∑ n ∈ E, ∑ z ∈ B, ∑ u ∈ S, short P L r u n z.1 z.2) =
    pair (Qmax P) S B E (fun _ => 1) (frontFee P L) +
    pair (Qmax P) S B E (fun _ => 1) (midFee P L) +
    ∑ k ∈ Icc 1 (period P), (fade (period P) k : ℂ) *
      pair (Qmax P) S B E (wav (period P) k) (tailFee P L r k) := by
  simp only [expand_pair _ _ _ _ hS,mul_sum,← sum_add_distrib,one_mul]
  rw [sum_comm (s:=Icc 1 (period P)), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm (s:=Icc 1 (period P)), ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm (s:=Icc 1 (period P)), ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [short, sum_comm (s:=Icc 1 (period P)), ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have ht := toll_formula hP hr hr' hd (he n hn).1 (he n hn).2 (Nat.zero_le _) L
  have hz (k : ℕ) : back (period P) k 0 = 1 := by simp [back,SunFourier.e]
  simp only [Nat.sub_zero,hz,mul_one] at ht
  rw [ht]
  by_cases h : u.Coprime d
  · simp only [ite_eq_left h, add_mul, sum_mul, mul_assoc]
  · simp [h]

private lemma fade_sum (T : ℕ) :
    ∑ k ∈ Icc 1 T, fade T k ≤ 32769^4 * 4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (edges_sum T) (by positivity : (0:ℝ) ≤ 32769^4))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [fade,div_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (widthK_pos T k) _)
    (pow_le_pow_right₀ (widthK_ge T k) (by decide))

theorem charge : ∃ C : ℝ, 1 ≤ C ∧ ∀ (P L r : ℕ) (S : Finset ℕ)
    (B : Finset (ℕ×ℕ)) (E : Finset ℕ) (F : ℝ), 1 ≤ P → 1 ≤ r → r ≤ 4 →
    (∀ u ∈ S, 0 < u) → (∀ n ∈ E, slab P n) → 0 ≤ F →
    (∀ a b : ℕ → ℂ, unitOn E a → localOn (Qmax P) L b → ‖pair (Qmax P) S B E a b‖ ≤ F) →
    ‖∑ n ∈ E, ∑ z ∈ B, ∑ u ∈ S, short P L r u n z.1 z.2‖ ≤ C * F := by
  refine ⟨2 + 32769^4 * 4,by norm_num,?_⟩
  intro P L r S B E F hP hr hr' hS he hf hb
  have ha : unitOn E (fun _ => 1) := fun _ _ => norm_one.le
  rw [charge_eq S B E hP hr hr' hS he, add_mul,two_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (hb _ _ ha (frontFee_local hP L)) (hb _ _ ha (midFee_local P L)))) ?_)
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (fade_sum (period P)) hf))
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  have hw : unitOn E (wav (period P) k) := fun _ _ => (wav_norm ..).le
  have hp := (fade_pos (period P) k).le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (hb _ _ hw (tailFee_local hP hr hr' (mem_Icc.mp hk).2 L)) hp

end HalfSun
