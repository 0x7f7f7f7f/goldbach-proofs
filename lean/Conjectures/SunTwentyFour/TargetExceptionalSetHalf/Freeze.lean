import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

-- Uses allezgavin's toll expansion and bounds on the Fourier coefficients,
-- chord and spectrum in Sun24ExceptionalSet11Part16.Averaging.
open Finset S24
open scoped Classical
namespace HalfSun

private theorem fade_edge (T : ℕ) :
    (∑ k ∈ Icc 1 T, fade T k * edge T k) ≤ 32769^4 * 4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (edges_sum T)
    (by positivity : (0:ℝ) ≤ 32769^4))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hw := widthK_pos T k
  have hb : edge T k ≤ widthK T k ^ 2 := by
    unfold widthK
    nlinarith [edge_nonneg T k]
  refine (mul_le_mul_of_nonneg_left hb (fade_pos T k).le).trans_eq ?_
  unfold fade
  field_simp

private theorem chord_freeze {P R h k : ℕ} (hP : 1 ≤ P) (hR : 1 ≤ R)
    (hh : h * R^4 ≤ 50*P^4) (hk : k ≤ period P) :
    ‖back (period P) k h - back (period P) k 0‖ ≤ edge (period P) k / (R:ℝ)^4 := by
  have he : (h:ℝ) * (R:ℝ)^4 ≤ (F0 P P:ℝ) := by rw [Fmax]; exact_mod_cast hh
  rw [back_pow (period P) k 0,pow_zero]
  refine (back_cost (period_pos hP) hk h).trans ?_
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  rw [le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (rate_nonneg ..)).trans (FM_bound hP k)

end HalfSun

open Finset S24
open scoped Classical
namespace HalfSun
theorem freeze : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (P L r d n h R : ℕ), 1 ≤ P → 1 ≤ r → r ≤ 4 → d ∈ Icc 1 (Qmax P) → slab P n →
    1 ≤ R → h * R^4 ≤ 50*P^4 →
    (‖toll P L r d (n-h) - toll P L r d n‖ ≤ C / (R:ℝ)^4) ∧
    (‖toll P L r d n‖ ≤ C) ∧
    (¬d.Coprime L → toll P L r d (n-h) = 0 ∧ toll P L r d n = 0) := by
  refine ⟨32769^4 * 4, by norm_num, ?_⟩
  intro P L r d n h R hP hr hr' hd hn hR hh
  refine ⟨?_,?_,?_⟩
  · have hh' : h ≤ 50*P^4 := (Nat.le_mul_of_pos_right _ (pow_pos hR 4)).trans hh
    have hz := toll_formula hP hr hr' hd hn.1 hn.2 (Nat.zero_le _) L
    rw [Nat.sub_zero] at hz
    rw [toll_formula hP hr hr' hd hn.1 hn.2 hh' L,hz,add_sub_add_left_eq_sub,
      ←sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (fade_edge (period P)) (by positivity))
    rw [sum_div]
    refine sum_le_sum fun k hk => ?_
    have hk' := (mem_Icc.mp hk).2
    have ht := (tailFee_local hP hr hr' hk' L).1 d hd
    rw [←mul_sub,←mul_sub,←mul_sub,norm_mul,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (fade_pos ..),wav_norm,one_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (chord_freeze hP hR hh hk'))
      (fade_pos ..).le
  · let _ : NeZero (slots P) := ⟨(show 0 < slots P from slots_pos hP).ne'⟩
    unfold toll
    refine avg_norm fun s => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (fee_le L d)).trans ?_
    unfold firstCut secondCut
    exact (norm_add_le ..).trans ((add_le_add (flag_norm _) (flag_norm _)).trans (by norm_num))
  · intro hcop
    simp [toll,fee,hcop]

end HalfSun
