import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.FirstAbel
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Prefix

open Finset MeasureTheory Filter
noncomputable section
namespace FWL

theorem H_lower (n : ℕ) : Q n ≤ H n := by
  have hp : 0 < Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  unfold H
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hp _))

theorem H_upper {n : ℕ} (h : Good n) : (H n:ℝ) ≤ Q n * L n ^ 4 := by
  have hT := h.nonneg
  have hn2 : 2 ≤ n := by
    by_contra! h1
    have : n = 1 := by have := h.pos; omega
    have h2 := h.big
    norm_num [this,L] at h2
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
  have hlg : (Nat.log 2 (n+2) : ℝ) ≤ 4 * L n := by
    refine (Real.natLog_le_logb _ _).trans ?_
    rw [Real.logb,Nat.cast_add,Nat.cast_ofNat]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    have h1 := Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
      (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith only [hn])
    rw [Real.log_pow] at h1
    norm_num at h1
    nlinarith only [h1, h.log, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hT,hT]
  unfold H
  push_cast
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlg 2)
    (show (0:ℝ)≤256*(Q n:ℝ) by positivity)).trans ?_
  have hh : 4096 ≤ L n ^ 2 := by nlinarith only [h.big]
  have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ (Q n:ℝ) * L n ^ 2 by positivity)
  linarith only [ht]

theorem width_nonneg (n q : ℕ) : 0 ≤ width n q := by unfold width; positivity

theorem width_small {n q : ℕ} (h : Good n) (hq : 0 < q) : width n q ≤ 1/2 := by
  have hn := h.real_pos
  have hT := h.nonneg
  have h2 : 2 ≤ L n := by linarith only [h.big]
  have hQ : (Q n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hp : 2 * (H n:ℝ) ≤ n := by
    refine (mul_le_mul h2 ((H_upper h).trans (mul_le_mul_of_nonneg_right hQ
      (by positivity : 0 ≤ L n ^ 4))) (Nat.cast_nonneg _) hT).trans ?_
    unfold L
    rw [← Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn]
    exact (Real.rpow_le_rpow_of_exponent_le h.real_one
      (by norm_num : (1/100000:ℝ)+(1/3+1/100000*↑(4:ℕ))≤1)).trans (Real.rpow_one _).le
  unfold width
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2),one_mul,mul_comm (H n:ℝ)]
  exact hp.trans (le_mul_of_one_le_left hn.le (by exact_mod_cast hq))

theorem first_scale {n : ℕ} (h : Good n) :
    132 * (H n:ℝ)^2 * B n * L n ^ 20 * L n ≤ (n:ℝ) / M n ^ 4 := by
  have hn := h.real_pos
  have hT := h.nonneg
  have hM := h.m_pos
  have hQ : (Q n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hB : (B n:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have h132 : 132 ≤ L n ^ 2 := by nlinarith only [h.big]
  rw [le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul h132
    (pow_le_pow_left₀ (by positivity)
      ((H_upper h).trans (mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ L n ^ 4))) 2)
    (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 hB (by positivity) (by positivity))
      (by positivity : 0 ≤ L n ^ 20)) hT) (by positivity : 0 ≤ M n ^ 4)).trans ?_
  calc
    _ = ((n:ℝ) ^ (1/3:ℝ))^2 * (n:ℝ)^(1/4:ℝ) * L n ^ 31 * M n ^ 4 := by ring
    _ ≤ _ := by
      unfold L M
      simp only [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
      exact (Real.rpow_le_rpow_of_exponent_le h.real_one (by norm_num :
        (1/3:ℝ)*↑(2:ℕ)+1/4+1/100000*↑(31:ℕ)+1/128*↑(4:ℕ) ≤ 1)).trans (Real.rpow_one _).le

theorem first_per_q {n q : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hR : ∀ x ≤ n, ∑ r ∈ units q, ‖pref (resid n q r) x‖^2 ≤
      (q:ℝ) * n * B n * L n ^ 20) :
    ∑ r ∈ units q, (∫ t in -(width n q)..width n q,
      ‖S n (f n (U n) (B n)) ((r:ℝ)/q + t) - D n (U n) (B n) q * V n t‖^2) ≤
      132 * (H n:ℝ)^2 * B n * L n ^ 20 * (q:ℝ)⁻¹ := by
  have hn := h.real_pos
  have hT := h.nonneg
  have hw := width_nonneg n q
  have h1 : 1 ≤ width n q * n := by
    unfold width
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hqQ.trans (H_lower _))) hn.le
  let K := (q:ℝ) * n * B n * L n ^ 20
  refine (wave_for_q hw (width_small h hq) hR).trans ?_
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 * width n q * K by unfold K; positivity)
  calc
    _ ≤ 132 * (width n q)^2 * n * K := by
      unfold K at *
      linarith only [h2]
    _ = _ := by unfold width K; field_simp

theorem first_err {n : ℕ} (h : Good n)
    (hAP : ∀ q ∈ Icc 1 (Q n), AP n q) :
    ∑ q ∈ Icc 1 (Q n), ∑ r ∈ units q,
     (∫ β in -(width n q)..width n q,
       ‖S n (f n (U n) (B n)) ((r : ℝ) / q + β) - D n (U n) (B n) q * V n β‖^2) ≤
      (n : ℝ) / M n ^ 4 := by
  have hT := h.nonneg
  refine (sum_le_sum (fun q hq => first_per_q h (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
    (fun x hx => prefix_bound h (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans h.q_n)
      (hAP q hq) hx))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.harmonic h.qpos h.q_n)
    (show 0 ≤ 132 * (H n:ℝ)^2 * B n * L n ^ 20 by positivity)).trans (first_scale h)

end FWL
