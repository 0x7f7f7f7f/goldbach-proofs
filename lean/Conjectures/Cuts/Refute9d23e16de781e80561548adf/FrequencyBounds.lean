import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Frequency
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitWindow
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace P61.Base

variable (B : Base) {i : ℕ × ℤ}

theorem theta_integer_iff (i : ℕ × ℤ) :
    (∃ z : ℤ, B.theta i = z) ↔ (B.b : ℤ) ∣ i.2 := by
  refine ⟨?_, B.theta_integer i⟩
  rintro ⟨z, hz⟩
  by_contra h
  exact B.theta_ne_int (i := i) ⟨fun he => h (by rw [he]; exact dvd_zero _), h⟩ z hz

private theorem one_le_abs_cast {k : ℤ} (hk : k ≠ 0) : 1 ≤ |(k : ℝ)| := by
  have h : (1 : ℤ) ≤ |k| := Int.add_one_le_of_lt (abs_pos.mpr hk)
  exact_mod_cast h

theorem mass_eq (i : ℕ × ℤ) : B.mass i = B.α ^ i.1 * |(i.2 : ℝ)| := by
  rw [mass, lam, abs_mul, abs_pow, abs_neg, abs_of_pos B.alpha_pos]

theorem abs_mu (i : ℕ × ℤ) : |B.mu i| = B.q ^ i.1 * |(i.2 : ℝ)| := by
  rw [mu, abs_mul, abs_pow, abs_of_pos B.q_pos]

theorem abs_mu_le_mass (i : ℕ × ℤ) : |B.mu i| ≤ B.mass i := by
  rw [B.mass_eq, B.abs_mu]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ B.q_pos.le (by linarith [B.hq₂, B.alpha_ge]) _) (abs_nonneg _)

theorem one_le_mass (hi : B.Valid i) : 1 ≤ B.mass i := by
  rw [B.mass_eq]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [B.alpha_ge]))
    (one_le_abs_cast hi.1)

theorem mass_mul_abs_mu (i : ℕ × ℤ) :
    B.mass i * |B.mu i| = (B.b : ℝ) ^ i.1 * |(i.2 : ℝ)| ^ 2 := by
  rw [B.mass_eq, B.abs_mu, ← B.hmul, mul_pow]
  ring

theorem inv_mass_le_abs_mu (hi : B.Valid i) : (B.mass i)⁻¹ ≤ |B.mu i| := by
  rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le zero_lt_one (B.one_le_mass hi)), mul_comm,
    B.mass_mul_abs_mu]
  have hb : (1 : ℝ) ≤ B.b := by exact_mod_cast B.hb.le
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ (one_le_abs_cast hi.1))

theorem theta_denom_bound (hi : B.Valid i) (z : ℤ) :
    1 ≤ (B.b : ℝ) * |B.theta i - z| := by
  have he : (B.b : ℝ) * (B.theta i - z) = ((B.numerator i - B.b * z : ℤ) : ℝ) := by
    rw [mul_sub, B.theta_num, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hd : B.numerator i - (B.b : ℤ) * z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at he
    exact B.theta_ne_int hi z (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left B.bpos_real.ne'))
  rw [← abs_of_pos B.bpos_real, ← abs_mul, he]
  exact one_le_abs_cast hd

theorem theta_zero (k : ℤ) : B.theta (0, k) = (2 + (B.a : ℝ) / B.b) * k := by
  apply mul_left_cancel₀ B.bpos_real.ne'
  rw [B.theta_num]
  simp only [numerator, freqTrace, Int.cast_mul, Int.cast_sub, Int.cast_neg,
    Int.cast_natCast, Int.cast_ofNat]
  have hb := B.bpos_real
  field_simp
  ring

private theorem norm_two_ne_zero {k : ℤ} (hk : k ≠ 0) (z : ℤ) :
    z ^ 2 - 2 * k ^ 2 ≠ 0 := by
  intro he
  have h : (z : ℝ) ^ 2 = 2 * (k : ℝ) ^ 2 := by exact_mod_cast sub_eq_zero.mp he
  apply irrational_sqrt_two.ne_rational |z| |k|
  rw [Int.cast_abs, Int.cast_abs, ← abs_div, ← Real.sqrt_sq_eq_abs, div_pow, h]
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]

theorem pell_cast : (B.a : ℝ) ^ 2 = 2 * (B.b : ℝ) ^ 2 + 1 := by
  exact_mod_cast B.pell

private theorem ratio_bound : (B.a : ℝ) / B.b ≤ 2 := by
  have hb : (1 : ℝ) ≤ B.b := by exact_mod_cast B.hb.le
  rw [div_le_iff₀ B.bpos_real]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [B.pell_cast]

private theorem pell_distance {k : ℤ} (hk : k ≠ 0) (hsmall : 2 * |(k : ℝ)| ≤ B.b) (z : ℤ) :
    1 ≤ 8 * |(k : ℝ)| * |(B.a : ℝ) / B.b * k - z| := by
  let v := (B.a : ℝ) / B.b * k
  have hk1 := one_le_abs_cast hk
  change 1 ≤ 8 * |(k : ℝ)| * |v - z|
  by_cases hlarge : 1 ≤ |v - z|
  · nlinarith
  have hv : |v| ≤ 2 * |(k : ℝ)| := by
    unfold v
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B.a : ℝ) / B.b)]
    exact mul_le_mul_of_nonneg_right B.ratio_bound (abs_nonneg _)
  have hz : |(z : ℝ) + v| ≤ 5 * |(k : ℝ)| := by
    rw [show (z : ℝ) + v = 2 * v - (v - z) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have he : (z : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2 =
      (z - v) * (z + v) + ((k : ℝ) / B.b) ^ 2 := by
    suffices hv2 : v ^ 2 = 2 * (k : ℝ) ^ 2 + ((k : ℝ) / B.b) ^ 2 by
      linarith
    unfold v
    rw [mul_pow, div_pow, B.pell_cast]
    have hb := B.bpos_real
    field_simp
  have hr : |(k : ℝ) / B.b| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos B.bpos_real, div_le_iff₀ B.bpos_real]
    linarith
  have hs : |((k : ℝ) / B.b) ^ 2| ≤ 1 / 4 := by
    rw [abs_pow]
    nlinarith [abs_nonneg ((k : ℝ) / B.b)]
  have hn := one_le_abs_cast (norm_two_ne_zero hk z)
  push_cast at hn
  rw [he] at hn
  have hb := hn.trans (abs_add_le _ _)
  rw [abs_mul, abs_sub_comm (z : ℝ) v] at hb
  nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg (v - z))]

theorem theta_distance (hi : B.Valid i) (z : ℤ) :
    1 ≤ 8 * B.mass i * |B.theta i - z| := by
  by_cases h : (B.b : ℝ) ≤ 2 * B.mass i
  · exact (B.theta_denom_bound hi z).trans (mul_le_mul_of_nonneg_right
      (by linarith [B.one_le_mass hi]) (abs_nonneg _))
  obtain ⟨j, k⟩ := i
  cases j with
  | zero =>
    simp only [B.mass_eq, pow_zero, one_mul] at h ⊢
    rw [B.theta_zero, show (2 + (B.a : ℝ) / B.b) * k - z =
      (B.a : ℝ) / B.b * k - ((z - 2 * k : ℤ) : ℝ) by push_cast; ring]
    exact B.pell_distance hi.1 (le_of_not_ge h) _
  | succ j =>
    exfalso
    apply h
    have hq := B.q_lt_one
    have ha := B.alpha_pos
    rw [B.mass_eq, ← B.hmul]
    have hp : (1 : ℝ) ≤ B.α ^ j := one_le_pow₀ (by linarith [B.alpha_ge])
    have hm := one_le_mul_of_one_le_of_one_le hp (one_le_abs_cast hi.1)
    simp only [pow_succ] at hm ⊢
    nlinarith [mul_le_mul_of_nonneg_left hm ha.le]

private theorem chord (x : ℝ) (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖1 - e x‖ := by
  rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have hp := Real.pi_pos
  have hb : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hs
  linarith

theorem theta_chord (hi : B.Valid i) : 1 ≤ 2 * B.mass i * ‖1 - e (B.theta i)‖ := by
  let z := round (B.theta i)
  have he : e (B.theta i - z) = e (B.theta i) := by
    calc
      _ = e (B.theta i - z) * e z := by rw [e_int, mul_one]
      _ = _ := by rw [← e_add, sub_add_cancel]
  have hc := chord _ (abs_sub_round (B.theta i))
  rw [he] at hc
  have hp := B.one_le_mass hi
  nlinarith [B.theta_distance hi z, mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ B.mass i)]

theorem inv_chord_le (hi : B.Valid i) : ‖1 - e (B.theta i)‖⁻¹ ≤ 2 * B.mass i := by
  have hc := B.theta_chord hi
  have hp : 0 < ‖1 - e (B.theta i)‖ := by
    by_contra! h
    have := le_antisymm h (norm_nonneg _)
    rw [this, mul_zero] at hc
    norm_num at hc
  rwa [inv_le_iff_one_le_mul₀ hp]

theorem irrational_neg_alpha_pow {j : ℕ} (hj : 0 < j) : Irrational ((-B.α) ^ j) := by
  intro h
  obtain ⟨k, hk⟩ := ((B.integral.neg.pow j).mem_range_ratCast_iff.mp h)
  have ht : ((B.freqTrace j - k : ℤ) : ℝ) = B.q ^ j := by
    rw [Int.cast_sub, hk, B.freqTrace_eq, add_sub_cancel_left]
  have hp : (0 : ℤ) < B.freqTrace j - k := by
    have : (0 : ℝ) < ((B.freqTrace j - k : ℤ) : ℝ) := by rw [ht]; exact pow_pos B.q_pos j
    exact_mod_cast this
  have hl : B.freqTrace j - k < 1 := by
    have : ((B.freqTrace j - k : ℤ) : ℝ) < 1 := by
      rw [ht]
      exact pow_lt_one₀ B.q_pos.le B.q_lt_one hj.ne'
    exact_mod_cast this
  omega

private theorem lam_ne_of_lt {i' : ℕ × ℤ} (hj : B.Valid i') (hlt : i.1 < i'.1) :
    B.lam i ≠ B.lam i' := by
  intro he
  unfold lam at he
  rw [← Nat.add_sub_of_le hlt.le, pow_add, mul_assoc] at he
  have hk := mul_left_cancel₀ (pow_ne_zero i.1 (neg_ne_zero.mpr B.alpha_pos.ne')) he
  apply (B.irrational_neg_alpha_pow (Nat.sub_pos_of_lt hlt)).ne_rational i.2 i'.2
  exact (eq_div_iff (by exact_mod_cast hj.1 : (i'.2 : ℝ) ≠ 0)).mpr hk.symm

theorem lam_injective {i' : ℕ × ℤ} (hi : B.Valid i) (hj : B.Valid i')
    (he : B.lam i = B.lam i') : i = i' := by
  have h : i.1 = i'.1 := le_antisymm
    (le_of_not_gt (fun h => B.lam_ne_of_lt hi h he.symm))
    (le_of_not_gt (fun h => B.lam_ne_of_lt hj h he))
  refine Prod.ext h ?_
  unfold lam at he
  rw [h] at he
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero i'.1 (neg_ne_zero.mpr B.alpha_pos.ne')) he

end P61.Base
