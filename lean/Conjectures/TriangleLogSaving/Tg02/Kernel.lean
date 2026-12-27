import Conjectures.TriangleLogSaving.Tg02.Product

/-! Real estimates for the logarithmic kernel. -/


noncomputable section
open Filter Real
namespace TG02

structure Large (T : ℝ) : Prop where
  big : 20 ≤ T
  logs : 2 ≤ log T

variable {T d b : ℝ}

lemma Large.pos (H : Large T) : 0 < T := by linarith [H.big]
lemma Large.lp (H : Large T) : 0 < log T := by linarith [H.logs]

lemma eventually_large : ∀ᶠ T : ℝ in atTop, Large T := by
  filter_upwards [eventually_ge_atTop 20, tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with T ht hl using ⟨ht, hl⟩

lemma K_nonneg (H : Large T) (d : ℝ) : 0 ≤ K T d := by
  have ht := H.pos
  have hl := H.lp
  have h := one_div_le_one_div_of_le hl (log_le_self ht.le)
  unfold K radial
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right
    (log_le_log (by positivity) (add_le_add_left
      (pow_le_pow_left₀ (by positivity) h 2) _)) (by norm_num))

lemma entry_nonneg (H : Large T) (v u : ℝ) : 0 ≤ entry T v u := by
  unfold entry
  split
  · exact le_rfl
  · exact mul_nonneg (w_nonneg _) (K_nonneg H _)

private lemma radial_lower {x : ℝ} (hx : 0 < x) (d : ℝ) :
    -log x ≤ radial (1/x) d := by
  have h := log_le_log (show 0 < (1/x)^2 by positivity)
    (le_add_of_nonneg_right (sq_nonneg d))
  rw [log_pow, one_div, log_inv, Nat.cast_ofNat] at h
  unfold radial
  rw [one_div]
  linarith

private lemma radial_upper (H : Large T) (hd : |d| ≤ 1/log T) :
    radial (1/log T) d ≤ 0 := by
  have hl := H.lp
  have ha : 1/log T ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) H.logs
  have h₁ := pow_le_pow_left₀ (abs_nonneg d) (hd.trans ha) 2
  rw [sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 1/log T by positivity) ha 2
  exact div_nonpos_of_nonpos_of_nonneg (log_nonpos (by positivity) (by linarith)) (by norm_num)

lemma K_close (H : Large T) (hd : |d| ≤ 1/log T) : K T d ≤ log T := by
  unfold K
  linarith [radial_upper H hd, radial_lower H.pos d]

lemma K_medium (H : Large T) (hd : |d| ≤ 1/log T) (h : T^(-b) < |d|) :
    K T d ≤ b * log T := by
  have ht := H.pos
  have h₁ := pow_le_pow_left₀ (rpow_pos_of_pos ht (-b)).le h.le 2
  rw [sq_abs] at h₁
  have h₂ := log_le_log (show 0 < (T^(-b))^2 by positivity)
    (h₁.trans (le_add_of_nonneg_left (sq_nonneg (1/T))))
  rw [log_pow, log_rpow ht, Nat.cast_ofNat] at h₂
  have hu := radial_upper H hd
  unfold K radial at *
  linarith only [hu, h₂]

lemma eventually_K_lower (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, |d| ≤ T^(-b) → (min b 1 / 2) * log T ≤ K T d := by
  let c := min b 1
  have hc : 0 < c := lt_min hb one_pos
  have hs := tendsto_log_atTop.eventually
    (isLittleO_log_id_atTop.bound (show 0 < c/4 by positivity))
  filter_upwards [eventually_large, hs, tendsto_log_atTop.eventually
    (eventually_ge_atTop (4/c))] with T H hlog hT
  intro d hd
  have ht := H.pos
  have hl := H.lp
  have h1 : 1 ≤ T := by linarith [H.big]
  have hL : log (log T) ≤ c/4 * log T := by
    simp only [Real.norm_eq_abs, id_eq, abs_of_pos hl] at hlog
    exact (le_abs_self _).trans hlog
  have h4 : 4 ≤ log T * c := (div_le_iff₀ hc).mp hT
  have hA : 1/T ≤ T^(-c) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_right b 1))
  have hB : |d| ≤ T^(-c) :=
    hd.trans (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_left b 1)))
  have hC := pow_le_pow_left₀ (abs_nonneg d) hB 2
  rw [sq_abs] at hC
  have hu : (1/T)^2 + d^2 ≤ 2*(T^(-c))^2 := by
    rw [two_mul]
    exact add_le_add (pow_le_pow_left₀ (by positivity) hA 2) hC
  have hU := log_le_log (by positivity) hu
  rw [log_mul (by norm_num) (by positivity), log_pow, log_rpow ht, Nat.cast_ofNat] at hU
  have hD := radial_lower hl d
  change c / 2 * log T ≤ radial (1/log T) d - radial (1/T) d
  unfold radial at hD ⊢
  linarith only [hL, h4, hU, hD, log_le_self (by norm_num : (0:ℝ) ≤ 2)]

lemma K_decay (H : Large T) (hd : 0 < |d|) :
    K T d ≤ (1/log T)^2 / d^2 := by
  have ht := H.pos
  have hl := H.lp
  have hq : 0 < d^2 := sq_pos_of_ne_zero (abs_pos.mp hd)
  let A := (1/log T)^2
  let B := (1/T)^2
  have ha : 0 ≤ A := sq_nonneg _
  have hb : 0 ≤ B := sq_nonneg _
  have he : K T d = log ((A + d^2)/(B + d^2)) / 2 := by
    rw [log_div (by positivity) (by positivity), sub_div]
    rfl
  have h₁ := log_le_sub_one_of_pos (show 0 < (A + d^2)/(B + d^2) by positivity)
  have h₂ : (A + d^2)/(B + d^2) ≤ A/d^2 + 1 := by
    calc
      _ ≤ (A + d^2)/d^2 := div_le_div_of_nonneg_left (by positivity) hq
        (le_add_of_nonneg_left hb)
      _ = _ := by rw [add_div, div_self hq.ne']
  rw [he]
  change _ ≤ A/d^2
  linarith only [h₁, h₂, show 0 ≤ A/d^2 by positivity]

lemma K_outside (H : Large T) (hd : 1/log T < |d|) : K T d ≤ 1 := by
  have hh := one_div_pos.mpr H.lp
  have hp := hh.trans hd
  have h := pow_le_pow_left₀ hh.le hd.le 2
  rw [sq_abs] at h
  exact (K_decay H hp).trans ((div_le_one (sq_pos_of_ne_zero (abs_pos.mp hp))).mpr h)

/-- For fixed b, absorb the entire tail into b times the unit-scale zero kernel. -/
lemma K_far (H : Large T) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 1/log T ≤ b^2/2) (hd : b < |d|) :
    K T d ≤ b * (1 / (1 + d^2)) := by
  have hp := hb.trans hd
  have hq := sq_pos_of_ne_zero (abs_pos.mp hp)
  have h := pow_le_pow_left₀ hb.le hd.le 2
  rw [sq_abs] at h
  have h₂ : b^2 ≤ 1 := by nlinarith
  have hs : (1/log T)^2 ≤ b * b^2/2 := by
    have h₁ := one_div_pos.mpr H.lp
    have hx : 1/log T ≤ b := by nlinarith
    rw [sq, mul_div_assoc]
    exact mul_le_mul hx hl h₁.le hb.le
  apply (K_decay H hp).trans
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hq (by positivity)]
  calc
    _ ≤ b * b^2/2 * (1 + d^2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = b/2 * (b^2 + b^2*d^2) := by ring
    _ ≤ b/2 * (d^2 + d^2) := mul_le_mul_of_nonneg_left
      (add_le_add h (mul_le_of_le_one_left hq.le h₂)) (by positivity)
    _ = _ := by ring

end TG02
