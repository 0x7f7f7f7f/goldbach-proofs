import Conjectures.Cuts.Refute00d052e310529964f4462881.Eta.Products

/- The nome has half the frequency of the Euler product in eta. -/
noncomputable section
open ModularForm
open scoped Real
namespace Mesh.Eta

def leading (z : ℂ) : ℂ := Function.Periodic.qParam 24 z

lemma leading_eq (z : ℂ) : leading z = Complex.exp (2 * π * Complex.I * z / 24) := by
  simp [leading, Function.Periodic.qParam]

lemma leading_ne (z : ℂ) : leading z ≠ 0 := by
  rw [leading_eq]
  exact Complex.exp_ne_zero _

lemma nome_ne (z : ℂ) : nome z ≠ 0 := Complex.exp_ne_zero _

lemma norm_nome (z : ℂ) : ‖nome z‖ = r z.im := by
  rw [nome, Complex.norm_exp, r]
  simp [Complex.mul_re, Complex.mul_im]

lemma nome_lt {z : ℂ} (hz : 0 < z.im) : ‖nome z‖ < 1 :=
  (norm_nome z).trans_lt (radius_lt hz)

lemma leading_half (z : ℂ) : leading (z/2)^2 = leading z := by
  rw [leading_eq, leading_eq, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma leading_double (z : ℂ) : leading (2*z) = leading z ^ 2 := by
  rw [leading_eq, leading_eq, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma leading_power (z : ℂ) : leading z ^ 12 = nome z := by
  rw [leading_eq, nome, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eta_euler (z : ℂ) : eta z = leading z * D (nome z ^ 2) := by
  have h : Function.Periodic.qParam 1 z = nome z ^ 2 := by
    rw [Function.Periodic.qParam, nome, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  change leading z * D (Function.Periodic.qParam 1 z) = _
  rw [h]

lemma eta_half (z : ℂ) : eta (z/2) = leading (z/2) * D (nome z) := by
  rw [eta_euler]
  have he : nome (z/2)^2 = nome z := by
    rw [nome, nome, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]

lemma eta_double (z : ℂ) : eta (2*z) = leading z ^ 2 * D (nome z ^ 4) := by
  rw [eta_euler, leading_double]
  have he : nome (2*z)^2 = nome z ^ 4 := by
    rw [nome, nome, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]

theorem theta_positive {z : ℂ} (hz : 0 < z.im) :
    T (nome z) = eta z ^ 5 / (eta (z/2)^2 * eta (2*z)^2) := by
  have h := leading_ne z
  rw [T_positive (nome_lt hz), eta_euler, eta_half, eta_double, mul_pow (leading (z/2)),
    leading_half]
  rw [mul_pow, mul_pow, ← pow_mul]
  have he : leading z * D (nome z) ^ 2 * (leading z ^ (2*2) * D (nome z ^ 4) ^ 2) =
      leading z ^ 5 * (D (nome z) ^ 2 * D (nome z ^ 4) ^ 2) := by ring
  rw [he, mul_div_mul_left _ _ (pow_ne_zero 5 h)]

theorem theta_negative {z : ℂ} (hz : 0 < z.im) :
    T (-nome z) = eta (z/2)^2 / eta z := by
  rw [T_negative (nome_lt hz), eta_half, eta_euler, mul_pow, leading_half,
    mul_div_mul_left _ _ (leading_ne z)]

theorem coordinate {z : ℂ} (hz : 0 < z.im) {q : ℂ} (hq : q^2 = nome z ^ 2) :
    H q / nome z = (T q / eta z) ^ 12 := by
  have hn := D_ne (power_lt (nome_lt hz) (j := 2) two_ne_zero)
  rw [T, hq, eta_euler, mul_comm (leading z), mul_div_mul_left _ _ hn,
    div_pow, leading_power, ← pow_mul, H]

end Mesh.Eta

end

/- Both scaled square roots occur squared. This fixes the multiplier
   without a choice of branches for a product of square roots. -/
noncomputable section
open HalfLog ModularForm
namespace Mesh.Eta

lemma reciprocal_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1/z).im := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr (Modular.nz hz))

lemma half_im {z : ℂ} (hz : 0 < z.im) : 0 < (z/2).im := by
  rw [Complex.div_ofNat_im]
  positivity

lemma double_im {z : ℂ} (hz : 0 < z.im) : 0 < (2*z).im := by
  rw [two_mul, Complex.add_im]
  positivity

lemma scaled_factors (z : ℂ) :
    Modular.factor (2*z)^2 * Modular.factor (z/2)^2 = Modular.factor z ^ 4 := by
  rw [Modular.factor_sq, Modular.factor_sq, show 4 = 2*2 by rfl, pow_mul, Modular.factor_sq]
  ring

lemma T_invert {z : ℂ} (hz : 0 < z.im) :
    T (nome (-1/z)) = Modular.factor z * T (nome z) := by
  have hn := Modular.factor_ne hz
  rw [theta_positive (reciprocal_im hz), theta_positive hz,
    show (-1/z)/2 = -1/(2*z) by ring,
    show 2*(-1/z) = -1/(z/2) by ring,
    Modular.eta_S hz, Modular.eta_S (double_im hz), Modular.eta_S (half_im hz),
    mul_pow, mul_pow, mul_pow, mul_mul_mul_comm (Modular.factor (2*z)^2),
    scaled_factors, mul_comm (eta (2*z)^2),
    show Modular.factor z ^ 5 = Modular.factor z ^ 4 * Modular.factor z by ring,
    mul_assoc (Modular.factor z ^ 4), mul_div_mul_left _ _ (pow_ne_zero 4 hn),
    mul_div_assoc]

lemma coordinate_invert {z : ℂ} (hz : 0 < z.im) :
    H (nome (-1/z)) / nome (-1/z) = H (nome z) / nome z := by
  rw [coordinate (reciprocal_im hz) rfl, coordinate hz rfl,
    T_invert hz, Modular.eta_S hz, mul_div_mul_left _ _ (Modular.factor_ne hz)]

theorem transform (P : Polynomial ℂ) (z : ℂ) (hz : 0 < z.im) :
    seriesForm T H P (-1/z) = Modular.factor z ^ 3 * seriesForm T H P z := by
  rw [seriesForm, seriesForm, T_invert hz, coordinate_invert hz, mul_pow, mul_assoc]

lemma wall_invert {v : ℂ} (hv : 0 < v.im) :
    Modular.factor v * T (-nome v) = 2 * eta (2 * (-1/v)) ^ 2 / eta (-1/v) := by
  have hf := Modular.factor_ne hv
  rw [theta_negative hv, show 2*(-1/v) = -1/(v/2) by ring,
    Modular.eta_S (half_im hv), Modular.eta_S hv, mul_pow,
    ← mul_assoc (2 : ℂ), show 2 * Modular.factor (v/2)^2 = Modular.factor v^2 by
      rw [Modular.factor_sq, Modular.factor_sq]; ring,
    sq (Modular.factor v), mul_assoc, mul_div_mul_left _ _ hf, mul_div_assoc]

end Mesh.Eta

end

/- Uniform control of the two Euler products after inversion. -/
noncomputable section
open Metric HalfLog ModularForm
open scoped Real
namespace Mesh.Eta

private lemma compact_bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ q : ℂ, ‖q‖ ≤ Real.exp (-π) → a ≤ ‖D q‖ ∧ ‖D q‖ ≤ b := by
  let K := closedBall (0 : ℂ) (Real.exp (-π))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hn : K.Nonempty := ⟨0, mem_closedBall_self (Real.exp_pos _).le⟩
  have hsub : K ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
  have hc : ContinuousOn D K := D_diff.continuousOn.mono hsub
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hn hc.norm
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hn hc.norm
  have hq' : ‖q‖ < 1 := by simpa [mem_ball] using hsub hq
  have hp' : ‖p‖ < 1 := by simpa [mem_ball] using hsub hp
  refine ⟨‖D q‖, ‖D p‖, norm_pos_iff.mpr (D_ne hq'), norm_pos_iff.mpr (D_ne hp'), ?_⟩
  intro z hz
  have hz' : z ∈ K := by simpa [K, mem_closedBall] using hz
  exact ⟨hmin hz', hmax hz'⟩

private lemma small_nome {w : ℂ} (hw : 1/2 ≤ w.im) :
    ‖nome w ^ 2‖ ≤ Real.exp (-π) ∧ ‖nome w ^ 4‖ ≤ Real.exp (-π) := by
  have he : ‖nome w ^ 2‖ ≤ Real.exp (-π) := by
    rw [norm_pow, norm_nome, r, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    nlinarith [Real.pi_pos]
  have hf := nome_lt (show 0 < w.im by linarith)
  refine ⟨he, ?_⟩
  rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (power_lt hf two_ne_zero).le two_ne_zero).trans he

private lemma leading_cube (w : ℂ) : ‖leading w‖ ^ 3 = Real.exp (-π * w.im / 4) := by
  rw [← norm_pow, leading_eq, ← Complex.exp_nat_mul, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re]
  ring

private lemma quotient_norm (w : ℂ) :
    ‖2 * eta (2*w) ^ 2 / eta w‖ =
      (2 * ‖D (nome w ^ 4)‖^2 / ‖D (nome w ^ 2)‖) * Real.exp (-π*w.im/4) := by
  have hn := norm_pos_iff.mpr (leading_ne w)
  rw [eta_double, eta_euler, norm_div, norm_mul, Complex.norm_two,
    norm_pow, norm_mul, norm_pow, norm_mul, ← leading_cube]
  have he : (2:ℝ) * ((‖leading w‖^2 * ‖D (nome w ^ 4)‖)^2) =
      ‖leading w‖ * (2 * ‖D (nome w ^ 4)‖^2 * ‖leading w‖^3) := by ring
  rw [he, mul_div_mul_left _ _ hn.ne', div_mul_eq_mul_div]

theorem inverted_bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ v : ℂ,
    0 < v.im → 1/2 ≤ (-1/v).im →
    a * Real.exp (-π * (-1/v).im / 4) ≤ ‖Modular.factor v‖ * ‖T (-nome v)‖ ∧
    ‖Modular.factor v‖ * ‖T (-nome v)‖ ≤ b * Real.exp (-π * (-1/v).im / 4) := by
  obtain ⟨a, b, ha, hb, h⟩ := compact_bounds
  refine ⟨2*a^2/b, 2*b^2/a, by positivity, by positivity, fun v hv hw => ?_⟩
  obtain ⟨h2, h4⟩ := small_nome hw
  obtain ⟨hc, hd⟩ := h _ h2
  obtain ⟨he, hf⟩ := h _ h4
  rw [← norm_mul, wall_invert hv, quotient_norm]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (by gcongr) (ha.trans_le hc) hd) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (by gcongr) ha hc) (Real.exp_pos _).le

end Mesh.Eta

end

/- The same non-tangential cone is used at the two real endpoints. -/
noncomputable section
open HalfLog
open scoped Real
namespace Mesh.Eta

lemma cone_height {v : ℂ} (hv : 0 < v.im) (ha : |v.re| ≤ v.im) :
    1 / (2*v.im) ≤ (-1/v).im := by
  rw [neg_div, one_div v, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg,
    div_le_div_iff₀ (by positivity) (Complex.normSq_pos.mpr (Modular.nz hv)), Complex.normSq_apply]
  have h := sq_le_sq.mpr (ha.trans (le_abs_self _))
  nlinarith

lemma cone_high {v : ℂ} (hv : 0 < v.im) (hy : v.im ≤ 1) (ha : |v.re| ≤ v.im) :
    1/2 ≤ (-1/v).im :=
  (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2*v.im)
    (by linarith : 2*v.im ≤ 2)).trans (cone_height hv ha)

lemma factor_lower {v : ℂ} (hv : 0 < v.im) (hy : v.im ≤ 1) :
    v.im ≤ ‖Modular.factor v‖ := by
  apply (sq_le_sq₀ hv.le (norm_nonneg _)).mp
  rw [← norm_pow, Modular.factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact (pow_le_of_le_one hv.le hy two_ne_zero).trans (Complex.im_le_norm _)

private lemma exp_power (n : ℕ) {y t : ℝ} (hy : 0 < y) (ht : 1/(2*y) ≤ t) :
    Real.exp (-π*t/4) ≤ (8^n * (n.factorial : ℝ)) * y^n := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h : 1 / (8*y) ≤ π*t/4 := by
    rw [show 1 / (8*y) = 1 / (2*y) / 4 by rw [div_div]; ring_nf]
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) ht'.le]
  calc
    _ ≤ Real.exp (-(1/(8*y))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (1/(8*y)))⁻¹ := Real.exp_neg _
    _ ≤ ((1/(8*y))^n / (n.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (1/(8*y)) (by positivity) n)
    _ = _ := by rw [inv_div, one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring

theorem cone_decay (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ v : ℂ, 0 < v.im → v.im ≤ 1 →
    |v.re| ≤ v.im → ‖T (-nome v)‖ ≤ A * v.im ^ m := by
  obtain ⟨_, B, _, hB, hb⟩ := inverted_bounds
  refine ⟨B * (8^(m+1) * ((m+1).factorial : ℝ)), by positivity, fun v hv hy ha => ?_⟩
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ ‖Modular.factor v‖ * ‖T (-nome v)‖ :=
      mul_le_mul_of_nonneg_right (factor_lower hv hy) (norm_nonneg _)
    _ ≤ B * Real.exp (-π * (-1/v).im / 4) := (hb v hv (cone_high hv hy ha)).2
    _ ≤ B * ((8^(m+1) * ((m+1).factorial : ℝ)) * v.im^(m+1)) :=
      mul_le_mul_of_nonneg_left (exp_power (m+1) hv (cone_height hv ha)) hB.le
    _ = _ := by rw [pow_succ v.im]; ring

theorem cone_coordinate : ∃ K : ℝ, 0 < K ∧ ∀ v : ℂ, 0 < v.im → v.im ≤ 1 →
    |v.re| ≤ v.im → ‖H (-nome v) / (-nome v)‖ ≤ K := by
  obtain ⟨_, B, _, hB, hb⟩ := inverted_bounds
  obtain ⟨c, hc, he⟩ := Modular.eta_lower
  refine ⟨(B/c)^12, by positivity, fun v hv hy ha => ?_⟩
  have hw := cone_high hv hy ha
  rw [div_neg, norm_neg, coordinate hv (neg_sq (nome v)), norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 12
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (ModularForm.eta_ne_zero hv))]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (Modular.factor_ne hv))
  rw [mul_left_comm _ (B/c), ← norm_mul (Modular.factor v) (ModularForm.eta v), ← Modular.eta_S hv]
  refine (hb v hv hw).2.trans ?_
  rw [show B * Real.exp (-π * (-1/v).im / 4) =
      B / c * (c * Real.exp (-π * (-1/v).im / 4)) by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']]
  exact mul_le_mul_of_nonneg_left (he _ hw) (by positivity)

end Mesh.Eta

end

noncomputable section
open Metric HalfLog
open scoped Real
namespace Mesh.Eta

private lemma nome_one (v : ℂ) : nome (1+v) = -nome v := by
  rw [nome, nome, mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

private lemma nome_minus (v : ℂ) : nome (v-1) = -nome v := by
  rw [nome, nome, mul_sub, mul_one, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma cone_reduce {z : ℂ} (hz : |z.re-1| ≤ z.im ∨ |z.re+1| ≤ z.im) :
    ∃ v : ℂ, v.im = z.im ∧ |v.re| ≤ v.im ∧ nome z = -nome v := by
  rcases hz with h|h
  · refine ⟨z-1, by simp, by simpa using h, ?_⟩
    rw [← nome_one, show 1+(z-1) = z by ring]
  · refine ⟨z+1, by simp, by simpa using h, ?_⟩
    rw [← nome_minus, add_sub_cancel_right]

private lemma eval_bound (P : Polynomial ℂ) (K : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ, ‖w‖ ≤ K → ‖P.eval w‖ ≤ B := by
  have hc : Continuous (fun w : ℂ => P.eval w) := P.continuous
  obtain ⟨B, h⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun w hw => ?_⟩
  exact (h w (by simpa [mem_closedBall] using hw)).trans (le_max_left _ _)

theorem flat (P : Polynomial ℂ) : cusp (seriesForm T H P) := by
  intro m
  obtain ⟨A, ha, h⟩ := cone_decay m
  obtain ⟨K, _, hk⟩ := cone_coordinate
  obtain ⟨B, hb, he⟩ := eval_bound P K
  refine ⟨A^3 * B, by positivity, fun z hz hy hs => ?_⟩
  obtain ⟨v, hv, hv', hn⟩ := cone_reduce hs
  rw [← hv] at hz hy
  have hp : (v.im ^ m)^3 ≤ v.im ^ m :=
    pow_le_of_le_one (by positivity) (pow_le_one₀ hz.le hy) (by norm_num)
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h v hz hy hv') 3
  rw [mul_pow] at ht
  rw [seriesForm, hn, norm_mul, norm_pow, ← hv]
  exact (mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    (he _ (hk v hz hy hv')) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Mesh.Eta

end

/- On the imaginary axis the inverted height is exactly the reciprocal
   of the original height. Absorb one power of the height into the exponential. -/
noncomputable section
open HalfLog
open scoped Real
namespace Mesh.Eta

private lemma nome_imag (y : ℝ) : nome (Complex.I*y) = (r y : ℂ) := by
  rw [nome, r, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 1
  rw [mul_assoc (π : ℂ), ← mul_assoc Complex.I, Complex.I_mul_I]
  ring

private lemma axis_im (y : ℝ) : (Complex.I * y).im = y := by simp

private lemma reciprocal_axis (y : ℝ) : (-1/(Complex.I*y)).im = y⁻¹ := by
  rw [neg_div, one_div, mul_inv, Complex.inv_I, neg_mul, neg_neg,
    ← Complex.ofReal_inv, axis_im]

private lemma axis_factor {y : ℝ} (hy : 0 < y) (ht : y ≤ 1) :
    y ≤ ‖Modular.factor (Complex.I * y)‖ ∧ ‖Modular.factor (Complex.I * y)‖ ≤ 1 := by
  have he : ‖Modular.factor (Complex.I * y)‖^2 = y := by
    rw [← norm_pow, Modular.factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_of_nonneg hy.le]
  constructor
  · apply (sq_le_sq₀ hy.le (norm_nonneg _)).mp
    rw [he]
    exact pow_le_of_le_one hy.le ht two_ne_zero
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [he, one_pow]
    exact ht

private lemma absorb_height {y : ℝ} (hy : 0 < y) :
    Real.exp (-π*y⁻¹/4) ≤ y * (8 * Real.exp (-(π/8)/y)) := by
  have h : 1 ≤ y * (8 * Real.exp ((π/8)/y)) := by
    have hx := Real.add_one_le_exp ((π/8)/y)
    have ha : 1/(8*y) ≤ Real.exp ((π/8)/y) := by
      refine le_trans ?_ hx
      field_simp
      linarith [Real.pi_gt_three]
    rw [← mul_assoc, mul_comm y (8:ℝ)]
    exact (div_le_iff₀' (by positivity : 0 < 8*y)).mp ha
  calc
    _ = 1 * Real.exp (-π*y⁻¹/4) := (one_mul _).symm
    _ ≤ (y * (8 * Real.exp ((π/8)/y))) * Real.exp (-π*y⁻¹/4) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, show (π/8)/y + -π*y⁻¹/4 = -(π/8)/y by ring]

theorem axis_bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ y : ℝ, 0 < y → y ≤ 1 →
    a * Real.exp (-(π/4)/y) ≤ ‖T (-(r y:ℂ))‖ ∧
    ‖T (-(r y:ℂ))‖ ≤ b * Real.exp (-(π/8)/y) := by
  obtain ⟨a, b, ha, hb, h⟩ := inverted_bounds
  refine ⟨a, b*8, ha, by positivity, fun y hy ht => ?_⟩
  have he := h (Complex.I*y) (by rw [axis_im]; exact hy)
    (by rw [reciprocal_axis, ← one_div, le_div_iff₀ hy]; linarith)
  rw [reciprocal_axis, nome_imag] at he
  obtain ⟨hl, hu⟩ := axis_factor hy ht
  constructor
  · rw [show -(π/4)/y = -π*y⁻¹/4 by ring]
    exact he.1.trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  · apply le_of_mul_le_mul_left _ hy
    refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (he.2.trans ?_)
    exact (mul_le_mul_of_nonneg_left (absorb_height hy) hb.le).trans_eq (by ring)

theorem decay : ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 0 < A ∧ ∀ y t : ℝ, 0 < y → y < t → t ≤ 1 →
    (‖T (-(r y:ℂ))‖ / ‖T (-(r t:ℂ))‖)^3 ≤ C * Real.exp (A/t - c/y) := by
  obtain ⟨a, b, ha, hb, h⟩ := axis_bounds
  refine ⟨(b/a)^3, 3*(π/8), 3*(π/4), by positivity, by positivity, by positivity,
    fun y t hy hyt ht => ?_⟩
  have ht' := hy.trans hyt
  have h1 := (h y hy (hyt.le.trans ht)).2
  have h2 := (h t ht' ht).1
  have hr := div_le_div₀ (by positivity) h1 (by positivity) h2
  refine (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hr 3).trans_eq ?_
  rw [mul_div_mul_comm, mul_pow, ← Real.exp_sub, ← Real.exp_nat_mul]
  push_cast
  ring_nf

end Mesh.Eta

end
