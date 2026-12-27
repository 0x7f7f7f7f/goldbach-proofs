import Conjectures.Cuts.Refute00d052e310529964f4462881.Faber.PrincipalPart
import Conjectures.Cuts.Refute00d052e310529964f4462881.Faber.Polynomials
import Conjectures.Cuts.Refute00d052e310529964f4462881.Chart

noncomputable section
open Real Metric

namespace Mesh.Faber

def tip (y : ℝ) := -(r y : ℂ)

lemma radius_pos (t : ℝ) : 0 < r t := exp_pos _

lemma radius_lt {t : ℝ} (ht : 0 < t) : r t < 1 := by
  rw [r, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) ht

lemma radius_mono {t y : ℝ} (hyt : y ≤ t) : r t ≤ r y :=
  exp_monotone (mul_le_mul_of_nonpos_left hyt (neg_nonpos.mpr pi_pos.le))

lemma tip_norm (t : ℝ) : ‖tip t‖ = r t := by
  rw [tip, norm_neg, Complex.norm_of_nonneg (radius_pos t).le]

lemma inv_rad_pow (m : ℕ) (t : ℝ) : (r t ^ m)⁻¹ = exp (π * m * t) := by
  rw [r, ← exp_nat_mul, ← exp_neg]
  congr 1
  ring

/-- Geometric loss for a circle a distance d above the evaluation point. -/
lemma gap_cost {d : ℝ} (hd : 0 < d) : (1 - r d)⁻¹ ≤ 1 + d⁻¹ := by
  have h : 1 + d ≤ exp (π*d) := by
    linarith [add_one_le_exp (π*d), mul_le_mul_of_nonneg_right pi_gt_three.le hd.le]
  have hr : 1 - r d = (exp (π*d) - 1) / exp (π*d) := by
    rw [r, neg_mul, exp_neg, sub_div, div_self (exp_pos _).ne', one_div]
  rw [hr, inv_div, div_le_iff₀ (by linarith : 0 < exp (π*d) - 1)]
  field_simp
  linarith

variable {T H : ℂ → ℂ}

lemma tip_nonzero (hc : Chart T H) {t : ℝ} (ht : 0 < t) :
    0 < ‖T (tip t)‖ :=
  norm_pos_iff.mpr (hc.tn _ ((tip_norm t).trans_lt (radius_lt ht)))

lemma tip_mono (hc : Chart T H) {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) :
    ‖T (tip y)‖ ≤ ‖T (tip t)‖ :=
  hc.tmin y hy _ ((tip_norm t).trans_le (radius_mono hyt))

/-- The geometric multiplier is strictly contractive on the entire disk. -/
lemma chart_ratio (hc : Chart T H) {y t : ℝ} (hy : 0 < y) (hyt : y < t)
    {w : ℂ} (hw : ‖w‖ ≤ r t) :
    ‖H (tip y) / tip y * w / H w‖ ≤ r (t-y) := by
  have hhw := hc.hmin y hy w (hw.trans (radius_mono hyt.le))
  have hp := norm_pos_iff.mpr (hc.hn w (hw.trans_lt (radius_lt (hy.trans hyt))))
  have he : r (t-y) = r t / r y := by
    rw [r, r, r, mul_sub, exp_sub]
  rw [norm_div, norm_mul, norm_div, tip_norm, he]
  have hy' := radius_pos y
  calc
    _ = (‖H (tip y)‖ / ‖H w‖) * (‖w‖ / r y) := by ring
    _ ≤ 1 * (r t / r y) :=
      mul_le_mul ((div_le_one hp).mpr hhw) (div_le_div_of_nonneg_right hw hy'.le)
        (by positivity) zero_le_one
    _ = _ := one_mul _

lemma denom_lower (hc : Chart T H) {y t : ℝ} (hy : 0 < y) (hyt : y < t)
    {w : ℂ} (hw : ‖w‖ ≤ r t) :
    1 - r (t-y) ≤ ‖1 - H (tip y) / tip y * w / H w‖ := by
  refine le_trans ?_ (norm_sub_norm_le (1:ℂ) _)
  rw [norm_one]
  exact sub_le_sub_left (chart_ratio hc hy hyt hw) _

end Mesh.Faber

end

noncomputable section
open Real Metric

namespace Mesh.Faber

variable {T H : ℂ → ℂ}

private lemma on_disk (hc : Chart T H) {y t : ℝ} (hy : 0 < y) (hyt : y < t) :
    AnalyticOnNhd ℂ (kernel H (numerator T H) (H (tip y) / tip y))
      (closedBall (0:ℂ) (r t)) := by
  intro w hw
  rw [mem_closedBall, dist_zero_right] at hw
  have hw1 := hw.trans_lt (radius_lt (hy.trans hyt))
  have hp := (sub_pos.mpr (radius_lt (sub_pos.mpr hyt))).trans_le (denom_lower hc hy hyt hw)
  exact kernel_at (hc.ha w (by simpa [mem_ball] using hw1)) (hc.hn w hw1)
    (numerator_at hc hw1) (norm_pos_iff.mp hp)

private lemma on_circle (hc : Chart T H) {y t B : ℝ} (hy : 0 < y) (hyt : y < t)
    (hB : ∀ w : ℂ, ‖w‖ = r t → ‖1 - w * deriv H w / H w‖ ≤ B)
    (w : ℂ) (hw : ‖w‖ = r t) :
    ‖kernel H (numerator T H) (H (tip y) / tip y) w‖ ≤
      B / ‖T (tip t)‖ ^ 3 * (1 + (t-y)⁻¹) := by
  have ht := hy.trans hyt
  have ht0 := tip_nonzero hc ht
  have hgap := sub_pos.mpr (radius_lt (sub_pos.mpr hyt))
  have hden := denom_lower hc hy hyt hw.le
  have hfac : ‖1 - H (tip y) / tip y * w / H w‖⁻¹ ≤ 1 + (t-y)⁻¹ :=
    (inv_anti₀ hgap hden).trans (gap_cost (sub_pos.mpr hyt))
  have hnum : ‖numerator T H w‖ ≤ B / ‖T (tip t)‖ ^ 3 := by
    rw [numerator, norm_div, norm_pow]
    exact div_le_div₀ ((norm_nonneg _).trans (hB w hw)) (hB w hw) (by positivity)
      (pow_le_pow_left₀ ht0.le (hc.tmin t ht w hw.le) 3)
  rw [kernel, norm_div, div_eq_mul_inv]
  exact mul_le_mul hnum hfac (by positivity) ((norm_nonneg _).trans hnum)

/-- The contour estimate keeps the theta ratio until after the
choice of height, so it can also be used at the low end. -/
theorem circle_estimate (hc : Chart T H) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ y t : ℝ, 0 < y → y < t →
      ‖family T H m (wall y)‖ ≤
        C * (1+t⁻¹)^4 * (1+(t-y)⁻¹) * (‖T (tip y)‖ / ‖T (tip t)‖)^3 *
          exp (π*m*t) := by
  obtain ⟨C, hC, hb⟩ := hc.logbound
  refine ⟨C, hC, fun m y t hy hyt => ?_⟩
  have hjet := jet_bound m (radius_pos t) (on_disk hc hy hyt)
    (on_circle hc hy hyt (hb t (hy.trans hyt)))
  rw [family, seriesForm, nome_wall, norm_mul, norm_pow]
  change ‖T (tip y)‖^3 * ‖(poly H m (numerator T H)).eval (H (tip y) / tip y)‖ ≤ _
  rw [as_jet hc]
  refine (mul_le_mul_of_nonneg_left hjet (by positivity : 0 ≤ ‖T (tip y)‖^3)).trans_eq ?_
  rw [div_pow, ← inv_rad_pow]
  ring

end Mesh.Faber

end

noncomputable section
open Real

namespace Mesh.Faber

variable {T H : ℂ → ℂ}

/-- When t is twice y or higher, one extra reciprocal power pays
for the geometric denominator. -/
theorem low_bound (hc : Chart T H) :
    ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 0 < A ∧
      ∀ m : ℕ, ∀ y t : ℝ, 0 < y → 2*y ≤ t → t ≤ 1 →
      ‖family T H m (wall y)‖ ≤ C * (1+t⁻¹)^5 * exp (π*m*t + A/t - c/y) := by
  obtain ⟨C, hC, hcircle⟩ := circle_estimate hc
  obtain ⟨D, c, A, hD, hℓ, hA, hdecay⟩ := hc.decay
  refine ⟨2*C*D, c, A, by positivity, hℓ, hA, fun m y t hy hyt ht1 => ?_⟩
  have hy' : y < t := by linarith
  have ht := hy.trans hy'
  have hgap := sub_pos.mpr hy'
  have hi : 1+(t-y)⁻¹ ≤ 2*(1+t⁻¹) := by
    have h : (t-y)⁻¹ ≤ (t/2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    rw [inv_div, div_eq_mul_inv] at h
    linarith
  have hr : (‖T (tip y)‖ / ‖T (tip t)‖)^3 ≤ D * exp (A/t - c/y) :=
    hdecay y t hy hy' ht1
  refine (hcircle m y t hy hy').trans ?_
  have h1 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ C * (1+t⁻¹)^4)
  have h2 := mul_le_mul h1 hr (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos (π*m*t)).le).trans_eq ?_
  rw [show π*m*t + A/t - c/y = π*m*t + (A/t - c/y) by ring, exp_add]
  ring

/-- Choosing t = y + 1/(m+1) bounds the loss at every positive height. -/
theorem crude_bound (hc : Chart T H) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ y : ℝ, 0 < y →
      ‖family T H m (wall y)‖ ≤ C * ((m:ℝ)+1)^5 * exp (π*m*y) := by
  obtain ⟨C, hC, hcircle⟩ := circle_estimate hc
  refine ⟨32*C*exp π, by positivity, fun m y hy => ?_⟩
  let N : ℝ := (m:ℝ)+1
  have hN : 1 ≤ N := by unfold N; simp
  have hN0 : 0 < N := by linarith
  let t := y + N⁻¹
  have hyt : y < t := lt_add_of_pos_right _ (inv_pos.mpr hN0)
  have ht := hy.trans hyt
  have hg : 1+(t-y)⁻¹ ≤ 2*N := by
    unfold t
    rw [add_sub_cancel_left, inv_inv]
    linarith
  have hi : 1+t⁻¹ ≤ 2*N := by
    have h : t⁻¹ ≤ (N⁻¹)⁻¹ := inv_anti₀ (by positivity) (by unfold t; linarith)
    rw [inv_inv] at h
    linarith
  have hr : (‖T (tip y)‖ / ‖T (tip t)‖)^3 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (tip_nonzero hc ht)).mpr
      (tip_mono hc hy hyt.le))
  have he : exp (π*m*t) ≤ exp π * exp (π*m*y) := by
    rw [← exp_add, exp_le_exp]
    have h : (m:ℝ) * N⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hN0]
      unfold N
      linarith
    unfold t
    linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  refine (hcircle m y t hy hyt).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 4) hC.le
  have h2 := mul_le_mul h1 hg (by have := sub_pos.mpr hyt; positivity) (by positivity)
  have h3 := mul_le_mul h2 hr (by positivity) (by positivity)
  refine (mul_le_mul h3 he (by positivity) (by positivity)).trans_eq ?_
  unfold N
  ring

end Mesh.Faber

end

noncomputable section
namespace Mesh

/-- Faber polynomials for an abstract chart, with uniform bounds on the
vertical side and a normalized principal part at infinity. -/
theorem has_principal {T H : ℂ → ℂ} (hc : Chart T H) : ∃ G, Principal G := by
  refine ⟨Faber.family T H, ?_⟩
  exact {
    diff := fun m => Faber.series_diff hc (Faber.poly H m (Faber.numerator T H))
    period := fun m z _ => Faber.series_period T H (Faber.poly H m (Faber.numerator T H)) z
    flat := fun m => hc.flat (Faber.poly H m (Faber.numerator T H))
    trans := fun m => hc.trans (Faber.poly H m (Faber.numerator T H))
    high := Faber.high_limit hc
    crude := Faber.crude_bound hc
    low := Faber.low_bound hc
  }

end Mesh

end
