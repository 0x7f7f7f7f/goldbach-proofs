import Mathlib
import Conjectures.TriangleLogSaving.Bv01
import Conjectures.TriangleLogSaving.Uv02.UVKernel
import Conjectures.TriangleLogSaving.Uv02.UVQuadratic

/-!
Continuous decay and the finite, positive sixth moment for UV02.
After passing to the limit in the two finite-sum estimates, one bound on
the squared kernel controls both coordinates of the plane.
-/

noncomputable section

namespace UVIntegral

open MeasureTheory Filter UVKernel
open scoped Topology

/-- The discrete sums use the phase convention of BV01. -/
theorem tendsto_I (x y : ℝ) :
    Tendsto (fun M : ℕ => UVQuadratic.F M (x / (M : ℝ)^2) (y / M) / (M : ℂ))
      atTop (𝓝 (I x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_const_nhds.squeeze'
    (tendsto_const_div_atTop_nhds_zero_nat (8 * (2 * |x| + |y|)))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  rw [UVQuadratic.repr]
  exact norm_F_div_sub_I_le M hM x y

/-- Decay in the nonstationary region, including its boundary. -/
theorem linear_bound (x y : ℝ) (hy : y ≠ 0) (hxy : 4 * |x| ≤ |y|) :
    ‖I x y‖ ≤ 6 / |y| := by
  apply le_of_tendsto (tendsto_I x y).norm
  have hev : ∀ᶠ M : ℕ in atTop, 2 * |y| ≤ (M : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with M hmy hM
  have hp : 0 < (M : ℝ) := by positivity
  have hd : 0 < |y| / (M : ℝ) := by positivity
  have hδ : 4 * (M : ℝ) * |x / (M : ℝ)^2| ≤ |y| / M := by
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
    field_simp
    exact hxy
  have hsep (k : ℤ) : |y| / M ≤ |y / M - (k : ℝ)| := by
    have he : |y / M| = |y| / M := by rw [abs_div, abs_of_pos hp]
    by_cases hk : k = 0
    · simpa only [hk, Int.cast_zero, sub_zero] using he.ge
    have hk' : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have htri := abs_sub_le (k : ℝ) (y / M) 0
    rw [sub_zero, sub_zero, abs_sub_comm (k : ℝ) (y / M), he] at htri
    have hs : |y| / M ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
    linarith
  rw [norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (UVQuadratic.linear_bound hd hδ hsep) hp.le).trans_eq ?_
  rw [div_div, div_mul_cancel₀ _ hp.ne']

/-- Decay in the quadratic coefficient, uniform in the linear coefficient. -/
theorem quadratic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, x ≠ 0 → ‖I x y‖ ≤ C / Real.sqrt |x| := by
  obtain ⟨C, hc, h⟩ := UVQuadratic.quadratic_bound
  refine ⟨C, hc, fun x y hx => ?_⟩
  apply le_of_tendsto (tendsto_I x y).norm
  have hev : ∀ᶠ M : ℕ in atTop, |x| ≤ (M : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with M hm hM
  have hp : 0 < (M : ℝ) := by positivity
  have hd : |x / (M : ℝ)^2| * M ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
    field_simp
    exact hm
  have hs := h M (x / (M : ℝ)^2) (y / M) (div_ne_zero hx (by positivity)) hd
  rw [norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hs hp.le).trans_eq ?_
  rw [abs_div, abs_of_pos (pow_pos hp 2), Real.sqrt_div (abs_nonneg _),
    Real.sqrt_sq hp.le, div_div, div_mul_cancel₀ _ hp.ne']

/-- A simultaneous bound in both coordinates that avoids a singularity at zero. -/
theorem weighted_sq_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : ℝ, ‖I x y‖^2 * (1 + ‖(x, y)‖) ≤ B := by
  obtain ⟨C, hc, h⟩ := quadratic_bound
  refine ⟨7 + 4 * C^2, by positivity, fun x y => ?_⟩
  have htriv : ‖I x y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_I_le_one x y)
  have hx : ‖I x y‖ ^ 2 * |x| ≤ C^2 := by
    by_cases hx : x = 0
    · rw [hx, abs_zero, mul_zero]
      exact sq_nonneg _
    have hs : 0 < Real.sqrt |x| := by positivity
    have hp := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hs).mp (h x y hx)) 2
    rwa [mul_pow, Real.sq_sqrt (abs_nonneg _)] at hp
  have hy : ‖I x y‖ ^ 2 * |y| ≤ 6 + 4 * C^2 := by
    by_cases hy : y = 0
    · rw [hy, abs_zero, mul_zero]
      positivity
    rcases le_total (4 * |x|) |y| with he | he
    · have hs := (le_div_iff₀ (abs_pos.mpr hy)).mp (linear_bound x y hy he)
      rw [sq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
        (by linarith [norm_I_le_one x y, sq_nonneg C])
    · have hs := mul_le_mul_of_nonneg_left he (sq_nonneg ‖I x y‖)
      linarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, mul_one,
    mul_max_of_nonneg _ _ (sq_nonneg _)]
  have hm := max_le (hx.trans (show C^2 ≤ 6 + 4 * C^2 by linarith [sq_nonneg C])) hy
  linarith

def f (r : ℝ × ℝ) : ℝ := ‖I r.1 r.2‖^6

theorem continuous_f : Continuous f := continuous_I.norm.pow 6

theorem f_nonneg : 0 ≤ f := fun _ => by unfold f; positivity

theorem sixth_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ × ℝ, f r ≤ D * (1 + ‖r‖)^(-(3 : ℝ)) := by
  obtain ⟨B, hB, h⟩ := weighted_sq_bound
  refine ⟨B^3, by positivity, ?_⟩
  rintro ⟨x, y⟩
  have hp := pow_le_pow_left₀ (by positivity) (h x y) 3
  rw [mul_pow, ← pow_mul] at hp
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hp

theorem integrable_f : Integrable f volume := by
  obtain ⟨D, _, hD⟩ := sixth_bound
  have hb : Integrable (fun r : ℝ × ℝ => (1 + ‖r‖)^(-(3 : ℝ))) volume := by
    apply integrable_one_add_norm
    norm_num [Module.finrank_prod]
  refine (hb.const_mul D).mono' continuous_f.aestronglyMeasurable (Eventually.of_forall ?_)
  intro r
  rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg r)]
  exact hD r

theorem pos_J : 0 < ∫ r : ℝ × ℝ, f r := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (0, 0)) continuous_f integrable_f f_nonneg
  simp [f, I_zero_zero]

/-- The two integral assertions in the original formulation of UV02. -/
theorem first_two : (open scoped Classical in
open MeasureTheory in
let e := fun x : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * x)
let _K := fun (M : ℕ) (w : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 M, e (w*((n:ℝ)+Real.sqrt 2*(n:ℝ)^2))‖ / (M:ℝ)
let f := fun r : ℝ × ℝ => ‖∫ u in (0:ℝ)..1, e (r.1*u^2+r.2*u)‖^6
let J := ∫ r : ℝ × ℝ, f r
Integrable f volume ∧ 0 < J) := by
  exact ⟨integrable_f, pos_J⟩

end UVIntegral

end
