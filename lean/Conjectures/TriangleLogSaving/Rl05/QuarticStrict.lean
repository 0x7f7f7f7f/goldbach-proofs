import Conjectures.TriangleLogSaving.Rl05.QuarticBounds
import Conjectures.TriangleLogSaving.Rl05.QuarticMean

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open scoped Classical

lemma quartic_sq (x : ℝ) : quartic x ^ 2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

lemma quartic_four {x : ℝ} (hx : 0 ≤ x) : quartic x ^ 4 = x := by
  rw [show 4 = 2*2 from rfl, pow_mul, quartic_sq, Real.sq_sqrt hx]

private lemma eight_control {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) :
    a^8 - 1 ≤ 10^10*(a^2 - 2*a + 1) + 1/10000 := by
  have ht : max |a| |(1:ℝ)| ≤ 2 := by rw [abs_of_nonneg ha, abs_one];norm_num [hb]
  have hc := (abs_pow_sub_pow_le a (1:ℝ) 8).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg a)) ht (8-1))
      (by positivity))
  norm_num at hc
  have hu : |a-1| * 8*128 ≤ 10^10*|a-1|^2 + 1/10000 := by
    nlinarith only [sq_nonneg (100000*|a-1| - 1/100),abs_nonneg (a-1)]
  rw [sq_abs] at hu
  linarith only [hu, hc, le_abs_self (a^8-1)]

private lemma visit_strict {K r : ℕ} {u : ℕ → ℂ} (hk : 1 ≤ K)
    (hr : r ≤ K) (he : u 0 = 1) (s : ℝ) (hx : K < 2*r) :
    1 + 1/4096/(10^11) ≤ ∫ t, Real.sqrt ‖visit K u r s t‖ ∂unitLaw := by
  let V := fun t => quartic ‖visit K u r s t‖
  have hc := visit_ct K u r s
  have hi : Integrable V unitLaw := unit_int hc.norm.sqrt.sqrt
  have hi₂ := unit_int hc.norm.sqrt
  have hm : 1 ≤ ∫ t, V t ∂unitLaw := by
    have h := visit_quartic K u r s
    rw [prefix_lone hx hr he] at h
    simpa [V,quartic] using h
  have hs := visit_gain hk hr he s
  rw [prefix_lone hx hr he, norm_one, one_pow, bonus, ite_eq_left hx] at hs
  have hp (t : ℝ) : ‖visit K u r s t‖^2 - 1 ≤
      (10:ℝ)^10 * (Real.sqrt ‖visit K u r s t‖ - 2*V t + 1) + 1/10000 := by
    have hv : ‖visit K u r s t‖ ≤ 8 := by
      rw [visit, quotient, prefix_full hx hr he, norm_div, norm_one, div_le_iff₀
        (by linarith [geo_floor K (orb_cap s t)])]
      linarith [geo_floor K (orb_cap s t)]
    have hv₂ : V t ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩⟩
    have hb := eight_control (a := V t) (Real.sqrt_nonneg _) hv₂
    rw [show V t^8 = ‖visit K u r s t‖^2 by
      rw [show 8 = 4*2 from rfl,pow_mul]; unfold V;rw [quartic_four (norm_nonneg _)],
      show V t^2 = Real.sqrt ‖visit K u r s t‖ from quartic_sq _] at hb
    exact hb
  have ha : Integrable (fun t => ‖visit K u r s t‖^2) unitLaw := unit_int (hc.norm.pow 2)
  have hd := hi₂.sub (hi.const_mul 2)
  have hb := hd.add (integrable_const (1:ℝ))
  have hh := hb.const_mul ((10:ℝ)^10)
  have hl := integral_mono (ha.sub (integrable_const (1:ℝ)))
    (hh.add (integrable_const (1/10000:ℝ))) hp
  rw [integral_sub' ha (integrable_const _), integral_add' hh (integrable_const _),
    integral_const_mul, integral_add' hd (integrable_const _), integral_sub' hi₂ (hi.const_mul 2),
    integral_const_mul] at hl
  simp only [integral_const,probReal_univ,one_smul] at hl
  linarith only [hm,hs,hl]

lemma visit_bonus {K r : ℕ} {u : ℕ → ℂ} (hk : 1 ≤ K)
    (hr : r ≤ K) (he : u 0 = 1) (s : ℝ) :
    Real.sqrt ‖prefix2 K u r‖ + bonus K r/(10^11) ≤
      ∫ t, Real.sqrt ‖visit K u r s t‖ ∂unitLaw := by
  by_cases hx : K < 2*r
  · rw [prefix_lone hx hr he, norm_one, Real.sqrt_one, bonus, ite_eq_left hx]
    exact visit_strict hk hr he s hx
  rw [bonus, ite_eq_right hx, zero_div, add_zero]
  let a := quartic ‖prefix2 K u r‖
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc := visit_ct K u r s
  let V := fun t => quartic ‖visit K u r s t‖
  have hi : Integrable V unitLaw := unit_int hc.norm.sqrt.sqrt
  have hp (t : ℝ) : 2*a * V t - a^2 ≤ Real.sqrt ‖visit K u r s t‖ := by
    rw [← quartic_sq]
    change 2*a * V t - a^2 ≤ V t^2
    nlinarith [sq_nonneg (V t-a)]
  have hl := integral_mono ((hi.const_mul (2*a)).sub (integrable_const (a^2)))
    (unit_int hc.norm.sqrt) hp
  rw [integral_sub' (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const,probReal_univ,one_smul] at hl
  have hm : a ≤ ∫ t, V t ∂unitLaw := visit_quartic ..
  rw [← quartic_sq]
  change a^2 ≤ _
  nlinarith only [hl,mul_le_mul_of_nonneg_left hm ha]

end Twist.RL
end
