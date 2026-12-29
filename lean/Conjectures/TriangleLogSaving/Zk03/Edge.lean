import Conjectures.TriangleLogSaving.Zk03.Moment
import Conjectures.TriangleLogSaving.Zk03.IntFour

noncomputable section
open MeasureTheory ZE
open scoped Real
namespace QuartZ

-- The centered fourth difference has multiplier (2 - 2 cos d)^2.
private lemma fourthCos (u d : ℝ) :
    |Real.cos (u - 2*d) - 4*Real.cos (u-d) + 6*Real.cos u -
      4*Real.cos (u+d) + Real.cos (u+2*d)| ≤ d^4 := by
  have he : Real.cos (u - 2*d) - 4*Real.cos (u-d) + 6*Real.cos u -
      4*Real.cos (u+d) + Real.cos (u+2*d) = Real.cos u * (2 - 2*Real.cos d)^2 := by
    rw [Real.cos_sub, Real.cos_sub, Real.cos_add, Real.cos_add, Real.cos_two_mul]
    ring
  have h : 2 - 2*Real.cos d ≤ d^2 := by
    linarith only [(Real.one_sub_sq_div_two_le_cos : 1 - d^2/2 ≤ Real.cos d)]
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg (2 - 2*Real.cos d))]
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one u)).trans
    ((pow_le_pow_left₀ (by linarith [Real.cos_le_one d]) h 2).trans_eq (by ring))

private lemma fourthInt {a b c d e r : ℝ → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c)
    (hd : Integrable d) (he : Integrable e) (hr : Integrable r)
    (hle : ∀ x, |a x - 4*b x + 6*c x - 4*d x + e x| ≤ r x) :
    |(∫ x, a x) - 4*(∫ x, b x) + 6*(∫ x, c x) - 4*(∫ x, d x) + (∫ x, e x)| ≤
      ∫ x, r x := by
  have hab : Integrable (fun x => a x - 4*b x) := ha.sub (hb.const_mul 4)
  have habc : Integrable (fun x => a x - 4*b x + 6*c x) := hab.add (hc.const_mul 6)
  have habcd : Integrable (fun x => a x - 4*b x + 6*c x - 4*d x) := habc.sub (hd.const_mul 4)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ha (hb.const_mul 4), ← integral_add hab (hc.const_mul 6),
    ← integral_sub habc (hd.const_mul 4), ← integral_add habcd he]
  exact abs_integral_le_integral_abs.trans (integral_mono (habcd.add he).abs hr hle)

theorem edge : ∀ T : ℝ, 0 < T → ∀ f : ℝ → ℝ, Tail T f →
    ∀ η : ℝ, 0 < η → (∀ y : ℝ, T ≤ y → |cf f y| ≤ η) →
    ∀ y : ℝ, y ≤ T → |cf f y| ≤ 15*η + (T-y)^4*m4 f := by
  intro T _ f hf η _ highFreq y hy
  let h := T-y
  have hp := hf.2.1
  have hd := fourthInt (cfInt hp y) (cfInt hp T) (cfInt hp (T+h))
    (cfInt hp (T+2*h)) (cfInt hp (T+3*h)) ((fourInt hf.1).const_mul (h^4))
  have hd' : |cf f y - 4*cf f T + 6*cf f (T+h) - 4*cf f (T+2*h) + cf f (T+3*h)| ≤
      h^4*m4 f := by
    unfold m4
    rw [← integral_const_mul]
    apply hd
    intro x
    have he := fourthCos ((T+h)*x) (h*x)
    rw [show (T+h)*x - 2*(h*x) = y*x by unfold h; ring,
        show (T+h)*x - h*x = T*x by ring,
        show (T+h)*x + h*x = (T+2*h)*x by ring,
        show (T+h)*x + 2*(h*x) = (T+3*h)*x by ring] at he
    have hm := mul_le_mul_of_nonneg_right he (hp.1 x)
    rw [← abs_of_nonneg (hp.1 x), ← abs_mul, abs_of_nonneg (hp.1 x)] at hm
    convert hm using 1
    · congr 1
      ring
    · ring
  have hh : 0 ≤ h := sub_nonneg.mpr hy
  have h₁ := abs_le.mp (highFreq T le_rfl)
  have h₂ := abs_le.mp (highFreq (T+h) (by linarith))
  have h₃ := abs_le.mp (highFreq (T+2*h) (by linarith))
  have h₄ := abs_le.mp (highFreq (T+3*h) (by linarith))
  change |cf f y| ≤ 15*η + h^4*m4 f
  rw [abs_le] at hd' ⊢
  constructor <;> linarith only [hd', h₁, h₂, h₃, h₄]

end QuartZ
