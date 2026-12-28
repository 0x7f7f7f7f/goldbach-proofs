import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL
open Osc MeasureTheory Set Real

variable {b : Base} {r : ℝ}

/-- One side of the discriminant remains when both zeros must be real. -/
lemma realSign_shift (hr : 0 ≤ r) :
    edgeAvg r - realSign r = ∫ v in Icc (1:ℝ) 2, bump v * (1/(2*v^2)) := by
  have hi : Integrable (Function.uncurry fun v t => bump v*lawSign v t)
      ((volume.restrict (Icc (1:ℝ) 2)).prod (volume.restrict (Icc 0 (r^2)))) := by
    rw [Measure.prod_restrict]
    exact ((bump.continuous.comp continuous_fst).mul lawSign_ct).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have ht := hi.integral_prod_left
  have hh := integral_integral_swap hi
  simp only [Function.uncurry_apply_pair,integral_const_mul] at ht hh
  unfold realSign signAt
  rw [← hh,edgeAvg,← integral_sub (edgeAvg_int r) ht]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  dsimp only
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (sq_nonneg r),
    integral_plus hr (zero_lt_one.trans_le hv.1)]
  ring

lemma sign_bounds (hr : 0 ≤ r) :
    1/32 ≤ edgeAvg r - realSign r ∧ edgeAvg r - realSign r ≤ 1 := by
  rw [realSign_shift hr]
  have hc : ContinuousOn (fun v : ℝ => bump v * (1/(2*v^2))) (Icc 1 2) :=
    bump.continuous.continuousOn.mul (continuousOn_const.div
      (continuousOn_const.mul (continuousOn_id.pow 2)) (fun v hv => by
        have := zero_lt_one.trans_le hv.1
        change 2*v^2 ≠ 0
        positivity))
  constructor
  · have hh : 1/32 ≤ ∫ v in Icc (1:ℝ) 2, bump v * (1/8) := by
      rw [integral_mul_const]
      linarith [bump_mass]
    refine hh.trans (setIntegral_mono_on (bump.continuous.integrableOn_Icc.mul_const _)
      (hc.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_)
    intro v hv
    have hv' := zero_lt_one.trans_le hv.1
    apply mul_le_mul_of_nonneg_left _ bump.nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hv.2]
  refine (le_abs_self _).trans (unit_real ?_)
  intro v hv
  have hp := zero_lt_one.trans_le hv.1
  rw [abs_mul,abs_of_nonneg bump.nonneg,abs_of_pos (by positivity : 0 < 1/(2*v^2))]
  refine mul_le_one₀ bump.le_one (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hv.1]

def Good (R : Ruler b) := 1/64 ≤ -realSign (R.L*R.q) ∧ -realSign (R.L*R.q) ≤ 5

lemma good_eventually : ∃ B : ℝ, ∀ {b : Base} (R : Ruler b), B ≤ b.x → Good R := by
  obtain ⟨N,hN⟩ := edgeAvg_price
  refine ⟨N,fun {b} R hb => ?_⟩
  have hn := hN (R.L*R.q) (hb.trans (by rw [← b.w1,R.prod];exact b.le (by decide)))
  obtain ⟨hl,hu⟩ := sign_bounds (mul_pos R.Lp R.qp).le
  constructor <;> linarith [abs_le.mp hn]

variable {R : Ruler b}
lemma Good.pay_price (h : Good R) : b.w (-120001) ≤ pay R ∧ pay R ≤ b.w (-119999) := by
  rw [pay,R.LL,b.inv]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (b.nn _))
    have he := R.rich.num (show (64:ℝ) ≤ 10^80 by norm_num)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]
    exact b.mul_le le_rfl he (by norm_num) (by decide)
  exact b.mul_le le_rfl (h.2.trans (R.rich.num (by norm_num)))
    ((by norm_num : (0:ℝ)≤1/64).trans h.1) (by decide)

lemma Good.pay_pos (h : Good R) : 0 < pay R := (b.p _).trans_le h.pay_price.1
lemma Good.fee_pos (h : Good R) : 0 < fee R :=
  mul_pos (mul_pos R.qp h.pay_pos) Ruler.rootD_pos
lemma Good.fee_upper (h : Good R) : fee R ≤ b.w (-178998) := by
  rw [fee,R.step]
  exact b.mul_le (b.mul_le le_rfl h.pay_price.2 h.pay_pos.le (k := -178999) (by decide))
    (Ruler.rootD_le.trans (R.rich.num (by norm_num))) Ruler.rootD_pos.le (by decide)
lemma Good.fee_lower (h : Good R) (hs : Ruler.Stocks b) : b.w (-179002) ≤ fee R := by
  refine le_trans ?_ (mul_le_mul (mul_le_mul R.step.ge h.pay_price.1 (b.nn _) R.qp.le)
    hs.basis (b.nn _) (mul_pos R.qp h.pay_pos).le)
  rw [b.prod,b.prod]
  exact b.le (by decide)
lemma Good.rate_lower (h : Good R) (hs : Ruler.Stocks b) : b.w (-120003) ≤ RL.rate R := by
  refine le_trans ?_ (mul_le_mul R.grip_floor (h.fee_lower hs) (b.nn _) ((b.nn _).trans R.grip_floor))
  rw [b.prod]
  exact b.le (by decide)
lemma Good.rate_upper (h : Good R) : RL.rate R ≤ b.w (-119997) := by
  have hg : R.grip ≤ b.w 59001 :=
    (Finset.sum_le_sum (s := R.nodes) fun n _ => bell_le (R.q*n)).trans
      (by simpa using R.nodes_num)
  exact b.mul_le hg h.fee_upper h.fee_pos.le (by decide)
end Twist.RL
end
