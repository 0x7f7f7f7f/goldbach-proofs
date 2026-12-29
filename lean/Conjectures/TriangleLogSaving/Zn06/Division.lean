import Conjectures.TriangleLogSaving.Zn06.Slide
import Conjectures.TriangleLogSaving.Ze02.Vertical.Quotient
import Conjectures.TriangleLogSaving.Ze02.Strip.Result
import Conjectures.TriangleLogSaving.Ze02.Axis.Result
import Conjectures.TriangleLogSaving.Ze02.Mobius.Zeta

/- Order comparison and removal of zeros use the local division lemmas
   of ZA01 and ZE02. The numerator has a separate factor for low zeros. -/
noncomputable section
open MeasureTheory Filter ZE GridStability ZetaWindow
open scoped Real ENat Topology
open private GridStability.xi_order_at_zero GridStability.zero_of_xi_eq_zero GridStability.exists_local_quotient GridStability.xi_order_finite
  from Conjectures.TriangleLogSaving.Ze02.Vertical.Quotient
open private ZE.lap_deriv from Conjectures.TriangleLogSaving.Ze01.Lap
open private GridStability.Axis.gamma_uniform from Conjectures.TriangleLogSaving.Ze02.Axis.Factors

namespace OneSide

lemma mirror_order (s : ℂ) :
    analyticOrderAt xi (1-s) = analyticOrderAt xi s := by
  have hd : HasDerivAt (fun w : ℂ => 1-w) (-1) s := by simpa using (hasDerivAt_id' s).const_sub (1:ℂ)
  have ha : AnalyticAt ℂ (fun w : ℂ => 1-w) s := by fun_prop
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := xi) ha (by rw [hd.deriv]; norm_num)
  rw [show xi ∘ (fun w : ℂ => 1-w) = xi from funext xi_sym] at h
  exact h.symm

lemma xi_zero_of_zero {s : ℂ} (hs : ZE.zero s) : xi s = 0 := by
  have h := GridStability.xi_order_at_zero hs
  apply (xi_diff.analyticAt s).analyticOrderAt_ne_zero.mp
  rw [← h.2]
  exact_mod_cast h.1.ne'

lemma zero_mirror {s : ℂ} (hs : ZE.zero s) : ZE.zero (1-s) :=
  GridStability.zero_of_xi_eq_zero ((xi_sym s).trans (xi_zero_of_zero hs))

lemma order_mirror {s : ℂ} (hs : ZE.zero s) :
    analyticOrderNatAt riemannZeta (1-s) = analyticOrderNatAt riemannZeta s := by
  have he := ((GridStability.xi_order_at_zero (zero_mirror hs)).2.trans (mirror_order s)).trans
    (GridStability.xi_order_at_zero hs).2.symm
  exact_mod_cast he

lemma lap_high {f : ℝ → ℝ} {s : ℂ} (hf : fast 2 f) (hs : ZE.zero s)
    (hk : kills f (1-s)) :
    analyticOrderAt xi s ≤ analyticOrderAt (fun w => lap f (1/2-w)) s := by
  have hd : HasDerivAt (fun w : ℂ => 1/2-w) (-1) s := by simpa using (hasDerivAt_id' s).const_sub (1/2:ℂ)
  have ha : AnalyticAt ℂ (fun w : ℂ => 1/2-w) s := by fun_prop
  have h : |(1/2-s).re| < 2-1 := by
    norm_num
    rw [abs_lt]
    constructor <;> linarith [hs.1,hs.2.1]
  change _ ≤ analyticOrderAt (lap f ∘ (fun w => 1/2-w)) s
  rw [analyticOrderAt_comp_of_deriv_ne_zero ha (by rw [hd.deriv]; norm_num),
    ← (GridStability.xi_order_at_zero hs).2, ← order_mirror hs,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (lap_analytic hf h)]
  intro j hj
  rw [ZE.lap_deriv hf h]
  have hj' := hk.2 j hj
  unfold ZE.J at hj'
  rw [show 1-s-1/2 = 1/2-s by ring] at hj'
  exact hj'

def num (f : ℝ → ℝ) (F : ℂ → ℂ) (s : ℂ) := mult F s * lap f (1/2-s)

lemma numerator {T : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hf : fast 2 f) (hk : ∀ s, ZE.zero s → T < |s.im| → kills f s)
    (hF : AnalyticOnNhd ℂ F band)
    (hl : ∀ s, ZE.zero s → |s.im| ≤ T → analyticOrderAt xi s ≤ analyticOrderAt F s) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q band ∧ ∀ s ∈ band, num f F s = Q s * xi s := by
  have ht (s : ℂ) (hs : s ∈ band) : AnalyticAt ℂ (fun w => lap f (1/2-w)) s := by
    have hr : |(1/2-s).re| < 2-1 := by
      rw [show (1/2-s).re = -(s.re-1/2) by norm_num,abs_neg]
      norm_num; exact hs
    exact (lap_analytic hf hr).comp (show AnalyticAt ℂ (fun w : ℂ => 1/2-w) s by fun_prop)
  have hh : Differentiable ℂ (fun z => 1-ix z (Real.log 2)) := by unfold ix; fun_prop
  have hm (s : ℂ) (hs : s ∈ band) : AnalyticAt ℂ (mult F) s :=
    (hF s hs).mul (hh.analyticAt s)
  have hn : AnalyticOnNhd ℂ (num f F) band := fun s hs => (hm s hs).mul (ht s hs)
  have hle (s : ℂ) (hs : s ∈ band) : analyticOrderAt xi s ≤ analyticOrderAt (num f F) s := by
    by_cases hx : xi s = 0
    · have hz := GridStability.zero_of_xi_eq_zero hx
      change _ ≤ analyticOrderAt (mult F * (fun w => lap f (1/2-w))) s
      rw [analyticOrderAt_mul (hm s hs) (ht s hs)]
      rcases le_or_gt |s.im| T with hi|hi
      · apply le_trans _ le_self_add
        change _ ≤ analyticOrderAt (F * (fun z => 1-ix z (Real.log 2))) s
        rw [analyticOrderAt_mul (hF _ hs) (hh.analyticAt s)]
        exact (hl s hz hi).trans le_self_add
      · exact (lap_high hf hz (hk _ (zero_mirror hz) (by simpa using hi))).trans le_add_self
    rw [(xi_diff.analyticAt s).analyticOrderAt_eq_zero.mpr hx]
    exact bot_le
  choose! q hq he using fun z hz =>
    GridStability.exists_local_quotient (hn z hz) (xi_diff.analyticAt z) (GridStability.xi_order_finite z) (hle z hz)
  refine ⟨fun z => q z z, fun z hz => ?_, fun z hz => (he z hz).self_of_nhds.1⟩
  apply (hq z hz).congr
  filter_upwards [he z hz, open_band.mem_nhds hz] with w hw hw'
  by_cases h : w = z
  · rw [h]
  exact mul_right_cancel₀ (hw.2 h) (hw.1.symm.trans (he w hw').self_of_nhds.1)

end OneSide
