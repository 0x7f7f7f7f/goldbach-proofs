import Conjectures.TriangleLogSaving.Zn06.Eta

noncomputable section
open MeasureTheory ZE Filter Set
open scoped Topology
namespace OneSide

lemma cover_fast {v : ℝ → ℝ} {D T : ℝ} (hc : Continuous v) (hp : Causal.posSupp v)
    (hd : 0 < D) (ht : 0 < T) (hb : ∀ x : ℝ, |v x| ≤ D * cover T x) : fast 2 v := by
  refine ⟨hc,D*T^3,by positivity,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx|hx
  · rw [hp x hx,abs_zero]; positivity
  rw [abs_of_nonneg hx,mul_assoc]
  refine (hb x).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))

lemma echo_fast {δ T u a : ℝ} {n : ℕ} {v : ℝ → ℝ}
    (h : Size δ T u a n) (hv : Ripple T a (amp T u) v) : fast 2 (echo v) := by
  have := h.up
  have := h.tp
  have hp : 0 < amp T u := by unfold amp; positivity
  exact cover_fast (echo_cont hv.box)
    (fun _ hx => echo_zero hv.box (by linarith [h.big,h.le]) (by linarith)) (by positivity)
    h.tp (echo_bound h hv hp.le)

lemma echo_eq {a : ℝ} {v : ℝ → ℝ} (hv : Box v (2/a)) (he : fast 2 (echo v))
    {z : ℂ} (hz : |z.re| < 1) (him : z.im ≠ 0) :
    lap (echo v) z = (eta (1/2-z)-1)*lap v z := by
  let b := point (-3/4) z.im
  obtain ⟨D,hd,ho,hz',hb,hne⟩ :
      ∃ D : Set ℂ, Convex ℝ D ∧ IsOpen D ∧ z ∈ D ∧ b ∈ D ∧ ∀ w ∈ D, w.im ≠ 0 := by
    rcases him.lt_or_gt with h|h
    · exact ⟨_,convex_halfSpace_im_lt 0,isOpen_lt Complex.continuous_im continuous_const,
        h,by simpa [b,point] using h,fun _ hw => ne_of_lt hw⟩
    exact ⟨_,convex_halfSpace_im_gt 0,isOpen_lt continuous_const Complex.continuous_im,
      h,by simpa [b,point] using h,fun _ hw => ne_of_gt hw⟩
  let U := D ∩ {w : ℂ | -1 < w.re} ∩ {w : ℂ | w.re < 1}
  have hu : Convex ℝ U :=
    (hd.inter (convex_halfSpace_re_gt (-1))).inter (convex_halfSpace_re_lt 1)
  have hf : AnalyticOnNhd ℂ (lap (echo v)) U := fun w hw =>
    lap_analytic he (by rw [show (2:ℝ)-1=1 by norm_num,abs_lt]; exact ⟨hw.1.2,hw.2⟩)
  have hg : AnalyticOnNhd ℂ (fun w => (eta (1/2-w)-1)*lap v w) U := by
    intro w hw
    have hh : 1/2-w ≠ 1 := by
      intro h
      apply hne w hw.1.1
      simpa using congrArg Complex.im h
    have hζ : AnalyticAt ℂ (fun r : ℂ => riemannZeta (1/2-r)) w :=
      AnalyticAt.comp (f := fun r : ℂ => 1/2-r) (analyticOn_riemannZeta _ hh) (by fun_prop)
    have ht : AnalyticAt ℂ (fun r : ℂ => 1-2*ix (1/2-r) (Real.log 2)) w := by unfold ix; fun_prop
    exact ((ht.mul hζ).sub analyticAt_const).mul (hv.analytic _)
  have hb' : b.re = -3/4 := point_re _ _
  have hw : b ∈ U := ⟨⟨hb,by show -1 < b.re; linarith⟩,by show b.re < 1; linarith⟩
  have hrel : lap (echo v) =ᶠ[𝓝 b] fun w => (eta (1/2-w)-1)*lap v w := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds (by linarith : b.re < -1/2))] with w hw'
    exact echo_lap hv w hw'
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hu.isPreconnected hw hrel
    (show z ∈ U from ⟨⟨hz',(abs_lt.mp hz).1⟩,(abs_lt.mp hz).2⟩)

lemma eta_zero {s : ℂ} (hs : ZE.zero s) :
    divAt (fun z : ℂ => eta (1/2-z)) (s-1/2) (analyticOrderNatAt riemannZeta s) := by
  let a := s-1/2
  let r := fun w : ℂ => 1/2 - w
  have he : r a = 1-s := by unfold r a; ring
  have hd : HasDerivAt r (-1) a := by simpa [r] using (hasDerivAt_id' a).const_sub (1/2:ℂ)
  have ha : AnalyticAt ℂ r a := by unfold r; fun_prop
  have hz : AnalyticAt ℂ riemannZeta (r a) := by
    rw [he]
    exact analyticOn_riemannZeta _ (ne_of_apply_ne Complex.re (zero_mirror hs).2.1.ne)
  have hg : AnalyticAt ℂ (riemannZeta ∘ r) a := hz.comp ha
  have hh : (analyticOrderNatAt riemannZeta s : ENat) ≤ analyticOrderAt (riemannZeta ∘ r) a := by
    rw [analyticOrderAt_comp_of_deriv_ne_zero ha (by rw [hd.deriv]; norm_num),he,← order_mirror hs]
    by_cases hm : analyticOrderAt riemannZeta (1-s) = ⊤
    · rw [hm]; exact le_top
    exact (Nat.cast_analyticOrderNatAt hm).le
  obtain ⟨g,hga,hge⟩ := (natCast_le_analyticOrderAt hg).mp hh
  refine ⟨fun z => (1-2*ix (1/2-z) (Real.log 2))*g z,?_,?_⟩
  · exact (show AnalyticAt ℂ (fun z : ℂ => 1-2*ix (1/2-z) (Real.log 2)) a by
      unfold ix; fun_prop).mul hga
  filter_upwards [hge] with z hz'
  change riemannZeta (1/2-z) = (z-(s-1/2))^_ • g z at hz'
  rw [eta,hz',smul_eq_mul]
  ring

end OneSide
