import Conjectures.TriangleLogSaving.Ze02.Vertical.Laplace
import Conjectures.TriangleLogSaving.Za01.Zeros.Result

/- Local cancellation adapted from our ZA01 Zeros modules. Here the
   transform is only known on the open band of absolute convergence. -/
noncomputable section
open MeasureTheory Filter ZetaWindow HalfLog
open scoped Topology ENat
namespace GridStability

private noncomputable def xiFactor (s : ℂ) : ℂ :=
  s * (s - 1) * Complex.Gammaℝ s / 2

private theorem xiFactor_ne {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xiFactor s ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos hs)
    (sub_ne_zero.mpr hs1)) (Complex.Gammaℝ_ne_zero_of_re_pos hs)) two_ne_zero

private theorem xi_factorization {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = riemannZeta s * xiFactor s := by
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hsub := sub_ne_zero.mpr hs1.symm
  rw [xi, xiFactor, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  field_simp
  ring

private theorem zero_of_xi_eq_zero {s : ℂ} (hs : xi s = 0) : zero s := by
  have hleft : 0 < s.re := by
    by_contra! h
    have hr : 1 ≤ (1 - s).re := by simpa using h
    exact xi_ne hr ((xi_sym s).trans hs)
  have hright : s.re < 1 := lt_of_not_ge fun h ↦ xi_ne h hs
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re hright.ne
  rw [xi_factorization hleft hs1] at hs
  exact ⟨hleft, hright, (mul_eq_zero.mp hs).resolve_right (xiFactor_ne hleft hs1)⟩

private theorem xi_order_finite (s : ℂ) : analyticOrderAt xi s ≠ ⊤ := by
  intro htop
  have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s xi_diff.analyticAt).mp htop
  exact xi_zero (congrFun he 0)

/- The archimedean factor is an analytic unit throughout the open strip.
Finiteness for zeta follows from finiteness for xi, including at multiple zeros. -/
private theorem xi_order_at_zero {s : ℂ} (hs : zero s) :
    0 < analyticOrderNatAt riemannZeta s ∧
      (analyticOrderNatAt riemannZeta s : ℕ∞) = analyticOrderAt xi s := by
  obtain ⟨hl, hr, hz⟩ := hs
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re hr.ne
  have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hG : AnalyticAt ℂ Complex.Gammaℝ s := by
    simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv.analyticAt s).fun_inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hl))
  have hu : AnalyticAt ℂ xiFactor s := by
    unfold xiFactor
    fun_prop
  have he : xi =ᶠ[𝓝 s] riemannZeta * xiFactor := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hl),
      eventually_ne_nhds hs1] with z h0 h1
    exact xi_factorization h0 h1
  have ho : analyticOrderAt xi s = analyticOrderAt riemannZeta s := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hu,
      hu.analyticOrderAt_eq_zero.mpr (xiFactor_ne hl hs1), add_zero]
  have hfin : analyticOrderAt riemannZeta s ≠ ⊤ := ho ▸ xi_order_finite s
  refine ⟨Nat.pos_of_ne_zero ?_, (Nat.cast_analyticOrderNatAt hfin).trans ho.symm⟩
  intro hn
  apply ha.analyticOrderAt_ne_zero.mpr hz
  rw [← Nat.cast_analyticOrderNatAt hfin, hn, Nat.cast_zero]

private theorem exists_local_quotient {F G : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z)
    (hfin : analyticOrderAt G z ≠ ⊤) (hle : analyticOrderAt G z ≤ analyticOrderAt F z) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧
      ∀ᶠ w in 𝓝 z, F w = q w * G w ∧ (w ≠ z → G w ≠ 0) := by
  obtain ⟨g, hg, hg0, hge⟩ := hG.analyticOrderAt_ne_top.mp hfin
  rw [← Nat.cast_analyticOrderNatAt hfin] at hle
  obtain ⟨f, hf, hfe⟩ := (natCast_le_analyticOrderAt hF).mp hle
  refine ⟨f / g, hf.div hg hg0, ?_⟩
  filter_upwards [hfe, hge, hg.continuousAt.eventually_ne hg0] with w hw gw hn
  rw [hw, gw, smul_eq_mul, smul_eq_mul, Pi.div_apply]
  constructor
  · rw [mul_left_comm, div_mul_cancel₀ _ hn]
  · exact fun h ↦ mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h)) hn

theorem band_quotient {f : ℝ → ℝ} (hf : ker f) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q band ∧
      ∀ s ∈ band, trans f s = Q s * xi s := by
  obtain ⟨ha, hd⟩ := band_transform hf
  have hle : ∀ z ∈ band, analyticOrderAt xi z ≤ analyticOrderAt (trans f) z := by
    intro s hs
    by_cases h : xi s = 0
    · have hz := zero_of_xi_eq_zero h
      rw [← (xi_order_at_zero hz).2,
        natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha s hs)]
      intro j hj
      rw [hd s hs, (hf.2.2 s hz).2 j hj]
    · rw [(xi_diff.analyticAt s).analyticOrderAt_eq_zero.mpr h]
      exact bot_le
  choose! q hq he using fun z hz ↦
    exists_local_quotient (ha z hz) (xi_diff.analyticAt z) (xi_order_finite z) (hle z hz)
  refine ⟨fun z => q z z, fun z hz => ?_, fun z hz => (he z hz).self_of_nhds.1⟩
  apply (hq z hz).congr
  filter_upwards [he z hz, open_band.mem_nhds hz] with w hw hw'
  by_cases h : w = z
  · rw [h]
  exact mul_right_cancel₀ (hw.2 h) (hw.1.symm.trans (he w hw').self_of_nhds.1)

theorem bounded_factors {f : ℝ → ℝ} (hf : ker f) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.re - 1/2| ≤ 19/20 →
      ‖xi z‖ ≤ M ∧ ‖trans f z‖ ≤ M := by
  have hp : ker phi := by
    refine ⟨phi_sym, ⟨phi_smooth, fun j => ?_⟩, ?_⟩
    · simpa using decay_super (phi_decay j) 1
    · exact (vanish_iff (trans_diff phi_cont phi_env) (trans_deriv phi_cont phi_env)).2
        ⟨fun _ => 1, differentiable_const _, fun z => by simp [phi_transform]⟩
  obtain ⟨A, hA, ha⟩ := band_bound hp (show (19:ℝ)/20 < 1 by norm_num)
  obtain ⟨B, _, hb⟩ := band_bound hf (show (19:ℝ)/20 < 1 by norm_num)
  rw [phi_transform] at ha
  exact ⟨max A B, lt_max_of_lt_left hA, fun z hz =>
    ⟨(ha z hz).trans (le_max_left _ _), (hb z hz).trans (le_max_right _ _)⟩⟩

end GridStability
