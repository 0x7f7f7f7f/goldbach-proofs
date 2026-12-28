import Conjectures.TriangleLogSaving.Ze02.Vertical.Result

/- Adapted from xiao-qiu-qiu's ZE02 vertical Laplace and quotient arguments.
Only continuity, a value bound and zeta cancellation are used on this side. -/
noncomputable section
open MeasureTheory Filter ZetaWindow HalfLog GridStability
open scoped Topology ENat
namespace OneSide

def Ready (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∃ B : ℝ, 0 < B ∧ ∀ x, |f x| ≤ B * Real.exp (-|x|)) ∧ vanish f

theorem moment_majorant {f : ℝ → ℝ} (hf : Ready f) {b : ℝ} (hb : b < 1) (j : ℕ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ s : ℂ, |s.re-1/2| ≤ b → ∀ x : ℝ,
      ‖(x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x‖ ≤ g x := by
  obtain ⟨C, hC, h⟩ := hf.2.1
  let r := 2/(1-b)
  have hr : 0 < r := div_pos two_pos (by linarith)
  have he : Integrable (fun x : ℝ => Real.exp (-(|x|/r))) := by
    simpa only [Positive.expTail, abs_div, abs_of_pos hr] using
      Positive.tail_int.comp_div (R := r) hr.ne'
  let K := (j.factorial:ℝ)*r^j
  refine ⟨_, he.const_mul (K*C), fun s hs x => ?_⟩
  have hk : 0 < K := by unfold K; positivity
  have hp : |x|^j ≤ K * Real.exp (|x|/r) := by
    have h1 := Real.pow_div_factorial_le_exp _ (show 0 ≤ |x|/r by positivity) j
    have h2 : (|x|/r)^j ≤ Real.exp (|x|/r) * j.factorial :=
      (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp h1
    rw [div_pow, div_le_iff₀ (by positivity : 0 < r^j)] at h2
    exact h2.trans_eq (by unfold K; ring)
  have hreal : ((s-1/2)*x).re ≤ b*|x| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (s-1/2).re = s.re-1/2 by norm_num]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul hp (Real.exp_le_exp.mpr hreal) (Real.exp_pos _).le
    (by positivity)) (h x) (abs_nonneg _) (by positivity)).trans_eq ?_
  have hx : |x|/r + b*|x| - |x| = -(|x|/r) := by
    unfold r
    rw [div_div_eq_mul_div]
    ring
  rw [← hx, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

private lemma moment_int {f : ℝ → ℝ} (hf : Ready f) {s : ℂ} (hs : s ∈ band) (j : ℕ) :
    Integrable (fun x : ℝ => (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x) := by
  obtain ⟨_, hi, hu⟩ := moment_majorant hf (show |s.re-1/2| < 1 from hs) j
  have hc := hf.1
  exact hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ (hu s le_rfl))

private lemma moment_deriv {f : ℝ → ℝ} (hf : Ready f) {s : ℂ} (hs : s ∈ band) (j : ℕ) :
    HasDerivAt (fun z => J f z j) (J f s (j+1)) s := by
  let F (n : ℕ) (z : ℂ) (x : ℝ) := (x:ℂ)^n * Complex.exp ((z-1/2)*x) * f x
  obtain ⟨b, hsb, hb⟩ := exists_between (show |s.re-1/2| < 1 from hs)
  obtain ⟨_, hi, hu⟩ := moment_majorant hf hb (j+1)
  have hn : {z : ℂ | |z.re-1/2| < b} ∈ 𝓝 s :=
    (isOpen_lt (show Continuous (fun z : ℂ => |z.re-1/2|) by fun_prop) continuous_const).mem_nhds hsb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F j) (F' := F (j+1))
    hn ?_ (moment_int hf hs j) (moment_int hf hs (j+1)).aestronglyMeasurable
    (ae_of_all _ fun x z hz => hu z (le_of_lt hz) x) hi ?_).2
  · filter_upwards [open_band.mem_nhds hs] with z hz
    exact (moment_int hf hz j).aestronglyMeasurable
  · refine ae_of_all _ fun x z _ => ?_
    have h := (((hasDerivAt_id' z).sub_const (1/2 : ℂ)).mul_const (x : ℂ)).cexp
    unfold F
    convert (h.const_mul ((x : ℂ)^j)).mul_const (f x : ℂ) using 1
    ring

theorem band_transform {f : ℝ → ℝ} (hf : Ready f) :
    AnalyticOnNhd ℂ (trans f) band ∧
    ∀ s ∈ band, ∀ j : ℕ, iteratedDeriv j (trans f) s = J f s j := by
  have h0 : trans f = fun z => J f z 0 := by funext z; simp [ZetaWindow.trans, J]
  constructor
  · intro s hs
    rw [Complex.analyticAt_iff_eventually_differentiableAt, h0]
    filter_upwards [open_band.mem_nhds hs] with z hz
    exact (moment_deriv hf hz 0).differentiableAt
  intro s hs j
  induction j generalizing s with
  | zero => rw [iteratedDeriv_zero, h0]
  | succ j ih =>
    have he : iteratedDeriv j (trans f) =ᶠ[𝓝 s] fun z => J f z j := by
      filter_upwards [open_band.mem_nhds hs] with z hz using ih z hz
    rw [iteratedDeriv_succ, he.deriv_eq, (moment_deriv hf hs j).deriv]

theorem band_bound {f : ℝ → ℝ} (hf : Ready f) {b : ℝ} (hb : b < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, |s.re-1/2| ≤ b → ‖trans f s‖ ≤ M := by
  obtain ⟨g, hi, hu⟩ := moment_majorant hf hb 0
  refine ⟨1 + |∫ x, g x|, by positivity, fun s hs => ?_⟩
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)).trans
    (by linarith [le_abs_self (∫ x, g x)])
  simpa only [pow_zero, one_mul] using hu s hs x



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

theorem band_quotient {f : ℝ → ℝ} (hf : Ready f) :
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

theorem bounded_factors {f : ℝ → ℝ} (hf : Ready f) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.re - 1/2| ≤ 19/20 →
      ‖xi z‖ ≤ M ∧ ‖trans f z‖ ≤ M := by
  have hp : ker phi := by
    refine ⟨phi_sym, ⟨phi_smooth, fun j => ?_⟩, ?_⟩
    · simpa using decay_super (phi_decay j) 1
    · exact (vanish_iff (trans_diff phi_cont phi_env) (trans_deriv phi_cont phi_env)).2
        ⟨fun _ => 1, differentiable_const _, fun z => by simp [phi_transform]⟩
  obtain ⟨A, hA, ha⟩ := GridStability.band_bound hp (show (19:ℝ)/20 < 1 by norm_num)
  obtain ⟨B, _, hb⟩ := band_bound hf (show (19:ℝ)/20 < 1 by norm_num)
  rw [phi_transform] at ha
  exact ⟨max A B, lt_max_of_lt_left hA, fun z hz =>
    ⟨(ha z hz).trans (le_max_left _ _), (hb z hz).trans (le_max_right _ _)⟩⟩

end OneSide
