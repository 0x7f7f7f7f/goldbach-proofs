import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Zeros
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.ZeroBands.OneSided

open MeasureTheory Filter
noncomputable section

/- In the log-frequency coordinate a, the phase is exp(i a L (y-t)). The Fourier
scale L/(2 pi) gives the exact Jacobian in the zero energy estimate. -/
namespace Annulus.Resonance

open scoped FourierTransform SchwartzMap Topology ContDiff

def profile (h : ℝ) (V : ℝ → ℝ) (v : ℝ) : ℝ := V ((1-v)/h)

lemma profile_supp {h : ℝ} (hh : 0 < h) {V : ℝ → ℝ}
    (hs : Function.support V ⊆ subband) :
    Function.support (profile h V) ⊆ Set.Icc (1-h) 1 := by
  intro v hv
  have hb : (1-v)/h ∈ subband := hs hv
  have hl := (le_div_iff₀ hh).mp hb.1
  have hu := (div_le_iff₀ hh).mp hb.2
  constructor <;> linarith

lemma profile_compact {h : ℝ} (hh : 0 < h) {V : ℝ → ℝ}
    (hs : Function.support V ⊆ subband) : HasCompactSupport (profile h V) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (profile_supp hh hs)

lemma profile_cont {V : ℝ → ℝ} (hv : Continuous V) (h : ℝ) :
    Continuous (profile h V) := by unfold profile; fun_prop

lemma profile_smooth {V : ℝ → ℝ} (hv : ContDiff ℝ ∞ V) (h : ℝ) :
    ContDiff ℝ ∞ (profile h V) := by unfold profile; fun_prop

lemma profile_integral {V : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hs : Function.support V ⊆ subband) (r : ℝ) :
    (∫ a : ℝ, (profile h V a : ℂ) * e (r*a)) =
    (h:ℂ) * (e r * ∫ z in subband, (V z : ℂ) * e (-(h*r)*z)) := by
  let F : ℝ → ℂ := fun z => (V z : ℂ) * e (-(h*r)*z)
  have he : (∫ z in subband, F z) = ∫ z, F z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have : V z = 0 := not_not.mp (fun hn => hz (hs hn))
    simp [F,this]
  change _ = _ * (e r * ∫ z in subband, F z)
  rw [he, ← integral_sub_left_eq_self (fun a => (profile h V a : ℂ) * e (r*a)) volume 1]
  have hx (a : ℝ) : (profile h V (1-a) : ℂ) * e (r*(1-a)) = e r * F (a/h) := by
    rw [profile, sub_sub_cancel, show r*(1-a) = r + -(h*r)*(a/h) by field_simp; ring, e_add]
    unfold F
    ring
  simp_rw [hx]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hh, Complex.real_smul]
  ring

lemma z_integral {V : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hs : Function.support V ⊆ subband) (G : Finset ℝ) (T t : ℝ) :
    ZWave G h T t V = ∑ y ∈ G, (mult y:ℂ) *
      ∫ a : ℝ, (profile h V a : ℂ) * e (u T t y * a) := by
  rw [ZWave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [profile_integral hh hs]
  ring

def spec (G : Finset ℝ) (h T : ℝ) (V : ℝ → ℝ) (a : ℝ) : ℂ :=
  (profile h V a : ℂ) * ZeroWindows.signal G (a*Real.log T)

lemma spec_compact {V : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hs : Function.support V ⊆ subband) (G : Finset ℝ) (T : ℝ) :
    HasCompactSupport (spec G h T V) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1-h) (b := (1:ℝ))) ?_
  intro a ha
  exact profile_supp hh hs (show profile h V a ≠ 0 from
    fun he => ha (by simp [spec,he]))

lemma spec_smooth {V : ℝ → ℝ} (hv : ContDiff ℝ ∞ V) (G : Finset ℝ) (h T : ℝ) :
    ContDiff ℝ ∞ (spec G h T V) := by
  have hq := profile_smooth hv h
  unfold spec ZeroWindows.signal
  refine (Complex.ofRealCLM.contDiff.comp hq).mul (ContDiff.sum fun y _ => ?_)
  have hc : ContDiff ℝ ∞ (fun a : ℝ => ((a*Real.log T*y:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun a : ℝ => a*Real.log T*y) by fun_prop)
  exact contDiff_const.mul (contDiff_const.mul hc).cexp

lemma spec_cont {V : ℝ → ℝ} (hv : Continuous V) (G : Finset ℝ) (h T : ℝ) :
    Continuous (spec G h T V) := by
  have hq := profile_cont hv h
  unfold spec ZeroWindows.signal
  fun_prop

lemma z_fourier {V : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hv : Continuous V)
    (hs : Function.support V ⊆ subband) (G : Finset ℝ) (T t : ℝ) :
    ZWave G h T t V = 𝓕 (spec G h T V) (t * (Real.log T / (2*Real.pi))) := by
  rw [z_integral hh hs, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae <| Eventually.of_forall fun a => ?_
    dsimp only [spec, ZeroWindows.signal]
    rw [smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hx : -2*Real.pi*a*(t*(Real.log T/(2*Real.pi))) = -t*Real.log T*a := by
      have := Real.pi_pos
      field_simp
    rw [hx, mul_comm _ Complex.I]
    change _ = e (-t*Real.log T*a) * ((profile h V a:ℂ) * ((mult y:ℂ) * e (a*Real.log T*y)))
    rw [show u T t y * a = -t*Real.log T*a + a*Real.log T*y by unfold u; ring, e_add]
    ring
  · intro y _
    apply Continuous.integrable_of_hasCompactSupport
    · have hq := profile_cont hv h
      unfold e
      fun_prop
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1-h) (b := (1:ℝ))) ?_
      intro a ha
      exact profile_supp hh hs (show profile h V a ≠ 0 from
        fun he => ha (by simp [he]))

lemma z_cont {V : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hv : Continuous V)
    (hs : Function.support V ⊆ subband) (G : Finset ℝ) (T : ℝ) :
    Continuous (fun t => ZWave G h T t V) := by
  have hi : Integrable (spec G h T V) := (spec_cont hv G h T).integrable_of_hasCompactSupport (spec_compact hh hs G T)
  simp_rw [z_fourier hh hv hs]
  have hF : Continuous (𝓕 (spec G h T V)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  exact hF.comp (continuous_id.mul continuous_const)

lemma schwartz_bound (B : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    (∫ t in S, ‖𝓕 (B : ℝ → ℂ) (t*c)‖^2) ≤ c⁻¹ * ∫ a, ‖B a‖^2 := by
  have hi : Integrable (fun a => ‖𝓕 B a‖^2) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by norm_num)
    exact (𝓕 B).memLp _
  refine (setIntegral_le_integral (s := S) (hi.comp_mul_right' hc.ne')
    (Eventually.of_forall fun t => sq_nonneg _)).trans_eq ?_
  rw [Measure.integral_comp_mul_right (fun a => ‖𝓕 B a‖^2),
    abs_of_pos (inv_pos.mpr hc),smul_eq_mul,SchwartzMap.integral_norm_sq_fourier]

lemma spec_sq_bound {h T D : ℝ} (hh : 0 < h) (ht : 1 < T) {V : ℝ → ℝ}
    (hv : Continuous V) (hs : Function.support V ⊆ subband) (hb : ∀ z, |V z| ≤ D)
    (G : Finset ℝ) :
    (∫ a, ‖spec G h T V a‖^2) ≤ D^2 *
      ((Real.log T)⁻¹ * ZeroWindows.window G (Real.log T - h*Real.log T) (Real.log T)) := by
  have hl := Real.log_pos ht
  let S := Set.Icc (1-h) 1
  have hr : (∫ a in S, ZeroWindows.energy G (a*Real.log T)) =
      (Real.log T)⁻¹ * ZeroWindows.window G (Real.log T - h*Real.log T) (Real.log T) := by
    unfold S ZeroWindows.window
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : 1-h ≤ 1),
      intervalIntegral.integral_comp_mul_right _ hl.ne', smul_eq_mul,sub_mul,one_mul]
  have hs' : (∫ a in S, ‖spec G h T V a‖^2) = ∫ a, ‖spec G h T V a‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a ha
    have he : profile h V a = 0 := not_not.mp fun hn => ha (profile_supp hh hs hn)
    simp [spec,he]
  rw [← hs',← hr,← integral_const_mul]
  refine setIntegral_mono_on (((spec_cont hv G h T).norm.pow 2).integrableOn_Icc)
    ((continuous_const.mul ((ZeroWindows.energy_continuous G).comp
      (continuous_id.mul continuous_const))).integrableOn_Icc) measurableSet_Icc ?_
  intro a _
  rw [spec,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,ZeroWindows.energy,
    Complex.normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb _) 2) (sq_nonneg _)

lemma smooth_energy {V : ℝ → ℝ} {h T D C : ℝ} (hh : 0 < h) (ht : 1 < T)
    (hv : ContDiff ℝ ∞ V) (hs : Function.support V ⊆ subband) (hb : ∀ z, |V z| ≤ D)
    (G : Finset ℝ)
    (hwin : ZeroWindows.window G (Real.log T-h*Real.log T) (Real.log T+1) ≤
        C * ZeroWindows.scale T * (h*Real.log T)) :
    (∫ t in Jmid T, ‖ZWave G h T t V‖^2) ≤ C * D^2 * h * T := by
  have hl := Real.log_pos ht
  have hp := Real.pi_pos
  let B := (spec_compact hh hs G T).toSchwartzMap (spec_smooth hv G h T)
  simp_rw [z_fourier hh hv.continuous hs]
  refine (schwartz_bound B (by positivity : 0 < Real.log T / (2*Real.pi)) (Jmid T)).trans ?_
  have hwin' := (ZeroWindows.window_mono G le_rfl
    (sub_le_self (Real.log T) (mul_pos hh hl).le) (by linarith : Real.log T ≤ Real.log T+1)).trans hwin
  calc
    _ ≤ (Real.log T / (2*Real.pi))⁻¹ * (D^2 * ((Real.log T)⁻¹ *
        ZeroWindows.window G (Real.log T-h*Real.log T) (Real.log T))) :=
      mul_le_mul_of_nonneg_left (spec_sq_bound hh ht hv.continuous hs hb G) (by positivity)
    _ ≤ (Real.log T / (2*Real.pi))⁻¹ *
        (D^2 * ((Real.log T)⁻¹ * (C * ZeroWindows.scale T * (h*Real.log T)))) := by gcongr
    _ = _ := by unfold ZeroWindows.scale; field_simp

lemma z_sub (G : Finset ℝ) (h T t : ℝ) {V Q : ℝ → ℝ}
    (hv : Continuous V) (hq : Continuous Q) :
    ZWave G h T t (V-Q) = ZWave G h T t V - ZWave G h T t Q := by
  unfold ZWave
  rw [← mul_sub,← Finset.sum_sub_distrib]
  refine congrArg ((h:ℂ) * ·) (Finset.sum_congr rfl fun y _ => ?_)
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]
  rw [integral_sub, mul_sub]
  · unfold subband e; apply Continuous.integrableOn_Icc; fun_prop
  · unfold subband e; apply Continuous.integrableOn_Icc; fun_prop

lemma sub_supp {V Q : ℝ → ℝ} (hs : Function.support V ⊆ subband)
    (hq : Function.support Q ⊆ subband) : Function.support (V-Q) ⊆ subband := by
  intro z hz
  by_contra h
  have h₁ : V z = 0 := not_not.mp fun hn => h (hs hn)
  have h₂ : Q z = 0 := not_not.mp fun hn => h (hq hn)
  exact hz (by simp [h₁,h₂])

end Annulus.Resonance

/- For a fixed finite G, a uniform approximation can absorb the total multiplicity.
This passes the Schwartz estimate to continuous spectra without any rate assumption. -/
namespace Annulus.Resonance

open scoped ContDiff

lemma vol_mid {T : ℝ} (ht : 0 ≤ T) : volume.real (Jmid T) = T/3 := by
  rw [Jmid,Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

lemma int_mid_const {T : ℝ} (ht : 0 ≤ T) (c : ℝ) : (∫ _t in Jmid T, c) = T/3 * c := by
  rw [setIntegral_const, vol_mid ht, smul_eq_mul]

lemma z_point {V : ℝ → ℝ} {h D : ℝ} (hh : 0 < h)
    (hb : ∀ z, |V z| ≤ D) (G : Finset ℝ) (T t : ℝ) :
    ‖ZWave G h T t V‖ ≤ h * ((∑ y ∈ G, (mult y:ℝ)) * D) := by
  rw [ZWave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hh.le
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast,e_norm,mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hd := (abs_nonneg _).trans (hb 0)
  refine (norm_setIntegral_le_of_norm_le_const (C := D) isCompact_Icc.measure_lt_top ?_).trans ?_
  · intro z _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,e_norm,mul_one]
    exact hb z
  · rw [Real.volume_real_Icc]
    norm_num
    linarith

lemma smooth_approx {V : ℝ → ℝ} (hv : Continuous V) (hs : Function.support V ⊆ subband)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ Function.support Q ⊆ subband ∧ ∀ z, |V z - Q z| ≤ δ := by
  obtain ⟨Q,hq,he,hsub⟩ := hv.exists_contDiff_approx ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hd)
  refine ⟨Q,hq,hsub.trans hs,fun z => ?_⟩
  rw [← Real.dist_eq,dist_comm]
  exact (he z).le

lemma near_bound {V Q : ℝ → ℝ} {D δ : ℝ} (hb : ∀ z, |V z| ≤ D)
    (he : ∀ z, |V z - Q z| ≤ δ) (hd : δ ≤ D) : ∀ z, |Q z| ≤ 2*D := by
  intro z
  linarith [(abs_sub_abs_le_abs_sub (Q z) (V z)).trans (by
    rw [abs_sub_comm]; exact he z : |Q z - V z| ≤ δ),hb z]

lemma wave_sq_le {U F : ℝ → ℂ} (hu : Continuous U) (hf : Continuous F) {T ε : ℝ}
    (ht : 0 ≤ T) (he : ∀ t ∈ Jmid T, ‖U t - F t‖ ≤ ε) :
    (∫ t in Jmid T, ‖U t‖^2) ≤ 2 * (∫ t in Jmid T, ‖F t‖^2) + T/3 * (2*ε^2) := by
  have hF : Continuous (fun t => (2:ℝ) * ‖F t‖^2) := continuous_const.mul (hf.norm.pow 2)
  have hFi : IntegrableOn (fun t => (2:ℝ) * ‖F t‖^2) (Jmid T) := hF.integrableOn_Icc
  have hCi : IntegrableOn (fun _ => (2:ℝ)*ε^2) (Jmid T) := continuous_const.integrableOn_Icc
  calc
    _ ≤ ∫ t in Jmid T, 2 * ‖F t‖^2 + 2 * ε^2 := by
      refine setIntegral_mono_on ((hu.norm.pow 2).integrableOn_Icc)
        ((hF.add continuous_const).integrableOn_Icc) measurableSet_Icc ?_
      intro t ht'
      have h : ‖U t‖ ≤ ε + ‖F t‖ := (norm_le_norm_sub_add _ _).trans
        (add_le_add_left (he t ht') _)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (ε-‖F t‖)]
    _ = _ := by
      rw [integral_add hFi hCi,integral_const_mul,int_mid_const ht]

lemma continuous_energy {V : ℝ → ℝ} {h T D C : ℝ} (hh : 0 < h) (hu : h ≤ 0.001)
    (ht : 1 < T) (hd : 0 < D) (hv : Continuous V) (hs : Function.support V ⊆ subband)
    (hb : ∀ z, |V z| ≤ D) (G : Finset ℝ)
    (hwin : ZeroWindows.window G (Real.log T-h*Real.log T) (Real.log T+1) ≤
        C * ZeroWindows.scale T * (h*Real.log T)) :
    (∫ t in Jmid T, ‖ZWave G h T t V‖^2) ≤ (8*C+1) * D^2 * h * T := by
  let M := ∑ y ∈ G, (mult y:ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have ht0 : 0 ≤ T := by linarith
  have hδ : 0 < D/(M+1) := by positivity
  obtain ⟨Q,hq,hsub,he⟩ := smooth_approx hv hs hδ
  have hq' := near_bound hb he (div_le_self hd.le (by linarith))
  have hz : ∀ t ∈ Jmid T, ‖ZWave G h T t V - ZWave G h T t Q‖ ≤ h*D := by
    intro t _
    rw [← z_sub G h T t hv hq.continuous]
    refine (z_point (V := V-Q) hh he G T t).trans (mul_le_mul_of_nonneg_left ?_ hh.le)
    calc
      _ ≤ (M+1) * (D/(M+1)) := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hδ.le
      _ = D := mul_div_cancel₀ _ (by positivity)
  refine (wave_sq_le (z_cont hh hv hs G T) (z_cont hh hq.continuous hsub G T) ht0 hz).trans ?_
  have hm' := smooth_energy hh ht hq hsub hq' G hwin
  have hsmall : T/3 * (2*(h*D)^2) ≤ D^2*h*T := by
    have : (2:ℝ)/3*h ≤ 1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right this (show 0 ≤ D^2*h*T by positivity)]
  linarith only [hm',hsmall]

theorem z_energy (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 0.001 →
    ∀ᶠ T : ℝ in atTop, ∀ G : Finset ℝ, Complete T G →
    ∀ V : ℝ → ℝ, Continuous V → Function.support V ⊆ subband →
    ∀ D : ℝ, 0 < D → (∀ z, |V z| ≤ D) →
    (∫ t in Jmid T, ‖ZWave G h T t V‖^2) ≤ C * D^2 * h * T := by
  obtain ⟨C,hc,hwin⟩ := ZeroWindows.left_window rh
  refine ⟨8*C+1,by positivity,?_⟩
  intro h hh hu
  filter_upwards [hwin,eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop (1/h)]
    with T hw ht hl
  intro G hg V hv hs D hd hb
  refine continuous_energy hh hu ht hd hv hs hb G ?_
  have he : G = ZeroWindows.band rh T := ZeroWindows.complete_unique hg
    (ZeroWindows.band_complete rh (by linarith))
  rw [he]
  apply hw
  · rw [mul_comm]
    exact (div_le_iff₀ hh).mp hl
  · nlinarith [Real.log_pos ht]

end Annulus.Resonance
