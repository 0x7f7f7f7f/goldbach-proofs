import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.LSeries.Dirichlet
import Conjectures.TriangleLogSaving.Bk02.Base

noncomputable section
namespace BK02
open Real MeasureTheory Filter Topology Set Metric FourierTransform
open scoped Interval

lemma inv_zeta_bd :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, 5/4 ≤ s.re → ‖(riemannZeta s)⁻¹‖ ≤ A := by
  let u := fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)
  let a : ℂ := 5/4
  have ha : LSeriesSummable u a := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr
    (by norm_num [a])
  refine ⟨|∑' n, ‖LSeries.term u a n‖|+1,by positivity,fun s hs => ?_⟩
  have hs' : 1 < s.re := by linarith
  have hi : riemannZeta s * LSeries u s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs']
    exact LSeries_one_mul_Lseries_moebius hs'
  have hb : LSeriesSummable u s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs'
  rw [inv_eq_of_mul_eq_one_right hi]
  refine (norm_tsum_le_tsum_norm hb.norm).trans ((hb.norm.tsum_le_tsum
    (LSeries.norm_term_le_of_re_le_re u (show a.re ≤ s.re by simpa [a] using hs)) ha.norm).trans ?_)
  exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

def Gi (z : ℂ) := ∫ x, GammaTerm z x

lemma Gi_bd : ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, 1/8 ≤ z.re → z.re ≤ 3/8 → ‖Gi z‖ ≤ A := by
  let g := fun x => ‖GammaTerm (1/8) x‖ + ‖GammaTerm (3/8) x‖
  have hg : Integrable g := (gamma_conv (z := 1/8) (by norm_num)).norm.add
    (gamma_conv (by norm_num)).norm
  refine ⟨|∫ x, g x|+1,by positivity, fun z h₁ h₂ => ?_⟩
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun x => ?_)).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  unfold g GammaTerm
  rcases le_total x 0 with hx|hx
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    simp only [Complex.norm_exp,exp_le_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
    norm_num
    nlinarith
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    simp only [Complex.norm_exp,exp_le_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
    norm_num
    nlinarith

lemma Gi_reflect {z : ℂ} (h : 0 < z.re) (h' : z.re < 1) :
    (Gi z)⁻¹ = 4 * Gi (1-z) * Complex.sin (π*z) := by
  have hz : 0 < (1-z).re := by simp; linarith
  have hn := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hs : Complex.sin (π*z) ≠ 0 := by
    intro he
    have hh := Complex.Gamma_mul_Gamma_one_sub z
    rw [he, div_zero] at hh
    exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h)
      (Complex.Gamma_ne_zero_of_re_pos hz) hh
  apply inv_eq_of_mul_eq_one_right
  unfold Gi
  rw [gamma_int h, gamma_int hz]
  calc
    _ = ((1/(π:ℂ))^z * (1/(π:ℂ))^(1-z)) *
      (Complex.Gamma z * Complex.Gamma (1-z)) * Complex.sin (π*z) := by ring
    _ = 1 := by
      rw [← Complex.cpow_add _ _ (one_div_ne_zero hn), add_sub_cancel, Complex.cpow_one,
        Complex.Gamma_mul_Gamma_one_sub]
      field_simp

lemma sin_bd (z : ℂ) : ‖Complex.sin z‖ ≤ exp |z.im| := by
  unfold Complex.sin
  rw [norm_div,norm_mul, Complex.norm_I,mul_one, RCLike.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_two]
  apply (norm_sub_le _ _).trans
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,zero_sub,neg_neg]
  exact add_le_add (exp_le_exp.mpr (le_abs_self _)) (exp_le_exp.mpr (neg_le_abs _))

def side (s : ℂ) := 5/4 ≤ s.re ∧ s.re ≤ 7/4

lemma side_mem {s : ℂ} (h : side s) : s ∈ U 2 := by
  change |s.re-1/2| < 2
  rw [abs_lt]
  constructor <;> linarith [h.1,h.2]

lemma inv_pd {s : ℂ} (hs : side s) :
    (L (p 0) s)⁻¹ = s⁻¹ * (s-1)⁻¹ * (4 * Gi (1-s/2) * Complex.sin (π*(s/2))) := by
  have hz : 0 < (s/2).re := by norm_num; linarith [hs.1]
  rw [first_term_lap (by linarith [hs.1]),
    ← Gi_reflect hz (by norm_num; linarith [hs.2])]
  have hi : 2 * (π:ℂ) * (s-1) * (∫ x, GammaTerm (s/2+1) x) =
      s * (s-1) * Gi (s/2) := by
    unfold Gi
    linear_combination (2*(s-1))*gamma_rec hz
  rw [hi,mul_inv,mul_inv]

lemma Xbd : ∃ A : ℝ, 0 < A ∧ ∀ s, side s → ‖(L K s)⁻¹‖ ≤ A * exp (2*|s.im|) := by
  obtain ⟨D,hD,d⟩ := inv_zeta_bd
  obtain ⟨G,hG,g⟩ := Gi_bd
  refine ⟨D*(1*4*(4*G)),by positivity,fun s hs => ?_⟩
  have h : 1 ≤ ‖s‖ := (by linarith [hs.1] : 1 ≤ s.re).trans (Complex.re_le_norm _)
  have h' : 1/4 ≤ ‖s-1‖ := le_trans (by simp; linarith [hs.1]) (Complex.re_le_norm _)
  have hs₁ : ‖s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  have hs₂ : ‖s-1‖⁻¹ ≤ 4 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/4) h'
  have hsin : ‖Complex.sin (π*(s/2))‖ ≤ exp (2*|s.im|) := by
    apply (sin_bd _).trans
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.div_ofNat_im,abs_mul,abs_div,abs_of_pos pi_pos,exp_le_exp]
    norm_num
    nlinarith [pi_lt_four, abs_nonneg s.im]
  rw [factor_right (side_mem hs) (by linarith [hs.1]),mul_inv,inv_pd hs]
  simp only [norm_mul,norm_inv, RCLike.norm_ofNat]
  rw [mul_assoc D, mul_assoc (1*4)]
  refine mul_le_mul (by rw [← norm_inv]; exact d s hs.1)
    (mul_le_mul (mul_le_mul hs₁ hs₂ (by positivity) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left (g _ ?_ ?_) (by norm_num)) hsin
      (by positivity) (by positivity)) (by positivity) (by norm_num))
    (by positivity) hD.le <;> norm_num <;> linarith [hs.1,hs.2]

open InnerProductSpace

lemma outer {X : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 (151/128)))
    (hne : X 1 ≠ 0) :
    ∃ (R : ℝ) (g : ℂ → ℂ), 75/64 < R ∧ R < 151/128 ∧
      AnalyticOnNhd ℂ g (closedBall 0 R) ∧ (∀ u ∈ closedBall 0 R, g u ≠ 0) ∧
      ∀ u ∈ sphere 0 R, ‖g u‖ = ‖X u‖ := by
  have h₀ : (1:ℂ) ∈ closedBall 0 (151/128) := by norm_num [mem_closedBall]
  have hd := (hX.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (isConnected_closedBall (by norm_num)).isPreconnected).resolve_left (fun he => hne (he h₀))
  have hf := (isCompact_closedBall (0:ℂ) (151/128)).finite_sdiff_of_mem_codiscreteWithin hd
  obtain ⟨R,⟨hR,hR'⟩,hr⟩ := (Ioo_infinite (by norm_num : (75:ℝ)/64 < 151/128)).exists_notMem_finite
    (hf.image (fun z : ℂ => ‖z‖))
  have rp : 0 < R := by linarith
  have hn (u : ℂ) (hu : u ∈ sphere 0 R) : X u ≠ 0 := by
    rw [mem_sphere,dist_zero_right] at hu
    intro he
    exact hr ⟨u,⟨mem_closedBall_zero_iff.mpr (hu.le.trans hR'.le),fun hh => hh he⟩,hu⟩
  have h := hX.mono (closedBall_subset_closedBall hR'.le)
  have hm := h.meromorphicOn
  have ht := hm.exists_meromorphicOrderAt_ne_top_iff_forall (isConnected_closedBall rp.le)
  have ho : (1:ℂ) ∈ closedBall 0 R := by rw [mem_closedBall_zero_iff,norm_one]; linarith
  obtain ⟨g,hg⟩ := hm.exists_ecanonicalDecomp (ht.mp
    ⟨⟨1,ho⟩, by change meromorphicOrderAt X 1 ≠ ⊤
                rw [(h 1 ho).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]
                exact WithTop.zero_ne_top⟩)
  refine ⟨R,g,hR,hR',hg.analyticOnNhd,hg.ne_zero,fun u hu => ?_⟩
  have huc := sphere_subset_closedBall hu
  have he (w : ℂ) (hw : w ∈ sphere 0 R) : meromorphicOrderAt X w = 0 :=
    (h w (sphere_subset_closedBall hw)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn w hw)
  have hq := hg.log_norm_eq huc (he u hu) rp
  rw [finsum_eq_zero_of_forall_eq_zero (fun i => by
    by_cases hi : i ∈ ball (0:ℂ) R
    · simp [Complex.norm_canonicalFactor_eval_circle_eq_one hi hu]
    · simp [hi]),
    finsum_eq_zero_of_forall_eq_zero (fun i => by
      by_cases hi : i ∈ sphere (0:ℂ) R
      · simp [MeromorphicOn.divisor_def,he i hi]
      · rw [MeromorphicOn.divisor_def]; split_ifs with h
        · exact (hi h.2).elim
        · simp),
    sub_zero,zero_add,(h u huc).meromorphicTrailingCoeffAt_of_ne_zero (hn u hu)] at hq
  exact log_injOn_pos (norm_pos_iff.mpr (hg.ne_zero u huc)) (norm_pos_iff.mpr (hn u hu)) hq

lemma disk_max {g : ℂ → ℂ} {R A : ℝ} (hr : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hA : ∀ z ∈ sphere 0 R, ‖g z‖ ≤ A)
    {w : ℂ} (hw : w ∈ closedBall 0 R) : ‖g w‖ ≤ A := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall (x := 0) (r := R))
    (DifferentiableOn.diffContOnCl ?_) ?_ (subset_closure hw)
  · rw [isClosed_closedBall.closure_eq]
    exact hg.differentiableOn
  · rwa [frontier_closedBall _ hr.ne']

lemma har {R : ℝ} (hr : 75/64 < R) (hr' : R < 151/128)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u (closedBall 0 R))
    (hp : ∀ z ∈ sphere 0 R, 0 ≤ u z)
    {w : ℂ} (hw : ‖w‖ ≤ 37/32) : u w ≤ 10000 * u 1 := by
  have h : 0 < R := by linarith
  have hw' : w ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  have ho : (1:ℂ) ∈ ball (0:ℂ) R := by rw [mem_ball_zero_iff,norm_one]; linarith
  have hc (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
      ContinuousOn ((Complex.re ∘ herglotzRieszKernel 0 z) • u) (sphere 0 R) := by
    have hn : z ∉ sphere (0:ℂ) |R| := by
      rw [abs_of_pos h,mem_sphere]
      exact (mem_ball.mp hz).ne
    have hl := continuousOn_herglotzRieszKernel_sphere hn
    rw [abs_of_pos h] at hl
    exact (Complex.continuous_re.comp_continuousOn hl).smul
      (fun x hx => (hu x (sphere_subset_closedBall hx)).1.continuousAt.continuousWithinAt)
  rw [← hu.circleAverage_re_herglotzRieszKernel_smul hw',
      ← hu.circleAverage_re_herglotzRieszKernel_smul ho,← smul_eq_mul,← circleAverage_smul]
  refine circleAverage_mono ((hc w hw').circleIntegrable h.le)
    ((continuousOn_const.smul (hc 1 ho)).circleIntegrable h.le) ?_
  intro z hz
  rw [abs_of_pos h] at hz
  have h₁ := re_herglotzRieszKernel_le hz hw'
  have h₂ := le_re_herglotzRieszKernel hz ho
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,herglotzRieszKernel_def,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hp z hz)
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
  rw [sub_zero,sub_zero,norm_one]
  calc
    (R + ‖w‖) / (R - ‖w‖) ≤ (200:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
    _ ≤ 10000 * ((R-1)/(R+1)) := by rw [← mul_div_assoc]; exact (le_div_iff₀ (by linarith)).mpr (by linarith)

lemma disc_bd {X Q : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 (151/128)))
    (hQ : AnalyticOnNhd ℂ Q (closedBall 0 (151/128)))
    {A B E : ℝ} (hb : 0 < B)
    (h₁ : ∀ z ∈ closedBall 0 (151/128), ‖X z‖ ≤ A)
    (h₂ : ∀ z ∈ closedBall 0 (151/128), ‖X z * Q z‖ ≤ B)
    (hne : X 1 ≠ 0) (hi : ‖(X 1)⁻¹‖ ≤ exp E)
    {w : ℂ} (hw : ‖w‖ ≤ 37/32) :
    ‖Q w‖ ≤ B * exp (10000 * (log A + E) - log A) := by
  obtain ⟨R,g,hR,hR',hg,hn,he⟩ := outer hX hne
  have hr : 0 < R := by linarith
  have sub : closedBall (0:ℂ) R ⊆ closedBall 0 (151/128) := closedBall_subset_closedBall hR'.le
  have ho : (1:ℂ) ∈ closedBall 0 R := by rw [mem_closedBall_zero_iff,norm_one]; linarith
  have hw' : w ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (by linarith)
  have hgo : ‖X 1 / g 1‖ ≤ 1 := by
    refine disk_max hr ((hX.mono sub).div hg hn) (fun z hz => ?_) ho
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn z (sphere_subset_closedBall hz))),one_mul,he z hz]
  have hgw : ‖g w * Q w‖ ≤ B := by
    refine disk_max hr (hg.mul (hQ.mono sub)) (fun z hz => ?_) hw'
    rw [norm_mul,he z hz,← norm_mul]
    exact h₂ z (sub (sphere_subset_closedBall hz))
  let u := fun z => log A - log ‖g z‖
  have hu : HarmonicOnNhd u (closedBall 0 R) := fun z hz =>
    (harmonicAt_const _).sub ((hg z hz).harmonicAt_log_norm (hn z hz))
  have hp (z) (hz : z ∈ sphere (0:ℂ) R) : 0 ≤ u z := sub_nonneg.mpr
    (log_le_log (norm_pos_iff.mpr (hn z (sphere_subset_closedBall hz)))
      ((he z hz).le.trans (h₁ z (sub (sphere_subset_closedBall hz)))))
  have ht := har hR hR' hu hp hw
  rw [norm_div,div_le_one (norm_pos_iff.mpr (hn 1 ho))] at hgo
  have hg₁ := log_le_log (norm_pos_iff.mpr hne) hgo
  rw [norm_inv] at hi
  have hl := log_le_log (inv_pos.mpr (norm_pos_iff.mpr hne)) hi
  rw [log_inv,log_exp] at hl
  rw [norm_mul,mul_comm] at hgw
  refine ((le_div_iff₀ (norm_pos_iff.mpr (hn w hw'))).mpr hgw).trans ?_
  have hg' : ‖g w‖⁻¹ = exp (-log ‖g w‖) := by rw [exp_neg,exp_log (norm_pos_iff.mpr (hn w hw'))]
  rw [div_eq_mul_inv,hg']
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold u at ht; linarith)) hb.le

def lp (f : ℝ → ℝ) (z : ℂ) := L f (z+1/2)

lemma lp_int (f : ℝ → ℝ) (z : ℂ) :
    lp f z = ∫ x : ℝ, Complex.exp (z*x) * f x := by simp [lp,L,F]

set_option maxHeartbeats 1000000 in
lemma lp_an {f : ℝ → ℝ} (h : Decay f 2) {z : ℂ} (hz : |z.re| < 2) :
    AnalyticAt ℂ (lp f) z := by
  change AnalyticAt ℂ (L f ∘ (fun w : ℂ => w+1/2)) z
  refine AnalyticAt.comp (g := L f) (f := fun w : ℂ => w+1/2) ?_ ?_
  · apply La h
    simpa [U] using hz
  · fun_prop

lemma lp_eq {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (z : ℂ) : lp f (-z) = lp f z := by
  rw [lp_int,lp_int,← integral_neg_eq_self (fun x : ℝ => Complex.exp (-z*x)*f x)]
  simp only [he,Complex.ofReal_neg,neg_mul_neg]

lemma lp_bd {f : ℝ → ℝ} (hf : Decay f 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, |z.re| ≤ 19/16 → ‖lp f z‖ ≤ D := by
  obtain ⟨A,ha,h⟩ := hf.2
  have hi := (exp_int (by norm_num : -(1/16:ℝ) < 0)).const_mul A
  refine ⟨|∫ x : ℝ, A * exp (-(1/16)*|x|)|+1,by positivity,fun z hz => ?_⟩
  rw [lp_int]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hx := mul_le_mul_of_nonneg_right hz (abs_nonneg x)
  rw [← abs_mul] at hx
  exact exp_le_exp.mpr (by linarith [le_abs_self (z.re*x)])

def QuotOK (f : ℝ → ℝ) (q : ℂ → ℂ) :=
  ∀ z : ℂ, |z.re| < 19/16 → AnalyticAt ℂ q z ∧ lp f z = lp K z * q z

lemma qbd {f : ℝ → ℝ} (hf : Valid f) {q : ℂ → ℂ} (hq : QuotOK f q) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, |z.re| ≤ 37/32 → ‖q z‖ ≤ D * exp (20000*|z.im|) := by
  obtain ⟨A,_,hA⟩ := lp_bd K_good.D
  obtain ⟨B,hb,hB⟩ := lp_bd hf.decay
  obtain ⟨C,hc,hC⟩ := Xbd
  refine ⟨B * exp (10000*(log A + log C) - log A),by positivity,fun z hz => ?_⟩
  let v := fun w : ℂ => w + z.im * Complex.I
  have hvr (w : ℂ) : (v w).re = w.re := by simp [v]
  have hv (w) (hw : w ∈ closedBall (0:ℂ) (151/128)) : |(v w).re| < 19/16 := by
    rw [hvr]
    exact (Complex.abs_re_le_norm _).trans_lt ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num))
  have va (w : ℂ) : AnalyticAt ℂ v w := by unfold v; fun_prop
  have hm : side (v 1 + 1/2) := by norm_num [v,side]
  have hi : ‖(lp K (v 1))⁻¹‖ ≤ exp (log C + 2*|z.im|) := by
    rw [exp_add,exp_log hc]
    simpa [lp,v] using hC _ hm
  have hd := disc_bd (X := lp K ∘ v) (Q := q ∘ v)
    (fun w hw => (lp_an decayK (show |(v w).re| < 2 by linarith [hv w hw])).comp (va w))
    (fun w hw => (hq _ (hv w hw)).1.comp (va w)) hb
    (fun w hw => hA _ (hv w hw).le)
    (fun w hw => by simp only [Function.comp_apply,← (hq _ (hv w hw)).2]; exact hB _ (hv w hw).le)
    (nonzero_right (side_mem hm) (by linarith [hm.1])) hi
    (w := z.re) (by simpa using hz)
  have he : v z.re = z := Complex.re_add_im _
  rw [Function.comp_apply,he] at hd
  refine hd.trans (le_of_eq ?_)
  rw [mul_assoc,← exp_add]
  ring_nf

def vert (a t : ℝ) := (a:ℂ) + t * Complex.I

@[simp] lemma vr (a t : ℝ) : (vert a t).re = a := by simp [vert]
@[simp] lemma vi (a t : ℝ) : (vert a t).im = t := by simp [vert]

lemma vc (a : ℝ) : Continuous (vert a) := by unfold vert; fun_prop

def StripBd (p : ℂ → ℂ) (a b D : ℝ) : Prop :=
  ∀ z : ℂ, z.re ∈ [[a,b]] → AnalyticAt ℂ p z ∧ ‖p z‖ ≤ D * exp (-1*|z.im|)

lemma strip_int {p : ℂ → ℂ} {a b D : ℝ} (h : StripBd p a b D)
    {r : ℝ} (hr : r ∈ [[a,b]]) : Integrable (fun t => p (vert r t)) := by
  have hc : Continuous (fun t => p (vert r t)) := continuous_iff_continuousAt.mpr fun t =>
    (h _ (by rw [vr]; exact hr)).1.continuousAt.comp (vc r).continuousAt
  refine ((exp_int (by norm_num : (-1:ℝ) < 0)).const_mul D).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simpa only [vi] using (h (vert r t) (by rw [vr]; exact hr)).2

lemma strip_shift {p : ℂ → ℂ} {a b D : ℝ} (h : StripBd p a b D) :
    (∫ t, p (vert a t)) = ∫ t, p (vert b t) := by
  let i := fun (r T : ℝ) => ∫ t in -T..T, p (vert r t)
  let j := fun (T : ℝ) => ∫ x in a..b, p (vert x T)
  have he (T : ℝ) : j (-T) - j T + Complex.I * i b T - Complex.I * i a T = 0 := by
    have q := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      p (vert a (-T)) (vert b T) (by
        intro z hz
        exact (h z (by simpa only [vr,mem_preimage] using hz.1)).1.differentiableWithinAt)
    simpa only [vr,vi,smul_eq_mul] using! q
  have hj (T : ℝ) : ‖j T‖ ≤ D * exp (-1*|T|) * |b-a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    simpa only [vi] using (h (vert x T) (by rw [vr]; exact uIoc_subset_uIcc hx)).2
  have hh : Tendsto (fun T => D * exp (-1*|T|) * |b-a|) atTop (𝓝 0) := by
    have q := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul D
    have q' : Tendsto (fun T : ℝ => D * exp (-T) * |b-a|) atTop (𝓝 0) := by
      simpa using q.mul_const |b-a|
    exact q'.congr' ((eventually_ge_atTop (0:ℝ)).mono fun T ht => by simp [abs_of_nonneg ht])
  have hj₁ : Tendsto j atTop (𝓝 0) :=
    squeeze_zero_norm hj hh
  have hj₂ : Tendsto (fun T => j (-T)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => by simpa only [abs_neg] using hj (-T)) hh
  have hi (r) (hr : r ∈ [[a,b]]) : Tendsto (i r) atTop (𝓝 (∫ t, p (vert r t))) :=
    intervalIntegral_tendsto_integral (strip_int h hr) tendsto_neg_atTop_atBot tendsto_id
  have hh' := ((hj₂.sub hj₁).add ((hi b right_mem_uIcc).const_mul Complex.I)).sub
    ((hi a left_mem_uIcc).const_mul Complex.I)
  have hout := tendsto_nhds_unique_of_eventuallyEq hh' tendsto_const_nhds (Eventually.of_forall he)
  rw [sub_self,zero_add,sub_eq_zero] at hout
  exact (mul_left_cancel₀ Complex.I_ne_zero hout).symm

def raw (T x : ℝ) := exp (-x^2) * sinc (T*x)^4
def massT (T : ℝ) := ∫ x, raw T x
def moll (T x : ℝ) := (massT T)⁻¹ * raw T x

lemma raw_ct (T : ℝ) : Continuous (raw T) :=
  (by fun_prop : Continuous fun x : ℝ => exp (-x^2)).mul
    ((continuous_sinc.comp (continuous_const.mul continuous_id')).pow 4)

lemma raw_nn (T : ℝ) (x : ℝ) : 0 ≤ raw T x := by unfold raw; positivity

lemma raw_dec (T : ℝ) : Decay (raw T) 2 := by
  refine ⟨raw_ct T, exp 4,exp_pos _,fun x => ?_⟩
  rw [abs_of_nonneg (raw_nn T x),raw,← exp_add]
  have h : sinc (T*x)^4 ≤ 1 := by
    rw [← abs_of_nonneg (show 0 ≤ sinc (T*x)^4 by positivity),abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  refine (mul_le_of_le_one_right (exp_pos _).le h).trans (exp_le_exp.mpr ?_)
  nlinarith [sq_nonneg (|x|-9/8),sq_abs x]

lemma raw_int (T : ℝ) : Integrable (raw T) := by
  obtain ⟨A,_,ha⟩ := (raw_dec T).2
  exact ((exp_int (by norm_num : -(2+1/4:ℝ) < 0)).const_mul A).mono'
    (raw_ct T).aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact ha x)

lemma massT_pos (T : ℝ) : 0 < massT T :=
  integral_pos_of_integrable_nonneg_ne_zero (raw_ct T) (raw_int T) (raw_nn T)
    (x := 0) (by simp [raw])

lemma massT_bound {T : ℝ} (ht : 1 ≤ T) :
    (massT T)⁻¹ ≤ (massT 1)⁻¹*T := by
  have ht' : 0 < T := by linarith
  have h : (∫ x, raw 1 (T*x)) ≤ massT T := by
    refine integral_mono ((raw_int 1).comp_mul_left' ht'.ne') (raw_int T) (fun x => ?_)
    simp only [raw,one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [exp_le_exp,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n := 2)) (sq_nonneg x)]
  rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr ht')] at h
  have hi := one_div_le_one_div_of_le (mul_pos (inv_pos.mpr ht') (massT_pos 1)) h
  simpa only [one_div,mul_inv,inv_inv, massT,mul_comm] using hi

lemma moll_nn (T x : ℝ) : 0 ≤ moll T x :=
  mul_nonneg (inv_pos.mpr (massT_pos T)).le (raw_nn T x)

lemma moll_even (T x : ℝ) : moll T (-x) = moll T x := by simp [moll,raw,sinc_neg]

lemma moll_dec (T : ℝ) : Decay (moll T) 2 := by
  obtain ⟨hc,A,ha,h⟩ := raw_dec T
  have hp := inv_pos.mpr (massT_pos T)
  refine ⟨continuous_const.mul hc,_,mul_pos hp ha,fun x => ?_⟩
  rw [moll,abs_mul,abs_of_pos hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) hp.le

lemma moll_int (T : ℝ) : Integrable (moll T) := (raw_int T).const_mul _

lemma moll_mass (T : ℝ) : (∫ x, moll T x) = 1 := by
  unfold moll
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (massT_pos _).ne'

lemma sinc_pow_bd (u : ℝ) : u^2 * sinc u^4 ≤ 2 * (1+u^2)⁻¹ := by
  have h₁ : sinc u ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  have h₂ : (u*sinc u)^2 ≤ 1 := by
    have he : u*sinc u = sin u := by
      by_cases h : u = 0
      · simp [h]
      · rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]
    rw [he,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (u*sinc u)^2 * sinc u^2 + ((u*sinc u)^2)^2 := by ring
    _ ≤ 1*1+1 := add_le_add (mul_le_mul h₂ h₁ (by positivity) zero_le_one)
      (pow_le_one₀ (by positivity) h₂)
    _ = 2 := by norm_num

def m2 (T x : ℝ) := moll T x * (x^2 * exp |x|)
def Bm := (massT 1)⁻¹ * exp 1 * 2 * (∫ u : ℝ, (1+u^2)⁻¹)

lemma moment {T : ℝ} (ht : 1 ≤ T) :
    Integrable (m2 T) ∧ (∫ x, m2 T x) ≤ Bm / T^2 := by
  have hT : 0 < T := by linarith
  have hi := inv_pos.mpr (massT_pos T)
  let A := (massT 1)⁻¹ * exp 1 * 2 / T
  have h (x : ℝ) : m2 T x ≤ A * (1+(T*x)^2)⁻¹ := by
    calc
      _ = (massT T)⁻¹ * exp (|x|-x^2) * ((T*x)^2 * sinc (T*x)^4) / T^2 := by
        unfold m2 moll raw
        rw [sub_eq_add_neg,exp_add]
        field_simp
      _ ≤ (massT 1)⁻¹*T * exp 1 * (2*(1+(T*x)^2)⁻¹) / T^2 := by
        have hx : |x|-x^2 ≤ 1 := by nlinarith [sq_nonneg (|x|-1/2),sq_abs x]
        have hp := massT_pos 1
        exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul (massT_bound ht)
          (exp_le_exp.mpr hx) (by positivity) (by positivity)) (sinc_pow_bd _) (by positivity)
          (by positivity)) (by positivity)
      _ = _ := by unfold A; field_simp
  have hi' := (integrable_inv_one_add_sq.comp_mul_left' hT.ne').const_mul A
  have hc := (moll_dec T).1
  have hm : Integrable (m2 T) := by
    refine hi'.mono' (Continuous.aestronglyMeasurable (by unfold m2; fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ m2 T x from mul_nonneg (moll_nn _ _) (by positivity))]
    exact h x
  refine ⟨hm,(integral_mono hm hi' h).trans (le_of_eq ?_)⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun u : ℝ => (1+u^2)⁻¹),
    smul_eq_mul,abs_of_pos (inv_pos.mpr hT)]
  unfold A Bm
  field_simp

def cs := dslope Complex.sin 0

lemma cs_an (z : ℂ) : AnalyticAt ℂ cs z := Complex.analyticAt_sin.dslope _

lemma cs_real (x : ℝ) : cs (x:ℂ) = (sinc x : ℂ) := by
  by_cases h : x = 0
  · simp [h,cs,dslope_same,Complex.deriv_sin]
  rw [cs,dslope_of_ne _ (Complex.ofReal_ne_zero.mpr h),slope_def_field,sinc_of_ne_zero h]
  simp

lemma cs_bd : ∃ A : ℝ, 0 < A ∧ ∀ z, ‖cs z‖ ≤ A*exp |z.im| := by
  have hc : Continuous cs := continuous_iff_continuousAt.mpr fun z => (cs_an z).continuousAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|D|+1,by positivity,fun z => ?_⟩
  by_cases h : ‖z‖ ≤ 1
  · refine (hD z (mem_closedBall_zero_iff.mpr h)).trans ?_
    exact le_trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
      (le_mul_of_one_le_right (by positivity) (one_le_exp (abs_nonneg _)))
  · have hz := lt_of_not_ge h
    rw [cs,dslope_of_ne _ (norm_pos_iff.mp (zero_lt_one.trans hz)),slope_def_field,
      Complex.sin_zero,sub_zero,sub_zero,norm_div]
    exact (div_le_self (norm_nonneg _) hz.le).trans ((sin_bd _).trans
      (le_mul_of_one_le_left (by positivity) (by simp)))

def rot (T : ℝ) (s z : ℂ) :=
  let u := -Complex.I*z
  Complex.exp (s*u - u^2) * cs (T*u)^4

lemma rot_an (T : ℝ) (s z : ℂ) : AnalyticAt ℂ (rot T s) z := by
  unfold rot
  exact AnalyticAt.mul (by fun_prop)
    (AnalyticAt.pow ((cs_an _).comp (by fun_prop : AnalyticAt ℂ
      (fun w : ℂ => T * (-Complex.I*w)) z)) _)

set_option maxHeartbeats 800000 in
lemma rot_bd {A T : ℝ} (ha : 0 < A) (hcs : ∀ z, ‖cs z‖ ≤ A*exp |z.im|)
    (ht : 1 ≤ T) {s : ℂ} (hs : |s.re| ≤ 2) {z : ℂ} {d : ℝ} (hz : |z.re| ≤ d) :
    ‖rot T s z‖ ≤ A^4 * exp (4*T*d + d^2+4 + s.im*z.re) * exp (-1*|z.im|) := by
  let u := -Complex.I*z
  have hr : u.re = z.im := by simp [u,Complex.mul_re]
  have hi : u.im = -z.re := by simp [u,Complex.mul_im]
  have ht' : 0 ≤ T := by linarith
  have hb : |((T:ℂ)*u).im| ≤ T*d := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hi,
      abs_mul,abs_neg,abs_of_nonneg ht']
    exact mul_le_mul_of_nonneg_left hz ht'
  change ‖Complex.exp (s*u-u^2) * cs (T*u)^4‖ ≤ _
  rw [norm_mul,Complex.norm_exp,norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcs _) 4)
    (exp_pos _).le).trans ?_
  rw [mul_pow A,← exp_nat_mul,mul_left_comm, mul_assoc (A^4), ← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,Complex.sub_re, sq u, Complex.mul_re s u, Complex.mul_re u u, hr, hi]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right hs (abs_nonneg z.im)
  rw [← abs_mul] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h2
  nlinarith [sq_nonneg (|z.im|-3/2),sq_abs z.im,le_abs_self (s.re*z.im)]

lemma rot_int (T : ℝ) (s : ℂ) :
    lp (moll T) s = ((massT T)⁻¹:ℂ) * ∫ x, rot T s (vert 0 x) := by
  rw [lp_int,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have h : -Complex.I * vert 0 x = x := by
    rw [vert,Complex.ofReal_zero,zero_add,neg_mul,mul_left_comm,Complex.I_mul_I]
    ring
  simp only [rot,h,← Complex.ofReal_mul,cs_real]
  simp only [moll,raw,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
    sub_eq_add_neg,Complex.exp_add]
  ring

def rate : ℝ := 4*20001+1

set_option maxHeartbeats 800000 in
lemma m_decay : ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : ℂ, |s.re| ≤ 2 →
    ‖lp (moll T) s‖ ≤ D * exp (rate*T) * exp (-20001*|s.im|) := by
  obtain ⟨A,ha,ha'⟩ := cs_bd
  let d : ℝ := 20001
  have hd : 0 < d := by unfold d; norm_num
  let L := (massT 1)⁻¹
  have hl : 0 < L := inv_pos.mpr (massT_pos _)
  let U := (∫ t : ℝ, exp (-1*|t|))
  have hu : 0 ≤ U := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨L*A^4 * exp (d^2+4) * (U+1),by positivity,fun T ht s hs => ?_⟩
  let b := if 0 ≤ s.im then -d else d
  have hb : |b| = d := by unfold b; split <;> simp [abs_of_pos hd]
  have he : s.im*b = -20001*|s.im| := by
    unfold b d
    split
    · next h => rw [abs_of_nonneg h]; ring
    · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  let P := 4*T*d + d^2+4
  have hrot : StripBd (rot T s) 0 b (A^4 * exp (P+|s.im| *d)) := by
    intro z hz
    have hzr : |z.re| ≤ d := abs_le.mpr
      (uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-d) d by constructor <;> linarith) (abs_le.mp hb.le) hz)
    refine ⟨rot_an _ _ _,(rot_bd ha ha' ht hs hzr).trans ?_⟩
    have hl' : s.im*z.re ≤ |s.im| *d := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hzr (abs_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (add_le_add_right hl' _)) (by positivity)) (by positivity)
  have hline : ‖∫ x, rot T s (vert b x)‖ ≤ A^4 * exp (P + s.im*b) * U := by
    unfold U
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((exp_int (by norm_num : (-1:ℝ) < 0)).const_mul _)
      (Eventually.of_forall fun x => ?_)
    have h := rot_bd ha ha' ht hs (z := vert b x) (d := d) (by rw [vr,hb])
    simpa only [vr,vi] using h
  rw [rot_int,strip_shift hrot,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (massT_pos T)]
  refine (mul_le_mul ((massT_bound ht).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp T)) hl.le))
    hline (norm_nonneg _) (by positivity)).trans ?_
  rw [he]
  have hp : P + -20001*|s.im| = d^2+4 + (rate*T - T) + -20001*|s.im| := by
    unfold P rate d
    ring
  rw [hp,exp_add,exp_add,exp_sub]
  calc
    _ = L*A^4*exp (d^2+4)*U * exp (rate*T) * exp (-20001*|s.im|) := by
      unfold L
      field_simp
    _ ≤ _ := by gcongr; linarith

lemma avg {μ : Measure ℝ} [SFinite μ] (g : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry g)) (A : ℝ → ℝ) (hA : Integrable A μ)
    (hi : ∀ y, WI (g y)) (hb : ∀ᵐ y ∂μ, W (g y) ≤ A y) :
    WI (fun x => ∫ y, g y x ∂μ) ∧ W (fun x => ∫ y, g y x ∂μ) ≤ ∫ y, A y ∂μ := by
  let G := fun y x => exp |x| * g y x
  have hG (y x) : ‖G y x‖ = exp |x| * |g y x| := by
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  have hGa : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume) := by
    exact (Continuous.mul (by fun_prop : Continuous fun p : ℝ × ℝ => exp |p.2|) hc).aestronglyMeasurable
  have hGi : Integrable (Function.uncurry G) (μ.prod volume) := by
    refine (integrable_prod_iff hGa).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (hi y).mono' ((by
        have hcy : Continuous (g y) := hc.comp (continuous_const.prodMk continuous_id')
        unfold G; fun_prop : Continuous (G y)).aestronglyMeasurable)
        (Eventually.of_forall fun x => (hG y x).le)
    · refine hA.mono' hGa.norm.integral_prod_right' ?_
      filter_upwards [hb] with y hy
      simp only [Function.uncurry,hG]
      change ‖W (g y)‖ ≤ A y
      rw [Real.norm_of_nonneg (W_nonneg (g y))]
      exact hy
  have hi' := hGi.integral_prod_right.norm
  have hn (x : ℝ) : ‖∫ y, G y x ∂μ‖ = exp |x| * |∫ y, g y x ∂μ| := by
    unfold G
    rw [integral_const_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  simp only [Function.uncurry,hn] at hi'
  refine ⟨hi',?_⟩
  have hni := hGi.norm.integral_prod_right
  refine (integral_mono hi' hni (fun x => ?_)).trans ?_
  · rw [← hn]
    exact norm_integral_le_integral_norm _
  · change (∫ x, ∫ y, ‖G y x‖ ∂μ) ≤ _
    rw [← integral_integral_swap (f := fun y x => ‖G y x‖) hGi.norm]
    refine integral_mono_ae hGi.integral_norm_prod_left hA ?_
    filter_upwards [hb] with y hy
    simpa only [Function.uncurry,hG,W] using hy

lemma wiScale {f : ℝ → ℝ} (hi : WI f) (a : ℝ) : WI (fun x => a*f x) := by
  simpa only [WI,abs_mul,mul_left_comm (exp _) |a|] using hi.const_mul |a|

lemma wiShift {f : ℝ → ℝ} (hc : Continuous f) (hi : WI f) (y : ℝ) :
    WI (fun x => f (x-y)) ∧ W (fun x => f (x-y)) ≤ exp |y| * W f := by
  have hm := (hi.comp_sub_right y).const_mul (exp |y|)
  have h (x : ℝ) : exp |x| * |f (x-y)| ≤ exp |y| * (exp |x-y| * |f (x-y)|) := by
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
      simpa [add_comm] using abs_add_le (x-y) y)) (abs_nonneg _)
  have hi' : WI (fun x => f (x-y)) := hm.mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact h x)
  refine ⟨hi',(integral_mono hi' hm h).trans (le_of_eq ?_)⟩
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => exp |x| * |f x|)]
  rfl

lemma wf {f : ℝ → ℝ} (hf : Valid f) : W f ≤ 1 ∧ W (iteratedDeriv 2 f) ≤ 1 := by
  have h := hf.2.2.2.2.1
  constructor <;> linarith [W_nonneg f,W_nonneg (iteratedDeriv 1 f), W_nonneg (iteratedDeriv 2 f)]

lemma good_f {f : ℝ → ℝ} (hf : Valid f) : Good f := by
  intro j
  refine ⟨hf.2.2.1 j,(hf.2.2.1 j).continuous_iteratedDeriv j le_rfl,?_⟩
  simpa only [show (1:ℝ)+1/4 = 5/4 by norm_num] using hf.2.2.2.1 j

def rem2 (f : ℝ → ℝ) (y x : ℝ) := f (x-y) - f x + y * iteratedDeriv 1 f x
def int2 (f : ℝ → ℝ) (y t x : ℝ) := (y^2 * (1-t)) * iteratedDeriv 2 f (x-y*t)

set_option maxHeartbeats 600000 in
lemma rem_eq {f : ℝ → ℝ} (hf : Valid f) (y x : ℝ) :
    rem2 f y x = ∫ t in Ioc (0:ℝ) 1, int2 f y t x := by
  let g := fun t => f (x-y*t) - y*(1-t)*iteratedDeriv 1 f (x-y*t)
  have hd (t : ℝ) : HasDerivAt g (int2 f y t x) t := by
    have h := ((hasDerivAt_id' t).const_mul y).const_sub x
    have h₁ := ((hf.2.2.1 1).differentiable (by simp) (x-y*t)).hasDerivAt.comp t h
    have h₂ := (((hf.2.2.1 2).differentiable_iteratedDeriv 1 (by norm_num)) (x-y*t)).hasDerivAt.comp t h
    have h₃ := (((hasDerivAt_id' t).const_sub 1).const_mul y).mul h₂
    convert h₁.sub h₃ using 1
    · rfl
    simp only [int2,iteratedDeriv_succ,iteratedDeriv_zero,Function.comp_apply]
    ring
  have hc := ((good_f hf) 2).2.1
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (Continuous.intervalIntegrable (by unfold int2; fun_prop) _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at ht
  rw [ht]
  simp [g,rem2]
  ring

lemma rem_bd {f : ℝ → ℝ} (hf : Valid f) (y : ℝ) :
    WI (rem2 f y) ∧ W (rem2 f y) ≤ y^2 * exp |y| := by
  have h₂ := ((good_f hf) 2).2.1
  have h (t : ℝ) := wiShift h₂ ((good_f hf).wi 2) (y*t)
  have hc : Continuous (Function.uncurry (int2 f y)) := by
    unfold Function.uncurry int2
    fun_prop
  rw [show rem2 f y = _ from funext (rem_eq hf y)]
  have hh := avg (μ := volume.restrict (Ioc 0 1)) (int2 f y) hc
    (fun _ => y^2 * exp |y|) (integrableOn_const (by simp)) (fun t => wiScale (h t).1 _) (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := (1:ℝ)))] with t ht
      have hn : 0 ≤ 1-t := sub_nonneg.mpr ht.2
      unfold int2
      rw [W_scale (mul_nonneg (sq_nonneg _) hn)]
      refine mul_le_mul (mul_le_of_le_one_right (sq_nonneg y) (by linarith [ht.1]))
        ((h t).2.trans ?_) (W_nonneg _) (sq_nonneg _)
      refine (mul_le_of_le_one_right (exp_pos _).le (wf hf).2).trans (exp_le_exp.mpr ?_)
      rw [abs_mul,abs_of_pos ht.1]
      exact mul_le_of_le_one_right (abs_nonneg y) ht.2)
  simpa using hh

lemma decay_bound {f : ℝ → ℝ} (hf : Decay f 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, |f x| ≤ A := by
  obtain ⟨A,ha,h⟩ := hf.2
  refine ⟨A,ha,fun x => (h x).trans (mul_le_of_le_one_right ha.le ?_)⟩
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))

lemma weighted_mul {g : ℝ → ℝ} (hg : Integrable g) {f : ℝ → ℝ} (hf : Continuous f)
    {A : ℝ} (hb : ∀ x, |f x| ≤ A) : Integrable fun y => g y * f y := by
  refine (hg.abs.mul_const A).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)

def app (f : ℝ → ℝ) (T x : ℝ) := ∫ y, moll T y * f (x-y)

lemma app_i {f : ℝ → ℝ} (hf : Valid f) (T x : ℝ) :
    Integrable fun y => moll T y * f (x-y) := by
  obtain ⟨A,_,h⟩ := decay_bound hf.decay
  have hc := hf.decay.1
  exact weighted_mul (moll_int T) (by fun_prop) (fun _ => h _)

lemma app_even {f : ℝ → ℝ} (hf : Valid f) (T x : ℝ) : app f T (-x) = app f T x := by
  unfold app
  rw [← integral_neg_eq_self (fun y => moll T y * f (-x-y))]
  simp only [moll_even,neg_sub_neg,← neg_sub x,hf.1]

lemma app_err {f : ℝ → ℝ} (hf : Valid f) {T : ℝ} (ht : 1 ≤ T) :
    WI (fun x => f x - app f T x) ∧ W (fun x => f x - app f T x) ≤ Bm/T^2 := by
  have hc := (moll_dec T).1
  have h₁ := ((good_f hf) 1).2.1
  have h₀ := hf.decay.1
  let g := fun y x => moll T y * rem2 f y x
  have hgc : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g rem2
    fun_prop
  obtain ⟨hi,hb⟩ := avg g hgc _ (moment ht).1 (fun y => wiScale (rem_bd hf y).1 _)
    (Eventually.of_forall fun y => by
      unfold g m2
      rw [W_scale (moll_nn T y)]
      exact mul_le_mul_of_nonneg_left (rem_bd hf y).2 (moll_nn _ _))
  have hlin : Integrable fun y => moll T y * y := by
    refine (WI_of_Decay (moll_dec T) (by norm_num)).mono' (Continuous.aestronglyMeasurable
      (by fun_prop)) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp |y|]) (abs_nonneg _)
  have hodd : (∫ y, moll T y*y) = 0 := by
    have he := integral_neg_eq_self (fun y => moll T y*y) volume
    simp only [moll_even,mul_neg,integral_neg] at he
    linarith
  have eq (x : ℝ) : (∫ y, g y x) = app f T x - f x := by
    simp only [g,rem2,mul_add,mul_sub,← mul_assoc]
    have hsub : Integrable fun y => moll T y * f (x-y) - moll T y * f x :=
      (app_i hf T x).sub ((moll_int T).mul_const _)
    rw [integral_add hsub (hlin.mul_const _),
      integral_sub (app_i hf T x) ((moll_int T).mul_const _),integral_mul_const,
      integral_mul_const,hodd,moll_mass,zero_mul,one_mul,add_zero]
    rfl
  simp only [WI,W,eq,abs_sub_comm (app f T _) (f _)] at hi hb
  exact ⟨hi,hb.trans (moment ht).2⟩

def back (p : ℂ → ℂ) (a x : ℝ) :=
  (∫ t : ℝ, Complex.exp (-(vert a t)*x)*p (vert a t)) / ((2*π:ℝ):ℂ)

lemma exnorm (z : ℂ) (x : ℝ) : ‖Complex.exp (-z*x)‖ = exp (-z.re*x) := by
  simp [Complex.norm_exp,Complex.mul_re]

lemma bkShift (p : ℂ → ℂ) {a b D : ℝ} (h : StripBd p a b D) (x : ℝ) :
    back p a x = back p b x := by
  let M := max |a| |b|
  have hM (t : ℝ) (ht : t ∈ [[a,b]]) : |t| ≤ M := abs_le.mpr
    (uIcc_subset_Icc (abs_le.mp (le_max_left _ _)) (abs_le.mp (le_max_right _ _)) ht)
  have hu : StripBd (fun z => Complex.exp (-z*x)*p z) a b (exp (M*|x|)*D) := by
    intro z hz
    refine ⟨AnalyticAt.mul (by fun_prop) (h z hz).1,?_⟩
    rw [norm_mul,exnorm,mul_assoc]
    refine mul_le_mul (exp_le_exp.mpr ?_) (h _ hz).2 (norm_nonneg _) (exp_pos _).le
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right (hM _ hz) (abs_nonneg _)
  unfold back
  rw [strip_shift hu]

lemma bkBd (p : ℂ → ℂ) {a b D : ℝ} (h : StripBd p a b D) {r : ℝ}
    (hr : r ∈ [[a,b]]) (x : ℝ) : ‖back p r x‖ ≤ D * E₀ * exp (-r*x) := by
  rw [back,norm_div]
  refine (div_le_self (norm_nonneg _) (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos two_pi_pos]; linarith [pi_gt_three])).trans ?_
  unfold E₀
  rw [← integral_const_mul,← integral_mul_const]
  refine norm_integral_le_of_norm_le (((exp_int (by norm_num : (-1:ℝ) < 0)).const_mul D).mul_const _)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul,exnorm,vr,mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa only [vi] using
    (h (vert r t) (by rw [vr]; exact hr)).2) (exp_pos _).le

lemma bkCont (p : ℂ → ℂ) (hi : Integrable fun t => p (vert 0 t)) :
    Continuous (back p 0) := by
  unfold back
  apply Continuous.div_const
  refine continuous_of_dominated (fun x => ?_) (fun x => Eventually.of_forall fun t => ?_)
    hi.norm (Eventually.of_forall fun t => by fun_prop)
  · exact (Continuous.aestronglyMeasurable
      (by unfold vert; fun_prop : Continuous fun t => Complex.exp (-vert 0 t*x))).mul
        hi.aestronglyMeasurable
  · rw [norm_mul,exnorm,vr]
    simp

set_option maxHeartbeats 1200000 in
lemma bk_inv {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hj : Integrable (fun t => lp f (vert 0 t))) (x : ℝ) : back (lp f) 0 x = (f x:ℂ) := by
  let g := fun x => (f x : ℂ)
  have hgi : Integrable g := hi.ofReal
  have hgc : Continuous g := by unfold g; fun_prop
  have he : 𝓕⁻ g = fun t => lp f (vert 0 (2*π*t)) := by
    funext t
    rw [Real.fourierInv_eq',lp_int]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    dsimp only
    rw [Real.inner_apply,smul_eq_mul]
    unfold vert g
    push_cast
    ring_nf
  have hgj : Integrable (𝓕 g) := by
    have hi' : Integrable (𝓕⁻ g) := by rw [he]; exact hj.comp_mul_left' two_pi_pos.ne'
    exact hi'.comp_neg.congr (Eventually.of_forall fun t => by
      dsimp only
      rw [fourierInv_eq_fourier_neg,neg_neg])
  have h := congrFun (hgc.fourier_fourierInv_eq hgi hgj) x
  rw [he,Real.fourier_eq'] at h
  let k := fun t : ℝ => Complex.exp (-(vert 0 t)*x)*lp f (vert 0 t)
  have heq : (∫ u : ℝ, k (2*π*u)) = g x := by
    rw [← h]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    dsimp only
    rw [Real.inner_apply,smul_eq_mul]
    unfold k vert
    push_cast
    ring_nf
  rw [Measure.integral_comp_mul_left k,abs_of_pos (inv_pos.mpr two_pi_pos),
    Complex.real_smul,Complex.ofReal_inv,mul_comm,← div_eq_mul_inv] at heq
  exact heq

lemma bk_conv {p : ℂ → ℂ} {a : ℝ} (hp : Integrable fun t => p (vert a t))
    {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable (fun y => exp (a*y)*|f y|))
    (x : ℝ) : back (fun z => lp f z * p z) a x =
      ∫ y : ℝ, (f y : ℂ) * back p a (x-y) := by
  let g := fun (y t : ℝ) => (f y:ℂ) * (Complex.exp (-vert a t * ↑(x-y)) * p (vert a t))
  have hn (y t) : ‖g y t‖ = (exp (a*y)*|f y|)* (exp (-a*x)*‖p (vert a t)‖) := by
    unfold g
    rw [norm_mul,norm_mul,exnorm,vr,Complex.norm_real,Real.norm_eq_abs,
      show -a*(x-y) = a*y + -a*x by ring,exp_add]
    ring
  have hi : Integrable (Function.uncurry g) (volume.prod volume) := by
    refine (hf.mul_prod (hp.norm.const_mul (exp (-a*x)))).mono' ?_ (Eventually.of_forall
      fun r => (hn _ _).le)
    have h₁ : Continuous fun r : ℝ × ℝ =>
        (f r.1:ℂ) * Complex.exp (-vert a r.2 * ↑(x-r.1)) := by unfold vert; fun_prop
    have h₂ : AEStronglyMeasurable (fun r : ℝ × ℝ => p (vert a r.2)) (volume.prod volume) :=
      hp.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h₃ := h₁.aestronglyMeasurable.mul h₂
    refine h₃.congr (Eventually.of_forall fun r => ?_)
    simp only [g,Function.uncurry,Pi.mul_apply,mul_assoc]
  have he (t : ℝ) : (∫ y : ℝ, g y t) = Complex.exp (-vert a t*x) *
      (lp f (vert a t) * p (vert a t)) := by
    rw [lp_int,← integral_mul_const,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [g]
    rw [Complex.ofReal_sub,show -vert a t * ((x:ℂ)-y) =
      -vert a t * x + vert a t*y by ring,Complex.exp_add]
    ring
  unfold back
  simp_rw [← he]
  rw [← integral_integral_swap hi,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [g]
  rw [integral_const_mul,mul_div_assoc]

lemma wi_a {f : ℝ → ℝ} (hc : Continuous f) (hf : WI f) {a : ℝ} (ha : |a| ≤ 1) :
    Integrable (fun y => exp (a*y)*|f y|) ∧ (∫ y, exp (a*y)*|f y|) ≤ W f := by
  have h (y) : exp (a*y)*|f y| ≤ exp |y| *|f y| := by
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans ?_)) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have hi : Integrable fun y => exp (a*y)*|f y| := hf.mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (by positivity)]; exact h y)
  exact ⟨hi,integral_mono hi hf h⟩

lemma sides : ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, 3/4 ≤ |z.re| → |z.re| ≤ 5/4 →
    lp K z ≠ 0 ∧ ‖(lp K z)⁻¹‖ ≤ A * exp (20000*|z.im|) := by
  obtain ⟨A,ha,h⟩ := Xbd
  have hh (z : ℂ) (h₁ : 3/4 ≤ z.re) (h₂ : z.re ≤ 5/4) :
      lp K z ≠ 0 ∧ ‖(lp K z)⁻¹‖ ≤ A * exp (20000*|z.im|) := by
    have hs : side (z+1/2) := by
      unfold side
      norm_num
      constructor <;> linarith
    refine ⟨nonzero_right (side_mem hs) (by linarith [hs.1]),(h _ hs).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ ha.le
    simp only [Complex.add_im,Complex.div_ofNat_im,Complex.one_im,zero_div,add_zero,exp_le_exp]
    linarith [abs_nonneg z.im]
  refine ⟨A,ha,fun z h₁ h₂ => ?_⟩
  rcases le_total 0 z.re with hz|hz
  · rw [abs_of_nonneg hz] at h₁ h₂
    exact hh z h₁ h₂
  · rw [abs_of_nonpos hz] at h₁ h₂
    simpa only [lp_eq evenK,Complex.neg_im,abs_neg] using
      hh (-z) (by simpa only [Complex.neg_re]) (by simpa only [Complex.neg_re])

def prodM (T : ℝ) (q : ℂ → ℂ) (z : ℂ) := lp (moll T) z * q z
def invX (z : ℂ) := (lp K z)⁻¹

lemma product_bd {T D : ℝ} {q : ℂ → ℂ} {z : ℂ} (hz : |z.re| < 2)
    (ha : AnalyticAt ℂ q z)
    (hm : ‖lp (moll T) z‖ ≤ D * exp (-20001*|z.im|))
    {A : ℝ} (hD : 0 ≤ D) (hq : ‖q z‖ ≤ A*exp (20000*|z.im|)) :
    AnalyticAt ℂ (prodM T q) z ∧ ‖prodM T q z‖ ≤ A*D * exp (-1*|z.im|) := by
  refine ⟨(lp_an (moll_dec T) (z := z) hz).mul ha,?_⟩
  rw [prodM,norm_mul]
  refine (mul_le_mul hm hq (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm,← exp_add,mul_comm D]
  ring_nf

def middle (T : ℝ) (q : ℂ → ℂ) (D : ℝ) :=
  ∀ a : ℝ, |a| ≤ 37/32 → StripBd (prodM T q) 0 a D

lemma mid_bd {f : ℝ → ℝ} (hf : Valid f) {q : ℂ → ℂ} (hq : QuotOK f q)
    {T : ℝ} (ht : 1 ≤ T) : ∃ D, 0 < D ∧ middle T q D := by
  obtain ⟨A,ha,h⟩ := qbd hf hq
  obtain ⟨B,hb,hB⟩ := m_decay
  refine ⟨_,mul_pos ha (mul_pos hb (exp_pos (rate*T))),fun a h₁ z hz => ?_⟩
  have hr : |z.re| ≤ 37/32 := abs_le.mpr
    (uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-(37/32)) (37/32) by norm_num) (abs_le.mp h₁) hz)
  exact product_bd (by linarith) (hq z (by linarith)).1 (hB T ht z (by linarith))
    (by positivity) (h z hr)

lemma end_bd : ∃ D, 0 < D ∧ ∀ T : ℝ, 1 ≤ T → ∀ a : ℝ, |a| = 1 →
    ∀ r : ℝ, |r-a| ≤ 1/8 → StripBd (prodM T invX) a r (D * exp (rate*T)) := by
  obtain ⟨A,ha,h⟩ := sides
  obtain ⟨B,hb,hB⟩ := m_decay
  refine ⟨A*B,by positivity,fun T ht a ha' r hr z hz => ?_⟩
  have hu : |z.re-a| ≤ 1/8 := (abs_sub_left_of_mem_uIcc hz).trans hr
  have h₁ : 3/4 ≤ |z.re| := by
    have hs := abs_add_le (a-z.re) z.re
    rw [sub_add_cancel,abs_sub_comm] at hs
    linarith
  have h₂ : |z.re| ≤ 5/4 := by
    have hs := abs_add_le (z.re-a) a
    rw [sub_add_cancel] at hs
    linarith
  rw [mul_assoc A B]
  exact product_bd (by linarith) ((lp_an decayK (show |z.re| < 2 by linarith)).inv
    (h z h₁ h₂).1) (hB T ht z (by linarith)) (by positivity) (h z h₁ h₂).2

lemma bkEdge {T a D : ℝ} (h : ∀ r : ℝ, |r-a| ≤ 1/8 →
    StripBd (prodM T invX) a r D) (x : ℝ) :
    ‖back (prodM T invX) a x‖ ≤ D * E₀ * exp (-(1/8)*|x|) * exp (-a*x) := by
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, |r-a| ≤ 1/8 ∧ -r*x = -(1/8)*|x| + -a*x := by
    rcases le_total 0 x with hx|hx
    · exact ⟨a+1/8,by norm_num,by rw [abs_of_nonneg hx]; ring⟩
    · exact ⟨a-1/8,by rw [sub_right_comm]; norm_num,by rw [abs_of_nonpos hx]; ring⟩
  rw [bkShift _ (h r hr),mul_assoc (D*E₀),← exp_add,← he]
  exact bkBd _ (h r hr) right_mem_uIcc x

def hh (T : ℝ) (q : ℂ → ℂ) (x : ℝ) := (back (prodM T q) 0 x).re
def E₁ := ∫ t : ℝ, exp (-(1/8)*|t|)

lemma E₀_nn : 0 ≤ E₀ := integral_nonneg fun _ => (exp_pos _).le
lemma E₁_nn : 0 ≤ E₁ := integral_nonneg fun _ => (exp_pos _).le

set_option maxHeartbeats 950000 in
lemma bkTransfer {T D a B : ℝ} {f : ℝ → ℝ} (hf : Valid f) {q : ℂ → ℂ}
    (hq : QuotOK f q) (hm : middle T q B) (ha : |a| = 1)
    (he : ∀ r : ℝ, |r-a| ≤ 1/8 → StripBd (prodM T invX) a r D)
    (x : ℝ) : back (prodM T q) 0 x = ∫ y : ℝ, (f y:ℂ) * back (prodM T invX) a (x-y) := by
  have hia := strip_int (he a (by norm_num)) left_mem_uIcc
  rw [bkShift _ (hm a (by rw [ha]; norm_num)),← bk_conv (p := prodM T invX) (a := a) hia hf.decay.1
    (wi_a hf.decay.1 (WI_of_Decay hf.decay le_rfl) ha.le).1]
  unfold back
  apply congrArg (fun u : ℂ => u / ((2*π:ℝ):ℂ))
  apply integral_congr_ae
  filter_upwards with t
  let z := vert a t
  have hz : |z.re| = 1 := by rw [show z = vert a t from rfl,vr,ha]
  obtain ⟨_,_,hx⟩ := sides
  have hn := (hx z (by linarith) (by linarith)).1
  change Complex.exp (-z*x) * (lp (moll T) z * q z) =
    Complex.exp (-z*x) * (lp f z * (lp (moll T) z * (lp K z)⁻¹))
  rw [(hq z (by linarith)).2]
  field_simp

set_option maxHeartbeats 1400000 in
lemma line_cost {T D a B : ℝ} {f : ℝ → ℝ} (hf : Valid f) {q : ℂ → ℂ}
    (hq : QuotOK f q) (hm : middle T q B) (ha : |a| = 1) (hd : 0 < D)
    (he : ∀ r : ℝ, |r-a| ≤ 1/8 → StripBd (prodM T invX) a r D) :
    (∫ x : ℝ, exp (a*x) * |hh T q x|) ≤ D * E₀ * E₁ := by
  let F := fun y => exp (a*y) * |f y|
  let G := fun x => D*E₀ * exp (-(1/8)*|x|)
  let P := fun x y => F y * G (x-y)
  obtain ⟨hi,hb⟩ := wi_a hf.decay.1 (WI_of_Decay hf.decay le_rfl) ha.le
  have hiG : Integrable G := (exp_int (by norm_num : -(1/8:ℝ) < 0)).const_mul _
  have hn (x : ℝ) : 0 ≤ G x := mul_nonneg (mul_nonneg hd.le E₀_nn) (exp_pos _).le
  have hP : Integrable (Function.uncurry P) (volume.prod volume) := by
    have hc := hf.decay.1
    have hpc : Continuous (fun p : ℝ × ℝ => P p.2 p.1) := by unfold P F G; fun_prop
    refine Integrable.swap (f := fun p : ℝ × ℝ => P p.2 p.1) (μ := volume) (ν := volume) ?_
    refine (integrable_prod_iff hpc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun y => (hiG.comp_sub_right y).const_mul (F y)), ?_⟩
    have eq (y) : (∫ x, ‖P x y‖) = ‖F y‖ * ∫ x, ‖G x‖ := by
      simp only [P,norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x => ‖G x‖)]
    exact (hi.norm.mul_const (∫ x, ‖G x‖)).congr (Eventually.of_forall fun y => (eq y).symm)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (exp_pos (a*x)).le (abs_nonneg (hh T q x))) hP.integral_prod_left ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    change exp (a*x) * |hh T q x| ≤ ∫ y, P x y
    unfold hh
    rw [bkTransfer hf hq hm ha he]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (exp_pos _).le).trans ?_
    rw [← Real.norm_of_nonneg (exp_pos (a*x)).le,← Complex.norm_real,← norm_mul,
      ← integral_const_mul]
    have hp : Integrable (P x) :=
      weighted_mul hi (f := fun y => G (x-y)) (by unfold G; fun_prop)
        (A := D*E₀) (fun y => by
          rw [abs_of_nonneg (hn _)]
          exact mul_le_of_le_one_right (mul_nonneg hd.le E₀_nn)
            (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))))
    refine norm_integral_le_of_norm_le hp (Eventually.of_forall fun y => ?_)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bkEdge he (x-y)) (abs_nonneg _))
      (exp_pos _).le).trans (le_of_eq ?_)
    unfold P F G
    rw [show a*y = a*x + -a*(x-y) by ring,exp_add]
    ring
  · change (∫ x, ∫ y, P x y) ≤ _
    rw [integral_integral_swap hP]
    have hpi (y) : (∫ x, P x y) = F y * (D * E₀ * E₁) := by
      unfold P
      rw [integral_const_mul,integral_sub_right_eq_self G]
      unfold G E₁
      rw [integral_const_mul]
    simp_rw [hpi]
    rw [integral_mul_const]
    exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hd.le E₀_nn) E₁_nn)
      (hb.trans (wf hf).1)

lemma h_cont {T D : ℝ} {q : ℂ → ℂ} (hm : middle T q D) :
    Continuous (hh T q) :=
  Complex.continuous_re.comp (bkCont _ (strip_int (hm 0 (by norm_num)) left_mem_uIcc))

lemma h_bd {T D : ℝ} {q : ℂ → ℂ} (hm : middle T q D) (x : ℝ) :
    |hh T q x| ≤ D*E₀ * exp (-(37/32)*|x|) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rcases le_total 0 x with hx|hx
  · have h := hm (37/32) (by norm_num)
    rw [bkShift _ h,abs_of_nonneg hx]
    exact bkBd _ h right_mem_uIcc x
  · have h := hm (-(37/32)) (by norm_num)
    rw [bkShift _ h,abs_of_nonpos hx]
    simpa only [neg_neg,neg_mul_neg] using bkBd _ h right_mem_uIcc x

lemma h_int {T D : ℝ} {q : ℂ → ℂ} (hm : middle T q D) :
    Integrable (hh T q) :=
  ((exp_int (by norm_num : -(37/32:ℝ) < 0)).const_mul _).mono'
    (h_cont hm).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact h_bd hm x)

lemma h_wi {T D : ℝ} {q : ℂ → ℂ} (hm : middle T q D) : WI (hh T q) := by
  have hc := h_cont hm
  refine ((exp_int (by norm_num : -(5/32:ℝ) < 0)).const_mul (D*E₀)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h_bd hm x) (exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_left_comm,← exp_add]
  ring_nf

lemma dense_half {T D : ℝ} {q : ℂ → ℂ} (hd : 0 < D) (hm : middle T q D) :
    dens (fun x => 1/2 * hh T q x) := by
  have hc := h_cont hm
  have hi := (h_int hm).const_mul (1/2:ℝ)
  refine ⟨continuous_const.mul hc,hi,wiScale (h_wi hm) _,?_,fun x => ?_⟩
  · have hp := E₀_nn
    refine ((exp_int (by norm_num : -(1/64:ℝ) < 0)).const_mul (1/2*(D*E₀)*64)).mono'
      (Continuous.aestronglyMeasurable (by unfold weight; fun_prop)) (Eventually.of_forall fun t => ?_)
    unfold weight
    rw [Real.norm_of_nonneg (by positivity),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have ht : |t| ≤ 64 * exp (1/64*|t|) := by linarith [add_one_le_exp (1/64*|t|)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h_bd hm t) (by norm_num : (0:ℝ) ≤ 1/2))
      (exp_pos _).le) ht (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc (1/2:ℝ) (D*E₀),mul_assoc (1/2:ℝ) _ (exp _),mul_assoc (D*E₀),← exp_add]
    rw [mul_mul_mul_comm _ _ _ (exp (1/64*|t|)),mul_assoc _ (exp _) (exp _),← exp_add]
    ring_nf
  · obtain ⟨_,_,h⟩ := decay_bound K_good.D
    have hk := decayK.1
    exact weighted_mul hi (by fun_prop) (fun t => h _)

lemma h_cost {T D B : ℝ} {f : ℝ → ℝ} (hf : Valid f) {q : ℂ → ℂ}
    (hq : QuotOK f q) (hm : middle T q B) (hd : 0 < D)
    (he : ∀ a : ℝ, |a| = 1 → ∀ r : ℝ, |r-a| ≤ 1/8 → StripBd (prodM T invX) a r D) :
    W (hh T q) ≤ 2 * (D*E₀*E₁) := by
  have hp := (wi_a (h_cont hm) (h_wi hm) (a := 1) (by norm_num)).1
  have hn := (wi_a (h_cont hm) (h_wi hm) (a := -1) (by norm_num)).1
  rw [two_mul]
  refine le_trans ?_ (add_le_add (line_cost hf hq hm (a := 1) (by norm_num) hd (he _ (by norm_num)))
    (line_cost hf hq hm (a := -1) (by norm_num) hd (he _ (by norm_num))))
  rw [← integral_add hp hn]
  refine integral_mono (h_wi hm) (hp.add hn) (fun x => ?_)
  simp only [one_mul,neg_mul]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonpos hx]
    exact le_add_of_nonneg_left (by positivity)

lemma M_int {T : ℝ} (ht : 1 ≤ T) : Integrable (fun t => lp (moll T) (vert 0 t)) := by
  obtain ⟨D,hd,h⟩ := m_decay
  have hstrip : StripBd (lp (moll T)) 0 0 (D * exp (rate*T)) := by
    intro z hz
    have h0 : z.re = 0 := by simpa using hz
    refine ⟨lp_an (moll_dec T) (by rw [h0]; norm_num),(h T ht z (by rw [h0]; norm_num)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) (by positivity)
  exact strip_int hstrip left_mem_uIcc

lemma app_back {T : ℝ} (ht : 1 ≤ T) {f : ℝ → ℝ} (hf : Valid f) (x : ℝ) :
    back (fun z => lp f z * lp (moll T) z) 0 x = (app f T x:ℂ) := by
  rw [bk_conv (M_int ht) hf.decay.1
    (wi_a hf.decay.1 (WI_of_Decay hf.decay le_rfl) (by norm_num : |(0:ℝ)| ≤ 1)).1]
  unfold app
  rw [← integral_sub_left_eq_self (fun y => moll T y * f (x-y)) volume x,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [bk_inv (moll_dec T).1 (moll_int T) (M_int ht),sub_sub_cancel,Complex.ofReal_mul,mul_comm]

set_option maxHeartbeats 600000 in
lemma K_back {T D : ℝ} (ht : 1 ≤ T) {f : ℝ → ℝ} (hf : Valid f)
    {q : ℂ → ℂ} (hq : QuotOK f q) (hm : middle T q D) (x : ℝ) :
    (∫ t, hh T q t * K (x-t)) = app f T x := by
  have hm' := hm 0 (by norm_num)
  have hk := (wi_a decayK.1 (WI_of_Decay decayK (by norm_num)) (by norm_num : |(0:ℝ)| ≤ 1)).1
  let g := fun y : ℝ => (K y:ℂ)*back (prodM T q) 0 (x-y)
  have h : (∫ y, g y) = (app f T x:ℂ) := by
    unfold g
    rw [← bk_conv (strip_int hm' left_mem_uIcc) decayK.1 hk,← app_back ht hf x]
    unfold back
    apply congrArg (fun u : ℂ => u / ((2*π:ℝ):ℂ))
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [prodM]
    rw [(hq (vert 0 t) (by norm_num)).2]
    ring
  have hi : Integrable g := by
    have hkc := decayK.1
    have hc := bkCont _ (strip_int hm' left_mem_uIcc)
    have hi' : Integrable (fun y => |K y|) := by simpa using hk
    refine (hi'.mul_const (D*E₀)).mono' (Continuous.aestronglyMeasurable (by unfold g; fun_prop))
      (Eventually.of_forall fun y => ?_)
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa using bkBd _ hm' left_mem_uIcc (x-y)) (abs_nonneg _)
  rw [← integral_sub_left_eq_self (fun t => hh T q t * K (x-t)) volume x]
  have hr : (∫ y, (g y).re) = app f T x :=
    (integral_re (𝕜 := ℂ) hi).trans (by rw [h]; rfl)
  refine Eq.trans ?_ hr
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [g,hh,Complex.mul_re,mul_comm]

lemma folded {w : ℝ → ℝ} (hw : dens w) (x : ℝ) :
    foldSum (smooth w) x = (∫ t, w t * K (x-t)) + ∫ t, w t * K (-x-t) := by
  have hi (u : ℝ) : Integrable (fun t => w t * K (u-t)) := by
    obtain ⟨A,_,h⟩ := decay_bound K_good.D
    have hc := decayK.1
    exact weighted_mul hw.2.1 (by fun_prop) (fun _ => h _)
  unfold foldSum smooth
  rw [← integral_add (hw.2.2.2.2 x) (hw.2.2.2.2 (-x)),← integral_add (hi x) (hi (-x))]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht,show x - -t = -(-x-t) by ring,show -x - -t = -(x-t) by ring,
      evenK,evenK,add_comm]

lemma match_app {T D : ℝ} (ht : 1 ≤ T) {f : ℝ → ℝ} (hf : Valid f)
    {q : ℂ → ℂ} (hq : QuotOK f q) (hd : 0 < D) (hm : middle T q D) :
    foldSum (smooth (fun x => 1/2 * hh T q x)) = app f T := by
  funext x
  rw [folded (dense_half hd hm)]
  simp only [mul_assoc,integral_const_mul,K_back ht hf hq hm,app_even hf]
  ring

set_option maxHeartbeats 750000 in
lemma synthesis :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ContinuousSynthesis C ε := by
  obtain ⟨D,hd,he⟩ := end_bd
  let R := 4*|Bm|+2
  let A := 2*(D*E₀*E₁)
  have hr : 1 ≤ R := by unfold R; linarith [abs_nonneg Bm]
  have ha : 0 ≤ A := by
    have h₀ := E₀_nn
    have h₁ := E₁_nn
    unfold A
    positivity
  have hp : 0 < rate := by unfold rate; norm_num
  refine ⟨(A+rate)*R,1, mul_pos (by positivity) (by linarith),zero_lt_one,
    fun ε hε hε' => ?_⟩
  let T := R / sqrt ε
  have hs := sqrt_pos.mpr hε
  have hs' := sq_sqrt hε.le
  have ht : 1 ≤ T := (one_le_div hs).mpr (by nlinarith)
  have ht' : 0 < T := by linarith
  have herr : Bm / T^2 ≤ ε/4 := by
    have hB : 4*Bm ≤ R^2 := by
      have hR : 4*Bm ≤ R := by unfold R; linarith [le_abs_self Bm]
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    unfold T
    rw [div_pow,hs']
    field_simp
    linarith
  have hcost : 2 * (D * exp (rate*T) * E₀ * E₁) ≤ exp ((A+rate)*R/sqrt ε) := by
    have h : A ≤ exp (A*T) := by nlinarith [add_one_le_exp (A*T)]
    rw [show (A+rate)*R/sqrt ε = A*T + rate*T by unfold T; ring,exp_add]
    calc
      _ = A*exp (rate*T) := by unfold A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (exp_pos _).le
  intro f hf h
  obtain ⟨H,hH,hq⟩ := h
  let q := fun z : ℂ => H (z+1/2)
  have ho : QuotOK f q := by
    intro z hz
    have hv : z+1/2 ∈ V := by simpa [V,U] using hz
    refine ⟨?_,hq _ hv⟩
    exact AnalyticAt.comp (f := fun w : ℂ => w+1/2) (g := H) (hH _ hv) (by fun_prop)
  obtain ⟨B,hb,hm⟩ := mid_bd hf ho ht
  refine ⟨_,dense_half hb hm,?_,?_⟩
  · rw [W_scale (by norm_num : (0:ℝ) ≤ 1/2),← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    exact (h_cost hf ho hm (mul_pos hd (exp_pos _)) (he T ht)).trans hcost
  · rw [match_app ht hf ho hb hm]
    exact ⟨fun x => integral_nonneg (fun y => mul_nonneg (moll_nn _ _) (hf.2.1 _)),
      (app_err hf ht).1,(app_err hf ht).2.trans herr⟩

end BK02

theorem Conjectures.TriangleLogSaving.Bk02 : (open scoped Classical in
open MeasureTheory in
let φ := fun x : ℝ => ∑' n : ℕ,
 let u := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x)
 (4*u^2 - 6*u) * Real.exp (x/2-u)
let J := fun (f : ℝ → ℝ) (s : ℂ) (k : ℕ) =>
 ∫ x : ℝ, (x:ℂ)^k * Complex.exp (s*x) * f x
let even := fun f : ℝ → ℝ => ∀ x : ℝ, f (-x) = f x
let W := fun f : ℝ → ℝ => ∫ x : ℝ, Real.exp |x| * |f x|
let valid := fun f : ℝ → ℝ =>
 even f ∧ (∀ x, 0 ≤ f x) ∧ (∀ j : ℕ, ContDiff ℝ j f) ∧
 (∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ,
    |iteratedDeriv j f x| ≤ B * Real.exp (-(5/4:ℝ)*|x|)) ∧
 W f + W (iteratedDeriv 1 f) + W (iteratedDeriv 2 f) ≤ 1 ∧
 ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
    ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f (s-1/2) j = 0
let cost := fun (n : ℕ) (a t : Fin n → ℝ) =>
 ∑ k, |a k| * Real.exp |t k|
let fits := fun (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (a t : Fin n → ℝ) =>
 let g := fun x : ℝ => ∑ k, a k * φ (x-t k)
 0 < n ∧ even g ∧ (∀ x, 0 ≤ g x) ∧ W (fun x => f x - g x) ≤ ε
∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
 (∀ f, valid f → ∃ n a t, fits f ε n a t ∧
   cost n a t ≤ Real.exp (C / Real.sqrt ε)) ∧
 (∃ f, valid f ∧ ∀ n a t, fits f ε n a t →
   Real.exp (c / Real.sqrt ε) ≤ cost n a t)) := by
  have hs := BK02.synthesis
  exact Conjectures.TriangleLogSaving.Bk02_of_continuous_synthesis hs
