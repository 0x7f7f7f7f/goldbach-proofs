import Conjectures.TriangleLogSaving.Zk03.Window
import Conjectures.TriangleLogSaving.Zk03.Tools

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace QuartZ


lemma lowerPoint (x : ℝ) : x^2 ≤ 8 * (Real.cosh (x/2)-1) := by
  have h : |x|/4 ≤ Real.sinh (|x|/4) := Real.self_le_sinh_iff.mpr (by positivity)
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ |x|/4) h 2
  have h3 := Real.cosh_two_mul (|x|/4)
  rw [show 2*(|x|/4) = |x/2| by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; ring,
      Real.cosh_abs] at h3
  rw [div_pow, sq_abs] at h2
  linarith [Real.sinh_sq (|x|/4)]

def cf (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, Real.cos (t*x)*f x

lemma cfInt {f : ℝ → ℝ} (hp : prob f) (t : ℝ) : Integrable (fun x => Real.cos (t*x)*f x) := by
  refine hp.2.1.mono' ((by fun_prop : Continuous (fun x => Real.cos (t*x))).aestronglyMeasurable.mul
    hp.2.1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.1 x)]
  exact mul_le_of_le_one_left (hp.1 x) (Real.abs_cos_le_one _)

private lemma lowInt {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (a : ℝ) (hle : ∀ x, f x - a*(g x - f x) ≤ h x) :
    (∫ x, f x) - a*((∫ x, g x) - (∫ x, f x)) ≤ ∫ x, h x := by
  have he : Integrable (fun x => g x - f x) := hg.sub hf
  have ha : Integrable (fun x => a * (g x - f x)) := he.const_mul a
  rw [← integral_sub hg hf, ← integral_const_mul, ← integral_sub hf ha]
  exact integral_mono (hf.sub ha) hh hle

private lemma lowCos (t x v : ℝ) (hv : 0 ≤ v) :
    v - 4*t^2*(Real.cosh (x/2)*v - v) ≤ Real.cos (t*x)*v := by
  have h : 1 - 4*t^2*(Real.cosh (x/2)-1) ≤ Real.cos (t*x) := by
    linarith only [(Real.one_sub_sq_div_two_le_cos : 1 - (t*x)^2/2 ≤ Real.cos (t*x)),
      mul_le_mul_of_nonneg_left (lowerPoint x) (sq_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_right h hv]

lemma cfLow {T : ℝ} {f : ℝ → ℝ} (hf : Tail T f) (t : ℝ) :
    1 - 4*t^2*(cost f - 1) ≤ cf f t := by
  have hp := hf.2.1
  have h := lowInt hp.2.1 (nCostInt hf.1) (cfInt hp t) (4*t^2) (fun x => lowCos t x (f x) (hp.1 x))
  rw [hp.2.2] at h
  exact h

private lemma realTol {u x : ℝ} (h : |u| ≤ |x|/2) :
    |Real.exp u - 1| ≤ 2*(Real.cosh (x/2)-1) + |x|/2 := by
  have h1 := Real.add_one_le_exp u
  have h2 := Real.add_one_le_exp (-(|x|/2))
  have h3 := Real.exp_le_exp.mpr ((le_abs_self u).trans h)
  have h4 := Real.one_le_cosh (x/2)
  have h5 := Real.cosh_eq (|x/2|)
  rw [Real.cosh_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h5
  rw [abs_le] at h ⊢
  constructor <;> linarith

private lemma pointDiff {s : ℂ} (hs : zero s) {t : ℝ} (h : |t - s.im| ≤ 100)
    {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    |Real.cos (t*x) - (Complex.exp ((s-1/2)*x)).re| ≤
      δ + (2+81608/δ)*(Real.cosh (x/2)-1) := by
  have he : |(s.re - 1/2)*x| ≤ |x|/2 := by
    rw [abs_mul]
    have he' : |s.re - 1/2| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2.1]
    linarith [mul_le_mul_of_nonneg_right he' (abs_nonneg x)]
  have ha := mul_le_mul_of_nonneg_right h (abs_nonneg x)
  have hc := Real.abs_cos_sub_cos_le (t*x) (s.im*x)
  rw [← sub_mul,abs_mul] at hc
  have hb : 101*|x| ≤ δ + (81608/δ) * (Real.cosh (x/2)-1) := by
    field_simp
    nlinarith [lowerPoint x, sq_nonneg (δ-101*|x|), sq_abs x]
  rw [Complex.exp_re, show ((s-1/2)*x).im = s.im*x by simp,
      show ((s-1/2)*x).re = (s.re-1/2)*x by simp]
  refine (abs_sub_le _ (Real.cos (s.im*x)) _).trans ?_
  rw [show Real.cos (s.im*x) - Real.exp ((s.re-1/2)*x)*Real.cos (s.im*x) =
    -(Real.exp ((s.re-1/2)*x)-1)*Real.cos (s.im*x) by ring, abs_mul, abs_neg]
  linarith only [hc, ha, abs_nonneg x, hb, realTol he, mul_le_of_le_one_right
    (abs_nonneg (Real.exp ((s.re-1/2)*x)-1)) (Real.abs_cos_le_one (s.im*x))]

private lemma tolInt {f g h r : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) (hr : Integrable r) (a b : ℝ)
    (hle : ∀ x, |h x - r x| ≤ a*f x + b*(g x - f x)) :
    |(∫ x, h x) - (∫ x, r x)| ≤ a*(∫ x, f x) + b*((∫ x, g x) - (∫ x, f x)) := by
  have he : Integrable (fun x => g x - f x) := hg.sub hf
  have hb : Integrable (fun x => b * (g x - f x)) := he.const_mul b
  have ha : Integrable (fun x => a * f x) := hf.const_mul a
  have hh' : Integrable (fun x => h x - r x) := hh.sub hr
  rw [← integral_sub hh hr, ← integral_sub hg hf, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ha hb]
  exact abs_integral_le_integral_abs.trans (integral_mono hh'.abs (ha.add hb) hle)

private lemma nearTol {s : ℂ} {T : ℝ} {f : ℝ → ℝ} (hf : Tail T f) (hs : zero s)
    (hk : kills f s) (t : ℝ) (h : |t - s.im| ≤ 100) (δ : ℝ) (hd : 0 < δ) :
    |cf f t| ≤ δ + (2+81608/δ)*(cost f - 1) := by
  have hp := hf.2.1
  have hm := nMomInt (nSlow (by norm_num) hf.1) hs 0
  have hr : Integrable (fun x => (nMom f s 0 x).re) := hm.re
  have he : (∫ x, (nMom f s 0 x).re) = 0 := by
    have hz : (∫ x, nMom f s 0 x) = 0 := hk.2 0 hk.1
    have hx := integral_re hm
    rw [hz] at hx
    exact hx.trans (by simp)
  have hle := tolInt hp.2.1 (nCostInt hf.1) (cfInt hp t) hr δ (2+81608/δ)
  have haux : ∀ x, |Real.cos (t*x)*f x - (nMom f s 0 x).re| ≤
      δ*f x+(2+81608/δ)*(Real.cosh (x/2)*f x - f x) := by
    intro x
    rw [nMom, pow_zero, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, ← sub_mul, abs_mul, abs_of_nonneg (hp.1 x)]
    exact (mul_le_mul_of_nonneg_right (pointDiff hs h hd x) (hp.1 x)).trans_eq (by ring)
  specialize hle haux
  rw [hp.2.2,he,sub_zero,mul_one] at hle
  exact hle

lemma high : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → ℝ,
    Tail T f → Y T f ≤ π^2 → ∀ t : ℝ, T ≤ t → |cf f t| ≤ ε := by
  intro ε hε
  let a := 2+81608/(ε/2)
  have hδ : 0 < ε/2 := by positivity
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [eventually_ge_atTop (100:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 100), eventually_ge_atTop (a*π^2/(ε/2))] with T hT hl hq
  intro f hf hb t ht
  obtain ⟨s,hs,hst,hsi⟩ := window t (by linarith)
    (hl.trans (Real.log_le_log (by linarith) ht))
  have hk := hf.2.2.2 s hs ((ht.trans_lt hst).trans_le (le_abs_self _))
  refine (nearTol hf hs hk t (abs_le.mpr ⟨by linarith, by linarith⟩) _ hδ).trans ?_
  have hbound : a*(cost f - 1) ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < T^2 by positivity)
    change T^2*(cost f-1) ≤ π^2 at hb
    linarith only [mul_le_mul_of_nonneg_left hb ha.le,(div_le_iff₀ hδ).mp hq,
       mul_le_mul_of_nonneg_right (show T ≤ T^2 by nlinarith) hδ.le]
  change ε/2+a*(cost f - 1) ≤ ε
  linarith

end QuartZ
