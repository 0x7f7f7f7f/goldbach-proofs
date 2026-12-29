import Conjectures.TriangleLogSaving.Zn06.Flux
import Conjectures.TriangleLogSaving.Zn06.Low

/- Put T=u^n. Smooth compact transforms at distance comparable with u
   are then negligible against any fixed power of T. -/
noncomputable section
open MeasureTheory Filter ZE
open scoped Topology ContDiff Real
namespace OneSide

lemma Box.remote {R δ : ℝ} {f : ℝ → ℝ} (h : Box f R) (hd : ContDiff ℝ ∞ f)
    (hδ : 0 < δ) (m k : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ z : ℂ, δ*u ≤ ‖z‖ →
      ‖lap f z‖ * ‖z‖^k * u^m ≤ Real.exp (|z.re| * R) := by
  obtain ⟨D,hD,hb⟩ := h.rapid hd (k+(m+1))
  filter_upwards [eventually_ge_atTop (D/δ^(m+1)),eventually_ge_atTop (1:ℝ)] with u hu hu' z hz
  have hp : 0 < u := by linarith
  have hD' : 0 < D := by linarith
  have hh : D*u^m ≤ ‖z‖^(m+1) := calc
    _ ≤ u*δ^(m+1) * u^m := by gcongr; exact (div_le_iff₀ (by positivity)).mp hu
    _ = (δ*u)^(m+1) := by rw [mul_pow,pow_succ u]; ring
    _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_left _ hD'
  rw [← mul_assoc,mul_comm D,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (by simpa only [pow_add,mul_assoc] using hb z)

lemma eventually_exp {b : ℝ} (hb : 0 < b) (m : ℕ) (D : ℝ) :
    ∀ᶠ t : ℝ in atTop, D * t^m * Real.exp (-b*t) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) b hb).const_mul D
  simp only [mul_zero,Real.rpow_natCast,← mul_assoc] at h
  exact h.eventually (ge_mem_nhds zero_lt_one)

lemma cnorm (z : ℂ) : ‖z‖ ≤ |z.re|+|z.im| := by
  conv_lhs => rw [← Complex.re_add_im z]
  simpa using norm_add_le (z.re:ℂ) (z.im*Complex.I)

private lemma exp_spec (q : ℝ) {a : ℝ} (ha : 3 ≤ a) (z : ℂ) (hz : |z.re| ≤ 2) :
    Real.exp (|((z-center q)/a).re| * 1) ≤ 3 := by
  have ht : |((z-center q)/a).re| ≤ 1 := by
    simp only [Complex.div_ofReal_re,Complex.sub_re,center,point]
    simp
    rw [abs_div,abs_of_pos (by linarith : 0 < a), div_le_one (by linarith),abs_le]
    constructor <;> linarith [abs_le.mp hz]
  have hh := Real.abs_exp_sub_one_le (x := |((z-center q)/a).re|) (by simpa using ht)
  rw [mul_one]
  rw [abs_abs] at hh
  linarith [(abs_le.mp hh).2]

lemma spec_bd {a : ℝ} (ha : 3 ≤ a) (q : ℝ) (z : ℂ) (hz : |z.re| ≤ 2) :
    ‖spec a q z‖ ≤ 6 := by
  have hB : (∫ x, |cut x|) ≤ 2 := by
    have hh := (box_l1 cut.continuous cut_box.supp zero_le_one
      (D := 1) (fun x _ => by rw [Real.norm_eq_abs,abs_of_nonneg cut.nonneg]; exact cut.le_one)).2
    simpa using hh
  rw [spec,norm_div,norm_mul,Complex.norm_of_nonneg (by linarith : 0 ≤ a),
    Complex.norm_of_nonneg ang_pos.le]
  apply div_le_of_le_mul₀ (mul_nonneg (by linarith) ang_pos.le) (by norm_num)
  refine (cut_box.bound _).trans ?_
  apply (mul_le_mul hB (exp_spec q ha z hz) (Real.exp_pos _).le (by norm_num)).trans
  nlinarith [ang_ge]

lemma spec_remote {δ : ℝ} (hδ : 0 < δ) (n k : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ a T q : ℝ, 3 ≤ a → T = u^n → a*u = T →
      ∀ z : ℂ, |z.re| ≤ 2 → δ*T ≤ |z.im-q| → ‖spec a q z‖ * T^k ≤ 1 := by
  filter_upwards [cut_box.remote cut_smooth hδ (n*k) 0] with u hu a T q ha ht he z hz hy
  have hp : 0 < a := by linarith
  have hi : δ*u ≤ ‖(z-center q)/a‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.div_ofReal_im,Complex.sub_im,show (center q).im = q by simp [center,point],
      abs_div,abs_of_pos hp,le_div_iff₀ hp]
    rwa [mul_right_comm, mul_assoc, he]
  have hg := (hu _ hi).trans (exp_spec q ha z hz)
  rw [pow_zero,mul_one,pow_mul,← ht] at hg
  rw [spec,norm_div,norm_mul,Complex.norm_of_nonneg hp.le,Complex.norm_of_nonneg ang_pos.le,
    div_mul_eq_mul_div,div_le_one (mul_pos hp ang_pos)]
  exact hg.trans (ha.trans (le_mul_of_one_le_right hp.le ang_ge))

lemma Low.remote {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ P : ℂ → ℂ, Low T P →
      ∀ z : ℂ, |z.re| ≤ 2 → (1+δ)*T ≤ |z.im| →
      6*‖P z-1‖ * (1+‖z‖)^4 * T^3 ≤ 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_exp (by positivity : 0 < δ/20) 9 (6*80*4^4))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℝ)] with T hT hp P hP z hz hy
  have ht : T ≤ |z.im| := by nlinarith
  have hq : 1+‖z‖ ≤ 4*|z.im| := by linarith [cnorm z]
  have he : (T-|z.im|)/10 ≤ -(δ/20)*|z.im| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ht)]
  apply le_trans _ (hN |z.im| (hT.trans ht))
  have htt : 0 ≤ T := by linarith
  calc
    _ ≤ 6*(80*|z.im|^2 * Real.exp (-(δ/20)*|z.im|)) * (4*|z.im|)^4 * |z.im|^3 := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        ((hP.close z (by linarith)).trans ?_) (by norm_num)) (by gcongr)
        (by positivity) (by positivity)) (by gcongr) (by positivity) (by positivity)
      gcongr
    _ = _ := by ring

end OneSide
