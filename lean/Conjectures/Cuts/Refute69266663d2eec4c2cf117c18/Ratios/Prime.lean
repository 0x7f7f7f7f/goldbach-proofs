import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Euler

noncomputable section
namespace Annulus.Ratios

open Finset Filter
open scoped Topology

/- Compare each finite cosine sum with the logarithm of the corresponding
   Euler product. The quadratic errors have a summable majorant independent of T. -/
def mass (T q : ℝ) (p : ℕ) := Real.exp (-(q*x T p)) / p

def wave (T q t : ℝ) (p : ℕ) := mass T q p * (e (t*x T p)).re

def cut (T q t : ℝ) (n : ℕ) := ∑ p ∈ Nat.primesBelow n, wave T q t p

def point (L q t : ℝ) : ℂ := 1 + ((q/L : ℝ) : ℂ) - ((t/L : ℝ) : ℂ)*Complex.I

lemma point_re {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (t : ℝ) :
    1 < (point L q t).re := by
  simpa [point] using div_pos hq hL

lemma mass_nonneg (T q : ℝ) (p : ℕ) : 0 ≤ mass T q p := by
  unfold mass
  positivity

lemma x_nonneg {T : ℝ} (hT : 0 < Real.log T) {p : ℕ} (hp : p.Prime) : 0 ≤ x T p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) hT.le

lemma mass_le {T q : ℝ} (hT : 0 < Real.log T) (hq : 0 < q) {p : ℕ} (hp : p.Prime) :
    mass T q p ≤ (p : ℝ)⁻¹ := by
  have h : Real.exp (-(q*x T p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (x_nonneg hT hp)))
  unfold mass
  rw [← one_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

lemma wave_zero (T q : ℝ) (p : ℕ) : wave T q 0 p = mass T q p := by
  simp [wave, e]

lemma wave_abs (T q t : ℝ) (p : ℕ) : |wave T q t p| ≤ mass T q p := by
  unfold wave
  rw [abs_mul, abs_of_nonneg (mass_nonneg ..)]
  exact mul_le_of_le_one_right (mass_nonneg ..) ((Complex.abs_re_le_norm _).trans (e_norm _).le)

lemma mass_radius (T : ℝ) (p : ℕ) : mass T 2 p = radius T p ^ 2 := by
  unfold mass radius
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq, ← Real.exp_add]
  congr 2
  ring

private lemma cpow_point (T q t : ℝ) {p : ℕ} (hp : p.Prime) :
    (p : ℂ) ^ (-point (Real.log T) q t) =
      (mass T q p : ℂ) * e (t*x T p) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlog : Complex.log p = (Real.log p : ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero hp0]
  have hexp : Complex.log p * -point (Real.log T) q t =
      (((-(q*x T p) : ℝ) : ℂ) - Complex.log p) + Complex.I * (↑(t*x T p) : ℂ) := by
    rw [hlog]
    unfold point x
    push_cast
    ring
  unfold mass e
  rw [hexp, Complex.exp_add, Complex.exp_sub, Complex.exp_log hp0,
    Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_natCast]

private lemma log_error {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    |Real.log ‖(1-z)⁻¹‖ - z.re| ≤ ‖z‖^2 := by
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  rw [← Complex.log_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans
    ((Complex.norm_log_one_sub_inv_sub_self_le (by linarith : ‖z‖ < 1)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖z‖)]

private def factor (T q t : ℝ) (p : ℕ) : ℂ :=
  (1 - (p : ℂ) ^ (-point (Real.log T) q t))⁻¹

private lemma factor_estimate {T q : ℝ} (hT : 0 < Real.log T) (hq : 0 < q)
    (t : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖factor T q t p‖ ≠ 0 ∧
      |Real.log ‖factor T q t p‖ - wave T q t p| ≤ ((p : ℝ)^2)⁻¹ := by
  let z := (p : ℂ) ^ (-point (Real.log T) q t)
  have hn : ‖z‖ ≤ (p : ℝ)⁻¹ := by
    unfold z
    rw [cpow_point T q t hp, norm_mul, e_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mass_nonneg ..)]
    exact mass_le hT hq hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hz : ‖z‖ ≤ 1/2 := hn.trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2)
  have hre : z.re = wave T q t p := by
    unfold z wave
    rw [cpow_point T q t hp, Complex.re_ofReal_mul]
  constructor
  · have hne : 1 ≠ z := by
      intro h
      rw [← h, norm_one] at hz
      norm_num at hz
    exact norm_ne_zero_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hne))
  · rw [← hre, ← inv_pow]
    exact (log_error hz).trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)

def primeError : ℝ := ∑' n : ℕ, ((n : ℝ)^2)⁻¹

lemma primeError_nonneg : 0 ≤ primeError := tsum_nonneg (fun _ ↦ by positivity)

private lemma product_error {T q : ℝ} (hT : 0 < Real.log T) (hq : 0 < q)
    (t : ℝ) (n : ℕ) :
    |Real.log ‖∏ p ∈ Nat.primesBelow n, factor T q t p‖ - cut T q t n| ≤ primeError := by
  rw [norm_prod, Real.log_prod (fun p hp ↦
    (factor_estimate hT hq t (Nat.prime_of_mem_primesBelow hp)).1), cut, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p hp ↦
    (factor_estimate hT hq t (Nat.prime_of_mem_primesBelow hp)).2)).trans ?_)
  exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum _ (fun _ _ ↦ by positivity)

lemma cut_close {T q : ℝ} (hT : 0 < Real.log T) (hq : 0 < q) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |cut T q t n - Real.log ‖riemannZeta (point (Real.log T) q t)‖| ≤ primeError + 1 := by
  have hs := point_re hT hq t
  have hlim := (riemannZeta_eulerProduct hs).norm.log
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs))
  filter_upwards [Metric.tendsto_nhds.mp hlim 1 zero_lt_one] with n hn
  rw [Real.dist_eq] at hn
  have he := product_error hT hq t n
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans (add_le_add he hn.le)

/- In a fixed punctured disc around one the residue controls the logarithm
   of the modulus uniformly, including the two real arguments used below. -/
def height (t : ℝ) := Real.log (1+|t|)

lemma height_zero : height 0 = 0 := by simp [height]

lemma height_nonneg (t : ℝ) : 0 ≤ height t :=
  Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _))

lemma height_neg (t : ℝ) : height (-t) = height t := by simp [height]

private lemma point_distance {L q : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (hq' : q ≤ 2) (t : ℝ) :
    ‖point L q t - 1‖ ≤ 2*((1+|t|)/L) ∧
    (1+|t|)/L ≤ 2*‖point L q t - 1‖ := by
  have hr : |(point L q t - 1).re| = q/L := by
    have h : (point L q t - 1).re = q/L := by simp [point]
    rw [h, abs_of_nonneg (div_nonneg (by linarith) hL.le)]
  have hi : |(point L q t - 1).im| = |t|/L := by
    simp [point, abs_div, abs_of_pos hL]
  constructor
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hr, hi, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg t]) hL.le
  · have hr' := Complex.abs_re_le_norm (point L q t - 1)
    have hi' := Complex.abs_im_le_norm (point L q t - 1)
    rw [hr] at hr'
    rw [hi] at hi'
    rw [add_div]
    linarith [div_le_div_of_nonneg_right hq hL.le]

private lemma pole :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 1 < z.re → ‖z - 1‖ < δ →
      |Real.log ‖z - 1‖ + Real.log ‖riemannZeta z‖| ≤ 1 := by
  have hlim : Tendsto (fun z : ℂ ↦ Real.log ‖(z-1)*riemannZeta z‖) (𝓝[≠] 1) (𝓝 0) := by
    simpa using riemannZeta_residue_one.norm.log (by simp)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist
  have hne : z ≠ 1 := by
    rintro rfl
    simp at hz
  have h0 : dist (Real.log ‖(z-1)*riemannZeta z‖) 0 < 1 :=
    h ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]), hne⟩
  rw [Real.dist_eq, sub_zero, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hz))] at h0
  exact h0.le

private lemma log_compare {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ 2*y) (h' : y ≤ 2*x) : |Real.log x - Real.log y| ≤ Real.log 2 := by
  have h1 := Real.log_le_log hx h
  have h2 := Real.log_le_log hy h'
  rw [Real.log_mul (by norm_num) hy.ne'] at h1
  rw [Real.log_mul (by norm_num) hx.ne'] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma near_cut :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ q t : ℝ, 1 ≤ q → q ≤ 2 → |t| ≤ c * Real.log T →
        ∀ᶠ n : ℕ in atTop,
          |cut T q t n - (Real.log (Real.log T) - height t)| ≤ C := by
  obtain ⟨δ, hδ, hζ⟩ := pole
  refine ⟨δ/8, primeError + 2 + Real.log 2, by positivity, add_nonneg
    (add_nonneg primeError_nonneg (by norm_num)) (Real.log_nonneg (by norm_num)), ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8/δ))] with T hT
  have hL : 0 < Real.log T := (by positivity : 0 < 8/δ).trans_le hT
  intro q t hq hq' ht
  have hq0 : 0 < q := by linarith
  have hd := point_distance hL hq hq' t
  have hdist : ‖point (Real.log T) q t - 1‖ < δ := by
    have hsmall : (1+|t|)/Real.log T ≤ δ/4 := by
      rw [div_le_iff₀ hL]
      linarith [(div_le_iff₀ hδ).mp hT]
    linarith [hd.1]
  have hp := hζ _ (point_re hL hq0 t) hdist
  have hpos : 0 < (1+|t|)/Real.log T := by positivity
  have hc := log_compare (by linarith [hd.2]) hpos hd.1 hd.2
  rw [Real.log_div (by positivity) hL.ne'] at hc
  filter_upwards [cut_close hL hq0 t] with n hn
  unfold height
  rw [abs_le] at hn hp hc ⊢
  constructor <;> linarith

/- Truncate at the prescribed primes, then use the zero frequency bound
   for shifts outside the disc. -/
def P (T t : ℝ) := cut T 2 t (N T + 1)

lemma primes_eq (T : ℝ) : primes T = Nat.primesBelow (N T + 1) := by
  ext p
  rw [primes, mem_filter, mem_Icc, Nat.mem_primesBelow, Nat.lt_succ_iff]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩

lemma P_eq (T t : ℝ) :
    P T t = ∑ p ∈ primes T, radius T p^2 * (e (t*x T p)).re := by
  simp only [P, cut, primes_eq, wave, mass_radius]

private lemma tail_x {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : N T < p) :
    1/50 ≤ x T p := by
  have ht : 0 < T := by linarith
  have hpow : T^(0.02 : ℝ) < p := Nat.lt_of_floor_lt hp
  have hlog := Real.log_le_log (by positivity) hpow.le
  rw [Real.log_rpow ht] at hlog
  rw [x, le_div_iff₀ (Real.log_pos hT)]
  linarith

/- The difference at two real arguments pays for the absolute sum beyond the cutoff. -/
private lemma mass_gap (T : ℝ) (p : ℕ) :
    mass T 2 p * x T p ≤ wave T 1 0 p - wave T 2 0 p := by
  rw [wave_zero, wave_zero]
  calc
    _ ≤ mass T 2 p * (Real.exp (x T p) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x T p)]) (mass_nonneg ..)
    _ = _ := by
      unfold mass
      rw [mul_sub, mul_one, div_mul_eq_mul_div, ← Real.exp_add,
        show -(2*x T p) + x T p = -(1*x T p) by ring]

private lemma tail_bound {T : ℝ} (hT : 1 < T) (t : ℝ) {n : ℕ} (hn : N T + 1 ≤ n) :
    |cut T 2 t n - P T t| ≤ 50*(cut T 1 0 n - cut T 2 0 n) := by
  have hs : Nat.primesBelow (N T + 1) ⊆ Nat.primesBelow n := by
    intro p hp
    exact Nat.mem_primesBelow.mpr ⟨(Nat.lt_of_mem_primesBelow hp).trans_le hn,
      Nat.prime_of_mem_primesBelow hp⟩
  unfold P cut
  rw [← sum_sdiff_eq_sub hs, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := Nat.primesBelow (N T + 1))) ?_))
  · apply sum_le_sum
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
    have hlarge : N T < p := by
      by_contra! h
      exact hp₂ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr h,
        Nat.prime_of_mem_primesBelow hp₁⟩)
    refine (wave_abs T 2 t p).trans ?_
    linarith [mass_gap T p, mul_le_mul_of_nonneg_left (tail_x hT hlarge) (mass_nonneg T 2 p)]
  · intro p hp _
    exact mul_nonneg (by norm_num) ((mul_nonneg (mass_nonneg T 2 p)
      (x_nonneg (Real.log_pos hT) (Nat.prime_of_mem_primesBelow hp))).trans (mass_gap T p))

private lemma P_abs (T t : ℝ) : |P T t| ≤ P T 0 := by
  unfold P cut
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  rw [wave_zero]
  exact wave_abs ..

private lemma near_P :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ t : ℝ, |t| ≤ c*Real.log T →
        |P T t - (Real.log (Real.log T) - height t)| ≤ C := by
  obtain ⟨c, C, hc, hC, he⟩ := near_cut
  refine ⟨c, 101*C, hc, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T h hT
  intro t ht
  have h0 : |(0 : ℝ)| ≤ c*Real.log T := by
    rw [abs_zero]
    exact mul_nonneg hc.le (Real.log_pos hT).le
  obtain ⟨n, ht', h1, h2, hn⟩ := ((h 2 t (by norm_num) le_rfl ht).and
    ((h 1 0 le_rfl (by norm_num) h0).and ((h 2 0 (by norm_num) le_rfl h0).and
      (eventually_ge_atTop (N T + 1))))).exists
  have htail := tail_bound hT t hn
  rw [height_zero] at h1 h2
  rw [abs_le] at h1 h2 ht' htail ⊢
  constructor <;> linarith

private lemma height_rescale {L : ℝ} (hL : 1 ≤ L) (t : ℝ) :
    height t ≤ Real.log L / 2 + height (t / Real.sqrt L) := by
  have hL0 : 0 < L := by linarith
  have hs := Real.sqrt_pos_of_pos hL0
  unfold height
  rw [← Real.log_sqrt hL0.le, ← Real.log_mul hs.ne' (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [abs_div, abs_of_pos hs, mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
  exact add_le_add (Real.one_le_sqrt.mpr hL) le_rfl

private lemma height_large {c L t : ℝ} (hc : 0 < c) (hL : 0 < L) (ht : c*L ≤ |t|) :
    Real.log L / 2 ≤ height (t / Real.sqrt L) + |Real.log c| := by
  have hs := Real.sqrt_pos_of_pos hL
  have h : c*Real.sqrt L ≤ 1 + |t/Real.sqrt L| := by
    rw [abs_div, abs_of_pos hs]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rwa [le_div_iff₀ hs, mul_assoc, Real.mul_self_sqrt hL.le]
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul hc.ne' hs.ne', Real.log_sqrt hL.le] at hlog
  unfold height
  linarith [neg_le_abs (Real.log c)]

lemma prime_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ t : ℝ, |P T t - (Real.log (Real.log T) - height t)| ≤
        C + 5 * height (t / Real.sqrt (Real.log T)) := by
  obtain ⟨c, C, hc, hC, he⟩ := near_P
  refine ⟨C + 4*|Real.log c|, by positivity, ?_⟩
  filter_upwards [he, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T h hL
  have hL0 : 0 < Real.log T := by linarith
  intro t
  have hscale := height_nonneg (t / Real.sqrt (Real.log T))
  rcases le_total |t| (c*Real.log T) with ht | ht
  · exact (h t ht).trans (by linarith [abs_nonneg (Real.log c)])
  have h0 := h 0 (by rw [abs_zero]; positivity)
  rw [height_zero, abs_le] at h0
  have hbig := height_large hc hL0 ht
  have hfull := height_rescale hL t
  have hp := abs_le.mp (P_abs T t)
  rw [abs_le]
  constructor <;> linarith [height_nonneg t, Real.log_nonneg hL, abs_nonneg (Real.log c)]

end Annulus.Ratios
