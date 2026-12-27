import Conjectures.Cuts.Refute00d052e310529964f4462881.Chart

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

/- A single real frequency. The zeroth mode will also give the centering
   condition needed in the reflection argument. -/
def osc (v : ℝ) (z : ℂ) : ℂ := Complex.exp (π * Complex.I * z * v)

def tone (g : ℂ → ℂ) (v : ℝ) (z : ℂ) : ℂ := g z * osc v z

def chord (g : ℂ → ℂ) (y : ℝ) : ℂ :=
  ∫ x : ℝ in (-1 : ℝ)..1, g (x + Complex.I * y)

def coeff (g : ℂ → ℂ) (v : ℝ) : ℂ := arcInt (tone g v)

lemma osc_norm (v : ℝ) (z : ℂ) :
    ‖osc v z‖ = Real.exp (-π * v * z.im) := by
  rw [osc, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma osc_le_one {v : ℝ} (hv : 0 ≤ v) {z : ℂ} (hz : 0 < z.im) :
    ‖osc v z‖ ≤ 1 := by
  rw [osc_norm, Real.exp_le_one_iff, neg_mul, neg_mul]
  exact neg_nonpos.mpr (by positivity)

lemma osc_nat (n : ℕ) (z : ℂ) : osc n z = nome z ^ n := by
  rw [osc, nome, ← Complex.exp_nat_mul, Complex.ofReal_natCast, mul_comm _ (n : ℂ)]

lemma osc_period (n : ℕ) (z : ℂ) : osc n (2 + z) = osc n z := by
  have h2 : nome (2+z) = nome z := by
    rw [nome, nome, mul_add, Complex.exp_add,
      show (π:ℂ)*Complex.I*2 = 2*π*Complex.I by ring,
      Complex.exp_two_pi_mul_I, one_mul]
  rw [osc_nat, osc_nat, h2]

lemma osc_shift (m : ℕ) (v : ℝ) (z : ℂ) :
    (nome z ^ m)⁻¹ * osc v z = osc (v-m) z := by
  rw [← osc_nat, osc, osc, osc, ← Complex.exp_neg, ← Complex.exp_add,
    Complex.ofReal_sub]
  congr 1
  ring

lemma osc_zero_limit {v : ℝ} (hv : 0 < v) :
    Tendsto (osc v) Samples.high (𝓝 0) := by
  have ht : Tendsto Complex.im Samples.high atTop := tendsto_comap
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (show 0 < π * v by positivity))
  apply squeeze_zero_norm' (Eventually.of_forall (fun z => le_of_eq (osc_norm v z)))
  simpa only [Function.comp_def, neg_mul] using he

lemma osc_nat_limit (n : ℕ) :
    Tendsto (osc n) Samples.high (𝓝 ((0 : ℂ) ^ n)) := by
  exact (Samples.phase_zero.pow n).congr fun z => (osc_nat n z).symm

lemma chord_zero {g : ℂ → ℂ} (hg : Tendsto g Samples.high (𝓝 0)) :
    Tendsto (chord g) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := Metric.tendsto_nhds.mp hg (ε/3) (by positivity)
  filter_upwards [eventually_comap.mp ht] with y hy
  rw [dist_zero_right, chord]
  have hbound (x : ℝ) : ‖g (x + Complex.I*y)‖ ≤ ε/3 := by
    simpa only [dist_zero_right] using
      (hy (x + Complex.I*y) (by simp)).le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => hbound x)).trans_lt ?_
  norm_num
  linarith

variable {G : ℕ → ℂ → ℂ}

lemma tone_diff (h : Principal G) (m : ℕ) (v : ℝ) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (tone (G m) v) z := by
  unfold tone osc
  exact (h.diff m z hz).fun_mul (by fun_prop)

lemma tone_cusp (h : Principal G) (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    cusp (tone (G m) v) := by
  intro j
  obtain ⟨C, hC, hb⟩ := h.flat m j
  refine ⟨C, hC, fun z hz hy ht => ?_⟩
  rw [tone, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (osc_le_one hv hz)).trans (hb z hz hy ht)

lemma tone_period (h : Principal G) (m n : ℕ) (z : ℂ) (hz : 0 < z.im) :
    tone (G m) n (2+z) = tone (G m) n z := by
  rw [tone, tone, h.period m z hz, osc_period]

lemma tone_high (h : Principal G) {m : ℕ} {v : ℝ} (hv : (m : ℝ) < v) :
    Tendsto (tone (G m) v) Samples.high (𝓝 0) := by
  have h₁ := (h.high m).mul (osc_zero_limit ((Nat.cast_nonneg m).trans_lt hv))
  have h₂ := osc_zero_limit (sub_pos.mpr hv)
  have ht := h₁.add h₂
  rw [zero_mul, zero_add] at ht
  refine ht.congr fun z => ?_
  rw [sub_mul, osc_shift, sub_add_cancel, tone]

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

/- The principal monomial need not have a limit at the top when n < m.
   Its integral is nevertheless exactly zero throughout the upper half-plane. -/
private lemma principal_period (m n : ℕ) (y : ℝ) :
    chord (osc ((n:ℝ)-m)) y = if n = m then 2 else 0 := by
  by_cases hnm : n = m
  · subst n
    simp [chord, osc, intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  rw [ite_eq_right hnm]
  let c : ℂ := π * Complex.I * (↑(n:ℝ) - ↑(m:ℝ))
  have hne : (↑(n:ℝ) : ℂ) ≠ ↑(m:ℝ) := by exact_mod_cast hnm
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
    (sub_ne_zero.mpr hne)
  have hp : osc ((n:ℝ)-m) (2 + (-1 : ℂ)) = osc ((n:ℝ)-m) (-1) := by
    rw [← osc_shift, ← osc_shift, ← osc_nat m, ← osc_nat m, osc_period, osc_period]
  have he : Complex.exp (c * ((1:ℝ):ℂ)) = Complex.exp (c * ((-1:ℝ):ℂ)) := by
    simpa only [osc, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
      show (2:ℂ)+ -1 = 1 by norm_num, mul_one, mul_neg, neg_mul, c] using hp
  have heq (x : ℝ) : osc ((n:ℝ)-m) (x + Complex.I*y) =
      Complex.exp (c * (x:ℂ)) * Complex.exp (c * (Complex.I*y)) := by
    rw [osc, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    unfold c
    ring
  rw [chord]
  simp_rw [heq]
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hc, he,
    sub_self, zero_div, zero_mul]

variable {G : ℕ → ℂ → ℂ}

theorem coeff_nat (h : Principal G) (m n : ℕ) :
    coeff (G m) n = if n=m then 2 else 0 := by
  let rem (z : ℂ) := (G m z - (nome z ^ m)⁻¹) * osc n z
  have hr : Tendsto rem Samples.high (𝓝 0) := by
    simpa only [zero_mul] using (h.high m).mul (osc_nat_limit n)
  have he : chord rem =ᶠ[atTop] (fun _ =>
      coeff (G m) n - (if n=m then 2 else 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hc : Continuous (fun x : ℝ => tone (G m) n (x + Complex.I*y)) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact (tone_diff h m n _ (by simpa using hy)).continuousAt.comp
        (f := fun t : ℝ => (t:ℂ)+Complex.I*y) (x := x) (by fun_prop)
    have hd : Continuous (fun x : ℝ => osc ((n:ℝ)-m) (x + Complex.I*y)) := by
      unfold osc
      fun_prop
    have hrem (z : ℂ) : rem z = tone (G m) n z - osc ((n:ℝ)-m) z := by
      dsimp only [rem]
      rw [sub_mul, osc_shift, tone]
    rw [← principal_period m n y, coeff,
      arcInt_horizontal (tone_diff h m n) (tone_period h m n)
        (tone_cusp h m (Nat.cast_nonneg n)) hy]
    unfold chord
    simp_rw [hrem]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
  exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) (chord_zero hr))

lemma arc_zero (h : Principal G) {m : ℕ} (hm : 1 ≤ m) : arcInt (G m) = 0 := by
  have hz : tone (G m) 0 = G m := by
    funext z
    simp [tone, osc]
  simpa [coeff, hz, show 0 ≠ m by omega] using coeff_nat h m 0

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped Real Topology
namespace Mesh.Contour

/- Reflection of the full theta integral, as for the centered forms
   in Zd04, but using the transformation law of the given family. -/
private def full (g : ℂ → ℂ) (x t : ℝ) : ℂ :=
  (Real.exp (x / 2) : ℂ) * (HalfLog.weight g t * jacobiTheta (Regular.scale (arc t) x))

/- The constant theta coefficient integrates to zero against the centered weight. -/
private lemma packet_full {g : ℂ → ℂ} (hg : flat g) (hz : arcInt g = 0) (x : ℝ) :
    packet g x = (∫ t : ℝ in Ioo (-1) 1, full g x t).re := by
  have hi : IntegrableOn (fun t => HalfLog.weight g t * HalfLog.wave (arc t) x) (Ioo (-1 : ℝ) 1) := by
    have h0 : Regular.density g 0 x = fun t => HalfLog.weight g t * HalfLog.wave (arc t) x := by
      funext t
      simp only [Regular.density, pow_zero, one_mul, iteratedDeriv_zero, Regular.kernel,
        Regular.scale, HalfLog.wave]
    rw [← h0]
    exact Regular.density_integrable hg 0 x
  have hsum : (∫ t : ℝ in Ioo (-1) 1, HalfLog.weight g t * jacobiTheta (Regular.scale (arc t) x)) =
      (∫ t : ℝ in Ioo (-1) 1, HalfLog.weight g t * HalfLog.wave (arc t) x) + arcInt g := by
    unfold arcInt
    rw [← integral_add hi (Reflection.weight_integrable hg)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [Regular.scale, HalfLog.wave]
    ring
  unfold packet full
  rw [integral_const_mul, Complex.re_ofReal_mul, hsum, hz, add_zero]

private lemma scale_neg (t x : ℝ) :
    Regular.scale (arc (-t)) (-x) = -1 / Regular.scale (arc t) x := by
  unfold Regular.scale
  rw [arc_neg, mul_neg, Real.exp_neg, Complex.ofReal_inv, ← div_eq_mul_inv, div_div]

private lemma factor_scale (z : ℂ) (x : ℝ) :
    Modular.factor (Regular.scale z x) = Modular.factor z * (Real.exp x : ℂ) := by
  have ha : (-Complex.I * z).arg + (Real.exp (2 * x) : ℂ).arg ∈
      Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Real.exp_pos _).le, add_zero]
    exact Complex.arg_mem_Ioc _
  have he : (Real.exp (2 * x) : ℂ) ^ (2⁻¹ : ℂ) = (Real.exp x : ℂ) := by
    rw [two_mul x, Real.exp_add, Complex.ofReal_mul, ← sq]
    exact Complex.sq_cpow_two_inv (by rw [Complex.ofReal_re]; exact Real.exp_pos _)
  unfold Modular.factor Complex.sqrt Regular.scale
  rw [← mul_assoc, Complex.mul_cpow ha, he]

private lemma full_neg {g : ℂ → ℂ}
    (hS : ∀ z : ℂ, 0 < z.im → g (-1/z) = Modular.factor z ^ 3 * g z) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    full g (-x) (-t) = full g x t := by
  have he : (Real.exp (-x / 2) : ℂ) * (Real.exp x : ℂ) = (Real.exp (x / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -x / 2 + x = x / 2 by ring]
  have hs : speed (-t) * Modular.factor (arc t) ^ 4 = speed t := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Modular.factor_sq, speed_neg]
  unfold full HalfLog.weight
  rw [scale_neg, arc_neg, hS _ (arc_pos ht),
    Modular.theta_S (Regular.scale_pos (arc_pos ht) x), factor_scale, ← hs, ← he]
  ring

private lemma integral_reflect (f : ℝ → ℂ) :
    (∫ t : ℝ in Ioo (-1) 1, f (-t)) = ∫ t : ℝ in Ioo (-1) 1, f t := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_neg_eq_self ((Ioo (-1 : ℝ) 1).indicator f) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h : -t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  simp only [Set.indicator, h]

private lemma packet_sym {g : ℂ → ℂ} (hg : flat g) (hz : arcInt g = 0)
    (hS : ∀ z : ℂ, 0 < z.im → g (-1/z) = Modular.factor z ^ 3 * g z) :
    sym (packet g) := by
  intro x
  rw [packet_full hg hz (-x), packet_full hg hz x]
  apply congrArg Complex.re
  rw [← integral_reflect (full g (-x))]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => full_neg hS x ht)

variable {G : ℕ → ℂ → ℂ}

def correction (G : ℕ → ℂ → ℂ) (m : ℕ) (x : ℝ) : ℝ := (1/4 : ℝ) * packet (G m) x

theorem correction_good (h : Principal G) (m : ℕ) (hm : 1 ≤ m) : ker (correction G m) := by
  have hf := cusp_flat (h.diff m) (h.flat m)
  have hs := packet_sym hf (arc_zero h hm) (h.trans m)
  obtain ⟨hr, hb⟩ := packet_regular hf hs
  have hc := (hr.1 0).continuous
  have hk : ker (packet (G m)) :=
    ⟨hs, hr, rapid_vanish hc hb (packet_mellin hf (rapid_diff hc hb))⟩
  exact Collision.scale hk (1/4)

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh.Contour

/- Index the positive squares by j+1 throughout, so no estimate needs a
   convention for the zero frequency. -/
def freq (j : ℕ) (v : ℝ) : ℝ := ((j:ℝ)+1)^2 * v

def invSquare (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)^2

lemma invSquare_nonneg (j : ℕ) : 0 ≤ invSquare j := by
  unfold invSquare
  positivity

lemma invSquare_sum : Summable invSquare := by
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine ((summable_nat_add_iff 1).mpr hs).congr fun j => ?_
  simp only [invSquare, Nat.cast_add, Nat.cast_one]

lemma freq_ge (j : ℕ) {v : ℝ} (hv : 0 ≤ v) : v ≤ freq j v := by
  exact le_mul_of_one_le_left hv (one_le_pow₀ (by simp))

lemma freq_nat (j n : ℕ) : freq j n = (↑((j+1)^2*n : ℕ) : ℝ) := by
  simp only [freq, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

private lemma osc_decay (j : ℕ) {v : ℝ} (hv : 1 ≤ v) {z : ℂ} (hz : 0 < z.im) :
    z.im * ‖osc (freq j v) z‖ ≤ invSquare j := by
  have ht : ((j:ℝ)+1)^2 * z.im ≤ π * freq j v * z.im := by
    apply mul_le_mul_of_nonneg_right _ hz.le
    exact (le_mul_of_one_le_right (by positivity) hv).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))
  rw [osc_norm, neg_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv, invSquare,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact ht.trans (by linarith [Real.add_one_le_exp (π * freq j v * z.im)])

private lemma theta_expansion {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (z * v) - 1 = 2 * ∑' j : ℕ, osc (freq j v) z := by
  have hp : 0 < (z * v).im := by simpa using mul_pos hz hv
  rw [jacobiTheta_eq_tsum_nat hp, add_sub_cancel_left]
  refine congrArg (fun y : ℂ => 2*y) (tsum_congr fun j => ?_)
  unfold osc freq
  apply congrArg Complex.exp
  push_cast
  ring

variable {G : ℕ → ℂ → ℂ}

private lemma weight_bound (h : Principal G) (m : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ t ∈ Ioo (-1:ℝ) 1,
      ‖HalfLog.weight (tone (G m) (freq j v)) t‖ ≤ C * invSquare j := by
  obtain ⟨C, hC, hc⟩ := (cusp_flat (h.diff m) (h.flat m)).2 1
  refine ⟨2*C, by positivity, fun j t ht => ?_⟩
  have hb := hc t ht
  rw [pow_one] at hb
  rw [HalfLog.weight, tone, ← mul_assoc, norm_mul, norm_mul]
  calc
    _ ≤ 2 * (C * (arc t).im) * ‖osc (freq j v) (arc t)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (speed_bound t) hb (norm_nonneg _) (by norm_num)) (norm_nonneg _)
    _ = (2*C) * ((arc t).im * ‖osc (freq j v) (arc t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (osc_decay j hv (arc_pos ht)) (by positivity)

private lemma integral_modes (h : Principal G) (m : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    (∫ t : ℝ in Ioo (-1) 1, ∑' j : ℕ, HalfLog.weight (tone (G m) (freq j v)) t) =
      ∑' j : ℕ, coeff (G m) (freq j v) := by
  let f (j : ℕ) := HalfLog.weight (tone (G m) (freq j v))
  have hi (j : ℕ) : IntegrableOn (f j) (Ioo (-1:ℝ) 1) :=
    Reflection.weight_integrable (cusp_flat (tone_diff h m _)
      (tone_cusp h m (le_trans (zero_le_one.trans hv) (freq_ge j (zero_le_one.trans hv)))))
  obtain ⟨C, hC, hb⟩ := weight_bound h m hv
  have hs : Summable (fun j : ℕ => ∫ t : ℝ in Ioo (-1) 1, ‖f j t‖) := by
    have hs' : Summable (fun j : ℕ => ∫ _t : ℝ in Ioo (-1) 1, C * invSquare j) := by
      simp_rw [setIntegral_const, smul_eq_mul]
      exact (invSquare_sum.mul_left C).mul_left _
    refine hs'.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) ?_
    intro j
    refine integral_mono_ae (hi j).norm (integrableOn_const measure_Ioo_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hb j t ht
  exact (integral_tsum_of_summable_integral_norm (F := f) hi hs).symm

theorem correction_series (h : Principal G) (m : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    correction G m (Real.log v / 2) =
      Real.exp ((Real.log v / 2) / 2) * (∑' j : ℕ, coeff (G m) (freq j v)).re / 2 := by
  have hv0 := zero_lt_one.trans_le hv
  have he : (∫ t : ℝ in Ioo (-1) 1,
      HalfLog.weight (G m) t * HalfLog.wave (arc t) (Real.log v / 2)) =
      2 * ∑' j : ℕ, coeff (G m) (freq j v) := by
    rw [← integral_modes h m hv, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [HalfLog.wave, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), Real.exp_log hv0,
      theta_expansion hv0 (arc_pos ht)]
    rw [mul_left_comm, ← tsum_mul_left]
    refine congrArg (fun y : ℂ => 2*y) (tsum_congr fun j => ?_)
    rw [HalfLog.weight, HalfLog.weight, tone, mul_assoc]
  rw [correction, packet, he, Complex.mul_re]
  norm_num
  ring

end Mesh.Contour

end

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology Classical
namespace Mesh.Contour

variable {G : ℕ → ℂ → ℂ}

private lemma square_unique {i j n : ℕ} (hn : 1 ≤ n) (he : i^2*n = j^2*n) :
    i = j := by
  have hp := Nat.eq_of_mul_eq_mul_right (show 0 < n from hn) he
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hp

private lemma series_hit (h : Principal G) (m n : ℕ) (hn : 1 ≤ n) :
    (∑' j : ℕ, coeff (G m) (freq j n)) =
      if ∃ d : ℕ, 1 ≤ d ∧ d^2*n=m then (2:ℂ) else 0 := by
  simp_rw [freq_nat, coeff_nat h]
  split_ifs with he
  · obtain ⟨d, hd, he⟩ := he
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [tsum_eq_single j]
    · exact ite_eq_left he
    · intro i hi
      apply ite_eq_right
      intro h'
      exact hi (Nat.succ.inj (square_unique hn (h'.trans he.symm)))
  · have hz (j : ℕ) : (if (j+1)^2*n=m then (2:ℂ) else 0) = 0 :=
      ite_eq_right (fun hj => he ⟨j+1, Nat.succ_pos _, hj⟩)
    simp_rw [hz, tsum_zero]

theorem correction_hit (h : Principal G) (m n : ℕ) (hn : 1 ≤ n) :
    correction G m (node n) = Real.exp (node n/2) *
      (if ∃ d : ℕ, 1 ≤ d ∧ d^2*n=m then 1 else 0) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [node, correction_series h m hn', series_hit h m n hn]
  split_ifs <;> norm_num

end Mesh.Contour

end
