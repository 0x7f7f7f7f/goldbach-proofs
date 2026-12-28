import Conjectures.TriangleLogSaving.Zi04

section
-- The following local estimates are adapted from the verified SM23, §3.
namespace SM23

/-- Range of the real part on `Dom K`. -/
private theorem p3x_range (K : ℕ) (hK : 1000 ≤ K) (z : ℂ) (hz : z ∈ Dom K) :
    2 * Real.pi ≤ z.re ∧ z.re ≤ 8 * (K:ℝ)^2 ∧ |z.im| < 1/3 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hKr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hp1 := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  refine ⟨?_, ?_, h3⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hKr)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp2.le) (sq_nonneg ((K:ℝ)+1))]

private theorem p3x_exp_sq (G : ℂ → ℂ) (hG : IsLogGamma G) (z : ℂ) (hy : |z.im| < 1/3) :
    Complex.exp (Complex.I * th G z) ^ 2 =
      Complex.Gamma (1/4+Complex.I*z/2) / Complex.Gamma (1/4-Complex.I*z/2) *
        Complex.exp (-(Complex.I*z*(Real.log Real.pi:ℂ))) ∧
    Complex.exp (-(Complex.I * th G z)) ^ 2 =
      Complex.Gamma (1/4-Complex.I*z/2) / Complex.Gamma (1/4+Complex.I*z/2) *
        Complex.exp (Complex.I*z*(Real.log Real.pi:ℂ)) := by
  have hy' := abs_lt.mp hy
  have h1 : 0 < (1/4+Complex.I*z/2).re := by
    have : (1/4+Complex.I*z/2).re = 1/4 - z.im/2 := by simp; ring
    rw [this]; linarith
  have h2 : 0 < (1/4-Complex.I*z/2).re := by
    have : (1/4-Complex.I*z/2).re = 1/4 + z.im/2 := by simp; ring
    rw [this]; linarith
  rw [← (hG.2 _ h1).2, ← (hG.2 _ h2).2, ← Complex.exp_sub, ← Complex.exp_sub,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  constructor
  · congr 1; simp only [th]; field_simp; ring
  · congr 1; simp only [th]; field_simp; ring

private theorem p3x_ratio_aux (a b c C E t u v : ℝ) (hc : 0 < c) (hcC : c ≤ C) (hE : 0 < E)
    (ht : 1 ≤ t) (ha : a ≤ C * E * u) (hb : c * E * v ≤ b) (hu : u ≤ 1) (hv : t⁻¹ ≤ v) :
    a / b ≤ C / c * t := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < c * E * t⁻¹ := by positivity
  have hb1 : c * E * t⁻¹ ≤ b :=
    le_trans (mul_le_mul_of_nonneg_left hv (by positivity)) hb
  rw [div_le_iff₀ (lt_of_lt_of_le hb0 hb1)]
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  calc a ≤ C * E * u := ha
    _ ≤ C * E * 1 := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = C / c * t * (c * E * t⁻¹) := by field_simp
    _ ≤ C / c * t * b := mul_le_mul_of_nonneg_left hb1 (by positivity)

private theorem p3x_gamma_ratio : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, 2 ≤ z.re → |z.im| < 1/3 →
    ‖Complex.Gamma (1/4+Complex.I*z/2)‖ / ‖Complex.Gamma (1/4-Complex.I*z/2)‖ ≤ M * z.re ∧
    ‖Complex.Gamma (1/4-Complex.I*z/2)‖ / ‖Complex.Gamma (1/4+Complex.I*z/2)‖ ≤ M * z.re := by
  obtain ⟨c, C, hc, hcC, h⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (1/12) (5/12)
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  refine ⟨C/c, by positivity, fun z hx hy => ?_⟩
  have hy' := abs_lt.mp hy
  have e1 : (1/4+Complex.I*z/2) =
      (((1/4 - z.im/2 : ℝ)) : ℂ) + ((z.re/2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have e2 : (1/4-Complex.I*z/2) =
      (((1/4 + z.im/2 : ℝ)) : ℂ) + ((-(z.re/2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have ht0 : (0:ℝ) < z.re/2 := by linarith
  have ht : 1 ≤ |z.re/2| := by rw [abs_of_pos ht0]; linarith
  have ht' : 1 ≤ |-(z.re/2)| := by rwa [abs_neg]
  have b1 := h (σ := 1/4 - z.im/2) (t := z.re/2) ⟨by linarith, by linarith⟩ ht
  have b2 := h (σ := 1/4 + z.im/2) (t := -(z.re/2)) ⟨by linarith, by linarith⟩ ht'
  rw [← e1] at b1
  rw [← e2, abs_neg] at b2
  rw [abs_of_pos ht0] at b1 b2
  have ht1 : (1:ℝ) ≤ z.re/2 := by linarith
  have hE : 0 < Real.exp (-(Real.pi / 2) * (z.re/2)) := Real.exp_pos _
  have hu : ∀ s : ℝ, s ≤ 1/2 → (z.re/2) ^ (s - 1/2) ≤ 1 := fun s hs =>
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  have hv : ∀ s : ℝ, 0 ≤ s → (z.re/2)⁻¹ ≤ (z.re/2) ^ (s - 1/2) := fun s hs => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hMx : C / c * (z.re/2) ≤ C / c * z.re :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  constructor
  · exact le_trans (p3x_ratio_aux _ _ c C _ _ _ _ hc hcC hE ht1 b1.2 b2.1
      (hu _ (by linarith)) (hv _ (by linarith))) hMx
  · exact le_trans (p3x_ratio_aux _ _ c C _ _ _ _ hc hcC hE ht1 b2.2 b1.1
      (hu _ (by linarith)) (hv _ (by linarith))) hMx

private theorem p3x_exp_log_le (u L : ℝ) (hu : |u| ≤ 1) (hL : 0 ≤ L) :
    Real.exp (u * L) ≤ Real.exp L := by
  apply Real.exp_le_exp.mpr
  have := (abs_le.mp hu).2
  nlinarith

private theorem p3x_re1 (z : ℂ) (r : ℝ) : (-(Complex.I*z*(r:ℂ))).re = z.im * r := by simp

private theorem p3x_re2 (z : ℂ) (r : ℝ) : (Complex.I*z*(r:ℂ)).re = (-z.im) * r := by simp

private theorem p3x_exp_bound : ∃ M : ℝ, 0 < M ∧ ∀ G : ℂ → ℂ, IsLogGamma G →
    ∀ z : ℂ, 2 ≤ z.re → |z.im| < 1/3 →
    ‖Complex.exp (Complex.I * th G z)‖ ^ 2 ≤ M * z.re ∧
    ‖Complex.exp (-(Complex.I * th G z))‖ ^ 2 ≤ M * z.re := by
  obtain ⟨M, hM, h⟩ := p3x_gamma_ratio
  refine ⟨M * 4, by positivity, fun G hG z hx hy => ?_⟩
  obtain ⟨e1, e2⟩ := p3x_exp_sq G hG z hy
  obtain ⟨g1, g2⟩ := h z hx hy
  have hL : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi : Real.exp (Real.log Real.pi) ≤ 4 := by
    rw [Real.exp_log Real.pi_pos]; linarith [Real.pi_lt_four]
  have hy1 : |z.im| ≤ 1 := by linarith
  have hy2 : |-z.im| ≤ 1 := by rw [abs_neg]; exact hy1
  have hMx : 0 ≤ M * z.re := by positivity
  constructor
  · rw [← norm_pow, e1, norm_mul, norm_div, Complex.norm_exp, p3x_re1]
    calc _ ≤ M * z.re * 4 := mul_le_mul g1
          (le_trans (p3x_exp_log_le _ _ hy1 hL) hpi) (Real.exp_pos _).le hMx
      _ = M * 4 * z.re := by ring
  · rw [← norm_pow, e2, norm_mul, norm_div, Complex.norm_exp, p3x_re2]
    calc _ ≤ M * z.re * 4 := mul_le_mul g2
          (le_trans (p3x_exp_log_le _ _ hy2 hL) hpi) (Real.exp_pos _).le hMx
      _ = M * 4 * z.re := by ring

private theorem p3x_Rr : ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 1000 ≤ K → ∀ z ∈ Dom K, ‖Rr K z‖ ≤ B := by
  have hS : IsCompact (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn Psi (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, _⟩ := hp
    exact (analyticAt_Psi p (by linarith) (by linarith)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun K hK z hz => ?_⟩
  obtain ⟨hp1, hp2, hp3⟩ := p_mem_strip K hK z hz
  have hPsi := hC _ (show _ ∈ (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) from
    ⟨⟨hp1.le, hp2.le⟩, abs_le.mp hp3⟩)
  obtain ⟨hx, -, -⟩ := p3x_range K hK z hz
  have hre : (z/(2*(Real.pi:ℂ))).re = z.re/(2*Real.pi) := by
    rw [show (2*(Real.pi:ℂ)) = ((2*Real.pi:ℝ):ℂ) by push_cast; ring, Complex.div_ofReal_re]
  have hy : 1 ≤ ‖z/(2*(Real.pi:ℂ))‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hre, le_div_iff₀ (by positivity)]
    linarith
  have hne : z/(2*(Real.pi:ℂ)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy; linarith
  have hcp : ‖(z/(2*(Real.pi:ℂ)))^(-1/4:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_cpow_of_ne_zero hne]
    have h4 : (-1/4:ℂ) = ((-1/4:ℝ):ℂ) := by push_cast; ring
    rw [h4, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  rw [Rr_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc _ ≤ 1 * (|C| + 1) :=
        mul_le_mul hcp (by linarith [le_abs_self C]) (norm_nonneg _) zero_le_one
    _ = |C| + 1 := one_mul _

private theorem F_le {K : ℕ} (x : Fin (K+1) → ℝ) (z : ℂ) (hy : |z.im| < 1/3) :
    ‖Mesh12.F K x z‖ ≤ K := by
  unfold Mesh12.F
  apply (norm_sum_le _ _).trans
  have hc : ∑ _i ∈ Finset.Icc 1 K, (1:ℝ) = K := by simp [Nat.card_Icc]
  rw [← hc]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := (Finset.mem_Icc.mp hi).1
  rw [norm_mul, Mesh12.e, Complex.norm_exp]
  simp only [Complex.I_mul_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul]
  rw [Complex.norm_natCast_cpow_of_pos h]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h)
  norm_num [Complex.I_mul_re]
  linarith [(abs_lt.mp hy).2]

theorem mesh_upper : ∀ᶠ K:ℕ in Filter.atTop, ∀ G : ℂ → ℂ, IsLogGamma G →
    ∀ z ∈ Dom K, ∀ x, ‖Mesh12.Y G K x z‖ ≤ (K:ℝ)^10 := by
  obtain ⟨M,hM,hexp⟩ := p3x_exp_bound
  obtain ⟨B,hB,hR⟩ := p3x_Rr
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Filter.eventually_ge_atTop (B + 2*(8*M+1)))
  filter_upwards [hh, Filter.eventually_ge_atTop 1000] with K hb hK
  intro G hG z hz x
  obtain ⟨hx, hx2, hy⟩ := p3x_range K hK z hz
  have hx' : 2 ≤ z.re := by linarith [Real.pi_gt_three]
  have hKr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by linarith
  have hK1 : (1:ℝ) ≤ K := by linarith
  obtain ⟨E1, E2⟩ := hexp G hG z hx' hy
  have hB1 : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ M * z.re → a ≤ (8*M+1) * K := by
    intro a ha h
    have h' : a ^ 2 ≤ ((8*M+1) * K) ^ 2 := by
      have : M * z.re ≤ M * (8 * (K:ℝ)^2) := mul_le_mul_of_nonneg_left hx2 hM.le
      nlinarith [mul_pos hM hM, sq_nonneg (K:ℝ)]
    exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).mp h'
  have F1 := hB1 _ (norm_nonneg _) E1
  have F2 := hB1 _ (norm_nonneg _) E2
  have F3 : ‖Complex.exp (-Complex.I * th G z)‖ ≤ (8*M+1)*K := by rw [neg_mul]; exact F2
  have hc : |(star z).im| < 1/3 := by simpa using hy
  unfold Mesh12.Y
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  simp only [norm_mul,norm_star]
  apply (add_le_add (add_le_add (hR K hK z hz)
    (mul_le_mul F1 (F_le x z hy) (norm_nonneg _) (by positivity)))
    (mul_le_mul F3 (F_le x _ hc) (norm_nonneg _) (by positivity))).trans
  have hB' := le_mul_of_one_le_right hB.le (one_le_pow₀ hK1 (n:=2))
  calc
    _ ≤ (B+2*(8*M+1))*(K:ℝ)^2 := by linarith only [hB']
    _ ≤ (K:ℝ)*K^2 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (K:ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hK1 (by decide)
end SM23
end

section
namespace ZJ3
open Mesh12 Mesh12.Jensen ZIWindow Set MeasureTheory Filter Metric
open scoped ENNReal Topology
noncomputable section

private def wide_wt (a c L : ℝ) (z : ℂ) : ℝ := g ((z.re-c)/a)*h (L*z.im)
private def wide_pw (a c : ℝ) (z : ℂ) : ℂ := wide_wt a c 100 z
private def wide_wave (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))

private lemma wide_wave_add (x y : ℝ) : wide_wave x * wide_wave y = wide_wave (x+y) := by
  simp [wide_wave,mul_add,Complex.exp_add]

private lemma wide_wave_re (x : ℝ) : (wide_wave x).re = Real.cos x := by
  rw [wide_wave,mul_comm,Complex.exp_ofReal_mul_I_re]

private lemma wide_dephase (a c : ℝ) (z : ℂ) :
    w a c 100 z * wide_wave (-(100*z.re)) = wide_pw a c z := by
  change (wide_wt a c 100 z:ℂ) * wide_wave (100*z.re) * wide_wave _ = _
  rw [mul_assoc,wide_wave_add,add_neg_cancel,show wide_wave 0 = 1 by simp [wide_wave],mul_one]
  rfl

private lemma wide_bg (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
  unfold g
  split
  · exact ⟨sq_nonneg _,by nlinarith [Real.cos_le_one (Real.pi*x/2),Real.neg_one_le_cos (Real.pi*x/2)]⟩
  · norm_num

private lemma wide_bh (x : ℝ) : 0 ≤ h x ∧ h x ≤ 3 := by
  have hg := wide_bg (max 0 (2*|x|-1))
  refine ⟨mul_nonneg (Real.cosh_pos x).le hg.1,?_⟩
  by_cases hx : |x| ≤ 1
  · apply (mul_le_of_le_one_right (Real.cosh_pos x).le hg.2).trans
    rw [Real.cosh_eq]
    have h₁ := Real.exp_le_exp.mpr (le_trans (le_abs_self x) hx)
    have h₂ := Real.exp_le_exp.mpr (le_trans (neg_le_abs x) hx)
    linarith [Real.exp_one_lt_three]
  · have ht : ¬ |max 0 (2*|x|-1)| ≤ 1 := by
      linarith [le_max_right (0:ℝ) (2*|x|-1),le_abs_self (max 0 (2*|x|-1))]
    norm_num [h,g,ht]

private lemma wide_bwt (a c L : ℝ) (z : ℂ) : 0 ≤ wide_wt a c L z ∧ wide_wt a c L z ≤ 3 := by
  obtain ⟨hx,hx'⟩ := wide_bg ((z.re-c)/a)
  obtain ⟨hy,hy'⟩ := wide_bh (L*z.im)
  exact ⟨mul_nonneg hx hy,(mul_le_of_le_one_left hy hx').trans hy'⟩

private lemma wide_dom (a c L : ℝ) (hL : 200 ≤ L) (z : ℂ) :
    ‖w a c L z‖ ≤ 3 * (wide_pw a c z).re := by
  change ‖(wide_wt a c L z:ℂ) * wide_wave _‖ ≤ 3 * ((wide_wt a c 100 z:ℂ)).re
  rw [norm_mul,show ‖wide_wave (L*z.re)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wide_bwt _ _ _ _).1,Complex.ofReal_re]
  by_cases hz : |L*z.im| ≤ 1
  · have hu : 2*|100*z.im|-1 ≤ 0 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100)]
      rw [abs_mul,abs_of_pos (show 0 < L by linarith)] at hz
      nlinarith [abs_nonneg z.im]
    have ht : 1 ≤ h (100*z.im) := by
      unfold h
      rw [max_eq_left hu,show g 0 = 1 by norm_num [g],mul_one]
      exact Real.one_le_cosh _
    unfold wide_wt
    rw [mul_left_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(wide_bh (L*z.im)).2]) (wide_bg _).1
  · have ht : ¬ |max 0 (2*|L*z.im|-1)| ≤ 1 := by
      linarith [le_max_right (0:ℝ) (2*|L*z.im|-1),le_abs_self (max 0 (2*|L*z.im|-1))]
    have hh : h (L*z.im) = 0 := by rw [h,g,ite_eq_right ht,mul_zero]
    rw [show wide_wt a c L z = 0 by simp [wide_wt,hh]]
    exact mul_nonneg (by norm_num) (wide_bwt _ _ _ _).1

private lemma wide_approx (C a c : ℝ)
    (hC : ∀ z u : ℂ, ‖u‖ ≤ 1 →
      ‖w a c 100 (z+u) + w a c 100 (z-u) - 2*w a c 100 z‖ ≤ C*‖u‖^2)
    (z u : ℂ) (hu : ‖u‖ ≤ 1) :
    ‖wide_pw a c (z+u) + wide_pw a c (z-u) - 2*wide_pw a c z‖ ≤ (C+30000)*‖u‖^2 := by
  let p := wide_wt a c 100 (z+u)
  let q := wide_wt a c 100 (z-u)
  let v := wide_wt a c 100 z
  let t := 100*u.re
  let b := wide_wave (-(100*z.re))
  have hzi (w' : ℂ) : w a c 100 w' * b = (wide_wt a c 100 w':ℂ)*wide_wave (100*w'.re - 100*z.re) := by
    change (wide_wt a c 100 w':ℂ)*wide_wave (100*w'.re)*wide_wave _ = _
    rw [mul_assoc,wide_wave_add,sub_eq_add_neg]
  have hp : w a c 100 (z+u)*b = (p:ℂ)*wide_wave t := by
    rw [hzi,Complex.add_re,show 100*(z.re+u.re)-100*z.re = t by unfold t;ring]
  have hq : w a c 100 (z-u)*b = (q:ℂ)*wide_wave (-t) := by
    rw [hzi,Complex.sub_re,show 100*(z.re-u.re)-100*z.re = -t by unfold t;ring]
  have hv : w a c 100 z*b = (v:ℂ) := wide_dephase _ _ _
  have hb : ‖b‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hr := Complex.abs_re_le_norm ((w a c 100 (z+u)+w a c 100 (z-u)-2*w a c 100 z)*b)
  rw [norm_mul,hb,mul_one,sub_mul,add_mul,hp,hq,mul_assoc, hv] at hr
  have hs : |(p+q)*Real.cos t - 2*v| ≤ C*‖u‖^2 := by
    apply le_trans _ (hC z u hu)
    convert hr using 1
    simp [Complex.mul_re,wide_wave_re,add_mul]
  have hu' : t^2 ≤ 10000*‖u‖^2 := by
    have he := sq_le_sq.mpr ((Complex.abs_re_le_norm u).trans (le_abs_self _))
    unfold t
    linarith
  have hp' : 0 ≤ p ∧ p ≤ 3 := wide_bwt _ _ _ _
  have hq' : 0 ≤ q ∧ q ≤ 3 := wide_bwt _ _ _ _
  have hc : 0 ≤ 1-Real.cos t := sub_nonneg.mpr (Real.cos_le_one _)
  have hb' : 1-Real.cos t ≤ 5000*‖u‖^2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hd := mul_le_mul (show p+q ≤ 6 by linarith) hb' hc (by norm_num : (0:ℝ) ≤ 6)
  have hl := mul_nonneg (add_nonneg hp'.1 hq'.1) hc
  change ‖(p:ℂ)+(q:ℂ)-2*(v:ℂ)‖ ≤ _
  rw [show (p:ℂ)+(q:ℂ)-2*(v:ℂ) = ((p+q-2*v:ℝ):ℂ) by push_cast;ring,
    Complex.norm_real,Real.norm_eq_abs]
  rw [abs_le] at hs ⊢
  constructor <;> linarith [sq_nonneg ‖u‖]


private theorem wide_rectangle (a c L : ℝ) (ha' : a ≤ 10) (hL : 100 ≤ L)
    (f : ℂ → ℂ) (hzero : ∀ z : ℂ, a < |z.re-c| ∨ 1/L < |z.im| → f z = 0) :
    ∃ R : Set ℂ, MeasurableSet R ∧ volume R < ⊤ ∧ volume.real R ≤ 100/L ∧
      ∀ r : ℝ, 0 < r → r ≤ 1/L → ∀ z : ℂ, z ∉ R →
        Real.circleAverage f z r - f z = 0 := by
  have hL' : 0 < L := by linarith
  have hsmall : 1/L ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  let S := Icc (c-11) (c+11) ×ˢ Icc (-(2/L)) (2/L)
  let R := Complex.measurableEquivRealProd ⁻¹' S
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hR : MeasurableSet R := hS.preimage Complex.measurableEquivRealProd.measurable
  have vol : volume R = ENNReal.ofReal (88/L) := by
    unfold R
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet,
      Measure.volume_eq_prod ℝ ℝ]
    unfold S
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ c + 11 - (c - 11))]
    congr 1
    ring
  refine ⟨R,hR,by rw [vol]; exact ENNReal.ofReal_lt_top,?_,?_⟩
  · rw [measureReal_def,vol,ENNReal.toReal_ofReal (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hL'.le
  intro r hr hr' z hz
  have hh (u : ℂ) (hu : u ∈ closedBall z r) : f u = 0 := by
    apply hzero
    by_contra! h
    apply hz
    have hdist : ‖u-z‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hu
    have hre : |u.re-z.re| ≤ r := (Complex.abs_re_le_norm (u-z)).trans hdist
    have him : |u.im-z.im| ≤ r := (Complex.abs_im_le_norm (u-z)).trans hdist
    obtain ⟨h₁,h₂⟩ := abs_le.mp hre
    obtain ⟨h₃,h₄⟩ := abs_le.mp him
    obtain ⟨h₅,h₆⟩ := abs_le.mp h.1
    obtain ⟨h₇,h₈⟩ := abs_le.mp h.2
    change (c-11 ≤ z.re ∧ z.re ≤ c+11) ∧ (-(2/L) ≤ z.im ∧ z.im ≤ 2/L)
    rw [show 2/L = 1/L + 1/L by ring]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [hh z (mem_closedBall_self hr.le), sub_zero]
  apply Real.circleAverage_const_on_circle
  intro u hu
  rw [abs_of_pos hr] at hu
  exact hh u (sphere_subset_closedBall hu)


private lemma wide_smaller {D : Set ℂ} {a c L : ℝ} (hD : IsCompact D) (hL : 200 ≤ L)
    (f : ℂ → ℂ) (hf : ∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤) :
    ‖trace D (w a c L) f‖ ≤ 3 * ‖trace D (wide_pw a c) f‖ := by
  classical
  obtain ⟨s,hs⟩ := roots hD hf
  let n := fun z : ℂ => (analyticOrderNatAt f z : ℂ)
  have htrace (W : ℂ → ℂ) : trace D W f = ∑ z ∈ s, n z * W z := by
    unfold trace
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · exact Finset.sum_congr rfl (fun z hz => ite_eq_left ((hs z).mp hz).1)
    · intro z hz
      simp only [Function.mem_support] at hz
      by_cases hzD : z ∈ D
      · refine (hs z).mpr ⟨hzD, apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
        intro he
        apply hz
        simp [hzD,he]
      · exact False.elim (hz (by simp [hzD]))
  rw [htrace,htrace]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Complex.re_le_norm _) (by norm_num : (0:ℝ) ≤ 3)))
  rw [Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  simp only [n,norm_mul,Complex.norm_natCast,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero]
  rw [mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (wide_dom a c L hL z) (by positivity)

theorem wide : ∃ A : ℝ, 0 < A ∧ ∀ {D : Set ℂ} {a c L : ℝ},
    IsCompact D → 1 ≤ a → a ≤ 10 → 200 ≤ L → Test D (w a c L) → Test D (w a c 100) →
    ∃ (W : ℂ → ℂ) (R : Set ℂ), Test D W ∧ MeasurableSet R ∧ volume R < ⊤ ∧
      volume.real R ≤ 1 ∧
      (∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0), (∀ z, ‖ZIFlow.ker W r z‖ ≤ A) ∧
        (∀ z, z ∉ R → ZIFlow.ker W r z = 0)) ∧
      ∀ (f : ℂ → ℂ), (∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤) →
        ‖trace D (w a c L) f‖ ≤ 3 * ‖trace D W f‖ := by
  obtain ⟨C,hC,hC'⟩ := ZIWeight.uniform
  obtain ⟨b,hb,hb'⟩ := mass_lower
  let B := C*100^2+30000
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B/b, by positivity,?_⟩
  intro D a c L hD ha ha' hL _ hw
  have hbound : ∀ z u : ℂ, ‖u‖ ≤ 1 →
      ‖wide_pw a c (z+u)+wide_pw a c (z-u)-2*wide_pw a c z‖ ≤ B*‖u‖^2 :=
    wide_approx _ _ _ (hC' a c 100 ha le_rfl)
  have hsup (z : ℂ) (hz : w a c 100 z = 0) : wide_pw a c z = 0 := by
    rw [← wide_dephase,hz,zero_mul]
  have ht : Test D (wide_pw a c) := by
    obtain ⟨hc,hcp,⟨ρ,hρ,hball⟩,_⟩ := hw
    have he : wide_pw a c = w a c 100 * (fun z : ℂ => wide_wave (-(100*z.re))) :=
      funext fun z => (wide_dephase _ _ _).symm
    refine ⟨?_,?_,⟨ρ,hρ,fun z hz => hball z (mt (hsup z) hz)⟩,B,hB,hbound⟩
    · rw [he]
      exact hc.mul (by unfold wide_wave; fun_prop)
    · rw [he]
      exact hcp.mul_right
  obtain ⟨_,hz,_⟩ := weight a c 100 (by linarith) (by norm_num)
  obtain ⟨R,hR,hfin,hvol,hzero⟩ := wide_rectangle a c 100 ha' le_rfl (wide_pw a c)
    (fun z h => hsup z (hz z h))
  refine ⟨wide_pw a c,R,ht,hR,hfin,hvol.trans (by norm_num),?_,wide_smaller hD hL⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/100)] with r hr
  refine ⟨ZIFlow.ker_est ht hb hB hbound hb' hr.1 (by linarith [hr.2]),?_⟩
  intro z hz'
  rw [ZIFlow.ker,hzero r hr.1 hr.2.le z hz',zero_div]

end
end ZJ3
end

section
namespace ZJ3
open Mesh12 Mesh12.Jensen Set MeasureTheory Real Filter

theorem major {D R : Set ℂ} {W f : ℂ → ℂ} {A m : ℝ}
    (hD : IsCompact D) (hR : MeasurableSet R) (hfin : volume R < ⊤)
    (hv : volume.real R ≤ 1) (hA : 0 < A) (hm : 0 ≤ m) (hw : Test D W)
    (hk : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0), (∀ z, ‖ZIFlow.ker W r z‖ ≤ A) ∧
      (∀ z, z ∉ R → ZIFlow.ker W r z = 0))
    (hf : ∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤)
    (hi : IntegrableOn (fun z => log ‖f z‖) D) :
    ‖trace D W f‖ ≤ A * (m + ‖∫ z in D ∩ R, ((max (|log ‖f z‖| - m) 0 : ℝ):ℂ)‖) := by
  have hi' : IntegrableOn (fun z => |log ‖f z‖|) (D ∩ R) := (hi.mono_set inter_subset_left).abs
  have hx : ‖trace D W f‖ ≤ A * ∫ z in D ∩ R, |log ‖f z‖| := by
    have ht := ZIFlow.limit hD hw hf hi 1
    simp only [mul_one] at ht
    apply le_of_tendsto ht.norm
    filter_upwards [hk] with r hr
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
      (inter_subset_left : D ∩ R ⊆ D) (fun z hz => by rw [hr.2 z (fun h => hz.2 ⟨hz.1,h⟩),mul_zero]),
      ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi'.const_mul A)
    exact ae_of_all _ fun z => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm A]
      exact mul_le_mul_of_nonneg_left (hr.1 z) (abs_nonneg _)
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  let g := fun z => max (|log ‖f z‖| - m) 0
  have hc : IntegrableOn (fun _ => m) (D ∩ R) :=
    integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_right) hfin).ne
  have hg : IntegrableOn g (D ∩ R) := (hi'.sub hc).pos_part
  have hle : (∫ z in D ∩ R, |log ‖f z‖|) ≤ ∫ z in D ∩ R, m + g z := by
    refine integral_mono_ae hi' (hc.add hg) ?_
    filter_upwards [ae_restrict_mem (hD.measurableSet.inter hR)] with z _
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  refine hle.trans ?_
  rw [integral_add hc hg,setIntegral_const,smul_eq_mul,integral_complex_ofReal,
    Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left hm
    ((measureReal_mono inter_subset_right hfin.ne).trans hv)) (le_abs_self _)

end ZJ3
end

section
namespace ZJ3
open MeasureTheory Set

private theorem dualMoment {ν : Measure ℂ} [IsFiniteMeasure ν] (hv : ν.real univ ≤ 1)
    {f : ℂ → ℂ} (hi : Integrable (fun z => ‖f z‖^2) ν) :
    ‖∫ z, f z ∂ν‖^2 ≤ ∫ z, ‖f z‖^2 ∂ν := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans
  let a := ∫ z, ‖f z‖ ∂ν
  have ha : 0 ≤ a := integral_nonneg fun _ => norm_nonneg _
  have hh : (∫ z, 2*a * ‖f z‖ ∂ν) ≤ ∫ z, ‖f z‖^2 + a^2 ∂ν := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      (hi.add (integrable_const _))
    exact ae_of_all _ fun z => by
      dsimp only [Pi.add_apply]
      linarith only [sq_nonneg (‖f z‖-a)]
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,smul_eq_mul] at hh
  change 2*a*a ≤ (∫ z, ‖f z‖^2 ∂ν) + ν.real univ * a^2 at hh
  change a^2 ≤ _
  linarith only [hh,mul_le_of_le_one_left (sq_nonneg a) hv]

theorem dual {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {S : Set ℂ} (hS : MeasurableSet S) (hfin : volume S < ⊤) (hv : volume.real S ≤ 1)
    {A B : ℝ} (hA : 0<A) (hB : 0≤B) {f : α → ℂ → ℂ} {g : α → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict S)))
    (hm : ∀ z ∈ S, Integrable (fun x => ‖f x z‖^2) μ ∧ (∫ x, ‖f x z‖^2 ∂μ) ≤ B)
    (hg : ∀ x, 0≤g x ∧ g x ≤ A*‖∫ z in S, f x z‖) : (∫ x, g x ^ 2 ∂μ) ≤ A^2*B := by
  let ν := volume.restrict S
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hfin⟩
  have hν : ν.real univ ≤ 1 := by simpa [ν,measureReal_def] using hv
  have hm' : ∀ᵐ z ∂ν, Integrable (fun x => ‖f x z‖^2) μ ∧ (∫ x, ‖f x z‖^2 ∂μ) ≤ B :=
    (ae_restrict_mem hS).mono hm
  let H := fun x z => ‖f x z‖ ^ 2
  have hme : AEStronglyMeasurable (Function.uncurry H) (μ.prod ν) := hf.norm.pow _
  have hint : Integrable (Function.uncurry H) (μ.prod ν) := by
    refine (integrable_prod_iff' hme).mpr ⟨hm'.mono fun _ h => h.1, ?_⟩
    apply (integrable_const B).mono' hme.norm.prod_swap.integral_prod_right'
    filter_upwards [hm'] with z hz
    have h0 (x : α) : 0 ≤ H x z := sq_nonneg _
    change ‖∫ x, ‖H x z‖ ∂μ‖ ≤ B
    simp_rw [show ∀ x, ‖H x z‖ = H x z from fun x => Real.norm_of_nonneg (h0 x)]
    rw [Real.norm_of_nonneg (integral_nonneg h0)]
    exact hz.2
  have ha : ∀ᵐ x ∂μ, g x^2 ≤ A^2 * ∫ z, H x z ∂ν := by
    filter_upwards [hint.prod_right_ae] with x hx
    apply (pow_le_pow_left₀ (hg x).1 (hg x).2 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (dualMoment hν (f := f x) hx) (sq_nonneg _)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hint.integral_prod_left.const_mul _) ha).trans
  simp only [Function.uncurry_apply_pair]
  rw [integral_const_mul, integral_integral_swap hint]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hA 2).le
  apply (integral_mono_ae hint.integral_prod_right (integrable_const B)
    (hm'.mono fun _ h => h.2)).trans
  rw [integral_const,smul_eq_mul]
  exact mul_le_of_le_one_left hB hν

end ZJ3
end

section
namespace ZJ3
open MeasureTheory Set Real Filter Mesh12

noncomputable def extra (k : ℝ) (u : ℂ) := max (|log ‖u‖| - 10*log k) 0

private lemma extra_le (k : ℝ) (hk : 1 ≤ k) (u : ℂ) (hu : ‖u‖ ≤ k^10) :
    extra k u ≤ |log ‖u‖ - log ‖u + ((2 / k^10 : ℝ):ℂ)‖| := by
  have hk' : 0 < k := by linarith
  unfold extra
  refine max_le ?_ (abs_nonneg _)
  by_cases hz : u = 0
  · simp only [hz,norm_zero,log_zero,abs_zero]
    exact (sub_nonpos.mpr (mul_nonneg (by norm_num) (log_nonneg hk))).trans (abs_nonneg _)
  have huo := norm_pos_iff.mpr hz
  have lo : log (1/k^10) = -(10*log k) := by rw [one_div,log_inv,log_pow]; norm_num
  have up : log ‖u‖ ≤ 10*log k := (log_le_log huo hu).trans (by rw [log_pow]; norm_num)
  by_cases hs : 1/k^10 ≤ ‖u‖
  · have h := log_le_log (by positivity) hs
    rw [lo] at h
    exact (sub_nonpos.mpr (abs_le.mpr ⟨h,up⟩)).trans (abs_nonneg _)
  have hm : 1/k^10 ≤ ‖u + ((2 / k^10 : ℝ):ℂ)‖ := by
    have h := norm_sub_norm_le ((2 / k^10 : ℝ):ℂ) (-u)
    rw [norm_neg,sub_neg_eq_add,add_comm, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    linarith [show 2/k^10 = 1/k^10+1/k^10 by ring]
  have hn := log_le_log (by positivity) hm
  rw [lo] at hn
  rcases le_total (log ‖u‖) 0 with h|h
  · rw [abs_of_nonpos h]
    exact le_trans (by linarith only [hn]) (neg_le_abs _)
  · rw [abs_of_nonneg h]
    exact (sub_nonpos.mpr up).trans (abs_nonneg _)

theorem excess_moment (B : ℝ) (hB : 0<B) : ∃ T:ℝ, 0<T ∧
    ∀ {α : Type} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (k : ℝ), 1 ≤ k → ∀ F : α → ℂ, AEMeasurable F μ → (∀ x, ‖F x‖ ≤ k^10) →
    (∀ (a:ℂ) (s:ℝ), 0<s → μ.real {x| ‖F x + a‖ ≤ s} ≤ B * sqrt (log k) * s) →
    Integrable (fun x => extra k (F x) ^ 2) μ ∧
    (∫ x, extra k (F x) ^ 2 ∂μ) ≤ T/k^2 := by
  obtain ⟨C,hC,h⟩ := ZIProb.logMoments
  refine ⟨C*(B+1)*2, by positivity, ?_⟩
  intro α _ μ _ k hk F hm hu hb
  have hk' : 0<k := by linarith
  let r := 2/k^10
  let G := fun x => F x + (r:ℂ)
  have hr : 0 < r := by unfold r; positivity
  have hg : AEMeasurable G μ := hm.add aemeasurable_const
  have ht : sqrt (log k) ≤ k := by
    have h1 : log k ≤ k := by linarith [log_le_sub_one_of_pos hk']
    exact (sqrt_le_iff.mpr ⟨hk'.le, h1.trans (by nlinarith)⟩)
  have hp (a : ℂ) (s:ℝ) (hs:0<s) : μ.real {x| ‖F x + a‖ ≤ s} ≤ (B+1)*k*s := by
    apply (hb a s hs).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ht (by positivity) (by positivity)) hs.le
  obtain ⟨_,hc,_,_,hi⟩ := h μ F G ((B+1)*k) r 1 (by positivity) hr.le one_pos le_rfl
    hm hg (by intro x; simp [G, Real.norm_of_nonneg hr.le])
    (by intro s hs; simpa using hp 0 s hs) (hp r)
  have hme : AEMeasurable (fun x => extra k (F x) ^ 2) μ :=
    ((hm.norm.log.abs.sub_const _).sup aemeasurable_const).pow_const _
  have hle (x : α) : extra k (F x)^2 ≤ |log ‖F x‖ - log ‖G x‖|^2 :=
    pow_le_pow_left₀ (le_max_right _ _) (extra_le k hk _ (hu x)) _
  have him : Integrable (fun x => extra k (F x)^2) μ :=
    hi.mono' hme.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  refine ⟨him,le_trans (integral_mono him hi hle) (hc.trans ?_)⟩
  unfold r
  calc
    _ = C*(B+1)*2 / k^9 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hk (by decide))
end ZJ3
end

section
namespace ZJ3
open Mesh12 Mesh12.Jensen ZIWindow Set MeasureTheory Filter Real

theorem fiber_cont {K:ℕ} {D V:Set ℂ} {G:ℂ → ℂ} (hi : D ⊆ interior V)
    (hy : Regular V (Y G K)) (u : Angle K → Angle K) (hu : Continuous u)
    {z:ℂ} (hz : z ∈ D) : Continuous (fun x => Y G K (u x) z) := by
  have hc : Continuous (fun x => (u x,z)) := hu.prodMk continuous_const
  exact continuousOn_univ.mp (ContinuousOn.comp
    (f := fun x => (u x,z)) (g := Function.uncurry (Y G K))
    hy.1 hc.continuousOn (fun _ _ => ⟨Set.mem_univ _,interior_subset (hi hz)⟩))

theorem tail (M:ℝ) (hM:0<M) : ∃ B C:ℝ, 0<B ∧ 0<C ∧
    ∀ᶠ K:ℕ in atTop, ∀ {D V:Set ℂ} {G:ℂ → ℂ} {a c L:ℝ},
    IsCompact D → D ⊆ interior V → V ⊆ SM23.Dom K → SM23.IsLogGamma G →
    Regular V (Y G K) → 1≤a → a≤10 → 200≤L → Test D (w a c L) → Test D (w a c 100) →
    ∀ u : Angle K → Angle K, Continuous u →
    (∀ z∈D, ∀ (s:ℂ) (b:ℝ), 0<b →
      (volume.restrict (cube (Fin (K+1)))).real {x | ‖Y G K (u x) z + s‖ ≤ b}
        ≤ M * sqrt (log K) * b) →
    (∫ x in cube (Fin (K+1)), (max (‖trace D (w a c L) (Y G K (u x))‖-B*log K) 0)^2)
      ≤ C/(K:ℝ)^2 := by
  obtain ⟨A,hA,hwide⟩ := wide
  obtain ⟨T,hT,hmom⟩ := excess_moment M hM
  refine ⟨3*A*10,(3*A)^2*T, by positivity,by positivity,?_⟩
  filter_upwards [SM23.mesh_upper,eventually_ge_atTop (1:ℕ)] with K hcap hk
  intro D V G a c L hD hi hDom hG hy ha ha' hL hw hw' u hu hsmall
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  obtain ⟨W,R,hW,hR,hfin,hvol,hkern,hmajor⟩ := hwide hD ha ha' hL hw hw'
  let μ := volume.restrict (cube (Fin (K+1)))
  let S := D ∩ R
  have hS : MeasurableSet S := hD.measurableSet.inter hR
  have hf : volume S < ⊤ := (measure_mono inter_subset_right).trans_lt hfin
  have hv : volume.real S ≤ 1 := (measureReal_mono inter_subset_right hfin.ne).trans hvol
  let f := fun (x : Angle K) (z:ℂ) => (extra K (Y G K (u x) z) : ℂ)
  have hp : IsProbabilityMeasure μ := ZIMix.probability _
  have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict S)) := by
    have hc : Continuous (fun a : Angle K × ℂ => (u a.1, a.2)) := by fun_prop
    have ht : ContinuousOn (Function.uncurry (fun x => Y G K (u x))) (cube (Fin (K+1)) ×ˢ S) :=
      ContinuousOn.comp (f := fun a : Angle K × ℂ => (u a.1, a.2))
        (g := Function.uncurry (Y G K)) hy.1 hc.continuousOn
        (fun _ h => ⟨mem_univ _,interior_subset (hi h.2.1)⟩)
    unfold μ
    rw [Measure.prod_restrict]
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (((ht.aemeasurable (measurableSet_Icc.prod hS)).norm.log.abs.sub_const _).sup
        aemeasurable_const)).aestronglyMeasurable
  rw [mul_div_assoc]
  refine dual (μ:=μ) hS hf hv (A:=3*A) (B:=T/(K:ℝ)^2) (by positivity) (by positivity) hm ?_ ?_
  · intro z hz
    have ht := hmom μ K hk' (fun x => Y G K (u x) z) (fiber_cont hi hy u hu hz.1).aemeasurable
      (fun x => hcap G hG z (hDom (interior_subset (hi hz.1))) (u x)) (hsmall z hz.1)
    have hnorm (x) : ‖f x z‖ = extra K (Y G K (u x) z) := by
      unfold f extra
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
    simpa only [hnorm] using ht
  intro x
  obtain ⟨_,_,hint⟩ := ZICost.cost hD hi hy (ZIArc.per K G)
  have han := fun z hz => hy.2.1 (u x) z (interior_subset (hi hz))
  have hb := major hD hR hfin hvol hA (mul_nonneg (by norm_num : (0:ℝ)≤10) (log_nonneg hk'))
    hW hkern han (hint _).1
  have hh : ‖trace D (w a c L) (Y G K (u x))‖ ≤
      3 * (A * (10*log K + ‖∫ z in S, f x z‖)) :=
    (hmajor _ han).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  exact ⟨le_max_right _ _, max_le (by linarith only [hh]) (by positivity)⟩

end ZJ3
end

section
noncomputable section
namespace ZJ3
open Mesh12 ZIWindow

-- The top-prime support observation and power estimate adapt the argument of Zi04.
private lemma cpow_bound {K p : ℕ} (hp : 1 ≤ p) (hpk : p ≤ K) (hk : K < 2*p)
    (z : ℂ) (hz : |z.im| * Real.log K ≤ 2) :
    ‖(p:ℂ)^(-1/2-Complex.I*z)‖^2 ≤ 2*Real.exp 4 / (K:ℝ) := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hk' : (K:ℝ) < 2*p := by exact_mod_cast hk
  have hpk' : (p:ℝ) ≤ K := by exact_mod_cast hpk
  have hK : 0 < (K:ℝ) := hp0.trans_le hpk'
  have hl := Real.log_nonneg hp'
  have hup : Real.log p * z.im ≤ 2 := calc
    _ ≤ Real.log p * |z.im| := mul_le_mul_of_nonneg_left (le_abs_self _) hl
    _ ≤ Real.log K * |z.im| :=
      mul_le_mul_of_nonneg_right (Real.log_le_log hp0 hpk') (abs_nonneg _)
    _ ≤ 2 := by rwa [mul_comm]
  rw [Complex.norm_natCast_cpow_of_pos hp, Real.rpow_def_of_pos hp0, sq, ← Real.exp_add]
  norm_num [Complex.I_mul_re]
  calc
    _ ≤ Real.exp (4 - Real.log p) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 4 / p := by rw [Real.exp_sub, Real.exp_log hp0]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hp0 hK]
      linarith only [mul_le_mul_of_nonneg_left hk'.le (Real.exp_pos 4).le]

private def swapScale := Real.sqrt (2 * Real.exp 4)
private def tone (p : ℕ) (v : ℝ) (z : ℂ) := ZI.e v * (p:ℂ)^(-1/2-Complex.I*z)

private lemma tone_bound {K : ℕ} {p : Fin (K+1)} (hp : p ∈ top K) (v : ℝ)
    {z : ℂ} (hz : |z.im| * Real.log K ≤ 2) :
    ‖tone p.val v z‖ ≤ swapScale / Real.sqrt K := by
  obtain ⟨_,hp',hkp⟩ := Finset.mem_filter.mp hp
  unfold tone swapScale
  rw [norm_mul,ZI.e_norm,one_mul,← Real.sqrt_div (by positivity)]
  exact Real.le_sqrt_of_sq_le (cpow_bound hp'.pos (Nat.le_of_lt_succ p.isLt) hkp z hz)

private lemma tone_change {K : ℕ} {p q : Fin (K+1)} (hp : p ∈ top K) (hq : q ∈ top K)
    (v c : ℝ) {z : ℂ} (hz : |z.im| * Real.log K ≤ 2) (hi : |z.im| ≤ 1/8)
    (hc : |z.re-c| ≤ 11) :
    let ω := Real.log p.val - Real.log q.val
    let h := c*ω/(2*Real.pi)
    ‖tone p.val (v+h) z - tone q.val v z‖ ≤ (swapScale / Real.sqrt K) * (24*|ω|) := by
  intro ω h
  have hs : 0 ≤ swapScale / Real.sqrt K := by unfold swapScale; positivity
  by_cases hsmall : 12*|ω| ≤ 1
  · let u : ℂ := (-1/2-Complex.I*(z-c)) * (ω:ℂ)
    have hnorm : ‖u‖ ≤ 12*|ω| := by
      unfold u
      rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have hm := Complex.norm_le_abs_re_add_abs_im (z-(c:ℂ))
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hm
      apply (norm_sub_le _ _).trans
      rw [norm_mul,Complex.norm_I,one_mul]
      norm_num
      linarith
    have hid : tone p.val (v+h) z = tone q.val v z * Complex.exp u := by
      have hp' : (p.val:ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.ne_zero
      have hq' : (q.val:ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.ne_zero
      have hh : 2*Real.pi*h = c*ω := by unfold h; field_simp
      unfold tone
      rw [ZI.e_add,Complex.cpow_def_of_ne_zero hp',Complex.cpow_def_of_ne_zero hq']
      unfold ZI.e u
      rw [hh,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
      congr 1
      simp only [ω,Complex.ofReal_sub,Complex.ofReal_mul,Complex.natCast_log]
      ring
    rw [hid,← mul_sub_one,norm_mul]
    exact mul_le_mul (tone_bound hq v hz)
      ((Complex.norm_exp_sub_one_le (hnorm.trans hsmall)).trans (by linarith))
      (norm_nonneg _) hs
  · refine (norm_sub_le _ _).trans ((add_le_add (tone_bound hp _ hz) (tone_bound hq _ hz)).trans ?_)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith) hs

private def base {K : ℕ} (n : ℕ) (x : Fin (K+1) → ℝ) :=
  Mesh12.e (∑ p : Fin (K+1), (n.factorization p.val:ℝ) *
    (if K < p.val^2 then 2*Real.pi*x p else 0))

private lemma base_prime {K : ℕ} (p : Fin (K+1)) (hp : p.val.Prime)
    (ht : K < 2*p.val) (x : Angle K) : base p.val x = ZI.e (x p) := by
  have hK : K < p.val^2 := by nlinarith [hp.two_le]
  unfold base
  rw [Finset.sum_eq_single p]
  · simp [hp.factorization_self, hK]
    rfl
  · intro q _ hne
    have hne' : q.val ≠ p.val := fun h => hne (Fin.ext h)
    simp [hp.factorization, Finsupp.single_eq_of_ne hne']
  · simp

private lemma F_difference {K : ℕ} (S : Finset (Fin (K+1))) (ht : S ⊆ top K)
    (x y : Angle K) (hyx : ∀ p, p ∉ S → y p = x p) (z : ℂ) :
    F K y z - F K x z =
      ∑ p ∈ S, (tone p.val (y p) z - tone p.val (x p) z) := by
  let f (n : ℕ) (v : Angle K) := base n v * (n:ℂ)^(-1/2-Complex.I*z)
  have htop (p) (hp : p ∈ S) := (Finset.mem_filter.mp (ht hp)).2
  have hsub : S.image Fin.val ⊆ Finset.Icc 1 K := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨(htop p hp).1.pos, Nat.le_of_lt_succ p.isLt⟩
  have hzero (n : ℕ) (hn : n ∈ Finset.Icc 1 K) (hne : n ∉ S.image Fin.val) :
      f n y - f n x = 0 := by
    have hy : base n y = base n x := by
      apply congrArg Mesh12.e
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∈ S
      · have hd : ¬p.val ∣ n := by
          obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
          have hlt := (htop p hp).2
          rintro ⟨m, hm⟩
          have hne' : n ≠ p.val := fun h => hne (Finset.mem_image.mpr ⟨p,hp,h.symm⟩)
          have h₀ : m ≠ 0 := by rintro rfl; simp at hm; omega
          have h₁ : m ≠ 1 := by rintro rfl; simp at hm; omega
          have hm' : 2*p.val ≤ n := by
            rw [hm, mul_comm 2]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        simp [Nat.factorization_eq_zero_of_not_dvd hd]
      · rw [hyx p hp]
    simp only [f,hy,sub_self]
  change (∑ n ∈ Finset.Icc 1 K, f n y) - (∑ n ∈ Finset.Icc 1 K, f n x) = _
  rw [← Finset.sum_sub_distrib,← Finset.sum_subset hsub hzero,
    Finset.sum_image (Fin.val_injective.injOn)]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [f,tone,base_prime p (htop p hp).1 (htop p hp).2]

private lemma F_change {K : ℕ} {p q : Fin (K+1)} (hp : p ∈ top K) (hq : q ∈ top K)
    (hne : p ≠ q) (c : ℝ) (x : Angle K) {z : ℂ} (hz : |z.im| * Real.log K ≤ 2)
    (hi : |z.im| ≤ 1/8) (hc : |z.re-c| ≤ 11) :
    let ω := Real.log p.val - Real.log q.val
    let h := c*ω/(2*Real.pi)
    let y := fun i => if i=p then x q + h else if i=q then x p - h else x i
    ‖F K y z - F K x z‖ ≤ (swapScale / Real.sqrt K) * (48*|ω|) := by
  intro ω h y
  have hd := F_difference {p,q} (by
    intro i hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact hp
    · exact hq) x y (by
    intro i h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp only [y,ite_eq_right h.1,ite_eq_right h.2]) z
  rw [Finset.sum_pair hne,show y p = x q + h by simp [y],
    show y q = x p - h by simp [y,hne.symm]] at hd
  have hd' : F K y z - F K x z = (tone p.val (x q+h) z - tone q.val (x q) z) +
      (tone q.val (x p-h) z - tone p.val (x p) z) := by rw [hd]; ring
  have h1 := tone_change hp hq (x q) c hz hi hc
  have h2 := tone_change hq hp (x p) c hz hi hc
  dsimp only at h2
  rw [show Real.log q.val - Real.log p.val = -ω by unfold ω; ring,abs_neg,mul_neg,neg_div,
    ← sub_eq_add_neg] at h2
  rw [hd']
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by unfold ω; ring))

theorem swap : ∃ A : ℝ, 0 < A ∧ ∀ᶠ K : ℕ in Filter.atTop, ∀ (t : ℝ), 0 < t →
    let l := 2 * Real.sqrt t
    (∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    let L := 2 * (deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re + 11/5
    ∀ p ∈ top K, ∀ q ∈ top K, p ≠ q →
    ∀ (c : ℝ) (x : Angle K) (z : ℂ), z ∈ box t l → |z.im| ≤ 2/L → |z.re-c| ≤ 11 →
    let ω := Real.log (p.val:ℝ) - Real.log (q.val:ℝ)
    let h := c*ω/(2*Real.pi)
    let y := fun i => if i=p then x q + h else if i=q then x p - h else x i
    ‖Y G K y z - Y G K x z‖ ≤ A * |ω| / Real.sqrt K := by
  obtain ⟨B,hB,hbound⟩ := ZIGamma.bounds
  refine ⟨96*B*swapScale,by unfold swapScale; positivity,?_⟩
  filter_upwards [hbound] with K hK
  intro t ht l hw G hG L p hp q hq hne c x z hz hy hc ω h y
  obtain ⟨hz',hG₁,hG₂⟩ := (hK t ht hw G hG).2 z hz hy
  let D := (swapScale / Real.sqrt K) * (48*|ω|)
  have h1 : ‖F K y z - F K x z‖ ≤ D := F_change hp hq hne c x hz' hz.2.2 hc
  have h2 : ‖F K y (star z) - F K x (star z)‖ ≤ D := by
    exact F_change hp hq hne c x (z := star z) (by simpa using hz') (by simpa using hz.2.2)
      (by simpa using hc)
  have he : Y G K y z - Y G K x z =
      Complex.exp (Complex.I*SM23.th G z) * (F K y z - F K x z) +
      Complex.exp (-Complex.I*SM23.th G z) * star (F K y (star z) - F K x (star z)) := by
    unfold Y
    rw [star_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star]
  exact (add_le_add (mul_le_mul hG₁ h1 (norm_nonneg _) hB.le)
    (mul_le_mul hG₂ h2 (norm_nonneg _) hB.le)).trans_eq (by unfold D; ring)

end ZJ3
end
end

section
namespace ZJ3
open ZIWindow

private lemma loggap {K p q : ℕ} (hp : 1 ≤ p) (hpq : p < q)
    (hq : q ≤ K) (hkp : K < 2*p) :
    1/(K:ℝ) ≤ |Real.log p - Real.log q| ∧ |Real.log p - Real.log q| ≤ 1 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hpq' : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
  have hq' : (q:ℝ) ≤ K := by exact_mod_cast hq
  have hkp' : (K:ℝ) < 2*p := by exact_mod_cast hkp
  have hq0 : 0 < (q:ℝ) := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp' hq0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hq0 hp')
  rw [Real.log_div hp'.ne' hq0.ne'] at h1
  rw [Real.log_div hq0.ne' hp'.ne'] at h2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp' (by linarith : (p:ℝ) ≤ q)))]
  constructor
  · refine (one_div_le_one_div_of_le hq0 hq').trans ?_
    have h : (1:ℝ)/q + (p:ℝ)/q ≤ 1 := by
      rw [← add_div,div_le_one hq0]
      linarith
    linarith
  · have h : (q:ℝ)/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
    linarith

theorem scale : ∀ᶠ K : ℕ in Filter.atTop, 200 ≤ Real.log K ∧
    ∀ p ∈ top K, ∀ q ∈ top K, p ≠ q →
    let ω := Real.log (p.val:ℝ) - Real.log (q.val:ℝ)
    let d := |ω| * Real.sqrt (Real.log K / K)
    1/(K:ℝ)^2 ≤ d ∧ d ≤ 1/2 ∧ 1 ≤ Real.log (2/d) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (Filter.eventually_ge_atTop 200),
    Filter.eventually_ge_atTop 1] with K h hk
  change 200 ≤ Real.log K at h
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (K:ℝ) := by linarith
  have hl : 0 ≤ Real.log K := by linarith
  have hlow : 1/(K:ℝ) ≤ Real.sqrt (Real.log K / K) := by
    apply Real.le_sqrt_of_sq_le
    field_simp
    nlinarith
  have hupp : Real.sqrt (Real.log K / K) ≤ 1/2 := by
    have hb := Real.sum_le_exp_of_nonneg hl 3
    rw [Real.exp_log hk0] at hb
    norm_num [Finset.sum_range_succ,Nat.factorial] at hb
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num,(div_le_iff₀ hk0).mpr ?_⟩
    nlinarith
  refine ⟨h,?_⟩
  intro p hp q hq hne ω d
  obtain ⟨_,hp0,hkp⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hq0,hkq⟩ := Finset.mem_filter.mp hq
  have hgap : 1/(K:ℝ) ≤ |ω| ∧ |ω| ≤ 1 := by
    have hne' : p.val ≠ q.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hne' with hlt|hgt
    · exact loggap hp0.pos hlt (Nat.le_of_lt_succ q.isLt) hkp
    · unfold ω
      rw [abs_sub_comm]
      exact loggap hq0.pos hgt (Nat.le_of_lt_succ p.isLt) hkq
  have hd : 1/(K:ℝ)^2 ≤ d := by
    convert mul_le_mul hgap.1 hlow (by positivity) (abs_nonneg _) using 1
    ring
  have hd' : d ≤ 1/2 := by
    exact (mul_le_mul hgap.2 hupp (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨hd,hd',?_⟩
  have hpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have he : (2:ℝ)*2 ≤ 2/d := (le_div_iff₀ hpos).mpr (by linarith)
  refine le_trans ?_ (Real.log_le_log (by norm_num) he)
  rw [Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

theorem prod (A B : ℝ) {K : ℕ} (hk : 0 < K) (ω : ℝ) :
    B * Real.sqrt (Real.log K) * (A * |ω| / Real.sqrt K) =
    B * A * (|ω| * Real.sqrt (Real.log K / K)) := by
  rw [Real.sqrt_div (Real.log_nonneg (by exact_mod_cast hk : 1 ≤ (K:ℝ)))]
  ring

end ZJ3
end

section
namespace ZJ3
open Real MeasureTheory

theorem first (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ ∀ {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (K : ℕ) (ω : ℝ), 0 < K → 1 ≤ log K →
    let d := |ω| * sqrt (log K / K)
    0 < d → d ≤ 1/2 → 1 ≤ log (2/d) →
    ∀ (F G : α → ℂ), AEMeasurable F μ → AEMeasurable G μ →
    (∀ x, ‖F x-G x‖ ≤ A*|ω|/sqrt K) →
    (∀ s : ℝ, 0 < s → μ.real {x | ‖F x‖ ≤ s} ≤ B*sqrt (log K)*s) →
    (∀ s : ℝ, 0 < s → μ.real {x | ‖G x‖ ≤ s} ≤ B*sqrt (log K)*s) →
    let H := fun x => |log ‖F x‖ - log ‖G x‖|
    Integrable H μ ∧ (∫ x, H x ∂μ) ≤ T*d*log (2/d) := by
  obtain ⟨C,hC,hm⟩ := ZIProb.logMoments
  refine ⟨C*(B*A+1),by positivity,?_⟩
  intro α _ μ _ K ω hk hl d hd hd' hlog F G hF hG hfg hf hg H
  have hl' : 0 < log K := zero_lt_one.trans_le hl
  have h := hm μ F G (B*sqrt (log K)) (A*|ω|/sqrt K) d (by positivity) (by positivity)
    hd (by linarith) hF hG hfg hf hg
  refine ⟨h.2.2.2.1,h.1.trans ?_⟩
  rw [prod A B hk ω]
  change C * (B*A*d * log (2/d) + d) ≤ _
  have he : d ≤ d * log (2/d) := le_mul_of_one_le_right hd.le hlog
  exact (mul_le_mul_of_nonneg_left (add_le_add_right he _) hC.le).trans_eq (by ring)

end ZJ3
end

section
namespace ZJ3
open ZIWindow Mesh12 MeasureTheory

private theorem excessBound (q : ℝ) (hq : 0 ≤ q) (u v : ℂ) :
    |‖v‖^2 - ‖u‖^2| ≤ 4*q*‖v-u‖ + 8*((max (‖u‖-q) 0)^2 + (max (‖v‖-q) 0)^2) := by
  let e := max (‖u‖-q) 0
  let f := max (‖v‖-q) 0
  have he : ‖u‖-q ≤ e := le_max_left _ _
  have hf : ‖v‖-q ≤ f := le_max_left _ _
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hv hu)]
  rcases le_total (‖v‖+‖u‖) (4*q) with h | h
  · exact (mul_le_mul h (abs_norm_sub_norm_le v u) (abs_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hs : ‖v‖+‖u‖ ≤ 2*(e+f) := by linarith
  have hd : |‖v‖-‖u‖| ≤ 2*(e+f) := abs_le.mpr ⟨by linarith,by linarith⟩
  apply (mul_le_mul hs hd (abs_nonneg _) ((add_nonneg hv hu).trans hs)).trans
  apply le_add_of_nonneg_of_le (by positivity)
  change 2*(e+f)*(2*(e+f)) ≤ 8*(e^2+f^2)
  linarith [sq_nonneg (e-f)]

theorem finish (A B C : ℝ) (hA : 0<A) (hB : 0<B) (hC : 0<C) :
    ∃ T : ℝ, 0<T ∧ ∀ {K : ℕ} {d : ℝ}, 0 < K → 1 ≤ Real.log K → 1/(K:ℝ)^2 ≤ d →
    1 ≤ Real.log (2/d) → ∀ (u v : Angle K → ℂ), Continuous u → Continuous v →
    let L := Real.log K
    let S := cube (Fin (K+1))
    (∫ x in S, ‖v x - u x‖) ≤ A*L*d*Real.log (2/d) →
    (∫ x in S, (max (‖u x‖-B*L) 0)^2) ≤ C/(K:ℝ)^2 →
    (∫ x in S, (max (‖v x‖-B*L) 0)^2) ≤ C/(K:ℝ)^2 →
    let D := fun x => L*‖v x-u x‖ + |‖v x‖^2 - ‖u x‖^2|
    IntegrableOn D S ∧ (∫ x in S,D x) ≤ T*L^2*d*Real.log (2/d) := by
  refine ⟨(1+4*B)*A + 16*C,by positivity,?_⟩
  intro K d hK hL hd hr u v hu hv L S hdiff htu htv D
  have hL' : 1 ≤ L := hL
  have hLp : 0 < L := zero_lt_one.trans_le hL'
  have hdp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have htail : C/(K:ℝ)^2 ≤ C*L^2*d*Real.log (2/d) := by
    calc
      _ = C*(1/(K:ℝ)^2) := by ring
      _ ≤ C*d := mul_le_mul_of_nonneg_left hd hC.le
      _ ≤ C*L^2*d := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC.le (one_le_pow₀ hL')) hdp.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hr
  let W := (1+4*B)*L
  let f := fun x => ‖v x-u x‖
  let p := fun (w : Angle K → ℂ) x => (max (‖w x‖-B*L) 0)^2
  have ic : IsCompact S := isCompact_Icc
  have iD : IntegrableOn D S :=
    (show Continuous D by unfold D; fun_prop).continuousOn.integrableOn_compact ic
  have if' : Integrable f (volume.restrict S) :=
    (hv.sub hu).norm.continuousOn.integrableOn_compact ic
  have ip (w : Angle K → ℂ) (hw : Continuous w) : Integrable (p w) (volume.restrict S) :=
    (show Continuous (p w) by unfold p; fun_prop).continuousOn.integrableOn_compact ic
  have ip' : Integrable (fun x => 8*(p u x+p v x)) (volume.restrict S) :=
    ((ip u hu).add (ip v hv)).const_mul 8
  refine ⟨iD,?_⟩
  calc
    _ ≤ ∫ x in S, W*f x + 8*(p u x + p v x) := by
      apply integral_mono iD.integrable
        ((if'.const_mul W).add ip')
      intro x
      dsimp only [D,W,f,p,Pi.add_apply]
      linarith only [excessBound (B*L) (by positivity) (u x) (v x)]
    _ = W*(∫ x in S, f x) + 8*((∫ x in S, p u x) + (∫ x in S, p v x)) := by
      rw [integral_add (if'.const_mul W) ip',
        integral_const_mul,integral_const_mul,integral_add (ip u hu) (ip v hv)]
    _ ≤ W*(A*L*d*Real.log (2/d)) + 8*(C*L^2*d*Real.log (2/d)+C*L^2*d*Real.log (2/d)) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hdiff (by unfold W; positivity))
           (mul_le_mul_of_nonneg_left (add_le_add (htu.trans htail) (htv.trans htail)) (by norm_num))
    _ = _ := by unfold W; ring

end ZJ3
end

section
namespace ZJ3
open Mesh12 Mesh12.Jensen ZIWindow Set MeasureTheory Metric Filter
open Real (log)
open scoped Topology

theorem traceCont {K : ℕ} {D V : Set ℂ} {G W : ℂ → ℂ} (hD : IsCompact D)
    (hi : D ⊆ interior V) (hy : Regular V (Y G K)) (hw : Test D W) :
    Continuous (fun x => trace D W (Y G K x)) :=
  ZICost.cont hD hi hy (ZIArc.per K G) hw

private theorem kerStrip {a c L : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 10) (hL : 100 ≤ L) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z : ℂ, ¬ |z.re-c| ≤ 11 → ZIFlow.ker (w a c L) r z = 0 := by
  obtain ⟨_,hz,_⟩ := weight a c L (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with r hr
  intro z h
  have hh (u : ℂ) (hu : u ∈ closedBall z r) : w a c L u = 0 := by
    apply hz
    left
    by_contra! h'
    apply h
    have hd : ‖u-z‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hu
    have hre : |u.re-z.re| ≤ r := (Complex.abs_re_le_norm (u-z)).trans hd
    obtain ⟨h₁,h₂⟩ := abs_le.mp hre
    obtain ⟨h₃,h₄⟩ := abs_le.mp h'
    exact abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.2]⟩
  have hav : Real.circleAverage (w a c L) z r = 0 := by
    apply Real.circleAverage_const_on_circle
    intro u hu
    rw [abs_of_pos hr.1] at hu
    exact hh u (sphere_subset_closedBall hu)
  rw [ZIFlow.ker, hav, hh z (mem_closedBall_self hr.1.le), sub_zero, zero_div]

theorem diff : ∃ H:ℝ, 0<H ∧ ∀ {K : ℕ} {D V : Set ℂ} {G : ℂ → ℂ} {a c L B : ℝ},
    IsCompact D → D ⊆ interior V → Regular V (Y G K) → 1 ≤ a → a ≤ 10 → 100 ≤ L →
    Test D (w a c L) → 0 ≤ B → ∀ (v u : Angle K → Angle K), Continuous v → Continuous u →
    (∀ z ∈ D, |z.im| ≤ 2/L → |z.re-c| ≤ 11 →
      let d := fun x => |log ‖Y G K (v x) z‖ - log ‖Y G K (u x) z‖|
      IntegrableOn d (cube (Fin (K+1))) ∧ (∫ x in cube (Fin (K+1)), d x) ≤ B) →
    (∫ x in cube (Fin (K+1)),
      ‖trace D (w a c L) (Y G K (v x)) - trace D (w a c L) (Y G K (u x))‖) ≤ H*L*B := by
  obtain ⟨H,hH,hkern⟩ := ZIWindow.kernels
  refine ⟨H,hH,?_⟩
  intro K D V G a c L B hD hi hy ha ha' hL hw hB v u hv hu hm
  obtain ⟨R,A,t,hR,hfin,hstrip,ht,hvol,hA,hJ,hk⟩ := hkern ha ha' hL hw
  let S := R ∩ {z : ℂ | |z.re-c| ≤ 11}
  have hS : MeasurableSet S := hR.inter (measurableSet_le (by fun_prop) measurable_const)
  have hfin' : volume S < ⊤ := (measure_mono inter_subset_left).trans_lt hfin
  have hvol' : volume.real S ≤ t := (measureReal_mono inter_subset_left hfin.ne).trans hvol
  have hk' : ∀ᶠ r in 𝓝[>] (0:ℝ), (∀ z, ‖ZIFlow.ker (w a c L) r z‖ ≤ A) ∧
      (∀ z, z ∉ S → ZIFlow.ker (w a c L) r z = 0) := by
    filter_upwards [hk,kerStrip (c := c) ha ha' hL] with r hr hs
    refine ⟨hr.1,fun z hz => ?_⟩
    by_cases h : z ∈ R
    · exact hs z (fun h' => hz ⟨h,h'⟩)
    exact hr.2 z h
  let f := fun (x : Angle K) (z : ℂ) => (log ‖Y G K x z‖ : ℂ)
  have hmeas (s : Angle K → Angle K) (hs : Continuous s) :
      AEStronglyMeasurable (Function.uncurry (fun x => f (s x)))
        ((cubeMeasure (Fin (K+1))).prod (volume.restrict D)) := by
    have hc : Continuous (fun a : Angle K × ℂ => (s a.1, a.2)) := by fun_prop
    have ht : ContinuousOn (Function.uncurry (fun x => Y G K (s x))) (cube (Fin (K+1)) ×ˢ D) :=
      ContinuousOn.comp (f := fun a : Angle K × ℂ => (s a.1, a.2))
        (g := Function.uncurry (Y G K)) hy.1 hc.continuousOn
        (fun _ h => ⟨mem_univ _,interior_subset (hi h.2)⟩)
    unfold cubeMeasure
    rw [Measure.prod_restrict]
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (ht.aemeasurable (measurableSet_Icc.prod hD.measurableSet)).norm.log).aestronglyMeasurable
  have hf : AEStronglyMeasurable (Function.uncurry (fun x z => f (v x) z - f (u x) z))
      ((cubeMeasure (Fin (K+1))).prod (volume.restrict D)) :=
    (hmeas v hv).sub (hmeas u hu)
  let : IsProbabilityMeasure (cubeMeasure (Fin (K+1))) := ZIMix.probability _
  let g := fun x => trace D (w a c L) (Y G K (v x)) - trace D (w a c L) (Y G K (u x))
  have htr : ∀ x, Tendsto (fun r => ∫ z in D, (f (v x) z - f (u x) z) *
      ZIFlow.ker (w a c L) r z) (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by
    intro x
    obtain ⟨_,_,hint⟩ := ZICost.cost hD hi hy (ZIArc.per K G)
    have hx (y : Angle K) :
        Tendsto (fun r => ∫ z in D, f y z * ZIFlow.ker (w a c L) r z) (𝓝[>] (0:ℝ))
          (𝓝 (trace D (w a c L) (Y G K y))) := by
      simpa only [f, mul_one] using ZIFlow.limit hD hw
        (fun z hz => hy.2.1 y z (interior_subset (hi hz))) (hint y).1 1
    refine ((hx (v x)).sub (hx (u x))).congr' ?_
    filter_upwards [hk] with r hr
    have hI (y : Angle K) : IntegrableOn (fun z => f y z * ZIFlow.ker (w a c L) r z) D :=
      (Complex.ofRealCLM.integrable_comp (hint y).1.integrable).mul_bdd
        (ZIFlow.ker_meas hD hw r) (ae_of_all _ hr.1)
    simp only [← integral_sub (hI (v x)).integrable (hI (u x)).integrable,sub_mul]
  have hh := ZITransfer.transfer (μ := cubeMeasure (Fin (K+1))) hD hS hfin' ht hvol'
    hA hB (p := 1) (Or.inl rfl) hf (fun z hz => by
      simpa only [cubeMeasure,IntegrableOn,f,pow_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        using hm z hz.1 (hstrip z hz.2.1) hz.2.2) hk' htr
  simp only [pow_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hJ hB)

end ZJ3
end

set_option maxHeartbeats 1400000 in
theorem Conjectures.TriangleLogSaving.Zj03 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
∀ P : Finset (Fin (K+1)), P ⊆ top → top.card ≤ 2*P.card →
  ∀ p ∈ top, ∀ q ∈ top, p ≠ q → p ∉ P → q ∉ P →
  ∀ (x : Fin (K+1) → ℝ) (j : ℕ), j ∈ J →
    let u := fun (y : Fin (K+1) → ℝ) (i : Fin (K+1)) => if i ∈ P then y i else x i
    let ω := Real.log (p.val:ℝ)-Real.log (q.val:ℝ)
    let d := |ω| * Real.sqrt (Real.log K/K)
    let θ₀ := c j * ω / (2*Real.pi)
    let v := fun (y : Fin (K+1) → ℝ) (i : Fin (K+1)) =>
      if i = p then x q + θ₀ else if i = q then x p - θ₀ else u y i
    let D := fun y => Real.log K * ‖W (Y (v y)) j - W (Y (u y)) j‖ +
      |X (v y) j - X (u y) j|
    MeasureTheory.IntegrableOn D B ∧
    (∫ y in B, D y) ≤ C*(Real.log K)^2*d*Real.log (2/d)) := by
  obtain ⟨A,hA,hswap⟩ := ZJ3.swap
  obtain ⟨M,hM,hball⟩ := ZIMix.balls
  obtain ⟨T,hT,hfirst⟩ := ZJ3.first A M hA hM
  obtain ⟨H,hH,hdiff⟩ := ZJ3.diff
  obtain ⟨U,E,hU,hE,htail⟩ := ZJ3.tail M hM
  obtain ⟨C,hC,hfinish⟩ := ZJ3.finish (H*3*T) U E (by positivity) hU hE
  obtain ⟨_,_,hgam⟩ := ZIGamma.bounds
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (((Mesh12.setup.and ZIFlow.scales).and (hswap.and hball)).and
      (htail.and (hgam.and ZJ3.scale)))
  refine ⟨C,hC,max N 100,by omega,?_⟩
  intro K t hK ht l hwin G hg₀ hg θ vder a R e F Y g L J c h w W X B top P hP hcard
    p hp q hq hpq hpP hqP x j hj u ω d θ₀ v D
  obtain ⟨⟨⟨hSetup,hk,hscale⟩,hs,hb⟩,htl,hga,hlog,hsz⟩ := hN K (by omega)
  have hG : SM23.IsLogGamma G := ⟨hg₀,hg⟩
  obtain ⟨_,hL,⟨V,hV,hi,hDom⟩,hcen⟩ := hSetup t ht hwin G hG
  obtain ⟨ha,ha',hupper⟩ := hscale t ht hwin G hG
  obtain ⟨hl,hr⟩ := hcen j hj
  have hy := Mesh12.regular K hk G hG V hV hDom
  obtain ⟨hD,hw,heq⟩ := Mesh12.window (by linarith : 0 < a) hL hl hr
  have hw' := (Mesh12.window (by linarith : 0 < a) (le_refl (100:ℝ)) hl hr).2.1
  have hlarge : 200 ≤ L := hlog.trans (hga t ht hwin G hG).1
  have hk' : 0<K := by omega
  have hlg : 1 ≤ Real.log K := by linarith
  obtain ⟨hd,hd',hdL⟩ := hsz p hp q hq hpq
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hlog0 : 0 < Real.log (2/d) := lt_of_lt_of_le one_pos hdL
  have cu : Continuous u := by
    apply continuous_pi
    intro i
    by_cases hpi : i ∈ P
    · simpa only [u,ite_eq_left hpi] using (continuous_apply i : Continuous (fun y : ZIWindow.Angle K => y i))
    · simpa only [u,ite_eq_right hpi] using (continuous_const : Continuous (fun _ : ZIWindow.Angle K => x i))
  have cv : Continuous v := by
    apply continuous_pi
    intro i
    by_cases hip : i = p
    · simp only [v, ite_eq_left hip]; exact continuous_const
    by_cases hiq : i = q
    · simp only [v, ite_eq_right hip, ite_eq_left hiq]; exact continuous_const
    simpa only [v, ite_eq_right hip, ite_eq_right hiq, Function.comp_def] using (continuous_apply i).comp cu
  let Z := Mesh12.box t l
  let μ := MeasureTheory.volume.restrict (Mesh12.cube (Fin (K+1)))
  have hμ : MeasureTheory.IsProbabilityMeasure μ := ZIMix.probability _
  have bu (z:ℂ) (_:z∈Z) (s:ℂ) (b:ℝ) (hb':0<b) :
      μ.real {y | ‖Mesh12.Y G K (u y) z + s‖ ≤ b} ≤ M * Real.sqrt (Real.log K) * b :=
    hb t ht hwin G hG P hP hcard x z s b hb'
  have bv (z:ℂ) (_:z∈Z) (s:ℂ) (b:ℝ) (hb':0<b) :
      μ.real {y | ‖Mesh12.Y G K (v y) z + s‖ ≤ b} ≤ M * Real.sqrt (Real.log K) * b := by
    have hv : v = fun (y:ZIWindow.Angle K) i => if i ∈ P then y i else v x i := by
      funext y i
      by_cases hip : i = p
      · subst i; simp [hpP, v]
      by_cases hiq : i = q
      · subst i; simp [hqP, v]
      by_cases hit : i ∈ P <;> simp [hit, hip, hiq, v, u]
    exact (show μ.real {y | ‖Mesh12.Y G K (v y) z + s‖ ≤ b} =
      μ.real {y | ‖Mesh12.Y G K (fun i => if i ∈ P then y i else v x i) z + s‖ ≤ b}
      from congrArg (fun w' : ZIWindow.Angle K → ZIWindow.Angle K =>
        μ.real {y | ‖Mesh12.Y G K (w' y) z + s‖ ≤ b}) hv).le.trans
        (hb t ht hwin G hG P hP hcard (v x) z s b hb')
  let f := fun y => Mesh12.Jensen.trace Z (Mesh12.w a (c j) L) (Mesh12.Y G K y)
  have cf : Continuous f := ZJ3.traceCont hD hi hy hw
  have ew (y : ZIWindow.Angle K) : W (Y y) j = f y := heq (Mesh12.Y G K y)
  have ex (y : ZIWindow.Angle K) : X y j = ‖f y‖^2 := congrArg (fun z : ℂ => ‖z‖^2) (ew y)
  have deq : D = fun y => Real.log K * ‖f (v y) - f (u y)‖ + |‖f (v y)‖^2 - ‖f (u y)‖^2| := by
    funext y
    unfold D
    rw [ew,ew,ex,ex]
  rw [deq]
  refine hfinish hk' hlg hd hdL (fun y => f (u y)) (fun y => f (v y))
    (cf.comp cu) (cf.comp cv) ?_
    (htl hD hi hDom hG hy ha ha' hlarge hw hw' u cu bu)
    (htl hD hi hDom hG hy ha ha' hlarge hw hw' v cv bv)
  have hi1 : H*L*(T*d*Real.log (2/d)) ≤ H*3*T*Real.log K*d*Real.log (2/d) := by
    calc
      _ ≤ H*(3*Real.log K)*(T*d*Real.log (2/d)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hH.le) (by positivity)
      _ = _ := by ring
  apply le_trans _ hi1
  apply hdiff hD hi hy ha ha' hL hw (by positivity) v u cv cu
  intro z hz him hre
  have ub (y) : ‖Mesh12.Y G K (v y) z - Mesh12.Y G K (u y) z‖ ≤ A*|ω|/Real.sqrt K := by
    have up : u y p = x p := ite_eq_right hpP
    have uq : u y q = x q := ite_eq_right hqP
    simpa only [up,uq] using hs t ht hwin G hG p hp q hq hpq (c j) (u y) z hz him hre
  exact hfirst μ K ω hk' hlg hd0 hd' hdL (fun y => Mesh12.Y G K (v y) z)
    (fun y => Mesh12.Y G K (u y) z) (ZJ3.fiber_cont hi hy v cv hz).aemeasurable
    (ZJ3.fiber_cont hi hy u cu hz).aemeasurable ub
    (fun s hs => by simpa using bv z hz 0 s hs) (fun s hs => by simpa using bu z hz 0 s hs)
