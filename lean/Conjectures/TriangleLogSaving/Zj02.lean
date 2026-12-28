import Conjectures.TriangleLogSaving.Zi04
import Conjectures.TriangleLogSaving.Zj01

section
namespace ZJ2
open Mesh12 ZIWindow

-- As in SM12.Regular, conjugate twice, so the resulting polynomial is holomorphic.
theorem poly_an (K : ℕ) (x : Angle K) (z : ℂ) :
    AnalyticAt ℂ (F K x) z ∧ AnalyticAt ℂ (fun v => star (F K x (star v))) z := by
  have hf (u : ℂ) : AnalyticAt ℂ (F K x) u := by
    unfold F
    apply Finset.analyticAt_fun_sum
    intro n hn
    have h : (n:ℂ) ∈ Complex.slitPlane := Or.inl (by
      rw [Complex.natCast_re]
      exact_mod_cast (Finset.mem_Icc.mp hn).1)
    have ha : AnalyticAt ℂ (fun v : ℂ => -1/2-Complex.I*v) u := by fun_prop
    exact analyticAt_const.mul (analyticAt_const.cpow ha h)
  refine ⟨hf z,?_⟩
  apply Differentiable.analyticAt
  intro v
  have h := (hf ((starRingEnd ℂ) v)).differentiableAt.hasDerivAt.conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableAt

private lemma coeff (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (z : ℂ) :
    ‖e a * (n:ℂ)^(-1/2-Complex.I*z)‖ = (n:ℝ) ^ (-1/2+z.im) := by
  rw [norm_mul,e,Complex.norm_exp_I_mul_ofReal,one_mul,Complex.norm_natCast_cpow_of_pos hn]
  norm_num [Complex.I_mul_re]

theorem poly_up (K : ℕ) (x : Angle K) (z : ℂ) (m : ℕ) (hz : z.im ≤ m) :
    ‖F K x z‖ ≤ (K:ℝ)^(m+1) := by
  unfold F
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 K, (K:ℝ)^m := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      rw [coeff n hn₁]
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
      exact (Real.rpow_le_rpow_of_exponent_le hn' (show -1/2+z.im ≤ (m:ℝ) by linarith)).trans
        ((Real.rpow_natCast _ _).le.trans (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast hn₂) _))
    _ = _ := by simp [Nat.card_Icc,pow_succ,mul_comm]

private lemma step_low (a : ℝ) (ha : 1 ≤ a) : 1 / (a+1)^3 ≤ 1/(2*a)-1/(2*(a+1)) := by
  have : 0 < a := by linarith
  field_simp
  nlinarith [sq_nonneg a]

private lemma poly_bound (a : ℕ → ℝ) {z : ℂ} (hz : z.im = -6) (k : ℕ) (hk : 1 ≤ k) :
    1/2 + 1/(2*(k:ℝ)) ≤ ‖∑ n ∈ Finset.Icc 1 k, e (a n) * (n:ℂ)^(-1/2-Complex.I*z)‖ := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [e,Complex.norm_exp_I_mul_ofReal]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1)]
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hb : ‖e (a (k+1)) * ((k+1:ℕ):ℂ)^(-1/2-Complex.I*z)‖ ≤
        1/(2*(k:ℝ))-1/(2*(k+1:ℝ)) := by
      rw [coeff _ (by omega : 1 ≤ k+1),Nat.cast_add,Nat.cast_one,hz]
      apply le_trans _ (step_low _ hk')
      apply le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (k:ℝ)+1)
        (by norm_num : (-1:ℝ)/2 + -6 ≤ -(3:ℝ)))
      rw [Real.rpow_neg (by positivity),one_div,← Real.rpow_natCast]
      norm_num
    rw [Nat.cast_add,Nat.cast_one]
    have aux := (show ∀ a b : ℂ, ‖a‖ - ‖b‖ ≤ ‖a+b‖ from fun u v => by
      simpa [sub_neg_eq_add] using norm_sub_norm_le u (-v))
    apply le_trans _ (aux _ _)
    linarith only [ih,hb]

theorem poly_low {K : ℕ} (hk : 1 ≤ K) (x : Angle K) (z : ℂ) (hz : z.im = -6) :
    1/2 ≤ ‖F K x z‖ :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(2*(K:ℝ)))).trans
    (poly_bound (fun n => ∑ p : Fin (K+1),
      (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) hz K hk)

end ZJ2
end

section
namespace ZJ2

open SM23 Filter

-- Adapted to the wider rectangle from SM23.p_mem_strip, analyticAt_Rr and the
-- compactness argument for p3x_Rr in the verified TriangleLogSaving.SM23.
private theorem rrStrip (K : ℕ) (hK : 1000 ≤ K) (z : ℂ)
    (hz1 : 2*Real.pi*(K:ℝ)^2 - 40 ≤ z.re) (hz2 : z.re ≤ 2*Real.pi*((K:ℝ)+1)^2 + 40)
    (hz3 : |z.im| ≤ 40) :
    let p := (z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ);
    1 ≤ (z/(2*(Real.pi:ℂ))).re ∧ (-1/8 < p.re ∧ p.re < 9/8 ∧ |p.im| ≤ 1/100) := by
  intro p
  have hK' : (1000:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hpi := Real.pi_gt_three
  have hpi0 : (0:ℝ) < 2*Real.pi := by positivity
  have hyc : z/(2*(Real.pi:ℂ)) = z * (((2*Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [div_eq_mul_inv]
  have hyre : (z/(2*(Real.pi:ℂ))).re = z.re/(2*Real.pi) := by
    rw [hyc, Complex.re_mul_ofReal, div_eq_mul_inv]
  have hyim : (z/(2*(Real.pi:ℂ))).im = z.im/(2*Real.pi) := by
    rw [hyc, Complex.im_mul_ofReal, div_eq_mul_inv]
  have hp_re : p.re = ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ)).re - K := by simp [p]
  have hp_im : p.im = ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ)).im := by simp [p]
  generalize z/(2*(Real.pi:ℂ)) = y at *
  have hy1 : (K:ℝ)^2 - 7 < y.re := by
    rw [hyre, lt_div_iff₀ hpi0]; nlinarith
  have hy2 : y.re < ((K:ℝ)+1)^2 + 7 := by
    rw [hyre, div_lt_iff₀ hpi0]; nlinarith
  have hy3 : |y.im| < 7 := by
    rw [hyim, abs_div, abs_of_pos hpi0, div_lt_iff₀ hpi0]; nlinarith
  have hy' : 1 ≤ y.re := by nlinarith
  refine ⟨hy',?_⟩
  have hy0 := zero_lt_one.trans_le hy'
  obtain ⟨b1, b2, b3⟩ := re_cpow_half_bounds y hy0
  have hs1 : (K:ℝ) - 1/8 < Real.sqrt y.re := by
    apply Real.lt_sqrt_of_sq_lt; nlinarith
  have hs2 : Real.sqrt ‖y‖ < (K:ℝ) + 1 + 1/8 := by
    rw [Real.sqrt_lt' (by linarith)]
    have : ‖y‖ ≤ |y.re| + |y.im| := Complex.norm_le_abs_re_add_abs_im y
    rw [abs_of_pos hy0] at this
    nlinarith
  rw [hp_re, hp_im]
  refine ⟨by linarith, by linarith, ?_⟩
  refine b3.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg y.im]

private lemma rrComp {g f : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g (f z)) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => g (f w)) z := hg.comp hf

theorem rr : ∀ᶠ K:ℕ in Filter.atTop, ∀ z:ℂ, 2*Real.pi*(K:ℝ)^2 - 40 ≤ z.re →
    z.re ≤ 2*Real.pi*((K:ℝ)+1)^2 + 40 → |z.im| ≤ 40 →
    AnalyticAt ℂ (SM23.Rr K) z ∧ ‖SM23.Rr K z‖ ≤ (K:ℝ) := by
  have hS : IsCompact (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn Psi (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, _⟩ := hp
    exact (analyticAt_Psi p (by linarith) (by linarith)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  filter_upwards [eventually_ge_atTop (1000 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)] with K hK hCK
  intro z hz1 hz2 hz3
  obtain ⟨hy1,hp1,hp2,hp3⟩ := rrStrip K hK z hz1 hz2 hz3
  have hyre := zero_lt_one.trans_le hy1
  constructor
  · have hslit : z/(2*(Real.pi:ℂ)) ∈ Complex.slitPlane := Or.inl hyre
    have hy : AnalyticAt ℂ (fun z : ℂ => z/(2*(Real.pi:ℂ))) z := analyticAt_id.div_const
    have h1 : AnalyticAt ℂ (fun z : ℂ => (z/(2*(Real.pi:ℂ)))^(-1/4:ℂ)) z :=
      hy.cpow analyticAt_const hslit
    have h2 : AnalyticAt ℂ (fun z : ℂ => (z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ)) z :=
      (hy.cpow analyticAt_const hslit).sub analyticAt_const
    have h3 : AnalyticAt ℂ (fun z : ℂ => Psi ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ))) z :=
      rrComp (g := Psi) (analyticAt_Psi _ (by linarith [hp1]) (by linarith [hp2])) h2
    have : Rr K = fun z : ℂ => (-1:ℂ)^(K-1) * (z/(2*(Real.pi:ℂ)))^(-1/4:ℂ) *
        Psi ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ)) := funext (Rr_eq K)
    rw [this]
    exact (analyticAt_const.mul h1).mul h3
  have hy : 1 ≤ ‖z/(2*(Real.pi:ℂ))‖ := hy1.trans (Complex.re_le_norm _)
  have hPsi := hC _ (show _ ∈ (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) from
    ⟨⟨hp1.le, hp2.le⟩, abs_le.mp hp3⟩)
  have hne : z/(2*(Real.pi:ℂ)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy; linarith
  have hcp : ‖(z/(2*(Real.pi:ℂ)))^(-1/4:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_cpow_of_ne_zero hne]
    have h4 : (-1/4:ℂ) = ((-1/4:ℝ):ℂ) := by push_cast; ring
    rw [h4, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  rw [Rr_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hcp).trans (hPsi.trans hCK)

end ZJ2
end

section
namespace ZJ2
open Filter

noncomputable def E (z : ℂ) :=
  Complex.Gamma (1/4+Complex.I*z/2) / Complex.Gamma (1/4-Complex.I*z/2) *
    Complex.exp (-Complex.I*z*(Real.log Real.pi:ℂ))

-- The phase identity is the first direction of the estimate in SM23, §3.
theorem phase (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (z : ℂ) (hz : |z.im| < 1/3) :
    E z = Complex.exp (Complex.I * SM23.th G z)^2 := by
  have hy := abs_lt.mp hz
  have h1 : 0 < (1/4+Complex.I*z/2).re := by
    have : (1/4+Complex.I*z/2).re = 1/4 - z.im/2 := by simp; ring
    rw [this]; linarith
  have h2 : 0 < (1/4-Complex.I*z/2).re := by
    have : (1/4-Complex.I*z/2).re = 1/4 + z.im/2 := by simp; ring
    rw [this]; linarith
  rw [E, ← (hG.2 _ h1).2, ← (hG.2 _ h2).2, ← Complex.exp_sub,
    ← Complex.exp_add, ← Complex.exp_nat_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  congr 1
  simp only [SM23.th]
  field_simp
  ring

private theorem gammaE {s : ℂ} (hs : s.im ≠ 0) :
    AnalyticAt ℂ Complex.Gamma s ∧ Complex.Gamma s ≠ 0 := by
  have h (w : ℂ) (hw : w.im ≠ 0) (m : ℕ) : w ≠ -(m:ℂ) := by
    rintro rfl
    simp at hw
  have hd : DifferentiableOn ℂ Complex.Gamma {w | w.im ≠ 0} :=
    fun w hw => (Complex.differentiableAt_Gamma w (h w hw)).differentiableWithinAt
  exact ⟨hd.analyticAt ((isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hs),
    Complex.Gamma_ne_zero (h s hs)⟩

private theorem analyticE (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ E z := by
  have ha : (1/4+Complex.I*z/2).im ≠ 0 := by simp; positivity
  have hb : (1/4-Complex.I*z/2).im ≠ 0 := by simp; positivity
  have h₁ : AnalyticAt ℂ (fun t => 1/4+Complex.I*t/2) z := by fun_prop
  have h₂ : AnalyticAt ℂ (fun t => 1/4-Complex.I*t/2) z := by fun_prop
  have h₃ : AnalyticAt ℂ (fun t => -Complex.I*t*(Real.log Real.pi:ℂ)) z := by fun_prop
  have h1 : AnalyticAt ℂ (fun t => Complex.Gamma (1/4+Complex.I*t/2)) z :=
    (gammaE ha).1.comp (f := fun t : ℂ => 1/4+Complex.I*t/2) h₁
  have h2 : AnalyticAt ℂ (fun t => Complex.Gamma (1/4-Complex.I*t/2)) z :=
    (gammaE hb).1.comp (f := fun t : ℂ => 1/4-Complex.I*t/2) h₂
  unfold E
  exact (h1.div h2 (gammaE hb).2).mul h₃.cexp'

private theorem ratioPow {c C x D u v a b : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hx : 0 < x) (hD : 0 < D)
    (ha : c*D*x^u ≤ a ∧ a ≤ C*D*x^u)
    (hb : c*D*x^v ≤ b ∧ b ≤ C*D*x^v) :
    c/C*x^(u-v) ≤ a/b ∧ a/b ≤ C/c*x^(u-v) := by
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  rw [le_div_iff₀ hb', div_le_iff₀ hb']
  constructor
  · calc
      _ ≤ c/C*x^(u-v)*(C*D*x^v) := mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = c*D*x^u := by rw [Real.rpow_sub hx]; field_simp
      _ ≤ _ := ha.1
  · calc
      a ≤ C*D*x^u := ha.2
      _ = C/c*x^(u-v)*(c*D*x^v) := by rw [Real.rpow_sub hx]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 (by positivity)

private theorem ratioStrip : ∃ d D : ℝ, 0 < d ∧ 0 < D ∧
    ∀ z : ℂ, 2 ≤ z.re → |z.im| ≤ 40 →
      ‖E z‖ ≤ D*(z.re/2)^40 ∧ (z.im = -6 → d*(z.re/2)^6 ≤ ‖E z‖) := by
  obtain ⟨c,C,hc,hcC,h⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (-21) 21
  have hC := hc.trans_le hcC
  refine ⟨c/C*Real.exp (-6 * Real.log Real.pi),C/c*Real.exp (40 * Real.log Real.pi),
    by positivity,by positivity,fun z hx hy => ?_⟩
  have hy' := abs_le.mp hy
  have e1 : (1/4+Complex.I*z/2) =
      (((1/4 - z.im/2 : ℝ)) : ℂ) + ((z.re/2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have e2 : (1/4-Complex.I*z/2) =
      (((1/4 + z.im/2 : ℝ)) : ℂ) + ((-(z.re/2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have ht0 : (0:ℝ) < z.re/2 := by linarith
  have ht : 1 ≤ |z.re/2| := by rw [abs_of_pos ht0]; linarith
  have ht' : 1 ≤ |-(z.re/2)| := by rwa [abs_neg]
  have b1 := h (σ := 1/4 - z.im/2) (t := z.re/2) ⟨by linarith,by linarith⟩ ht
  have b2 := h (σ := 1/4 + z.im/2) (t := -(z.re/2)) ⟨by linarith,by linarith⟩ ht'
  rw [← e1] at b1
  rw [← e2,abs_neg] at b2
  rw [abs_of_pos ht0] at b1 b2
  have hr := ratioPow hc hC ht0 (Real.exp_pos _) b1 b2
  rw [show 1/4-z.im/2-1/2-(1/4+z.im/2-1/2) = -z.im by ring] at hr
  have ht1 : 1 ≤ z.re/2 := by linarith
  have hre : (-Complex.I*z*(Real.log Real.pi:ℂ)).re = z.im * Real.log Real.pi := by simp
  rw [E,norm_mul,norm_div,Complex.norm_exp,hre]
  constructor
  · have hpow : (z.re/2)^(-z.im) ≤ (z.re/2)^40 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num; linarith)
    have hexp : Real.exp (z.im * Real.log Real.pi) ≤ Real.exp (40 * Real.log Real.pi) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy'.2
        (Real.log_nonneg (by linarith [Real.pi_gt_three])))
    apply (mul_le_mul (hr.2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hexp
      (Real.exp_pos _).le (by positivity)).trans
    exact le_of_eq (mul_right_comm _ _ _)
  · intro him
    rw [him]
    have hlow := hr.1
    rw [him,neg_neg,show (6:ℝ) = ↑(6:ℕ) by norm_num,Real.rpow_natCast] at hlow
    rw [mul_right_comm (c/C)]
    exact mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le

private theorem sizeRange {x : ℝ} (hx : 10 ≤ x) {z : ℂ}
    (hz : 2*Real.pi*x^2 - 40 ≤ z.re) (hz' : z.re ≤ 2*Real.pi*(x+1)^2 + 40) :
    x^2 ≤ z.re/2 ∧ z.re/2 ≤ 40*x^2 := by
  have h1 : 100 ≤ x^2 := by nlinarith
  have h2 : (x+1)^2 ≤ 4*x^2 := by nlinarith
  constructor
  · nlinarith only [h1,hz,mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg x)]
  · nlinarith only [h1,h2,hz',mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (x+1))]

theorem ratio : ∀ᶠ K : ℕ in Filter.atTop, ∀ z : ℂ,
    2*Real.pi*(K:ℝ)^2 - 40 ≤ z.re → z.re ≤ 2*Real.pi*((K:ℝ)+1)^2 + 40 →
    |z.im| ≤ 40 → AnalyticAt ℂ E z ∧ ‖E z‖ ≤ (K:ℝ)^100 ∧
    (z.im = -6 → (K:ℝ)^11 ≤ ‖E z‖) := by
  obtain ⟨d,D,hd,hD,h⟩ := ratioStrip
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop 10),
    ht.eventually (eventually_ge_atTop (D * 40^40)),
    ht.eventually (eventually_ge_atTop (1/d))] with K hK hU hB
  intro z hlo hhi hy
  have hk : 1 ≤ (K:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 10) hK
  obtain ⟨hm,hM⟩ := sizeRange hK hlo hhi
  have hx : 2 ≤ z.re := by linarith only [hm,one_le_pow₀ hk (n := 2)]
  obtain ⟨hb,hl⟩ := h z hx hy
  refine ⟨analyticE z (by linarith),?_,?_⟩
  · calc
      _ ≤ D * (40*(K:ℝ)^2)^40 := hb.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) hD.le)
      _ = (D*40^40)*(K:ℝ)^80 := by rw [mul_pow,← pow_mul,← mul_assoc]
      _ ≤ (K:ℝ)*(K:ℝ)^80 := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = (K:ℝ)^81 := (pow_succ' _ 80).symm
      _ ≤ _ := pow_le_pow_right₀ hk (by norm_num)
  · intro hz
    have hdk : 1 ≤ d * (K:ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hd).mp hB
    calc
      _ ≤ d * (K:ℝ) * (K:ℝ)^11 := le_mul_of_one_le_left (by positivity) hdk
      _ = d*((K:ℝ)^2)^6 := by rw [mul_assoc,← pow_mul,pow_succ' _ 11]
      _ ≤ d*(z.re/2)^6 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) hm 6) hd.le
      _ ≤ _ := hl hz

end ZJ2
end

section
namespace ZJ2
open Mesh12 Mesh12.Jensen Metric Set MeromorphicOn

private lemma count_bg (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
  unfold g
  split
  · exact ⟨sq_nonneg _,by nlinarith [Real.cos_le_one (Real.pi*x/2),Real.neg_one_le_cos (Real.pi*x/2)]⟩
  · norm_num

private lemma count_bh (x : ℝ) : 0 ≤ h x ∧ h x ≤ 3 := by
  have hg := count_bg (max 0 (2*|x|-1))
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

private lemma count_weight (a c L : ℝ) (z : ℂ) : ‖w a c L z‖ ≤ 3 := by
  obtain ⟨hx,hx'⟩ := count_bg ((z.re-c)/a)
  obtain ⟨hy,hy'⟩ := count_bh (L*z.im)
  rw [w,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hx hy)]
  exact (mul_le_of_le_one_left hy hx').trans hy'

private lemma count_supp {a c L : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 10)
    (hL : 100 ≤ L) (z : ℂ) (hw : w a c L z ≠ 0) :
    z ∈ closedBall ((c:ℂ)-6*Complex.I) 16 := by
  obtain ⟨_,hz,_⟩ := weight a c L (by linarith) (by linarith)
  have he : ¬ (a < |z.re-c| ∨ 1/L < |z.im|) := mt (hz z) hw
  push Not at he
  have hi : |z.im| ≤ 1 := he.2.trans ((div_le_iff₀ (by linarith : 0 < L)).mpr (by linarith))
  let u := z - ((c:ℂ)-6*Complex.I)
  have hr : |u.re| ≤ 10 := by simpa [u] using he.1.trans ha'
  have hu : |u.im| ≤ 7 := by
    have heq : u.im = z.im + 6 := by simp [u]
    rw [heq]
    exact (abs_add_le _ _).trans (by norm_num;linarith)
  rw [mem_closedBall,dist_eq_norm]
  change ‖u‖ ≤ 16
  have hr' := sq_le_sq.mpr (hr.trans (le_abs_self _))
  have hi' := sq_le_sq.mpr (hu.trans (le_abs_self _))
  nlinarith only [hr',hi',Complex.sq_norm_sub_sq_re u]

private lemma count_order {c z : ℂ} {H f g : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (closedBall c 16))
    (h0 : H c ≠ 0) (hz : z ∈ closedBall c 16)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (he : H =ᶠ[nhds z] (fun w => f w * g w)) :
    (analyticOrderNatAt f z : ℝ) ≤ (divisor H (closedBall c 16) z : ℝ) := by
  have hc : c ∈ closedBall c 16 := mem_closedBall_self (by norm_num)
  have hfin : analyticOrderAt H z ≠ ⊤ := hH.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall c 16).isPreconnected hc hz (by
      rw [(hH c hc).analyticOrderAt_eq_zero.mpr h0];simp)
  have hle : analyticOrderAt f z ≤ analyticOrderAt H z := by
    rw [analyticOrderAt_congr he,analyticOrderAt_fun_mul hf hg]
    exact le_add_right le_rfl
  have hn : analyticOrderNatAt f z ≤ analyticOrderNatAt H z := ENat.toNat_le_toNat hle hfin
  have hdiv : divisor H (closedBall c 16) z = (analyticOrderNatAt H z : ℤ) := by
    rw [hH.divisor_apply hz,← Nat.cast_analyticOrderNatAt hfin]
    simp
  rw [hdiv]
  exact_mod_cast hn

theorem count : ∃ B : ℝ, 0 < B ∧ ∀ {D : Set ℂ} {a c L k : ℝ} {H f : ℂ → ℂ},
    1 ≤ a → a ≤ 10 → 100 ≤ L → 2 ≤ k →
    let z₀ : ℂ := (c:ℂ)-6*Complex.I
    (∀ z ∈ closedBall z₀ 32, AnalyticAt ℂ H z ∧ ‖H z‖ ≤ k^300) →
    1 ≤ ‖H z₀‖ →
    (∀ z ∈ D, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤) →
    (∀ z ∈ D, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ H =ᶠ[nhds z] (fun w => f w * g w)) →
    ‖trace D (w a c L) f‖ ≤ B*Real.log k := by
  classical
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨3 * (300 / Real.log 2),by positivity,?_⟩
  intro D a c L k H f ha ha' hL hk z₀ hH h0 hf hg
  have hk1 : 1 ≤ k := by linarith
  have h0' : H z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos h0)
  have h32 : AnalyticOnNhd ℂ H (closedBall z₀ 32) := fun z hz => (hH z hz).1
  have h16 : AnalyticOnNhd ℂ H (closedBall z₀ 16) :=
    h32.mono (closedBall_subset_closedBall (by norm_num))
  let d := divisor H (closedBall z₀ 16)
  have hsum : ((∑ᶠ z, d z : ℤ) : ℝ) ≤ 300 * Real.log k / Real.log 2 := by
    have h := AnalyticOnNhd.sum_divisor_le (r := 16) (R := 32) (M := k^300)
      (by norm_num) (by norm_num) (one_le_pow₀ hk1) (by simpa using h32) h0'
      (fun z hz => (hH z (sphere_subset_closedBall (by simpa using hz))).2)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 16),show (32:ℝ)/16 = 2 by norm_num] at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ hlog.le
    rw [Real.log_div (by positivity) (norm_pos_iff.mpr h0').ne',Real.log_pow]
    push_cast
    exact sub_le_self _ (Real.log_nonneg h0)
  let F := fun z => if z ∈ D then (analyticOrderNatAt f z : ℂ)*w a c L z else 0
  have hb (z : ℂ) : ‖F z‖ ≤ 3 * (d z : ℝ) := by
    have hn : 0 ≤ d z := h16.divisor_nonneg z
    by_cases hz : z ∈ D
    · by_cases hw : w a c L z = 0
      · rw [show F z = 0 by simp [F,hz,hw],norm_zero]
        positivity
      obtain ⟨g,hg',he⟩ := hg z hz
      have ho := count_order h16 h0' (count_supp ha ha' hL z hw) (hf z hz).1 hg' he
      simp only [F,ite_eq_left hz,norm_mul,Complex.norm_natCast]
      rw [mul_comm]
      exact mul_le_mul (count_weight _ _ _ _) ho (by positivity) (by norm_num)
    · rw [show F z = 0 by simp [F,hz],norm_zero]
      positivity
  have hd := d.finiteSupport (isCompact_closedBall z₀ 16)
  let s := hd.toFinset
  have hs : Function.support (fun z => d z) ⊆ (s : Set ℂ) := fun _ hz =>
    hd.mem_toFinset.mpr hz
  have ht : Function.support F ⊆ (s : Set ℂ) := by
    intro z hz
    apply hs
    intro he
    have h := hb z
    rw [show d z = 0 from he,Int.cast_zero,mul_zero] at h
    exact hz (norm_le_zero_iff.mp h)
  change ‖∑ᶠ z, F z‖ ≤ _
  rw [finsum_eq_sum_of_support_subset _ ht]
  rw [finsum_eq_sum_of_support_subset _ hs,Int.cast_sum] at hsum
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun z _ => hb z)).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 3)).trans (by right;ring)

end ZJ2
end

section
namespace ZJ2
open Mesh12 Mesh12.Jensen ZIWindow Metric Filter Set
open scoped Topology

private lemma grow {k : ℝ} (hk : 100 ≤ k) {m n : ℕ} (hm : m < n) :
    100*k^m ≤ k^n := by
  have h : 1 ≤ k := by linarith
  calc
    _ ≤ k*k^m := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = k^(m+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ h hm

private lemma large_up {k : ℝ} (hk : 100 ≤ k) {e x y r : ℂ} (he : ‖e‖ ≤ k^100)
    (hx : ‖x‖ ≤ k^41) (hy : ‖y‖ ≤ k^41) (hr : ‖r‖ ≤ k) :
    ‖(e*x+y)^2-e*r^2‖ ≤ k^300 := by
  have hk' : 0 < k := by linarith
  have hs : ‖e*x+y‖ ≤ k^142 := by
    calc
      _ ≤ ‖e*x‖+‖y‖ := norm_add_le _ _
      _ ≤ k^100*k^41+k^41 := by rw [norm_mul];gcongr
      _ ≤ _ := by
        rw [← pow_add]
        linarith only [grow hk (by decide : 100+41 < 142),grow hk (by decide : 41 < 142),
          show 0 ≤ k^142 by positivity]
  calc
    _ ≤ ‖(e*x+y)^2‖ + ‖e*r^2‖ := norm_sub_le _ _
    _ ≤ (k^142)^2 + k^100 * k^2 := by rw [norm_pow,norm_mul,norm_pow];gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      linarith only [grow hk (by decide : 142*2 < 300),grow hk (by decide : 100+2 < 300),
        show 0 ≤ k^300 by positivity]

private lemma large_low {k : ℝ} (hk : 100 ≤ k) {e x y r : ℂ} (he : k^11 ≤ ‖e‖)
    (hx : 1/2 ≤ ‖x‖) (hy : ‖y‖ ≤ k^7) (hr : ‖r‖ ≤ k) :
    1 ≤ ‖(e*x+y)^2-e*r^2‖ := by
  have hk' : 0 < k := by linarith
  have hs : ‖e‖ / 4 ≤ ‖e*x+y‖ := by
    have h : ‖e*x‖-‖y‖ ≤ ‖e*x+y‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (e*x) (-y)
    rw [norm_mul] at h
    linarith only [h,hy,he,grow hk (by decide : 7 < 11),mul_le_mul_of_nonneg_left hx (norm_nonneg e),
      norm_nonneg e]
  have ht : 32*k^2 ≤ ‖e‖ := by linarith only [grow hk (by decide : 2 < 11),he,sq_nonneg k]
  have hu : 1 ≤ ‖e‖ * k^2 :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [show 100 ≤ k^2 by nlinarith]) (by nlinarith)
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_pow,norm_mul,norm_pow]
  have hv : ‖e‖*‖r‖^2 ≤ ‖e‖*k^2 := by gcongr
  linarith only [hv,hu,pow_le_pow_left₀ (by positivity) hs 2,mul_le_mul_of_nonneg_left ht (norm_nonneg e)]

-- Squaring the two oscillatory terms removes both square roots of the gamma
-- ratio. The extra factor in this product can only increase zero orders.
noncomputable def wide (K : ℕ) (x : Angle K) (z : ℂ) :=
  (E z * F K x z + star (F K x (star z)))^2 - E z * SM23.Rr K z ^ 2

private lemma factor (K : ℕ) (x : Angle K) (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (z : ℂ) (hz : |z.im| < 1/3) :
    wide K x z = Y G K x z * (E z * (Y G K x z - 2*SM23.Rr K z)) := by
  rw [wide,Y,phase G hG z hz,neg_mul,Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

theorem uniform : ∃ B : ℝ, 0 < B ∧ ∀ᶠ K : ℕ in atTop,
    ∀ {D V : Set ℂ} {G : ℂ → ℂ} {a c L : ℝ}, D ⊆ interior V → V ⊆ SM23.Dom K →
    (c:ℂ) ∈ D → SM23.IsLogGamma G → Regular V (Y G K) → 1 ≤ a → a ≤ 10 → 100 ≤ L →
    ∀ x, ‖trace D (w a c L) (Y G K x)‖ ≤ B*Real.log K := by
  obtain ⟨B,hB,hcnt⟩ := ZJ2.count
  refine ⟨B,hB,?_⟩
  filter_upwards [ratio,rr,eventually_ge_atTop 100] with K hE hR hk
  intro D V G a c L hi hDom hc hG hy ha ha' hL x
  have hk' : 100 ≤ (K:ℝ) := by exact_mod_cast hk
  let z₀ : ℂ := (c:ℂ)-6*Complex.I
  have heq : z₀.im = -6 := by simp [z₀]
  have hbox (z : ℂ) (hz : z ∈ closedBall z₀ 32) :
      2*Real.pi*(K:ℝ)^2 - 40 ≤ z.re ∧ z.re ≤ 2*Real.pi*((K:ℝ)+1)^2 + 40 ∧ |z.im| ≤ 40 := by
    obtain ⟨hl,hr,_⟩ := hDom (interior_subset (hi hc))
    have hn : ‖z-z₀‖ ≤ 32 := by rwa [mem_closedBall,dist_eq_norm] at hz
    obtain ⟨hx,hx'⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
    obtain ⟨hy,hy'⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans hn)
    simp only [Complex.sub_re,show z₀.re = (c:ℂ).re by simp [z₀]] at hx hx'
    simp only [Complex.sub_im,heq] at hy hy'
    exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine hcnt (H := wide K x) ha ha' hL (by linarith) ?_ ?_
    (fun z hz => hy.2.1 x z (interior_subset (hi hz))) ?_
  · intro z hz
    obtain ⟨hl,hr,hm⟩ := hbox z hz
    obtain ⟨he,heu,_⟩ := hE z hl hr hm
    obtain ⟨hr,hru⟩ := hR z hl hr hm
    obtain ⟨hf,hc'⟩ := poly_an K x z
    refine ⟨(((he.mul hf).add hc').pow 2).sub (he.mul (hr.pow 2)),large_up hk' heu ?_ ?_ hru⟩
    · exact poly_up K x z 40 (by norm_num;exact (abs_le.mp hm).2)
    · rw [norm_star]
      exact poly_up K x (star z) 40 (by
        change ((starRingEnd ℂ) z).im ≤ _
        rw [Complex.conj_im];norm_num;linarith [(abs_le.mp hm).1])
  · obtain ⟨hl,hr,hm⟩ := hbox z₀ (mem_closedBall_self (by norm_num))
    refine large_low hk' ((hE z₀ hl hr hm).2.2 heq) (poly_low (by omega) x z₀ heq) ?_
      (hR z₀ hl hr hm).2
    rw [norm_star]
    exact poly_up K x (star z₀) 6 (by
      change ((starRingEnd ℂ) z₀).im ≤ _
      rw [Complex.conj_im,heq];norm_num)
  · intro z hz
    obtain ⟨hl,hr,hm⟩ := hDom (interior_subset (hi hz))
    have he := (hE z (by linarith) (by linarith) (by linarith)).1
    have hrr := (hR z (by linarith) (by linarith) (by linarith)).1
    have hf := (hy.2.1 x z (interior_subset (hi hz))).1
    refine ⟨fun u => E u * (Y G K x u - 2*SM23.Rr K u),he.mul (hf.sub (analyticAt_const.mul hrr)),?_⟩
    filter_upwards [IsOpen.mem_nhds (isOpen_lt (f := fun u:ℂ => |u.im|) (by fun_prop)
      (continuous_const (y := (1:ℝ)/3))) hm] with u hu
    exact factor K x G hG u hu

end ZJ2
end

section
noncomputable section
namespace ZJ2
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

private def shiftScale := Real.sqrt (2 * Real.exp 4)
private def tone (p : ℕ) (v : ℝ) (z : ℂ) := ZI.e v * (p:ℂ)^(-1/2-Complex.I*z)

private lemma tone_bound {K : ℕ} {p : Fin (K+1)} (hp : p ∈ top K) (v : ℝ)
    {z : ℂ} (hz : |z.im| * Real.log K ≤ 2) :
    ‖tone p.val v z‖ ≤ shiftScale / Real.sqrt K := by
  obtain ⟨_,hp',hkp⟩ := Finset.mem_filter.mp hp
  unfold tone shiftScale
  rw [norm_mul,ZI.e_norm,one_mul,← Real.sqrt_div (by positivity)]
  exact Real.le_sqrt_of_sq_le (cpow_bound hp'.pos (Nat.le_of_lt_succ p.isLt) hkp z hz)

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

noncomputable def sh {K:ℕ} (p q:Fin (K+1)) (a b:ℝ) (x:Angle K) : Angle K :=
  fun i => x i + (if i=p then a else 0) + (if i=q then b else 0)

theorem shift : ∃ A : ℝ, 0 < A ∧ ∀ᶠ K : ℕ in Filter.atTop, ∀ (t : ℝ), 0 < t →
    let l := 2 * Real.sqrt t
    (∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    let L := 2 * (deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re + 11/5
    ∀ p ∈ top K, ∀ q ∈ top K, p ≠ q →
    ∀ (x:Angle K) (z:ℂ), z ∈ box t l → |z.im| ≤ 2/L →
    ∀ h α β:ℝ, 0<h → h≤1/2 → |α|≤h → |β|≤h →
    let f := fun a b => Y G K (sh p q a b x) z
    f α β - f α 0 - f 0 β + f 0 0 = 0 ∧
    ‖f α 0 - f 0 0‖ ≤ A*h/Real.sqrt K ∧ ‖f 0 β - f 0 0‖ ≤ A*h/Real.sqrt K := by
  obtain ⟨B,hB,hbound⟩ := ZIGamma.bounds
  refine ⟨4*Real.pi*B*shiftScale,by unfold shiftScale; positivity,?_⟩
  filter_upwards [hbound] with K hK
  intro t ht l hw G hG L p hp q hq hne x z hz hy h α β _ _ hα hβ f
  obtain ⟨hz',hG₁,hG₂⟩ := (hK t ht hw G hG).2 z hz hy
  let d (r:Fin (K+1)) (a:ℝ) (w:ℂ) := tone r.val (x r+a) w - tone r.val (x r) w
  let D (r:Fin (K+1)) (a:ℝ) :=
    Complex.exp (Complex.I*SM23.th G z) * d r a z +
    Complex.exp (-Complex.I*SM23.th G z) * star (d r a (star z))
  have hd (a b : ℝ) (w : ℂ) : F K (sh p q a b x) w - F K x w = d p a w + d q b w := by
    rw [F_difference {p,q} (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩) x (sh p q a b x) (by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [sh,hi.1,hi.2]) w,Finset.sum_pair hne]
    simp [sh,d,hne,hne.symm]
  have he (a b:ℝ) : f a b - f 0 0 = D p a + D q b := by
    have h0 : sh p q 0 0 x = x := by funext i; simp [sh]
    unfold f D
    rw [h0]
    have hdiff (w:ℂ) := sub_eq_iff_eq_add.mp (hd a b w)
    unfold Y
    rw [hdiff z,hdiff (star z),star_add,star_add]
    ring
  have h0 (r) : D r 0 = 0 := by simp [D,d]
  have h1 := he α 0
  have h2 := he 0 β
  rw [h0,add_zero] at h1
  rw [h0,zero_add] at h2
  refine ⟨by linear_combination he α β - h1 - h2,?_⟩
  rw [h1,h2]
  have hb (r) (hr : r ∈ top K) (a:ℝ) (ha : |a| ≤ h) :
      ‖D r a‖ ≤ 4*Real.pi*B*shiftScale*h/Real.sqrt K := by
    have he' : ‖ZI.e a - 1‖ ≤ 2*Real.pi*h := by
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
      exact mul_le_mul_of_nonneg_left ha (by positivity)
    have hb' (w : ℂ) (hw : |w.im| * Real.log K ≤ 2) :
        ‖d r a w‖ ≤ (shiftScale / Real.sqrt K) * (2*Real.pi*h) := by
      have heq : d r a w = tone r.val (x r) w * (ZI.e a - 1) := by
        unfold d tone
        rw [ZI.e_add]; ring
      rw [heq,norm_mul]
      exact mul_le_mul (tone_bound hr _ hw) he' (norm_nonneg _) (by unfold shiftScale; positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_star]
    exact (add_le_add (mul_le_mul hG₁ (hb' z hz') (norm_nonneg _) hB.le)
      (mul_le_mul hG₂ (hb' (star z) (by simpa using hz')) (norm_nonneg _) hB.le)).trans_eq
      (by ring)
  exact ⟨hb p hp α hα,hb q hq β hβ⟩

end ZJ2
end
end

section
namespace ZJ2
open ZIWindow Mesh12 MeasureTheory

private lemma quad_point {U : ℝ} (a b c d : ℂ) (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) :
    |‖a‖^2-‖b‖^2-‖c‖^2+‖d‖^2| ≤
      2*U*‖a-b-c+d‖ + ‖c-d‖^2 + (1/2)*‖a-c‖^2 + (1/2)*‖b-d‖^2 := by
  have hid : ‖a‖^2-‖b‖^2-‖c‖^2+‖d‖^2 =
      inner ℝ (a-b-c+d) (a+b) + inner ℝ (c-d) ((a-c)+(b-d)) := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left ((norm_add_le a b).trans (add_le_add ha hb))
    (norm_nonneg (a-b-c+d))
  have h₂ := mul_le_mul_of_nonneg_left (norm_add_le (a-c) (b-d)) (norm_nonneg (c-d))
  linarith only [h₁,h₂,sq_nonneg (‖c-d‖-‖a-c‖),sq_nonneg (‖c-d‖-‖b-d‖)]

theorem quad {K:ℕ} {U B T:ℝ} (hU:0≤U) (a b c d:Angle K → ℂ)
    (ha:Continuous a) (hb:Continuous b) (hc:Continuous c) (hd:Continuous d)
    (h1:∀ x, ‖a x‖≤U) (h2:∀ x, ‖b x‖≤U)
    (hm : (∫ x in cube (Fin (K+1)), ‖a x-b x-c x+d x‖) ≤ T)
    (hac : (∫ x in cube (Fin (K+1)), ‖a x-c x‖^2) ≤ B)
    (hbd : (∫ x in cube (Fin (K+1)), ‖b x-d x‖^2) ≤ B)
    (hcd : (∫ x in cube (Fin (K+1)), ‖c x-d x‖^2) ≤ B) :
    let f:=fun x=> |‖a x‖^2-‖b x‖^2-‖c x‖^2+‖d x‖^2|
    IntegrableOn f (cube (Fin (K+1))) ∧
      (∫ x in cube (Fin (K+1)),f x) ≤ 2*U*T+2*B := by
  intro f
  let μ : Measure (Angle K) := volume.restrict (cube (Fin (K+1)))
  have hi (g : Angle K → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hf := hi f (by unfold f; fun_prop)
  have i₁ := hi (fun x => 2*U*‖a x-b x-c x+d x‖) (by fun_prop)
  have i₂ := hi (fun x => ‖c x-d x‖^2) (by fun_prop)
  have i₃ := hi (fun x => (1/2:ℝ)*‖a x-c x‖^2) (by fun_prop)
  have i₄ := hi (fun x => (1/2:ℝ)*‖b x-d x‖^2) (by fun_prop)
  refine ⟨hf,(integral_mono hf (((i₁.add i₂).add i₃).add i₄)
    (fun x => quad_point _ _ _ _ (h1 x) (h2 x))).trans ?_⟩
  rw [integral_add' ((i₁.add i₂).add i₃) i₄,integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂,
    integral_const_mul,integral_const_mul,integral_const_mul]
  unfold μ
  linarith only [hac,hbd,hcd,mul_le_mul_of_nonneg_left hm hU]

end ZJ2
end

section
namespace ZJ2
open Mesh12 Mesh12.Jensen ZIWindow Set MeasureTheory Filter
open Real (log)
open scoped Topology

private theorem fourMove {K : ℕ} {D V : Set ℂ} {G w : ℂ → ℂ} {L J B : ℝ}
    (hD : IsCompact D) (hi : D ⊆ interior V) (hy : Regular V (Y G K))
    (hw : Test D w) (hk : Kern L w J) (hB : 0 ≤ B) (p : ℕ) (hp : p = 1 ∨ p = 2)
    (v₁ v₂ v₃ v₄ : Angle K → Angle K)
    (h₁ : Continuous v₁) (h₂ : Continuous v₂) (h₃ : Continuous v₃) (h₄ : Continuous v₄)
    (hm : ∀ z ∈ D, |z.im| ≤ 2/L →
      let d := fun x => |log ‖Y G K (v₁ x) z‖ - log ‖Y G K (v₂ x) z‖ -
        log ‖Y G K (v₃ x) z‖ + log ‖Y G K (v₄ x) z‖|
      IntegrableOn (fun x => d x ^ p) (cube (Fin (K+1))) ∧
        (∫ x in cube (Fin (K+1)), d x ^ p) ≤ B) :
    let W := fun y => trace D w (Y G K y)
    (∫ x in cube (Fin (K+1)), ‖W (v₁ x)-W (v₂ x)-W (v₃ x)+W (v₄ x)‖^p) ≤ J^p * B := by
  intro W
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
  let g := fun x => W (v₁ x)-W (v₂ x)-W (v₃ x)+W (v₄ x)
  have hf : AEStronglyMeasurable (Function.uncurry (fun x z =>
      f (v₁ x) z - f (v₂ x) z - f (v₃ x) z + f (v₄ x) z))
      ((cubeMeasure (Fin (K+1))).prod (volume.restrict D)) :=
    (((hmeas v₁ h₁).sub (hmeas v₂ h₂)).sub (hmeas v₃ h₃)).add (hmeas v₄ h₄)
  apply ZIWindow.move hD hk hB hp (g := g) hf
  · intro z hz him
    simpa only [f,← Complex.ofReal_sub,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
      using hm z hz him
  intro x
  obtain ⟨_,_,hint⟩ := ZICost.cost hD hi hy (ZIArc.per K G)
  have hx (y : Angle K) :
      Tendsto (fun r => ∫ z in D, f y z * ZIFlow.ker w r z) (𝓝[>] (0:ℝ)) (𝓝 (W y)) := by
    simpa only [f,mul_one] using ZIFlow.limit hD hw
      (fun z hz => hy.2.1 y z (interior_subset (hi hz))) (hint y).1 1
  refine ((((hx (v₁ x)).sub (hx (v₂ x))).sub (hx (v₃ x))).add (hx (v₄ x))).congr' ?_
  obtain ⟨_,A,_,_,_,_,_,_,_,_,hb⟩ := hk
  filter_upwards [hb] with r hr
  have hI (y : Angle K) : Integrable (fun z => f y z * ZIFlow.ker w r z) (volume.restrict D) :=
    (Complex.ofRealCLM.integrable_comp (hint y).1.integrable).mul_bdd
      (ZIFlow.ker_meas hD hw r) (ae_of_all _ hr.1)
  simp only [add_mul,sub_mul]
  rw [integral_add (((hI (v₁ x)).sub' (hI (v₂ x))).sub' (hI (v₃ x))) (hI (v₄ x)),
    integral_sub ((hI (v₁ x)).sub' (hI (v₂ x))) (hI (v₃ x)),
    integral_sub (hI (v₁ x)) (hI (v₂ x))]

theorem single : ∃ H : ℝ, 0 < H ∧ ∀ {K : ℕ} {D V : Set ℂ} {G : ℂ → ℂ} {a c L B : ℝ},
    IsCompact D → D ⊆ interior V → Regular V (Y G K) → 1 ≤ a → a ≤ 10 → 100 ≤ L →
    Test D (w a c L) → 0 ≤ B → ∀ (v u : Angle K → Angle K), Continuous v → Continuous u →
    (∀ z ∈ D, |z.im| ≤ 2/L →
      let d := fun x => |log ‖Y G K (v x) z‖ - log ‖Y G K (u x) z‖|
      IntegrableOn (fun x => d x ^ 2) (cube (Fin (K+1))) ∧
        (∫ x in cube (Fin (K+1)), d x ^ 2) ≤ B) →
    (∫ x in cube (Fin (K+1)),
      ‖trace D (w a c L) (Y G K (v x)) - trace D (w a c L) (Y G K (u x))‖^2) ≤ (H*L)^2*B := by
  obtain ⟨H,hH,hkern⟩ := ZIWindow.kernels
  refine ⟨H,hH,?_⟩
  intro K D V G a c L B hD hi hy ha ha' hL hw hB v u hv hu hm
  simpa only [sub_add_cancel] using fourMove hD hi hy hw (hkern ha ha' hL hw)
    hB 2 (Or.inr rfl) v u u u hv hu hu hu
    (fun z hz him => by simpa only [sub_add_cancel] using hm z hz him)

theorem mixed : ∃ H : ℝ, 0 < H ∧ ∀ {K : ℕ} {D V : Set ℂ} {G : ℂ → ℂ} {a c L B : ℝ},
    IsCompact D → D ⊆ interior V → Regular V (Y G K) → 1 ≤ a → a ≤ 10 → 100 ≤ L →
    Test D (w a c L) → 0 ≤ B → ∀ (v₁ v₂ v₃ v₄ : Angle K → Angle K),
    Continuous v₁ → Continuous v₂ → Continuous v₃ → Continuous v₄ →
    (∀ z ∈ D, |z.im| ≤ 2/L →
      let d := fun x => |log ‖Y G K (v₁ x) z‖ - log ‖Y G K (v₂ x) z‖ -
        log ‖Y G K (v₃ x) z‖ + log ‖Y G K (v₄ x) z‖|
      IntegrableOn d (cube (Fin (K+1))) ∧ (∫ x in cube (Fin (K+1)), d x) ≤ B) →
    (∫ x in cube (Fin (K+1)),
      ‖trace D (w a c L) (Y G K (v₁ x)) - trace D (w a c L) (Y G K (v₂ x)) -
        trace D (w a c L) (Y G K (v₃ x)) + trace D (w a c L) (Y G K (v₄ x))‖) ≤ H*L*B := by
  obtain ⟨H,hH,hkern⟩ := ZIWindow.kernels
  refine ⟨H,hH,?_⟩
  intro K D V G a c L B hD hi hy ha ha' hL hw hB v₁ v₂ v₃ v₄ h₁ h₂ h₃ h₄ hm
  simpa only [pow_one] using fourMove hD hi hy hw (hkern ha ha' hL hw)
    hB 1 (Or.inl rfl) v₁ v₂ v₃ v₄ h₁ h₂ h₃ h₄
    (fun z hz him => by simpa only [pow_one] using hm z hz him)

end ZJ2
end

section
namespace ZJ2
open Mesh12 Mesh12.Jensen ZIWindow Set MeasureTheory Filter Real

theorem fiber_cont {K:ℕ} {D V:Set ℂ} {G:ℂ → ℂ} (hi : D ⊆ interior V)
    (hy : Regular V (Y G K)) (u : Angle K → Angle K) (hu : Continuous u)
    {z:ℂ} (hz : z ∈ D) : Continuous (fun x => Y G K (u x) z) := by
  have hc : Continuous (fun x => (u x,z)) := hu.prodMk continuous_const
  exact continuousOn_univ.mp (ContinuousOn.comp
    (f := fun x => (u x,z)) (g := Function.uncurry (Y G K))
    hy.1 hc.continuousOn (fun _ _ => ⟨Set.mem_univ _,interior_subset (hi hz)⟩))

theorem realBalls :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in Filter.atTop, ∀ (t : ℝ), 0 < t →
    let l := 2 * Real.sqrt t
    (∀ u ∈ Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
    ∀ P : Finset (Fin (K+1)), P ⊆ top → top.card ≤ 2*P.card →
    ∀ (x : Fin (K+1) → ℝ) (z : ℂ) (s : ℝ), 0 < s →
    (volume.restrict (cube (Fin (K+1)))).real
      {y | |(Y G K (fun p => if p ∈ P then y p else x p) z).re| ≤ s} ≤
      (C * Real.sqrt (Real.log K)) * s := by
  obtain ⟨C,hC,N,hN,h⟩ := Conjectures.TriangleLogSaving.Zi03
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N] with K hK
  intro t ht l hwin G hG top P hP hcard x z s hs
  let R := fun y : Fin (K+1) → ℝ =>
    (Y G K (fun p => if p ∈ P then y p else x p) z).re
  have hbound : (∫ y in cube (Fin (K+1)), if |R y - 0| ≤ s then (1:ℝ) else 0) ≤
      C*s*Real.sqrt (Real.log K) :=
    (h K t hK ht hwin G hG.1 hG.2 P hP hcard x z 0 s hs).2
  have hc : Continuous R := by
    obtain ⟨u,A,φ,_,he⟩ := AntiThree.decomp K (hN.trans hK) P
      (fun i hi => (Finset.mem_filter.mp (hP hi)).2) G x z
    rw [show R = fun y => u + ∑ p ∈ P, A p * cos (2*π*y p + φ p) from funext he]
    exact continuous_const.add (continuous_finsetSum P fun p _ => by fun_prop)
  have hS : MeasurableSet {y | |R y| ≤ s} :=
    measurableSet_le hc.abs.measurable measurable_const
  rw [← integral_indicator_one hS, mul_right_comm]
  simpa [Set.indicator] using hbound

end ZJ2
end

section
namespace ZJ2
open MeasureTheory

-- Adapted from the verified Zj01.Avoid, Zj01.Layer and Zj01.Point.
-- The general probability-space layer estimate follows from Zi04's logMoments
-- applied to |Re Z| + r and |Re Z|.
def sm {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (M : ℝ) (a : Ω → ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → μ.real {x | |(a x).re| ≤ s} ≤ M*s

private theorem smAvoid {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {a : Ω → ℂ} (hM : 0 < M) (ha : sm μ M a) :
    ∀ᵐ x ∂μ, (a x).re ≠ 0 := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have he : 0 < ε/M := by positivity
  rw [zero_add]
  apply le_trans _ ((ha (ε/M) he).trans_eq (mul_div_cancel₀ _ hM.ne'))
  refine measureReal_mono ?_
  intro x hx
  change ¬ (a x).re ≠ 0 at hx
  change |(a x).re| ≤ ε/M
  rw [not_not.mp hx,abs_zero]
  exact he.le

theorem logSingle : ∃ C : ℝ, 0<C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M r : ℝ}, 0<M → 0<r → ∀ b d : Ω → ℂ,
    Measurable b → Measurable d → (∀ x, ‖b x-d x‖ ≤ r) → sm μ M b → sm μ M d →
    let f := fun x => (Real.log ‖b x‖ - Real.log ‖d x‖)^2
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C*M*r := by
  obtain ⟨C,hC,h⟩ := ZIProb.logMoments
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ M r hM hr b d hb hd hbd sb sd
  have hsm (a : Ω → ℂ) (ha : sm μ M a) (s : ℝ) (hs : 0<s) :
      μ.real {x | ‖a x‖ ≤ s} ≤ M*s :=
    (measureReal_mono (fun x hx => (Complex.abs_re_le_norm (a x)).trans hx)).trans (ha s hs)
  obtain ⟨_,hi,_,_,hint⟩ := h μ b d M r 1 hM hr.le one_pos le_rfl
    hb.aemeasurable hd.aemeasurable hbd (hsm b sb) (hsm d sd)
  simpa only [sq_abs] using And.intro hint hi

private theorem smLayer : ∃ C : ℝ, 0<C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M r : ℝ}, 0<M → 0<r → ∀ a : Ω → ℂ,
    Measurable a → sm μ M a →
    Integrable (fun x => ZJ.H r (a x).re) μ ∧ (∫ x, ZJ.H r (a x).re ∂μ) ≤ C*M*r := by
  obtain ⟨C,hC,h⟩ := logSingle
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ M r hM hr a ha sa
  let b := fun x => ((|(a x).re| + r : ℝ) : ℂ)
  let d := fun x => ((|(a x).re| : ℝ) : ℂ)
  have hb : Measurable b := by unfold b; fun_prop
  have hd : Measurable d := by unfold d; fun_prop
  have hbd (x) : ‖b x - d x‖ ≤ r := by
    simp [b,d,abs_of_pos hr]
  have sb : sm μ M b := by
    intro s hs
    apply le_trans _ (sa s hs)
    refine measureReal_mono ?_
    intro x hx
    change |(a x).re| ≤ s
    exact (le_add_of_nonneg_right hr.le).trans ((le_abs_self _).trans hx)
  have sd : sm μ M d := by
    intro s hs
    simpa only [d,Complex.ofReal_re,abs_abs] using sa s hs
  obtain ⟨hint,hi⟩ := h μ hM hr b d hb hd hbd sb sd
  have heq : (fun x => (Real.log ‖b x‖ - Real.log ‖d x‖)^2) =ᵐ[μ]
      (fun x => ZJ.H r (a x).re) := by
    filter_upwards [smAvoid hM sa] with x hx
    have hx' := abs_pos.mpr hx
    simp only [ZJ.H,b,d,Complex.norm_real,Real.norm_eq_abs,abs_abs,
      abs_of_pos (show 0 < |(a x).re| + r by positivity)]
    rw [← Real.log_div (by positivity) hx'.ne',add_div,div_self hx'.ne']
  exact ⟨hint.congr heq,(integral_congr_ae heq).symm.trans_le hi⟩

theorem logMixed : ∃ C : ℝ, 0<C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M r : ℝ}, 0<M → 0<r → ∀ a b c d : Ω → ℂ,
    Measurable a → Measurable b → Measurable c → Measurable d →
    (∀ x, a x-b x-c x+d x=0) → (∀ x, ‖b x-d x‖≤r) → (∀ x, ‖c x-d x‖≤r) →
    sm μ M a → sm μ M b → sm μ M c → sm μ M d →
    let f := fun x => |Real.log ‖a x‖-Real.log ‖b x‖-Real.log ‖c x‖+Real.log ‖d x‖|
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C*M*r := by
  obtain ⟨C,hC,h⟩ := smLayer
  refine ⟨80*C,by positivity,?_⟩
  intro Ω _ μ _ M r hM hr a b c d ha hb hc hd he hbd hcd sa sb sc sd f
  let H := fun (w : Ω → ℂ) x => ZJ.H r (w x).re
  let g := fun x => 20 * (H d x + H b x + H c x + H a x)
  obtain ⟨ia,ja⟩ := h μ hM hr a ha sa
  obtain ⟨ib,jb⟩ := h μ hM hr b hb sb
  obtain ⟨ic,jc⟩ := h μ hM hr c hc sc
  obtain ⟨id',jd⟩ := h μ hM hr d hd sd
  have ig : Integrable g μ := (((id'.add ib).add ic).add ia).const_mul _
  have hle : f ≤ᵐ[μ] g := by
    filter_upwards [smAvoid hM sa,smAvoid hM sb,smAvoid hM sc,smAvoid hM sd]
      with x h1 h2 h3 h4
    have eb : d x + (b x-d x) = b x := by abel
    have ec : d x + (c x-d x) = c x := by abel
    have ea : d x + (b x-d x) + (c x-d x) = a x := by
      rw [← sub_eq_zero,show d x + (b x-d x) + (c x-d x)-a x = -(a x-b x-c x+d x) by abel,
        he,neg_zero]
    have hp := ZJ.point r hr (b x-d x) (c x-d x) (d x) (hbd x) (hcd x)
      h4 (by rwa [eb]) (by rwa [ec]) (by rwa [ea])
    rw [ZJ.D,ea,eb,ec] at hp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hp
  have i : Integrable f μ := by
    apply ig.mono' (show Measurable f by unfold f; fun_prop).aestronglyMeasurable
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ f x by unfold f; positivity)]
    exact hx
  refine ⟨i,(integral_mono_ae i ig hle).trans ?_⟩
  unfold g
  rw [integral_const_mul,
    integral_add (f := fun x => H d x+H b x+H c x) ((id'.add ib).add ic) ia,
    integral_add (f := fun x => H d x+H b x) (id'.add ib) ic,
    integral_add id' ib]
  linarith only [ja,jb,jc,jd]

end ZJ2
end

section
namespace ZJ2
open Mesh12 Mesh12.Jensen ZIWindow Set MeasureTheory
open Real (log)

set_option maxHeartbeats 1000000 in
theorem combine : ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ {K:ℕ} {D V:Set ℂ} {G:ℂ → ℂ} {a c L U M r : ℝ},
    IsCompact D → D ⊆ interior V → Regular V (Y G K) → 1 ≤ a → a ≤ 10 → 100 ≤ L →
    Test D (w a c L) → 0 ≤ U → 0 < M → 0 < r →
    let μ := volume.restrict (cube (Fin (K+1)))
    let W := fun x => trace D (w a c L) (Y G K x)
    (∀ x, ‖W x‖ ≤ U) →
    ∀ v₁ v₂ v₃ v₄ : Angle K → Angle K,
    Continuous v₁ → Continuous v₂ → Continuous v₃ → Continuous v₄ →
    (∀ z ∈ D, |z.im| ≤ 2/L →
      let f := fun (v : Angle K → Angle K) x => Y G K (v x) z
      sm μ M (f v₁) ∧ sm μ M (f v₂) ∧ sm μ M (f v₃) ∧ sm μ M (f v₄) ∧
      ∀ x, f v₁ x - f v₂ x - f v₃ x + f v₄ x = 0 ∧
        ‖f v₂ x - f v₄ x‖ ≤ r ∧ ‖f v₃ x - f v₄ x‖ ≤ r) →
    let d := fun x => |‖W (v₁ x)‖^2 - ‖W (v₂ x)‖^2 - ‖W (v₃ x)‖^2 + ‖W (v₄ x)‖^2|
    IntegrableOn d (cube (Fin (K+1))) ∧
      (∫ x in cube (Fin (K+1)), d x) ≤ (C*U*L+E*L^2)*(M*r) := by
  obtain ⟨H,hH,hmi⟩ := mixed
  obtain ⟨J,hJ,hsi⟩ := single
  obtain ⟨A,hA,hm⟩ := logMixed
  obtain ⟨B,hB,hs⟩ := logSingle
  refine ⟨2*H*A,2*J^2*B,by positivity,by positivity,?_⟩
  intro K D V G a c L U M r hD hi hy ha ha' hL hw hU hM hr μ W hu
    v₁ v₂ v₃ v₄ h₁ h₂ h₃ h₄ hb d
  let : IsProbabilityMeasure μ := ZIMix.probability _
  have hW : Continuous W := ZICost.cont hD hi hy (ZIArc.per K G) hw
  have hM' := hmi hD hi hy ha ha' hL hw (show 0 ≤ A*M*r by positivity)
    v₁ v₂ v₃ v₄ h₁ h₂ h₃ h₄ (by
      intro z hz him
      obtain ⟨s₁,s₂,s₃,s₄,h⟩ := hb z hz him
      exact hm μ hM hr _ _ _ _
        (fiber_cont hi hy _ h₁ hz).measurable (fiber_cont hi hy _ h₂ hz).measurable
        (fiber_cont hi hy _ h₃ hz).measurable (fiber_cont hi hy _ h₄ hz).measurable
        (fun x => (h x).1) (fun x => (h x).2.1) (fun x => (h x).2.2) s₁ s₂ s₃ s₄)
  have pair (u v : Angle K → Angle K) (cu : Continuous u) (cv : Continuous v)
      (huv : ∀ z ∈ D, |z.im| ≤ 2/L →
        sm μ M (fun x => Y G K (u x) z) ∧ sm μ M (fun x => Y G K (v x) z) ∧
        ∀ x, ‖Y G K (u x) z - Y G K (v x) z‖ ≤ r) :
      (∫ x in cube (Fin (K+1)), ‖W (u x) - W (v x)‖^2) ≤ (J*L)^2*(B*M*r) := by
    apply hsi hD hi hy ha ha' hL hw (by positivity) u v cu cv
    intro z hz him
    obtain ⟨su,sv,h⟩ := huv z hz him
    simpa only [sq_abs,IntegrableOn,μ] using hs μ hM hr _ _
      (fiber_cont hi hy _ cu hz).measurable (fiber_cont hi hy _ cv hz).measurable h su sv
  have h₁₃ := pair _ _ h₁ h₃ (by
    intro z hz him
    obtain ⟨s₁,_,s₃,_,h⟩ := hb z hz him
    refine ⟨s₁,s₃,fun x => ?_⟩
    have he : Y G K (v₁ x) z - Y G K (v₃ x) z = Y G K (v₂ x) z - Y G K (v₄ x) z := by
      linear_combination (h x).1
    rw [he]
    exact (h x).2.1)
  have h₂₄ := pair _ _ h₂ h₄ (by
    intro z hz him
    obtain ⟨_,s₂,_,s₄,h⟩ := hb z hz him
    exact ⟨s₂,s₄,fun x => (h x).2.1⟩)
  have h₃₄ := pair _ _ h₃ h₄ (by
    intro z hz him
    obtain ⟨_,_,s₃,s₄,h⟩ := hb z hz him
    exact ⟨s₃,s₄,fun x => (h x).2.2⟩)
  obtain ⟨hint,hval⟩ := quad hU _ _ _ _ (hW.comp h₁) (hW.comp h₂) (hW.comp h₃) (hW.comp h₄)
    (fun x => hu _) (fun x => hu _) hM' h₁₃ h₂₄ h₃₄
  exact ⟨hint,hval.trans_eq (by ring)⟩

end ZJ2
end

set_option maxHeartbeats 1400000 in
theorem Conjectures.TriangleLogSaving.Zj02 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
    ∀ h α β : ℝ, 0 < h → h ≤ 1/2 → |α| ≤ h → |β| ≤ h →
      let F := fun (a b : ℝ) (y : Fin (K+1) → ℝ) =>
        X (fun i => u y i + (if i = p then a else 0) + (if i = q then b else 0)) j
      let D := fun y => |F α β y - F α 0 y - F 0 β y + F 0 0 y|
      MeasureTheory.IntegrableOn D B ∧
      (∫ y in B, D y) ≤ C*(Real.log K)^2 * Real.sqrt (Real.log K/K) * h) := by
  obtain ⟨A,hA,hshift⟩ := ZJ2.shift
  obtain ⟨M,hM,hballs⟩ := ZJ2.realBalls
  obtain ⟨U,hU,huniform⟩ := ZJ2.uniform
  obtain ⟨C,E,hC,hE,hcomb⟩ := ZJ2.combine
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((Mesh12.setup.and ZIFlow.scales).and (hshift.and (hballs.and huniform)))
  refine ⟨(C*U*3+E*9)*(M*A),by positivity,max N 100,by omega,?_⟩
  intro K t hK ht l hwin G hg₀ hg θ vder a R e F Y g L J c h w W X B top P hP hcard
    p hp q hq hpq hpP hqP x j hj u s α β hs hs' hα hβ Z D
  obtain ⟨⟨hSetup,hk,hscale⟩,hsh,hb,hun⟩ := hN K (by omega)
  have hG : SM23.IsLogGamma G := ⟨hg₀,hg⟩
  obtain ⟨_,hL,⟨V,hV,hi,hDom⟩,hcen⟩ := hSetup t ht hwin G hG
  obtain ⟨ha,ha',hupper⟩ := hscale t ht hwin G hG
  obtain ⟨hl,hr⟩ := hcen j hj
  change t + a + 2 ≤ c j at hl
  change c j + a + 2 ≤ t+l at hr
  change 1 ≤ a at ha
  change 100 ≤ L at hL
  change L ≤ 3*Real.log K at hupper
  have hy := Mesh12.regular K hk G hG V hV hDom
  obtain ⟨hD,hw,heq⟩ := Mesh12.window (by linarith : 0 < a) hL hl hr
  have hc : ((c j:ℝ):ℂ) ∈ Mesh12.box t l := by
    change t ≤ ((c j:ℝ):ℂ).re ∧ ((c j:ℝ):ℂ).re ≤ t+l ∧ |((c j:ℝ):ℂ).im| ≤ 1/8
    rw [Complex.ofReal_re,Complex.ofReal_im,abs_zero]
    exact ⟨by linarith,by linarith,by norm_num⟩
  have hk' : (1:ℝ) < K := by exact_mod_cast (by omega : 1 < K)
  have hlg := Real.log_pos hk'
  have hL' : 0 < L := by linarith
  have hu := hun hi hDom hc hG hy ha ha' hL
  let v := fun b d (y : ZIWindow.Angle K) => ZJ2.sh p q b d (u y)
  have cu : Continuous u := by
    apply continuous_pi
    intro i
    by_cases hpi : i ∈ P
    · simpa only [u,ite_eq_left hpi] using (continuous_apply i : Continuous (fun y : ZIWindow.Angle K => y i))
    · simpa only [u,ite_eq_right hpi] using (continuous_const : Continuous (fun _ : ZIWindow.Angle K => x i))
  have cv (b d : ℝ) : Continuous (v b d) := by
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp cu).add continuous_const).add continuous_const
  let f := fun b d y z => Mesh12.Y G K (v b d y) z
  let μ := MeasureTheory.volume.restrict (Mesh12.cube (Fin (K+1)))
  have sm (b d : ℝ) (z : ℂ) : ZJ2.sm μ (M*Real.sqrt (Real.log K)) (fun y => f b d y z) := by
    have hv : v b d = fun (y:ZIWindow.Angle K) i => if i ∈ P then y i else v b d x i := by
      funext y i
      by_cases hip : i ∈ P
      · have ip : i ≠ p := by rintro rfl;contradiction
        have iq : i ≠ q := by rintro rfl;contradiction
        simp [u,v,ZJ2.sh,hip,ip,iq]
      simp [u,v,ZJ2.sh,hip]
    unfold f
    rw [hv]
    exact hb t ht hwin G hG P hP hcard (v b d x) z
  let T := fun y => Mesh12.Jensen.trace (Mesh12.box t l) (Mesh12.w a (c j) L) (Mesh12.Y G K y)
  have ex (b d : ℝ) (y : ZIWindow.Angle K) : Z b d y = ‖T (v b d y)‖^2 :=
    congrArg (fun z : ℂ => ‖z‖^2) (heq (Mesh12.Y G K (v b d y)))
  have hd : D = fun y => |‖T (v α β y)‖^2 - ‖T (v α 0 y)‖^2 - ‖T (v 0 β y)‖^2 + ‖T (v 0 0 y)‖^2| := by
    funext y
    unfold D
    rw [ex,ex,ex,ex]
  rw [hd]
  have hpK : 0 < K := by omega
  obtain ⟨hint,hval⟩ := hcomb hD hi hy ha ha' hL hw (by positivity : 0 ≤ U*Real.log K)
    (by positivity : 0 < M*Real.sqrt (Real.log K)) (by positivity : 0 < A*s/Real.sqrt K)
    hu (v α β) (v α 0) (v 0 β) (v 0 0) (cv _ _) (cv _ _) (cv _ _) (cv _ _)
    (fun z hz him => ⟨sm _ _ _,sm _ _ _,sm _ _ _,sm _ _ _,fun y =>
      hsh t ht hwin G hG p hp q hq hpq (u y) z hz him s α β hs hs' hα hβ⟩)
  refine ⟨hint,hval.trans ?_⟩
  change (C * (U*Real.log K) * L + E * L^2) * (M*Real.sqrt (Real.log K)*(A*s/Real.sqrt K)) ≤ _
  calc
    _ ≤ (C * (U*Real.log K) * (3*Real.log K) + E * (3*Real.log K)^2) *
        (M*Real.sqrt (Real.log K)*(A*s/Real.sqrt K)) := by gcongr
    _ = _ := by rw [Real.sqrt_div hlg.le];ring
