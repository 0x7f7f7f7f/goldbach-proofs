import Mathlib
import Conjectures.TriangleLogSaving.Zn05.Part1

noncomputable section

namespace Zn05Upper
open MeasureTheory Filter ZE Set Causal SharpZ Zn05Kernel Zn05Shift
open scoped Real Topology Convolution

private def bWeight (h : ℝ → ℝ) (x : ℝ) := Real.exp (2 * x) * h x
private def bAcc (h : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, bWeight h t
private def bAdj (T : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  h x + (1 / T) * Real.exp (-(2 * x)) * bAcc h x

private lemma bWeightInt {h : ℝ → ℝ} (hh : fast 3 h) : Integrable (bWeight h) := by
  obtain ⟨hc, C, hC, hb⟩ := hh
  refine (nExpInt.const_mul C).mono' (Continuous.aestronglyMeasurable (by unfold bWeight; fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [bWeight, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hb x) (Real.exp_pos _).le).trans ?_
  dsimp only [nExp]
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_abs_self x])) hC.le

private lemma bAccZero {h : ℝ → ℝ} (hs : posSupp h) {x : ℝ} (hx : x < 0) : bAcc h x = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  simp [bWeight, hs t ((mem_Iic.mp ht).trans_lt hx)]

private lemma bAdjSupp (T : ℝ) {h : ℝ → ℝ} (hs : posSupp h) : posSupp (bAdj T h) := by
  intro x hx
  simp [bAdj, hs x hx, bAccZero hs hx]

private lemma bAdjFast {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ} (hh : fast 3 h) (hs : posSupp h) :
    fast 2 (bAdj T h) := by
  have hi := bWeightInt hh
  have hc : Continuous (bAcc h) := by
    have he : bAcc h = fun x => (∫ t in (0 : ℝ)..x, bWeight h t) + bAcc h 0 := by
      funext x
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
      exact (sub_add_cancel _ _).symm
    rw [he]
    exact (hi.continuous_primitive 0).add continuous_const
  obtain ⟨ch, C, hC, hb⟩ := hh
  let D := ∫ t, ‖bWeight h t‖
  have hd : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  refine ⟨by unfold bAdj; fun_prop, C + 1 / T * D, by positivity, ?_⟩
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · rw [bAdjSupp T hs x hx, abs_zero]
    positivity
  have ha : |bAcc h x| ≤ D := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (ae_of_all _ fun t => norm_nonneg _))
  have h1 : |h x| ≤ C * Real.exp (-(2 * |x|)) :=
    (hb x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg x])) hC.le)
  have h2 : |(1 / T) * Real.exp (-(2 * x)) * bAcc h x| ≤ (1 / T * D) * Real.exp (-(2 * |x|)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / T * Real.exp (-(2 * x))),
      abs_of_nonneg hx, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity))
      (Real.exp_pos _).le
  have htri := abs_add_le (h x) ((1 / T) * Real.exp (-(2 * x)) * bAcc h x)
  rw [add_mul]
  unfold bAdj
  linarith

private def bTilted (z : ℂ) (h : ℝ → ℝ) (x : ℝ) := Complex.exp (z * x) * h x
private def bDecay (z : ℂ) := (Ici (0 : ℝ)).indicator (fun x => Complex.exp ((z - 2) * x))

private lemma bTiltConv (z : ℂ) (h : ℝ → ℝ) (x : ℝ) :
    (bTilted z h ⋆[ContinuousLinearMap.mul ℂ ℂ] bDecay z) x =
    Complex.exp (z * x) * (Real.exp (-(2 * x)) * bAcc h x : ℝ) := by
  rw [convolution_def, bAcc, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_const_mul, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [ContinuousLinearMap.mul_apply', bDecay]
  by_cases ht : t ≤ x
  · rw [indicator_of_mem (mem_Iic.mpr ht), indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr ht))]
    unfold bWeight bTilted
    push_cast
    rw [mul_right_comm, ← Complex.exp_add, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    ring_nf
  · rw [indicator_of_notMem (show t ∉ Iic x from ht),
      indicator_of_notMem (show x - t ∉ Ici (0 : ℝ) from fun hm => ht (sub_nonneg.mp (mem_Ici.mp hm))), mul_zero]

private lemma bAdjLap (T : ℝ) {h : ℝ → ℝ} (hh : fast 3 h) (z : ℂ) (hz : |z.re| < 1) :
    lap (bAdj T h) z = lap h z * (1 + 1 / (T * (2 - z))) := by
  have hneg : (z - 2).re < 0 := by simp; linarith [le_abs_self z.re]
  have hi : Integrable (bTilted z h) := lap_int hh (by linarith)
  have hd : Integrable (bDecay z) :=
    (integrable_indicator_iff measurableSet_Ici).mpr (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_complex_Ioi hneg 0))
  have hval : ∫ x, bDecay z x = 1 / (2 - z) := by
    rw [bDecay, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi hneg]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← neg_sub 2 z, neg_div_neg_eq]
  have he : bTilted z (bAdj T h) = fun x => bTilted z h x +
      (1 / (T : ℂ)) * (bTilted z h ⋆[ContinuousLinearMap.mul ℂ ℂ] bDecay z) x := by
    funext x
    rw [bTiltConv]
    unfold bTilted bAdj
    push_cast
    ring
  change (∫ x, bTilted z (bAdj T h) x) = _
  rw [he, integral_add hi ((hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hd).const_mul _),
    integral_const_mul, integral_convolution _ hi hd, hval, ContinuousLinearMap.mul_apply']
  change lap h z + _ * (lap h z * _) = _
  rw [div_mul_eq_div_div]
  ring

private lemma bEarly {h : ℝ → ℝ} {b : ℝ} (he : ∀ x, x ≤ b → 0 ≤ h x) {x : ℝ} (hx : x ≤ b) :
    0 ≤ bAcc h x :=
  setIntegral_nonneg measurableSet_Iic fun t ht =>
    mul_nonneg (Real.exp_pos _).le (he t ((mem_Iic.mp ht).trans hx))

private lemma bReserve {T : ℝ} (hT : 0 < T) {n : ℝ} (hn : 2 ≤ n) {h : ℝ → ℝ} (hh : fast 3 h)
    (he : ∀ x, x ≤ n / T → 0 ≤ h x)
    (hl : ∀ x, (n - 1) / T ≤ x → x ≤ n / T → T / (200 * n) ≤ h x) :
    1 / (200 * n) ≤ bAcc h (n / T) := by
  have hp : 0 < n := by linarith
  let a := (n - 1) / T
  let b := n / T
  have ha : 0 ≤ a := div_nonneg (by linarith) hT.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hT.le
  have hi := bWeightInt hh
  have hb := bEarly he hab
  have hval : (∫ _ : ℝ in Ioc a b, T / (200 * n)) = 1 / (200 * n) := by
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
    unfold a b
    field_simp
    ring
  have hmon : 1 / (200 * n) ≤ bAcc h b - bAcc h a := by
    rw [← hval, bAcc, bAcc, intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn
      measurableSet_Ioc fun t ht => ?_
    have ht0 := ha.trans ht.1.le
    exact (hl t ht.1.le ht.2).trans (le_mul_of_one_le_left (he t ht.2)
      (Real.one_le_exp_iff.mpr (by positivity)))
  exact hmon.trans (sub_le_self _ hb)

private lemma bLoss (T : ℝ) {h : ℝ → ℝ} (hh : fast 3 h)
    (hf : ∀ x : ℝ, -(1 / T ^ 4) * Real.exp (-(3 * x)) ≤ h x)
    {b x : ℝ} (hb : 0 ≤ b) (hx : b ≤ x) :
    -(1 / T ^ 4) ≤ bAcc h x - bAcc h b := by
  have hi := bWeightInt hh
  have hd := (integrableOn_exp_neg_Ioi 0).mono_set
    (show Ioc b x ⊆ Ioi (0 : ℝ) from fun _ ht => hb.trans_lt ht.1)
  have hle : (∫ t in Ioc b x, Real.exp (-t)) ≤ 1 := by
    rw [← integral_exp_neg_Ioi_zero]
    refine setIntegral_mono_set (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun t => (Real.exp_pos _).le) ?_
    exact ae_of_all _ fun _ ht => hb.trans_lt ht.1
  rw [bAcc, bAcc, intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    intervalIntegral.integral_of_le hx]
  refine le_trans (b := ∫ t in Ioc b x, -(1 / T ^ 4) * Real.exp (-t)) ?_ ?_
  · rw [integral_const_mul]
    simpa using mul_le_mul_of_nonpos_left hle (show -(1 / T ^ 4) ≤ 0 by simp; positivity)
  · refine setIntegral_mono_on (hd.const_mul _) hi.integrableOn measurableSet_Ioc fun t _ => ?_
    unfold bWeight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf t) (Real.exp_pos _).le)
    rw [mul_left_comm, ← Real.exp_add, show 2 * t + -(3 * t) = -t by ring]

private lemma env_three_u {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} (hn : (n : ℝ) ≤ T) :
    env T n 3 ≤ 1 / T ^ 4 := by
  have hpos : 0 < T := by linarith
  have ht : 0 < T - 3 := by linarith
  have hbase : T / (T - 3) ≤ Real.exp (3 / (T - 3)) := by
    rw [show T / (T - 3) = 3 / (T - 3) + 1 by field_simp; ring]
    exact Real.add_one_le_exp _
  have hpow : (T / (T - 3)) ^ n ≤ T := by
    calc
      (T / (T - 3)) ^ n ≤ Real.exp (3 / (T - 3)) ^ n := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((n : ℝ) * (3 / (T - 3))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 6 := by
        rw [Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ ht]
        linarith
      _ = Real.exp 1 ^ 6 := by simp
      _ ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ T := by linarith
  unfold env
  calc
    (T - 3) / T ^ 6 * (T / (T - 3)) ^ n ≤ T / T ^ 6 * T := by gcongr; linarith
    _ = 1 / T ^ 4 := by field_simp

private lemma env_dom_pulse {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} (hn : 2 ≤ n) (hnT : (n : ℝ) ≤ T)
    {g : ℝ → ℝ} (hg : fast 3 g) (hgs : posSupp g)
    (he : ∀ σ : ℝ, σ ≤ 3 → ∀ x : ℝ, |g x| ≤ env T n σ * Real.exp (-(σ * x)))
    {x : ℝ} (hx : x ≤ (n : ℝ) / T) :
    |g x| ≤ (10 * (n : ℝ) / T ^ 6) * pulse T n x := by
  have hpos : 0 < T := by linarith
  have hnn : 0 ≤ pulse T n x := (gamma T (by linarith) n hn).2.2.1 x
  rcases lt_trichotomy x 0 with hx' | rfl | hx'
  · rw [hgs x hx', abs_zero]
    positivity
  · have hg0 : g 0 = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq
        (hg.1.continuousWithinAt.tendsto (s := Set.Iio (0 : ℝ))) tendsto_const_nhds ?_
      exact (eventually_mem_nhdsWithin).mono hgs
    rw [hg0, abs_zero]
    positivity
  · let σ := T - (n : ℝ) / x
    have hσ : σ ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hx').mpr
      (by rw [mul_comm]; exact (le_div_iff₀ hpos).mp hx))
    have ht_pos : 0 < T - σ := by unfold σ; rw [sub_sub_cancel]; positivity
    have hlo := (gamma T (by linarith) n hn).2.2.2.2.1 x hx' hx
    dsimp only at hlo
    have hge := he σ (by linarith) x
    have heq : env T n σ * Real.exp (-(σ * x)) =
        (10 * (n : ℝ) / T ^ 6) * ((T - σ) / (10 * (n : ℝ)) * (T / (T - σ)) ^ n * Real.exp (-(σ * x))) := by
      unfold env
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 10 * (n : ℝ) / T ^ 6 by positivity)
    linarith

lemma build_aux_kernel {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} (hn : 500 ≤ n) (hnT : (n : ℝ) ≤ T)
    {B : ℂ → ℂ} (ha : analyticLeft B) (hr : realLeft B)
    (hzero : ∀ a : ℂ, zero a → T < |a.im| → 0 < ord a ∧ divAt B (a - 1 / 2) (ord a))
    (hclose : ∀ z : ℂ, z.re ≤ 3 → |z.im| ≤ (T - z.re) / 4 → ‖B z - 1‖ ≤ 3 / T ^ 8)
    (hbnd : Bound T n (fun z => (B z - 1) * gen T n z)) :
    ∃ q : ℝ → ℝ, fast 2 q ∧ posSupp q ∧ (∀ x, 0 ≤ q x) ∧
      (∀ s, zero s → T < |s.im| → kills q s) ∧
      (∀ x, x ≤ (n : ℝ) / T → pulse T n x ≤ 2 * q x) ∧
      (∀ x, (n : ℝ) / T ≤ x → (1 / (800 * (n : ℝ) * T)) * Real.exp (-(2 * x)) ≤ q x) ∧
      (∫ x, Real.exp (x / 2) * q x) ≤ 1001 := by
  have hT10 : 10 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hn2 : 2 ≤ n := by omega
  have hnr : 2 ≤ (n : ℝ) := by exact_mod_cast hn2
  have ha_g : analyticLeft (fun z => (B z - 1) * gen T n z) := by
    intro z hz
    have hne : (T : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)
    exact ((ha z hz).sub analyticAt_const).mul
      ((analyticAt_const.div (analyticAt_const.sub analyticAt_id) hne).pow _)
  have hr_g : realLeft (fun z => (B z - 1) * gen T n z) := by
    intro z hz
    have hB : B (star z) = star (B z) := hr z hz
    have hgen : gen T n (star z) = star (gen T n z) := by
      unfold gen
      simp only [Complex.star_def, map_pow, map_div₀, map_sub, Complex.conj_ofReal]
    dsimp only
    rw [hB, hgen]
    simp only [Complex.star_def, map_mul, map_sub, map_one]
  obtain ⟨g, hg_fast, hg_supp, hg_lap, hg_env⟩ := inverse T hT10 n hn2 _ ha_g hr_g hbnd
  obtain ⟨hh_fast, hh_supp, hh_nn, hh_gap, hh_front, hh_lap⟩ :=
    saddle T hT n hn2 hnT g hg_fast hg_supp hg_env
  let h := fun x => pulse T n x + g x
  let q := bAdj T h
  have hq_fast : fast 2 q := bAdjFast hT_pos hh_fast hh_supp
  have hq_supp : posSupp q := bAdjSupp T hh_supp
  have hq_lap : ∀ z : ℂ, |z.re| < 1 → lap q z = B z * gen T n z * (1 + 1 / (T * (2 - z))) := by
    intro z hz
    rw [bAdjLap T hh_fast z hz, hh_lap z hz, hg_lap z hz]
    ring
  have hq_lo1 (x : ℝ) (hx : x ≤ (n : ℝ) / T) : pulse T n x ≤ 2 * q x := by
    have h1 := env_dom_pulse hT hn2 hnT hg_fast hg_supp hg_env hx
    have hsmall : 2 * (10 * (n : ℝ) / T ^ 6) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      have : 2 * (10 * (n : ℝ)) ≤ T ^ 2 := by nlinarith
      exact this.trans (pow_le_pow_right₀ (by linarith) (show 2 ≤ 6 by norm_num))
    have h2 : 2 * |g x| ≤ pulse T n x := by
      have hm := mul_le_mul_of_nonneg_right hsmall ((gamma T hT10 n hn2).2.2.1 x)
      linarith
    have h3 : pulse T n x ≤ 2 * h x := by unfold h; linarith [neg_le_abs (g x)]
    have h4 : 0 ≤ (1 / T) * Real.exp (-(2 * x)) * bAcc h x :=
      mul_nonneg (by positivity) (bEarly hh_nn hx)
    unfold q bAdj
    linarith
  have hq_lo2 (x : ℝ) (hx : (n : ℝ) / T ≤ x) :
      (1 / (800 * (n : ℝ) * T)) * Real.exp (-(2 * x)) ≤ q x := by
    have hb0 : 0 ≤ (n : ℝ) / T := by positivity
    have hres := bReserve hT_pos hnr hh_fast hh_nn hh_gap
    have hloss := bLoss T hh_fast hh_front hb0 hx
    have hacc_lo : 1 / (400 * (n : ℝ)) ≤ bAcc h x := by
      have h1 : 1 / T ^ 4 ≤ 1 / (400 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 400 * (n : ℝ) ≤ T ^ 2 := by nlinarith
        have h2 := this.trans (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 4))
        linarith
      linarith [show 1 / (200 * (n : ℝ)) = 1 / (400 * (n : ℝ)) + 1 / (400 * (n : ℝ)) by ring]
    have hpay : 1 / (800 * (n : ℝ) * T) + 1 / T ^ 4 ≤ (1 / T) * bAcc h x := by
      have h1 : 1 / T ^ 4 ≤ 1 / (800 * (n : ℝ) * T) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 800 * (n : ℝ) ≤ T ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right this hT_pos.le
        have h3 : T ^ 2 * T ≤ T ^ 4 := by nlinarith
        linarith
      have h2 := mul_le_mul_of_nonneg_left hacc_lo (show 0 ≤ 1 / T by positivity)
      linarith [show 1 / T * (1 / (400 * (n : ℝ))) = 1 / (800 * (n : ℝ) * T) + 1 / (800 * (n : ℝ) * T) by ring]
    have hex : Real.exp (-(3 * x)) ≤ Real.exp (-(2 * x)) :=
      Real.exp_le_exp.mpr (by linarith [hb0.trans hx])
    have hfront : -(1 / T ^ 4) * Real.exp (-(2 * x)) ≤ h x := by
      have hm := mul_le_mul_of_nonneg_left hex (show 0 ≤ 1 / T ^ 4 by positivity)
      linarith [hh_front x]
    have hterm : (1 / (800 * (n : ℝ) * T) + 1 / T ^ 4) * Real.exp (-(2 * x)) ≤
        (1 / T) * Real.exp (-(2 * x)) * bAcc h x := by
      have hm := mul_le_mul_of_nonneg_right hpay (Real.exp_pos (-(2 * x))).le
      linarith [show (1 / T) * Real.exp (-(2 * x)) * bAcc h x =
        (1 / T) * bAcc h x * Real.exp (-(2 * x)) by ring]
    unfold q bAdj
    linarith
  have hq_nn (x : ℝ) : 0 ≤ q x := by
    rcases le_total x ((n : ℝ) / T) with hx | hx
    · linarith [hq_lo1 x hx, (gamma T hT10 n hn2).2.2.1 x]
    · exact le_trans (by positivity) (hq_lo2 x hx)
  have hq_kill (a : ℂ) (ha0 : zero a) (hi : T < |a.im|) : kills q a := by
    obtain ⟨ho, gf, hgf, he⟩ := hzero a ha0 hi
    have hw : |(a - 1 / 2).re| < 1 := by
      norm_num
      exact abs_lt.mpr ⟨by linarith [ha0.1], by linarith [ha0.2.1]⟩
    have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT_pos.ne'
    have hd : (T : ℂ) - (a - 1 / 2) ≠ 0 := by
      intro e
      have := congrArg Complex.re e
      rw [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith [(abs_lt.mp hw).2]
    have hd' : 2 - (a - 1 / 2) ≠ 0 := by
      intro e
      have := congrArg Complex.re e
      rw [Complex.sub_re, Complex.re_ofNat, Complex.zero_re] at this
      linarith [(abs_lt.mp hw).2]
    have hmul : (T : ℂ) * (2 - (a - 1 / 2)) ≠ 0 := mul_ne_zero ht hd'
    apply ZE.yields hq_fast ha0 ho
    refine ⟨fun z => gf z * gen T n z * (1 + 1 / (T * (2 - z))), ?_, ?_⟩
    · unfold gen
      fun_prop (disch := first | exact hd | exact hmul)
    · filter_upwards [he, (isOpen_lt Complex.continuous_re.abs
        (continuous_const (y := 1))).mem_nhds hw] with z hz hw'
      rw [hq_lap z hw', hz]
      unfold ord
      ring
  have hq_exp : (∫ x, Real.exp (x / 2) * q x) ≤ 1001 := by
    have h1 : lap q ((1 / 2 : ℝ) : ℂ) = ((∫ x : ℝ, Real.exp (x / 2) * q x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      unfold lap
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    have h2 : gen T n ((1 / 2 : ℝ) : ℂ) = (((T / (T - 1 / 2)) ^ n : ℝ) : ℂ) := by simp [gen]
    have h3 : 1 + 1 / ((T : ℂ) * (2 - ((1 / 2 : ℝ) : ℂ))) = ((1 + 1 / (T * (2 - 1 / 2)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hq_lap ((1 / 2 : ℝ) : ℂ) (by norm_num), h2, h3] at h1
    have hre : (∫ x : ℝ, Real.exp (x / 2) * q x) =
        (B ((1 / 2 : ℝ) : ℂ)).re * (T / (T - 1 / 2)) ^ n * (1 + 1 / (T * (2 - 1 / 2))) := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
        congrArg Complex.re h1.symm
    rw [hre]
    have hB_le : (B ((1 / 2 : ℝ) : ℂ)).re ≤ 2 := by
      have hc := (Complex.abs_re_le_norm _).trans
        (hclose ((1 / 2 : ℝ) : ℂ) (by simp; norm_num) (by simp; linarith))
      have h3T : 3 / T ^ 8 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (3 : ℝ) ≤ T := by linarith
        exact this.trans (le_self_pow₀ (by linarith) (by norm_num))
      have hsub : |(B ((1 / 2 : ℝ) : ℂ)).re - 1| ≤ 3 / T ^ 8 := by simpa using hc
      linarith [(abs_le.mp hsub).2]
    have hG_le : (T / (T - 1 / 2)) ^ n ≤ 3 := by
      have hd : 0 < T - 1 / 2 := by linarith
      have hb1 : T / (T - 1 / 2) ≤ Real.exp (1 / T) := by
        refine le_trans (b := 1 / T + 1) ?_ (Real.add_one_le_exp _)
        rw [div_le_iff₀ hd]
        field_simp
        linarith
      have hp1 := pow_le_pow_left₀ (by positivity) hb1 n
      rw [← Real.exp_nat_mul, mul_one_div] at hp1
      have he1 : Real.exp ((n : ℝ) / T) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((div_le_one hT_pos).mpr hnT)
      linarith [Real.exp_one_lt_d9]
    have hC_le : 1 + 1 / (T * (2 - 1 / 2)) ≤ 2 := by
      have : 1 / (T * (2 - 1 / 2)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have h0B : 0 ≤ (B ((1 / 2 : ℝ) : ℂ)).re := by
      have hc := (Complex.abs_re_le_norm _).trans
        (hclose ((1 / 2 : ℝ) : ℂ) (by simp; norm_num) (by simp; linarith))
      have h3T : 3 / T ^ 8 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (3 : ℝ) ≤ T := by linarith
        exact this.trans (le_self_pow₀ (by linarith) (by norm_num))
      have hsub : |(B ((1 / 2 : ℝ) : ℂ)).re - 1| ≤ 3 / T ^ 8 := by simpa using hc
      linarith [(abs_le.mp hsub).1]
    have hG_nn : 0 ≤ (T / (T - 1 / 2)) ^ n := pow_nonneg (div_nonneg hT_pos.le (by linarith)) n
    have hC_nn : 0 ≤ 1 + 1 / (T * (2 - 1 / 2)) := by positivity
    have hprod := mul_le_mul (mul_le_mul hB_le hG_le hG_nn (by norm_num))
      hC_le hC_nn (by norm_num)
    linarith
  exact ⟨q, hq_fast, hq_supp, hq_nn, hq_kill, hq_lo1, hq_lo2, hq_exp⟩

private lemma cosh_shifted_le {T h' x : ℝ} (hT : 10 ≤ T) (hh0 : 0 ≤ h') (hh1 : h' ≤ 1 / 4)
    (hx : 0 ≤ x) :
    Real.cosh ((x - h') / 2) - 1 ≤
      (4 / 31) * (x - h') ^ 2 + 2 * Real.exp (-(T - 1) / 4) * Real.exp ((T / 2) * x) := by
  have hexp_nn : 0 ≤ 2 * Real.exp (-(T - 1) / 4) * Real.exp ((T / 2) * x) := by positivity
  by_cases hle : x ≤ h' + 1 / 2
  · have habs : |x - h'| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    let s := (x - h') ^ 2 / 8
    have hs_nn : 0 ≤ s := by unfold s; positivity
    have hs_le : s ≤ 1 / 32 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      unfold s
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have h1s_pos : 0 < 1 - s := by linarith
    have hcosh : Real.cosh ((x - h') / 2) ≤ Real.exp s := by
      refine (Real.cosh_le_exp_half_sq ((x - h') / 2)).trans (Real.exp_le_exp.mpr ?_)
      unfold s
      linarith [show ((x - h') / 2) ^ 2 / 2 = (x - h') ^ 2 / 8 by ring]
    have hexp_le : Real.exp s ≤ 1 / (1 - s) := by
      have h1 := Real.add_one_le_exp (-s)
      have hm := mul_le_mul_of_nonneg_right (show 1 - s ≤ Real.exp (-s) by linarith) (Real.exp_pos s).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      exact (le_div_iff₀' h1s_pos).mpr hm
    have hsub_le : 1 / (1 - s) - 1 ≤ (32 / 31) * s := by
      have heq : 1 / (1 - s) - 1 = s / (1 - s) := by field_simp; ring
      rw [heq, div_le_iff₀ h1s_pos]
      nlinarith
    have hs_eq : (32 / 31) * s = (4 / 31) * (x - h') ^ 2 := by unfold s; ring
    linarith
  · push Not at hle
    have hx_gt : 1 / 2 < x := by linarith
    have hx_h : 0 ≤ x - h' := by linarith
    have hcosh : Real.cosh ((x - h') / 2) ≤ Real.exp (x / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (-((x - h') / 2)) ≤ Real.exp ((x - h') / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp ((x - h') / 2) ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hexp_step : Real.exp (x / 2) ≤ Real.exp (-(T - 1) / 4) * Real.exp ((T / 2) * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsq_nn : 0 ≤ (4 / 31 : ℝ) * (x - h') ^ 2 := by positivity
    linarith [Real.exp_pos (-(T - 1) / 4), Real.exp_pos ((T / 2) * x)]

private lemma sq_shifted_le_exp {h x : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 4) (hx : 0 ≤ x) :
    (x - h) ^ 2 ≤ 16 * Real.exp (x / 2) := by
  have h1 := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 2
  norm_num [Nat.factorial] at h1
  have h2 := Real.add_one_le_exp (x / 2)
  have h3 : (x - h) ^ 2 ≤ x ^ 2 + 1 := by nlinarith
  have h4 : 16 * ((x / 2) ^ 2 / 2) = 2 * x ^ 2 := by ring
  nlinarith

private lemma cosh_le_two_exp {h' x : ℝ} (hh0 : 0 ≤ h') (hh1 : h' ≤ 1 / 4) (hx : 0 ≤ x) :
    Real.cosh ((x - h') / 2) - 1 ≤ 2 * Real.exp (x / 2) := by
  rw [Real.cosh_eq]
  have h1 : Real.exp ((x - h') / 2) ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((x - h') / 2)) ≤ 2 * Real.exp (x / 2) := by
    have h3 : Real.exp (-((x - h') / 2)) ≤ Real.exp (1 / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (1 / 8) ≤ 2 := by
      have := Real.exp_le_exp.mpr (show (1 / 8 : ℝ) ≤ 1 / 2 by norm_num)
      have h5 : Real.exp (1 / 2) ≤ 2 := by
        have hsq := Real.exp_one_lt_d9
        have he2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      linarith
    have h5 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by positivity)
    linarith
  linarith [Real.exp_pos (x / 2)]

private lemma quad_int {f : ℝ → ℝ} (hf : fast 2 f) (c : ℝ) :
    Integrable (fun x : ℝ => (x - c) ^ 2 * f x) := by
  obtain ⟨hc, C, hC, hb⟩ := hf
  refine (nExpInt.const_mul ((4 + 2 * c ^ 2) * C)).mono'
    (((continuous_id'.sub continuous_const).pow 2 |>.mul hc).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hx2 : (x - c) ^ 2 ≤ (4 + 2 * c ^ 2) * Real.exp |x| := by
    have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
    norm_num [Nat.factorial] at h1
    have h2 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    have h3 : (x - c) ^ 2 ≤ 2 * x ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (x + c)]
    nlinarith
  have hm := mul_le_mul hx2 (hb x) (abs_nonneg _) (by positivity)
  refine hm.trans_eq ?_
  dsimp only [nExp]
  rw [mul_assoc, mul_left_comm (Real.exp |x|), ← Real.exp_add, show |x| + -(2 * |x|) = -|x| by ring]
  ring

private lemma pos_var_shift {p : ℝ → ℝ} (hf : fast 2 p) (hp : prob p) (h : ℝ) :
    let h' := ∫ x, x * p x
    (∫ x, (x - h') ^ 2 * p x) ≤ ∫ x, (x - h) ^ 2 * p x := by
  intro h'
  have hi2 := quad_int hf h
  have hi2' := quad_int hf h'
  have hil := lin_int hf
  have hexp : (fun x => (x - h) ^ 2 * p x) =
      (fun x => (x - h') ^ 2 * p x + 2 * (h' - h) * (x * p x - h' * p x) + (h' - h) ^ 2 * p x) := by
    funext x
    ring
  have hsub_int : Integrable (fun x => 2 * (h' - h) * (x * p x - h' * p x)) :=
    (hil.sub (hp.2.1.const_mul h')).const_mul (2 * (h' - h))
  have h12_int : Integrable (fun x => (x - h') ^ 2 * p x + 2 * (h' - h) * (x * p x - h' * p x)) :=
    hi2'.add hsub_int
  rw [hexp, integral_add h12_int (hp.2.1.const_mul ((h' - h) ^ 2)),
    integral_add hi2' hsub_int,
    integral_const_mul, integral_sub hil (hp.2.1.const_mul h'),
    integral_const_mul, integral_const_mul, hp.2.2, mul_one, mul_one]
  have hzero : h' - h' = 0 := sub_self h'
  change (∫ x, (x - h') ^ 2 * p x) ≤
    (∫ x, (x - h') ^ 2 * p x) + 2 * (h' - h) * (h' - h') + (h' - h) ^ 2
  rw [hzero, mul_zero, add_zero]
  linarith [sq_nonneg (h' - h)]

private lemma zn05_upper_cost {T A MK K_err α m h h' : ℝ} {n : ℕ}
    {F0_fn g q Fpos p f : ℝ → ℝ}
    (hT10 : 10 ≤ T) (hT_pos : 0 < T) (hMK_pos : 0 < MK) (hn2 : 2 ≤ n) (hnr_pos : 0 < (n : ℝ))
    (hnA : (n : ℝ) ≤ A * Real.log T) (hA_pos : 0 < A) (hlog_pos : 0 < Real.log T)
    (hα_def : α = 800 * (n : ℝ) / T ^ 3) (hα_pos : 0 < α)
    (hK_def : K_err = (4 * 10 ^ 10) * A ^ 2 / MK)
    (hlogsq : K_err * Real.log T ^ 2 ≤ T / 100)
    (htail_bd : T ^ 2 * (8 * Real.exp (-(T - 1) / 4) * (2 : ℝ) ^ (A * Real.log T)) / ((MK / 100) / (A * Real.log T)) ≤ 1 / 10)
    (hF0_eq : F0_fn = F0 T n) (hF0_fast : fast 3 F0_fn) (hF0_supp : posSupp F0_fn) (hF0_nn : ∀ x, 0 ≤ F0_fn x)
    (hq_fast : fast 2 q) (hq_supp : posSupp q) (hq_exp : (∫ x, Real.exp (x / 2) * q x) ≤ 1001)
    (hg_dom : ∀ x, |g x| ≤ α * q x)
    (hFpos_def : ∀ x, Fpos x = F0_fn x + g x + α * q x) (hFpos_ge : ∀ x, F0_fn x ≤ Fpos x)
    (hm_pos : 0 < m) (hm_lo_n : (MK / 100) / (n : ℝ) ≤ m) (hm_lo_A : (MK / 100) / (A * Real.log T) ≤ m)
    (hp_def : ∀ x, p x = m⁻¹ * Fpos x) (hp_fast : fast 2 p) (hp_prob : prob p) (hp_supp : posSupp p)
    (hf_def : ∀ x, f x = p (x + h')) (hf_fast : fast 2 f)
    (hh'_def : h' = ∫ x, x * p x) (hh'_nn : 0 ≤ h') (hh'_le4 : h' ≤ 1 / 4)
    (hvar_p : (∫ x, (x - h) ^ 2 * p x) ≤ 13 / T ^ 2)
    (hT_F0 : (∫ x, Real.exp ((T / 2) * x) * F0_fn x) ≤ 4 * (2 : ℝ) ^ n) :
    T ^ 2 * ((∫ x : ℝ, Real.cosh (x / 2) * f x) - 1) ≤ 2 := by
  have hcosh_shift : (∫ x : ℝ, Real.cosh (x / 2) * f x) - 1 =
      ∫ x : ℝ, (Real.cosh ((x - h') / 2) - 1) * p x := by
    have heq1 : (∫ x : ℝ, Real.cosh (x / 2) * f x) =
        ∫ y : ℝ, Real.cosh ((y - h') / 2) * p y := by
      have h1 : (fun x : ℝ => Real.cosh (x / 2) * f x) =
          (fun x : ℝ => Real.cosh (((x + h') - h') / 2) * p (x + h')) := by
        funext x; rw [hf_def, add_sub_cancel_right]
      rw [h1, integral_add_right_eq_self (μ := volume) (fun y => Real.cosh ((y - h') / 2) * p y) h']
    have hint_c : Integrable (fun y : ℝ => Real.cosh ((y - h') / 2) * p y) := by
      have h1 := (nCostInt hf_fast).comp_sub_right h'
      refine h1.congr (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hf_def, sub_add_cancel]
    calc
      (∫ x : ℝ, Real.cosh (x / 2) * f x) - 1
          = (∫ y : ℝ, Real.cosh ((y - h') / 2) * p y) - ∫ y : ℝ, p y := by rw [heq1, hp_prob.2.2]
      _ = ∫ y : ℝ, (Real.cosh ((y - h') / 2) * p y - p y) := (integral_sub hint_c hp_prob.2.1).symm
      _ = ∫ x : ℝ, (Real.cosh ((x - h') / 2) - 1) * p x :=
        integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hcosh_shift]
  have hi_cosh : Integrable (fun x : ℝ => (Real.cosh ((x - h') / 2) - 1) * p x) := by
    have h1 : Integrable (fun y : ℝ => Real.cosh ((y - h') / 2) * p y) :=
      ((nCostInt hf_fast).comp_sub_right h').congr (ae_of_all _ fun y => by
        dsimp only; rw [hf_def, sub_add_cancel])
    refine (h1.sub hp_prob.2.1).congr (ae_of_all _ fun y => by dsimp only [Pi.sub_apply]; ring)
  have hi_tail : Integrable (fun x : ℝ =>
      (2 * Real.exp (-(T - 1) / 4) * m⁻¹) * (Real.exp ((T / 2) * x) * F0_fn x)) := by
    have hi_p := pulse_exp_int hT10 hn2 (by linarith : T / 2 ≤ T - 1)
    have hi_f : Integrable (fun x => Real.exp ((T / 2) * x) * F0_fn x) :=
      (hi_p.const_mul 4).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hF0_fast.1).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF0_nn x)), hF0_eq]
          unfold F0
          have hm := mul_le_mul_of_nonneg_left (SharpZ.mode.2.2.2.1 (b0 * T * (x - h0 T n)))
            (mul_nonneg (Real.exp_pos ((T / 2) * x)).le ((gamma T hT10 n hn2).2.2.1 x))
          linarith [show Real.exp (T / 2 * x) * (pulse T n x * SharpZ.K (b0 * T * (x - h0 T n))) =
            Real.exp (T / 2 * x) * pulse T n x * SharpZ.K (b0 * T * (x - h0 T n)) by ring])
    exact hi_f.const_mul _
  have hi_q : Integrable (fun x : ℝ => (4 * α * m⁻¹) * (Real.exp (x / 2) * q x)) :=
    (exp_half_int hq_fast).const_mul _
  have h12 : Integrable (fun x : ℝ => (4 / 31) * ((x - h') ^ 2 * p x) +
      (2 * Real.exp (-(T - 1) / 4) * m⁻¹) * (Real.exp ((T / 2) * x) * F0_fn x)) :=
    ((quad_int hp_fast h').const_mul (4 / 31)).add hi_tail
  have hpt_bd (x : ℝ) : (Real.cosh ((x - h') / 2) - 1) * p x ≤
      (4 / 31) * ((x - h') ^ 2 * p x) +
      (2 * Real.exp (-(T - 1) / 4) * m⁻¹) * (Real.exp ((T / 2) * x) * F0_fn x) +
      (4 * α * m⁻¹) * (Real.exp (x / 2) * q x) := by
    rcases lt_or_ge x 0 with hx | hx
    · simp [hp_supp x hx, hF0_supp x hx, hq_supp x hx]
    · have hsplit : Fpos x = F0_fn x + (g x + α * q x) := by rw [hFpos_def]; ring
      have hrem_nn : 0 ≤ g x + α * q x := by linarith [neg_le_abs (g x), hg_dom x]
      have hrem_le : g x + α * q x ≤ 2 * α * q x := by linarith [le_abs_self (g x), hg_dom x]
      have h1 := mul_le_mul_of_nonneg_right (cosh_shifted_le hT10 hh'_nn hh'_le4 hx) (hF0_nn x)
      have h2 := mul_le_mul_of_nonneg_right (cosh_le_two_exp hh'_nn hh'_le4 hx) hrem_nn
      have h3 := mul_le_mul_of_nonneg_left hrem_le (show 0 ≤ 2 * Real.exp (x / 2) by positivity)
      have h4 : (4 / 31) * (x - h') ^ 2 * F0_fn x ≤ (4 / 31) * (x - h') ^ 2 * Fpos x :=
        mul_le_mul_of_nonneg_left (hFpos_ge x) (by positivity)
      have hsum_Fpos : (Real.cosh ((x - h') / 2) - 1) * Fpos x ≤
          (4 / 31) * (x - h') ^ 2 * Fpos x +
          2 * Real.exp (-(T - 1) / 4) * (Real.exp ((T / 2) * x) * F0_fn x) +
          4 * α * (Real.exp (x / 2) * q x) := by
        have hlhs : (Real.cosh ((x - h') / 2) - 1) * Fpos x =
            (Real.cosh ((x - h') / 2) - 1) * F0_fn x +
            (Real.cosh ((x - h') / 2) - 1) * (g x + α * q x) := by rw [hsplit, mul_add]
        linarith [show ((4 / 31) * (x - h') ^ 2 + 2 * Real.exp (-(T - 1) / 4) * Real.exp (T / 2 * x)) * F0_fn x =
            (4 / 31) * (x - h') ^ 2 * F0_fn x + 2 * Real.exp (-(T - 1) / 4) * (Real.exp (T / 2 * x) * F0_fn x) by ring,
          show 2 * Real.exp (x / 2) * (2 * α * q x) = 4 * α * (Real.exp (x / 2) * q x) by ring]
      have hmul := mul_le_mul_of_nonneg_left hsum_Fpos (inv_pos.mpr hm_pos).le
      rw [hp_def x]
      linarith [show m⁻¹ * ((Real.cosh ((x - h') / 2) - 1) * Fpos x) = (Real.cosh ((x - h') / 2) - 1) * (m⁻¹ * Fpos x) by ring,
        show m⁻¹ * ((4 / 31) * (x - h') ^ 2 * Fpos x +
          2 * Real.exp (-(T - 1) / 4) * (Real.exp (T / 2 * x) * F0_fn x) +
          4 * α * (Real.exp (x / 2) * q x)) =
          (4 / 31) * ((x - h') ^ 2 * (m⁻¹ * Fpos x)) +
          (2 * Real.exp (-(T - 1) / 4) * m⁻¹) * (Real.exp (T / 2 * x) * F0_fn x) +
          (4 * α * m⁻¹) * (Real.exp (x / 2) * q x) by ring]
  have hmono := integral_mono hi_cosh (h12.add hi_q) hpt_bd
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add h12 hi_q, integral_add ((quad_int hp_fast h').const_mul (4 / 31)) hi_tail,
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hterm1 : T ^ 2 * ((4 / 31) * ∫ x, (x - h') ^ 2 * p x) ≤ 52 / 31 := by
    have hv : (∫ x, (x - h') ^ 2 * p x) ≤ 13 / T ^ 2 := by
      rw [hh'_def]; exact (pos_var_shift hp_fast hp_prob h).trans hvar_p
    have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ T ^ 2 * (4 / 31) by positivity)
    have hT2 : T ^ 2 ≠ 0 := by positivity
    have heq : T ^ 2 * (4 / 31) * (13 / T ^ 2) = 52 / 31 := by
      calc
        T ^ 2 * (4 / 31) * (13 / T ^ 2) = (T ^ 2 / T ^ 2) * (4 * 13 / 31) := by ring
        _ = 52 / 31 := by rw [div_self hT2]; norm_num
    linarith [show T ^ 2 * ((4 / 31) * ∫ x, (x - h') ^ 2 * p x) =
      T ^ 2 * (4 / 31) * ∫ x, (x - h') ^ 2 * p x by ring]
  have hterm2 : T ^ 2 * ((2 * Real.exp (-(T - 1) / 4) * m⁻¹) *
      ∫ x, Real.exp ((T / 2) * x) * F0_fn x) ≤ 1 / 10 := by
    have h2pow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (A * Real.log T) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hnA
    have h1 : (2 * Real.exp (-(T - 1) / 4) * m⁻¹) * ∫ x, Real.exp ((T / 2) * x) * F0_fn x ≤
        (8 * Real.exp (-(T - 1) / 4) * (2 : ℝ) ^ (A * Real.log T)) / ((MK / 100) / (A * Real.log T)) := by
      have hm1 := mul_le_mul_of_nonneg_left hT_F0 (show 0 ≤ 2 * Real.exp (-(T - 1) / 4) * m⁻¹ by positivity)
      have hm2 := mul_le_mul_of_nonneg_left h2pow (show 0 ≤ 8 * Real.exp (-(T - 1) / 4) * m⁻¹ by positivity)
      have hm3 : m⁻¹ ≤ ((MK / 100) / (A * Real.log T))⁻¹ := inv_anti₀ (by positivity) hm_lo_A
      have hm4 := mul_le_mul_of_nonneg_left hm3
        (show 0 ≤ 8 * Real.exp (-(T - 1) / 4) * (2 : ℝ) ^ (A * Real.log T) by positivity)
      calc (2 * Real.exp (-(T - 1) / 4) * m⁻¹) * ∫ x, Real.exp ((T / 2) * x) * F0_fn x
          ≤ (2 * Real.exp (-(T - 1) / 4) * m⁻¹) * (4 * (2 : ℝ) ^ n) := hm1
        _ = (8 * Real.exp (-(T - 1) / 4) * m⁻¹) * (2 : ℝ) ^ n := by ring
        _ ≤ (8 * Real.exp (-(T - 1) / 4) * m⁻¹) * (2 : ℝ) ^ (A * Real.log T) := hm2
        _ = (8 * Real.exp (-(T - 1) / 4) * (2 : ℝ) ^ (A * Real.log T)) * m⁻¹ := by ring
        _ ≤ (8 * Real.exp (-(T - 1) / 4) * (2 : ℝ) ^ (A * Real.log T)) * ((MK / 100) / (A * Real.log T))⁻¹ := hm4
        _ = (8 * Real.exp (-(T - 1) / 4) * (2 : ℝ) ^ (A * Real.log T)) / ((MK / 100) / (A * Real.log T)) :=
          (div_eq_mul_inv _ _).symm
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg T)
    rw [← mul_div_assoc] at h2
    linarith
  have hterm3 : T ^ 2 * ((4 * α * m⁻¹) * ∫ x, Real.exp (x / 2) * q x) ≤ 1 / 10 := by
    have h1 : (4 * α * m⁻¹) * ∫ x, Real.exp (x / 2) * q x ≤
        (4 * α * 1001) / ((MK / 100) / (n : ℝ)) := by
      have hm1 := mul_le_mul_of_nonneg_left hq_exp (show 0 ≤ 4 * α * m⁻¹ by positivity)
      have hm2 : m⁻¹ ≤ ((MK / 100) / (n : ℝ))⁻¹ := inv_anti₀ (by positivity) hm_lo_n
      have hm3 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 4 * α * 1001 by positivity)
      rw [div_eq_mul_inv]
      linarith [show 4 * α * m⁻¹ * 1001 = 4 * α * 1001 * m⁻¹ by ring]
    have h2 : T ^ 2 * ((4 * α * 1001) / ((MK / 100) / (n : ℝ))) =
        ((320320000 / MK) * (n : ℝ) ^ 2) / T := by rw [hα_def]; field_simp; ring
    have hn2_le : (n : ℝ) ^ 2 ≤ A ^ 2 * Real.log T ^ 2 := by
      have := pow_le_pow_left₀ hnr_pos.le hnA 2
      rwa [mul_pow] at this
    have h3 : (320320000 / MK) * (n : ℝ) ^ 2 ≤ K_err * Real.log T ^ 2 := by
      rw [hK_def]
      have h1' := mul_le_mul_of_nonneg_left hn2_le (show 0 ≤ 320320000 / MK by positivity)
      have h2' : (320320000 : ℝ) ≤ 4 * 10 ^ 10 := by norm_num
      have h3' := mul_le_mul_of_nonneg_right h2' (show 0 ≤ A ^ 2 * Real.log T ^ 2 / MK by positivity)
      linarith [show (320320000 / MK) * (A ^ 2 * Real.log T ^ 2) =
          320320000 * (A ^ 2 * Real.log T ^ 2 / MK) by ring,
        show 4 * 10 ^ 10 * A ^ 2 / MK * Real.log T ^ 2 =
          (4 * 10 ^ 10) * (A ^ 2 * Real.log T ^ 2 / MK) by ring]
    have h4 : ((320320000 / MK) * (n : ℝ) ^ 2) / T ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg T)
    linarith
  have hmul_tot := mul_le_mul_of_nonneg_left hmono (sq_nonneg T)
  linarith

theorem zn05_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∃ h ∈ gaps T, T * h ≤ C * Real.log T := by
  obtain ⟨D, hD, hbud⟩ := Zn05Notch.budget_wide
  obtain ⟨A, hA, hsup⟩ := suppress_both D hD
  let MK := ∫ x, SharpZ.K x
  have hMK_pos : 0 < MK := SharpZ.mode.2.2.2.2.2.2.1
  let K_err := (4 * 10 ^ 10) * A ^ 2 / MK
  have hK_err : 0 < K_err := by unfold K_err; positivity
  refine ⟨A + 5, by positivity, ?_⟩
  have hlog_sq_T : ∀ᶠ T : ℝ in atTop, K_err * Real.log T ^ 2 ≤ T / 100 := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      h1.bound (show 0 < 1 / (10 * Real.sqrt K_err) by positivity)] with T hT hb
    have hT_pos : 0 < T := by linarith
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT.le
    simp only [Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_pos (Real.rpow_pos_of_pos hT_pos _)] at hb
    have hsq := pow_le_pow_left₀ hlog_nn hb 2
    rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hK_err.le,
      ← Real.rpow_natCast (T ^ (1 / 2 : ℝ)), ← Real.rpow_mul hT_pos.le] at hsq
    norm_num at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hK_err.le
    have heq : K_err * (K_err⁻¹ * (1 / 100) * T) = T / 100 := by field_simp
    linarith
  have hexp_tail : ∀ᶠ T : ℝ in atTop,
      T ^ 2 * (8 * Real.exp (-(T - 1) / 4) * (2 : ℝ) ^ (A * Real.log T)) / ((MK / 100) / (A * Real.log T)) ≤ 1 / 10 := by
    filter_upwards [eventually_ge_atTop (100 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (8 * (A * Real.log 2 + 1)) by positivity),
      eventually_ge_atTop (10 * (192 * 6561 * 100 * A / MK) + 100)] with T hT hlog1 hb hTbig
    have hT_pos : 0 < T := by linarith
    change 1 ≤ Real.log T at hlog1
    have hlog_pos : 0 < Real.log T := by linarith
    have hlog_le_T : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos hT_pos, abs_of_pos hlog_pos] at hb
    have hAlog : A * Real.log T * Real.log 2 ≤ T / 8 := by
      have h1 : (A * Real.log 2 + 1) * Real.log T ≤ T / 8 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hb
        linarith
      linarith
    have h2pow : (2 : ℝ) ^ (A * Real.log T) = Real.exp (A * Real.log T * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [h2pow, mul_assoc 8, ← Real.exp_add]
    have hexp_arg : -(T - 1) / 4 + A * Real.log T * Real.log 2 ≤ -(T / 9) := by linarith
    have hexp_bd : Real.exp (-(T - 1) / 4 + A * Real.log T * Real.log 2) ≤ 24 / (T / 9) ^ 4 := by
      refine (Real.exp_le_exp.mpr hexp_arg).trans ?_
      have he := Real.pow_div_factorial_le_exp (T / 9) (by positivity) 4
      norm_num [Nat.factorial] at he
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      linarith
    have hT_cub : T ^ 2 * (8 * (24 / (T / 9) ^ 4)) / ((MK / 100) / (A * Real.log T)) ≤ 1 / 10 := by
      have heq : T ^ 2 * (8 * (24 / (T / 9) ^ 4)) / ((MK / 100) / (A * Real.log T)) =
          (192 * 6561 * 100 * A / MK) * (Real.log T / T ^ 2) := by field_simp; ring
      rw [heq]
      have h1 : Real.log T / T ^ 2 ≤ 1 / T := by
        rw [div_le_div_iff₀ (by positivity) hT_pos]
        nlinarith
      have h2 : (192 * 6561 * 100 * A / MK) * (Real.log T / T ^ 2) ≤
          (192 * 6561 * 100 * A / MK) / T := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 192 * 6561 * 100 * A / MK)
        linarith [show (192 * 6561 * 100 * A / MK) * (1 / T) = (192 * 6561 * 100 * A / MK) / T by ring]
      have h3 : (192 * 6561 * 100 * A / MK) / T ≤ 1 / 10 := by
        rw [div_le_div_iff₀ hT_pos (by norm_num)]
        linarith
      linarith
    have hstep := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_bd (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg T))
      (by positivity : 0 ≤ (MK / 100) / (A * Real.log T))
    linarith
  filter_upwards [eventually_ge_atTop (10000 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (8 * A) by positivity),
    hbud, hsup, hlog_sq_T, hexp_tail] with T hT hlog1 hAlogT hbudT hsupT hlogsq htail_bd
  change 1 ≤ Real.log T at hlog1
  have hT_pos : 0 < T := by linarith
  have hT10 : 10 ≤ T := by linarith
  have hT100 : 100 ≤ T := by linarith
  have hlog_pos : 0 < Real.log T := by linarith
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hT_pos, abs_of_pos hlog_pos] at hAlogT
  have hAT8 : A * Real.log T ≤ T / 8 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hAlogT
    linarith
  obtain ⟨n, hn500, hnT, hnA, hsup_n⟩ := hsupT
  have hn2 : 2 ≤ n := by omega
  have hnr_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨B, hB_ana, hB_real, hB_zero, hB_bd⟩ := Zn05Notch.notch_wide T hT10 D hD hbudT
  obtain ⟨hbnd_gen, hbnd_F0⟩ := hsup_n B hB_bd
  have hB_narrow : ∀ z : ℂ, z.re ≤ 3 → |z.im| ≤ (T - z.re) / 4 → ‖B z - 1‖ ≤ 3 / T ^ 8 := by
    intro z hz hi
    refine (hB_bd z hz).2 ?_
    have hmax : -z.re ≤ max 0 (-z.re) := le_max_right _ _
    linarith
  obtain ⟨q, hq_fast, hq_supp, hq_nn, hq_kill, hq_lo1, hq_lo2, hq_exp⟩ :=
    build_aux_kernel hT hn500 hnT hB_ana hB_real hB_zero hB_narrow hbnd_gen
  obtain ⟨hF0_ana, hF0_real⟩ := lap_F0_analytic_real hT10 hn2
  have ha_H : analyticLeft (fun z => (B z - 1) * lap (F0 T n) z) :=
    fun z hz => ((hB_ana z hz).sub analyticAt_const).mul (hF0_ana z hz)
  have hr_H : realLeft (fun z => (B z - 1) * lap (F0 T n) z) := by
    intro z hz
    simp only [hB_real z hz, hF0_real z hz, star_mul, star_sub, star_one]
    exact mul_comm _ _
  obtain ⟨g, hg_fast, hg_supp, hg_lap, hg_env⟩ := inverse T hT10 n hn2 _ ha_H hr_H hbnd_F0
  let α : ℝ := 800 * (n : ℝ) / T ^ 3
  have hα_pos : 0 < α := by unfold α; positivity
  have hg_dom (x : ℝ) : |g x| ≤ α * q x := by
    rcases le_total x ((n : ℝ) / T) with hx | hx
    · have h1 := env_dom_pulse hT hn2 hnT hg_fast hg_supp hg_env hx
      have h2 := hq_lo1 x hx
      have h3 : 20 * (n : ℝ) / T ^ 6 ≤ α := by
        unfold α
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hT3 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hT3 hnr_pos.le]
      have h4 : (10 * (n : ℝ) / T ^ 6) * pulse T n x ≤ (20 * (n : ℝ) / T ^ 6) * q x := by
        have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 10 * (n : ℝ) / T ^ 6 by positivity)
        linarith [show 10 * (n : ℝ) / T ^ 6 * (2 * q x) = 20 * (n : ℝ) / T ^ 6 * q x by ring]
      have h5 := mul_le_mul_of_nonneg_right h3 (hq_nn x)
      linarith
    · have h1 := (hg_env 3 le_rfl x).trans
        (mul_le_mul_of_nonneg_right (env_three_u hT hnT) (Real.exp_pos _).le)
      have h2 : Real.exp (-(3 * x)) ≤ Real.exp (-(2 * x)) :=
        Real.exp_le_exp.mpr (by linarith [show 0 ≤ (n : ℝ) / T by positivity])
      have h3 : |g x| ≤ (1 / T ^ 4) * Real.exp (-(2 * x)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 := mul_le_mul_of_nonneg_left (hq_lo2 x hx) hα_pos.le
      have heq : α * ((1 / (800 * (n : ℝ) * T)) * Real.exp (-(2 * x))) =
          (1 / T ^ 4) * Real.exp (-(2 * x)) := by unfold α; field_simp
      linarith
  obtain ⟨hF0_fast, hF0_supp, hF0_nn⟩ := F0_basic hT10 hn2
  have hF0_fast2 : fast 2 (F0 T n) := nSlow (by norm_num) hF0_fast
  have hg_fast2 : fast 2 g := nSlow (by norm_num) hg_fast
  let Fpos := fun x => (F0 T n x + g x) + α * q x
  have hFg_fast2 : fast 2 (fun x => F0 T n x + g x) := nSum hF0_fast2 hg_fast2
  have hFpos_fast : fast 2 Fpos := nSum hFg_fast2 (nMul hα_pos hq_fast)
  have hFpos_supp : posSupp Fpos := fun x hx => by simp [Fpos, hF0_supp x hx, hg_supp x hx, hq_supp x hx]
  have hFpos_ge (x : ℝ) : F0 T n x ≤ Fpos x := by
    unfold Fpos
    linarith [neg_le_abs (g x), hg_dom x]
  have hFpos_le (x : ℝ) : Fpos x ≤ F0 T n x + 2 * α * q x := by
    unfold Fpos
    linarith [le_abs_self (g x), hg_dom x]
  have hFpos_nn (x : ℝ) : 0 ≤ Fpos x := (hF0_nn x).trans (hFpos_ge x)
  have hFg_kill (a : ℂ) (ha0 : zero a) (hi : T < |a.im|) : kills (fun x => F0 T n x + g x) a := by
    obtain ⟨ho, gf, hgf, he⟩ := hB_zero a ha0 hi
    have hw : |(a - 1 / 2).re| < 1 := by
      norm_num
      exact abs_lt.mpr ⟨by linarith [ha0.1], by linarith [ha0.2.1]⟩
    apply ZE.yields hFg_fast2 ha0 ho
    refine ⟨fun z => gf z * lap (F0 T n) z, hgf.mul (hF0_ana _ (by linarith [(abs_lt.mp hw).2])), ?_⟩
    filter_upwards [he, (isOpen_lt Complex.continuous_re.abs
      (continuous_const (y := 1))).mem_nhds hw] with z hz hw'
    have hsum : lap (fun x => F0 T n x + g x) z = lap (F0 T n) z + lap g z := by
      simp only [lap, Complex.ofReal_add, mul_add]
      exact integral_add (lap_int hF0_fast (by linarith : |z.re| < 3 - 1))
        (lap_int hg_fast (by linarith : |z.re| < 3 - 1))
    rw [hsum, hg_lap z hw', hz]
    unfold ord
    ring
  have hFpos_kill (a : ℂ) (ha0 : zero a) (hi : T < |a.im|) : kills Fpos a := by
    obtain ⟨ho, hv1⟩ := hFg_kill a ha0 hi
    obtain ⟨_, hv2⟩ := hq_kill a ha0 hi
    refine ⟨ho, fun j hj => ?_⟩
    unfold Fpos
    rw [nJsum hFg_fast2 (nMul hα_pos hq_fast) ha0, nJmul, hv1 j hj, hv2 j hj]
    ring
  obtain ⟨hM1, hM2, hV_F0, hT_F0⟩ := F0_moments hT100 hn500
  set m := ∫ x, Fpos x
  have hm_ge_F0 : (∫ x, F0 T n x) ≤ m := integral_mono (nInt hF0_fast2) (nInt hFpos_fast) hFpos_ge
  have hm_lo_n : (MK / 100) / (n : ℝ) ≤ m := hM2.trans hm_ge_F0
  have hm_lo_A : (MK / 100) / (A * Real.log T) ≤ m :=
    (div_le_div_of_nonneg_left (by positivity) hnr_pos hnA).trans hm_lo_n
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo_n
  let p := fun x => m⁻¹ * Fpos x
  have hp_fast : fast 2 p := nMul (inv_pos.mpr hm_pos) hFpos_fast
  have hp_prob : prob p := ⟨fun x => mul_nonneg (inv_pos.mpr hm_pos).le (hFpos_nn x), nInt hp_fast, by
    unfold p; rw [integral_const_mul]; exact inv_mul_cancel₀ hm_pos.ne'⟩
  have hp_supp : posSupp p := fun x hx => by simp [p, hFpos_supp x hx]
  have hp_kill : ∀ s, zero s → T < |s.im| → kills p s := by
    intro s hs hTs
    obtain ⟨ho, hv⟩ := hFpos_kill s hs hTs
    refine ⟨ho, fun j hj => ?_⟩
    unfold p
    rw [nJmul, hv j hj, mul_zero]
  let h := h0 T n
  have hh_nn : 0 ≤ h := by
    unfold h h0
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_nonneg (by linarith) hT_pos.le
  have hh_le8 : h ≤ 1 / 8 := by
    unfold h h0
    rw [div_le_iff₀ hT_pos]
    linarith
  have hvar_p : (∫ x, (x - h) ^ 2 * p x) ≤ 13 / T ^ 2 := by
    have hq_sq : (∫ x, (x - h) ^ 2 * q x) ≤ 16 * 1001 := by
      have hm1 := integral_mono (quad_int hq_fast h) ((exp_half_int hq_fast).const_mul 16) (fun x => by
        rcases lt_or_ge x 0 with hx | hx
        · simp [hq_supp x hx]
        · have hs := sq_shifted_le_exp hh_nn (by linarith) hx
          have hmul := mul_le_mul_of_nonneg_right hs (hq_nn x)
          linarith)
      rw [integral_const_mul] at hm1
      linarith
    have hFpos_sq : (∫ x, (x - h) ^ 2 * Fpos x) ≤
        (∫ x, (x - h) ^ 2 * F0 T n x) + 2 * α * (16 * 1001) := by
      have hm1 := integral_mono (quad_int hFpos_fast h)
        ((quad_int hF0_fast2 h).add ((quad_int hq_fast h).const_mul (2 * α))) (fun x => by
          have h1 := mul_le_mul_of_nonneg_left (hFpos_le x) (sq_nonneg (x - h))
          change (x - h) ^ 2 * Fpos x ≤ (x - h) ^ 2 * F0 T n x + 2 * α * ((x - h) ^ 2 * q x)
          linarith)
      dsimp only [Pi.add_apply] at hm1
      rw [integral_add (quad_int hF0_fast2 h) ((quad_int hq_fast h).const_mul (2 * α)),
        integral_const_mul] at hm1
      have hq_mul := mul_le_mul_of_nonneg_left hq_sq (show 0 ≤ 2 * α by positivity)
      linarith
    have hmain_rat : (∫ x, (x - h) ^ 2 * F0 T n x) / m ≤ 129 / (10 * T ^ 2) := by
      have hP_pos : 0 < pulse T n (h0 T n) := by
        have hP_lo := (gamma T hT10 n hn2).2.2.2.2.2 (h0 T n) le_rfl (by
          unfold h0; exact div_le_div_of_nonneg_right (by linarith) hT_pos.le)
        exact lt_of_lt_of_le (by positivity) hP_lo
      have hden_pos : 0 < pulse T n (h0 T n) * (19 / 20) * (MK / (b0 * T)) := by
        unfold b0; positivity
      have h1 : (∫ x, (x - h) ^ 2 * F0 T n x) / m ≤
          (pulse T n (h0 T n) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) * (MK / (b0 * T))) /
            (pulse T n (h0 T n) * (19 / 20) * (MK / (b0 * T))) := by
        have h0_num : 0 ≤ ∫ x, (x - h) ^ 2 * F0 T n x :=
          integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hF0_nn x)
        exact (div_le_div_of_nonneg_left h0_num hden_pos (hM1.trans hm_ge_F0)).trans
          (div_le_div_of_nonneg_right hV_F0 hden_pos.le)
      have h2 : (pulse T n (h0 T n) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) * (MK / (b0 * T))) /
            (pulse T n (h0 T n) * (19 / 20) * (MK / (b0 * T))) =
          (20 / 19) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) := by
        have hP_ne : pulse T n (h0 T n) ≠ 0 := hP_pos.ne'
        have hMK_ne : MK ≠ 0 := hMK_pos.ne'
        have hbT_ne : b0 * T ≠ 0 := by unfold b0; positivity
        field_simp
      have hpi2 : π ^ 2 < 9.9225 := by
        have hpi := Real.pi_lt_d2
        have hpi0 := Real.pi_pos
        have := mul_lt_mul hpi hpi.le hpi0 (by norm_num)
        linarith [show π * π = π ^ 2 by ring]
      have h3 : (20 / 19) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) ≤ 129 / (10 * T ^ 2) := by
        unfold b0
        have hc : (2000 / 1539 : ℝ) * π ^ 2 ≤ 129 / 10 := by linarith
        have hd := div_le_div_of_nonneg_right hc (sq_nonneg T)
        linarith [show (20 / 19 : ℝ) * (π ^ 2 / (4 * (9 / 20) ^ 2 * T ^ 2)) =
          (2000 / 1539) * π ^ 2 / T ^ 2 by ring,
          show (129 / 10 : ℝ) / T ^ 2 = 129 / (10 * T ^ 2) by ring]
      linarith
    have herr_rat : (2 * α * (16 * 1001)) / m ≤ 1 / (10 * T ^ 2) := by
      have h1 : (2 * α * (16 * 1001)) / m ≤ (2 * α * (16 * 1001)) / ((MK / 100) / (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm_lo_n
      have heq : (2 * α * (16 * 1001)) / ((MK / 100) / (n : ℝ)) =
          ((2562560000 / MK) * (n : ℝ) ^ 2) / T ^ 3 := by unfold α; field_simp; ring
      have hn2_le : (n : ℝ) ^ 2 ≤ A ^ 2 * Real.log T ^ 2 := by
        have := pow_le_pow_left₀ hnr_pos.le hnA 2
        rwa [mul_pow] at this
      have hK_cmp : (2562560000 / MK) * (n : ℝ) ^ 2 ≤ K_err * Real.log T ^ 2 := by
        unfold K_err
        have h1' : (2562560000 / MK) * (n : ℝ) ^ 2 ≤ (2562560000 / MK) * (A ^ 2 * Real.log T ^ 2) :=
          mul_le_mul_of_nonneg_left hn2_le (by positivity)
        have h2' : (2562560000 : ℝ) ≤ 4 * 10 ^ 10 := by norm_num
        have h3' := mul_le_mul_of_nonneg_right h2' (show 0 ≤ A ^ 2 * Real.log T ^ 2 / MK by positivity)
        linarith [show (2562560000 / MK) * (A ^ 2 * Real.log T ^ 2) =
            2562560000 * (A ^ 2 * Real.log T ^ 2 / MK) by ring,
          show 4 * 10 ^ 10 * A ^ 2 / MK * Real.log T ^ 2 =
            (4 * 10 ^ 10) * (A ^ 2 * Real.log T ^ 2 / MK) by ring]
      have hdiv : ((2562560000 / MK) * (n : ℝ) ^ 2) / T ^ 3 ≤ 1 / (10 * T ^ 2) := by
        have hnum : (2562560000 / MK) * (n : ℝ) ^ 2 ≤ T / 100 := hK_cmp.trans hlogsq
        have hq1 := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ T ^ 3)
        have hT0 : T ≠ 0 := hT_pos.ne'
        have hq2 : (T / 100) / T ^ 3 = 1 / (100 * T ^ 2) := by field_simp
        have hq3 : 1 / (100 * T ^ 2) ≤ 1 / (10 * T ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg T])
        linarith
      linarith
    have hp_sq_eq : (∫ x, (x - h) ^ 2 * p x) = (∫ x, (x - h) ^ 2 * Fpos x) / m := by
      unfold p
      rw [div_eq_inv_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [hp_sq_eq]
    have hdiv := div_le_div_of_nonneg_right hFpos_sq hm_pos.le
    rw [add_div] at hdiv
    linarith [show 129 / (10 * T ^ 2) + 1 / (10 * T ^ 2) = 13 / T ^ 2 by ring]
  let h' := ∫ x, x * p x
  have hh'_nn : 0 ≤ h' := by
    refine integral_nonneg fun x => ?_
    rcases lt_or_ge x 0 with hx | hx
    · simp [hp_supp x hx]
    · exact mul_nonneg hx (hp_prob.1 x)
  have hh'_diff : |h' - h| ≤ 5 / T := by
    have hsub_eq : h' - h = ∫ x, (x - h) * p x := by
      have heq : (fun x => (x - h) * p x) = (fun x => x * p x - h * p x) := by funext x; ring
      rw [heq, integral_sub (lin_int hp_fast) (hp_prob.2.1.const_mul h),
        integral_const_mul, hp_prob.2.2, mul_one]
    rw [hsub_eq]
    have hi_abs : Integrable (fun x => |(x - h) * p x|) :=
      ((lin_int hp_fast).sub (hp_prob.2.1.const_mul h)).norm.congr (ae_of_all _ fun x => by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs]
        congr 1
        ring)
    have hmono := integral_mono hi_abs
      ((hp_prob.2.1.const_mul (1 / T)).add ((quad_int hp_fast h).const_mul (T / 4)))
      (fun x => by
        rw [abs_mul, abs_of_nonneg (hp_prob.1 x)]
        have hlin : |x - h| ≤ 1 / T + (T / 4) * (x - h) ^ 2 := by
          have hsq : 0 ≤ (x - h) ^ 2 - 2 * |x - h| * (2 / T) + (2 / T) ^ 2 := by
            have h1 := sq_nonneg (|x - h| - 2 / T)
            rw [sub_sq, sq_abs] at h1
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ T / 4 by positivity)
          have heq : T / 4 * ((x - h) ^ 2 - 2 * |x - h| * (2 / T) + (2 / T) ^ 2) =
              (T / 4) * (x - h) ^ 2 - |x - h| + 1 / T := by field_simp; ring
          linarith
        have hm := mul_le_mul_of_nonneg_right hlin (hp_prob.1 x)
        change |x - h| * p x ≤ 1 / T * p x + T / 4 * ((x - h) ^ 2 * p x)
        linarith)
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hp_prob.2.1.const_mul (1 / T)) ((quad_int hp_fast h).const_mul (T / 4)),
      integral_const_mul (1 / T) p, integral_const_mul (T / 4), hp_prob.2.2, mul_one] at hmono
    have habs_int : |∫ x, (x - h) * p x| ≤ ∫ x, |(x - h) * p x| := by
      calc
        |∫ x, (x - h) * p x| = ‖∫ x, (x - h) * p x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖(x - h) * p x‖ := norm_integral_le_integral_norm _
        _ = ∫ x, |(x - h) * p x| := integral_congr_ae (ae_of_all _ fun x => Real.norm_eq_abs _)
    have hT4 := mul_le_mul_of_nonneg_left hvar_p (show 0 ≤ T / 4 by positivity)
    have hT0 : T ≠ 0 := hT_pos.ne'
    have heq : T / 4 * (13 / T ^ 2) = 13 / (4 * T) := by
      calc
        T / 4 * (13 / T ^ 2) = (T / T) * (13 / (4 * T)) := by ring
        _ = 13 / (4 * T) := by rw [div_self hT0, one_mul]
    linarith [show 1 / T + 13 / (4 * T) = 17 / (4 * T) by ring,
      show 17 / (4 * T) ≤ 5 / T by rw [div_le_div_iff₀ (by positivity) hT_pos]; linarith]
  have hh'_le4 : h' ≤ 1 / 4 := by
    have h5T : 5 / T ≤ 1 / 8 := by rw [div_le_iff₀ hT_pos]; linarith
    linarith [(abs_le.mp hh'_diff).2]
  have hTh'_le : T * h' ≤ (A + 5) * Real.log T := by
    have h1 : h' ≤ h + 5 / T := by linarith [(abs_le.mp hh'_diff).2]
    have h2 := mul_le_mul_of_nonneg_left h1 hT_pos.le
    have h3 : T * (h + 5 / T) = (n : ℝ) - 1 + 5 := by unfold h h0; field_simp
    linarith
  let f := fun x => p (x + h')
  have hf_eq : f = fun x => p (x - (-h')) := by funext x; simp [f]
  have hf_fast : fast 2 f := by rw [hf_eq]; exact shift_fast hp_fast (-h')
  have hf_prob : prob f := by rw [hf_eq]; exact shift_prob hp_prob (-h')
  have hf_kill : ∀ s, zero s → T < |s.im| → kills f s := by
    rw [hf_eq]
    exact fun s hs hTs => shift_kills hp_fast hs (hp_kill s hs hTs) (-h')
  have hf_supp : ∀ x : ℝ, x < -h' → f x = 0 := fun x hx => hp_supp (x + h') (by linarith)
  have hf_mean : (∫ x : ℝ, x * f x) = 0 := by
    have heq : (fun x : ℝ => x * f x) = (fun x : ℝ => ((x + h') - h') * p (x + h')) := by
      funext x; simp [f]
    rw [heq, integral_add_right_eq_self (μ := volume) (fun y => (y - h') * p y) h']
    have hsub : (fun y : ℝ => (y - h') * p y) = (fun y : ℝ => y * p y - h' * p y) := by
      funext y; ring
    rw [hsub, integral_sub (lin_int hp_fast) (hp_prob.2.1.const_mul h'),
      integral_const_mul, hp_prob.2.2, mul_one]
    exact sub_self h'
  have hf_cost : T ^ 2 * ((∫ x : ℝ, Real.cosh (x / 2) * f x) - 1) ≤ 2 :=
    zn05_upper_cost hT10 hT_pos hMK_pos hn2 hnr_pos hnA hA hlog_pos rfl hα_pos rfl
      hlogsq htail_bd rfl hF0_fast hF0_supp hF0_nn hq_fast hq_supp hq_exp hg_dom
      (fun _ => rfl) hFpos_ge hm_pos hm_lo_n hm_lo_A (fun _ => rfl) hp_fast hp_prob hp_supp
      (fun _ => rfl) hf_fast rfl hh'_nn hh'_le4 hvar_p hT_F0
  exact ⟨h', ⟨hh'_nn, f, hf_fast, hf_prob, hf_kill, hf_supp, hf_mean, hf_cost⟩, hTh'_le⟩

end Zn05Upper

theorem Conjectures.TriangleLogSaving.Zn05 : (open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ MeasureTheory.Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let gaps := fun T : ℝ => {h : ℝ | 0 ≤ h ∧ ∃ f, fast f ∧ prob f ∧
 (∀ s, zero s → T < |s.im| → kill f s) ∧
 (∀ x : ℝ, x < -h → f x = 0) ∧ (∫ x : ℝ, x * f x) = 0 ∧
 T^2*((∫ x : ℝ, Real.cosh (x/2) * f x) - 1) ≤ 2}
∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
(gaps T).Nonempty ∧ ∃ h : ℝ, IsGLB (gaps T) h ∧
 c * Real.log T ≤ T*h ∧ T*h ≤ C * Real.log T) := by
  classical
  intro zero J kill prob fast gaps
  obtain ⟨c, hc, hlow⟩ := Zn05Shift.zn05_lower
  obtain ⟨C, hC, hup⟩ := Zn05Upper.zn05_upper
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 (hlow.and hup)
  refine ⟨c, max c C, hc, le_max_left _ _, max 2 t, le_max_left _ _, ?_⟩
  intro T hT
  obtain ⟨hl, y, hy, hub⟩ := ht T ((le_max_right _ _).trans hT)
  have hT_pos : 0 < T := by linarith [le_max_left (2 : ℝ) t]
  have hne : (Zn05Shift.gaps T).Nonempty := ⟨y, hy⟩
  have hlb : c * Real.log T / T ∈ lowerBounds (Zn05Shift.gaps T) := by
    intro h hh
    rw [div_le_iff₀ hT_pos, mul_comm h]
    exact hl h hh
  have hglb := isGLB_csInf hne ⟨_, hlb⟩
  refine ⟨hne, _, hglb, ?_, ?_⟩
  · rw [mul_comm T]
    exact (div_le_iff₀ hT_pos).mp (hglb.2 hlb)
  · exact (mul_le_mul_of_nonneg_left (hglb.1 hy) hT_pos.le).trans
      (hub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.log_nonneg (by linarith [le_max_left (2 : ℝ) t]))))
