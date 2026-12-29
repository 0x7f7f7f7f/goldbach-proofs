import Mathlib
import Conjectures.TriangleLogSaving.Zk01.Mode
import Conjectures.TriangleLogSaving.Zk01.Tools
import Conjectures.TriangleLogSaving.Zk04.Lower
import Conjectures.TriangleLogSaving.Zk04.Upper
import Conjectures.TriangleLogSaving.Zk04.Count
import Conjectures.TriangleLogSaving.Zk04.Gamma
import Conjectures.TriangleLogSaving.Zk04.Inverse
import Conjectures.TriangleLogSaving.Zk04.Saddle
import Conjectures.TriangleLogSaving.Zk04.Buffer
import Conjectures.TriangleLogSaving.Zk04.Normalize

noncomputable section

namespace Zn05Notch
open MeasureTheory Filter ZE Finset Complex Causal
open scoped Real Topology ComplexConjugate

private lemma range_facts_wide {T : ℝ} (hT : 100 ≤ T) (z : ℂ) (hz : z.re < 4)
    (a : Root T) (n : ℕ) (hn : bucket z.im a = n) :
    let p := ‖10 + (a.val - 1 / 2) - z‖
    let u := T - z.re
    5 ≤ p ∧ (n : ℝ) ≤ p ∧ u ≤ T * p ∧
    (|z.im| ≤ 19 / 20 * T + max 0 (-z.re) / 4 → T ≤ 40 * p) := by
  intro p u
  have hp : 9 - z.re ≤ p := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.one_re,
      Complex.div_ofNat_re]
    linarith [a.property.1.1]
  have hq : |a.val.im - z.im| ≤ p := by
    unfold p
    simpa using Complex.abs_im_le_norm (10 + (a.val - 1 / 2) - z)
  have h1 : 5 ≤ p := by linarith
  have h2 : (n : ℝ) ≤ p := by
    rw [← hn]
    exact (Nat.floor_le (abs_nonneg _)).trans ((abs_abs_sub_abs_le _ _).trans hq)
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold u
    nlinarith
  · intro hy
    rcases le_or_gt (-(T / 10)) z.re with hre | hre
    · have hmax : max 0 (-z.re) ≤ T / 10 := max_le (by linarith) (by linarith)
      have hh := (abs_sub_abs_le_abs_sub a.val.im z.im).trans hq
      linarith [a.property.2]
    · linarith

private lemma logcap_wide {T zre y n p : ℝ} (ht : 100 ≤ T) (hz : zre < 4) (hn : 0 ≤ n)
    (hp : 5 ≤ p) (hnp : n ≤ p) (hup : T - zre ≤ T * p) :
    let u := T - zre
    let L := Real.log T + Real.log (1 + (y / u) ^ 2)
    1 ≤ L ∧ 1 + Real.log (10 + |y| + n) ≤ 10 * p * L ∧
    (|y| ≤ 19 / 20 * T + max 0 (-zre) / 4 → T ≤ 40 * p → 1 + Real.log (10 + |y| + n) ≤ 10 * p) := by
  intro u L
  have hu : 0 < u := by unfold u; linarith
  let r := 1 + (y / u) ^ 2
  have hr : 1 ≤ r := by unfold r; linarith [sq_nonneg (y / u)]
  have ht0 : 0 < T := by linarith
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have he : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le ht0]
    linarith [Real.exp_one_lt_d9]
  have hm : |y| ≤ r * u := by
    rw [← div_le_iff₀ hu, ← abs_of_pos hu, ← abs_div]
    unfold r
    nlinarith [sq_abs (y / u), sq_nonneg (|y / u| - 1 / 2)]
  have htr : 10 ≤ T * r := by nlinarith
  have hw : 10 + |y| + n ≤ T * r * (4 * p) := by
    have hx := mul_le_mul_of_nonneg_left hup hr0.le
    nlinarith [mul_le_mul_of_nonneg_right htr hp0.le]
  have hl := Real.log_le_log (by positivity) hw
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ht0.ne' hr0.ne'] at hl
  have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * p)
  have hll : 1 ≤ Real.log T + Real.log r := by linarith [Real.log_nonneg hr]
  refine ⟨hll, ?_, ?_⟩
  · change _ ≤ 10 * p * (Real.log T + Real.log r)
    nlinarith
  · intro hy hpt
    have hyu : |y| ≤ u := by
      unfold u
      rcases le_or_gt 0 zre with h0 | h0
      · have hm0 : max 0 (-zre) = 0 := max_eq_left (by linarith)
        rw [hm0] at hy
        linarith
      · have hm0 : max 0 (-zre) = -zre := max_eq_right (by linarith)
        rw [hm0] at hy
        linarith
    have hh : |y / u| ≤ 1 := by rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]; linarith
    have hh' : r ≤ 2 := by
      unfold r
      nlinarith [sq_abs (y / u), abs_nonneg (y / u)]
    have hlogT : Real.log T ≤ 4 * p := by
      have h1 : Real.log T ≤ Real.log (40 * p) := Real.log_le_log ht0 hpt
      have h2 : Real.log (40 * p) = Real.log 40 + Real.log p := Real.log_mul (by norm_num) hp0.ne'
      have h3 : Real.log 40 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
          rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he1 4
        linarith [show (40 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
      have h4' := Real.log_le_sub_one_of_pos hp0
      linarith
    linarith [Real.log_le_sub_one_of_pos hr0]

private def capW : ℝ := (10 : ℝ) ^ 30
private lemma capW_pos : 0 < capW := by unfold capW; positivity

private lemma crush_wide {p L V n w : ℝ} (hp : 5 ≤ p) (hn : 0 ≤ n) (hnp : n ≤ p)
    (hv : 0 ≤ V) (hw : w ≤ 10 * p * L) (hl : L ≤ (40 : ℝ) ^ 9 * p ^ 9 * V) :
    (10 / p) ^ 12 * (80 * w) ≤ capW * V / (n + 1) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have he : w ≤ 10 * p * ((40 : ℝ) ^ 9 * p ^ 9 * V) :=
    hw.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hn' : (n + 1) ^ 2 ≤ (2 * p) ^ 2 := by gcongr; linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (10 / p) ^ 12 * (80 * (10 * p * ((40 : ℝ) ^ 9 * p ^ 9 * V))) * (2 * p) ^ 2 := by gcongr
    _ = ((10 : ℝ) ^ 12 * 80 * 10 * (40 : ℝ) ^ 9 * 4) * V := by field_simp; ring
    _ ≤ capW * V := by unfold capW; gcongr; norm_num

private lemma spike_le_wide {T : ℝ} (hT : 100 ≤ T) (z : ℂ) (hz : z.re < 4)
    (a : Root T) (n : ℕ) (hn : bucket z.im a = n) :
    let L := Real.log T + Real.log (1 + (z.im / (T - z.re)) ^ 2)
    let w := 1 + Real.log (10 + |z.im| + n)
    ‖spike a.val z‖ * (80 * w) ≤ capW * L / ((n : ℝ) + 1) ^ 2 ∧
    (|z.im| ≤ 19 / 20 * T + max 0 (-z.re) / 4 →
      ‖spike a.val z‖ * (80 * w) ≤ capW * (1 / T ^ 9) / ((n : ℝ) + 1) ^ 2) := by
  intro L w
  let p := ‖10 + (a.val - 1 / 2) - z‖
  obtain ⟨hp, hnp, hup, hp'⟩ := range_facts_wide hT z hz a n hn
  obtain ⟨hl, hw, h'⟩ := logcap_wide hT hz (y := z.im) (Nat.cast_nonneg (α := ℝ) n) hp hnp hup
  have hT0 : 0 < T := by linarith
  have he : ‖spike a.val z‖ = (10 / p) ^ 12 := by
    unfold spike p
    rw [norm_pow, norm_div]
    norm_num
  rw [he]
  have hp0 : 1 ≤ p := by change 5 ≤ p at hp; linarith
  constructor
  · refine crush_wide hp (by positivity) hnp (zero_le_one.trans hl) hw ?_
    have hm : 1 ≤ p ^ 9 := one_le_pow₀ hp0
    have h40 : (1 : ℝ) ≤ (40 : ℝ) ^ 9 * p ^ 9 := by
      have : (1 : ℝ) ≤ (40 : ℝ) ^ 9 := by norm_num
      nlinarith
    exact le_mul_of_one_le_left (zero_le_one.trans hl) h40
  · intro hy
    refine crush_wide hp (by positivity) hnp (L := 1) (by positivity)
      (by rw [mul_one]; exact h' hy (hp' hy)) ?_
    have hm := pow_le_pow_left₀ hT0.le (hp' hy) 9
    rw [mul_pow] at hm
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact hm

private def decayW (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
private lemma decW_summable : Summable decayW := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
  unfold decayW
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private lemma sumall_wide {T : ℝ} (hT : 10 ≤ T) (z : ℂ) (A : Finset (Root T))
    (V : ℝ) (hv : 0 ≤ V) (hb : ∀ a : Root T, ∀ n : ℕ, bucket z.im a = n →
      ‖spike a.val z‖ * (80 * (1 + Real.log (10 + |z.im| + n))) ≤ capW * V / ((n : ℝ) + 1) ^ 2) :
    ∑ a ∈ A, (ord a.val : ℝ) * ‖spike a.val z‖ ≤ (capW * ∑' n, decayW n) * V := by
  classical
  let b : Root T → ℕ := bucket z.im
  have hc := capW_pos
  have hd (n : ℕ) (_ : n ∉ A.image b) : 0 ≤ decayW n := by unfold decayW; positivity
  rw [← sum_fiberwise_of_maps_to (t := A.image b) (g := b) (fun i hi => mem_image_of_mem b hi)]
  apply le_trans _ (show capW * V * (∑ n ∈ A.image b, decayW n) ≤ _ from
    (mul_le_mul_of_nonneg_left (decW_summable.sum_le_tsum _ hd) (by positivity : 0 ≤ capW * V)).trans_eq
      (by ring))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  have h1 := Real.log_nonneg (show 1 ≤ 10 + |z.im| + n by
    linarith [abs_nonneg z.im, Nat.cast_nonneg (α := ℝ) n])
  let C := 80 * (1 + Real.log (10 + |z.im| + n))
  have hC : 0 < C := by unfold C; positivity
  have ha := countSum hT (A.filter fun a => b a = n) z.im n (fun _ h => (mem_filter.mp h).2)
  have he : capW * V * decayW n = capW * V / ((n : ℝ) + 1) ^ 2 := by unfold decayW; ring
  rw [he]
  apply (mul_le_mul_iff_left₀ hC).mp
  rw [sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right ha
    (show 0 ≤ capW * V / ((n : ℝ) + 1) ^ 2 by positivity) |>.trans_eq (mul_comm _ _))
  rw [sum_mul]
  refine sum_le_sum fun a h => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb a n (mem_filter.mp h).2) (by positivity)

theorem budget_wide : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
    ∀ z : ℂ, z.re < 4 → ∀ A : Finset (Root T),
       let s := ∑ a ∈ A, (ord a.val : ℝ) * ‖spike a.val z‖
       s ≤ D * (Real.log T + Real.log (1 + (z.im / (T - z.re)) ^ 2)) ∧
       (|z.im| ≤ 19 / 20 * T + max 0 (-z.re) / 4 → s ≤ 1 / T ^ 8) := by
  let K := capW * ∑' n, decayW n
  let D := max K 1
  refine ⟨D, le_max_right _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop D] with T hT hD
  intro z hz A s
  have hT0 : 0 < T := by linarith
  have hl := Real.log_nonneg (show 1 ≤ T by linarith)
  have hv := Real.log_nonneg (show 1 ≤ 1 + (z.im / (T - z.re)) ^ 2 by linarith [sq_nonneg (z.im / (T - z.re))])
  have hsum_nn : 0 ≤ Real.log T + Real.log (1 + (z.im / (T - z.re)) ^ 2) := by linarith
  constructor
  · exact (sumall_wide (by linarith) z A _ hsum_nn fun a n hn => (spike_le_wide hT z hz a n hn).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn)
  · intro hy
    exact (sumall_wide (by linarith) z A (1 / T ^ 9) (by positivity) fun a n hn =>
      (spike_le_wide hT z hz a n hn).2 hy).trans ((mul_le_mul_of_nonneg_right
        ((le_max_left K 1).trans hD) (by positivity : 0 ≤ 1 / T ^ 9)).trans_eq (by field_simp))

namespace Zn05NotchAux
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach

private lemma root_order {ρ : ℂ} (hz : zero ρ) :
    0 < ord ρ ∧ ord (conj ρ) = ord ρ := by
  have hρ : ρ ≠ 1 := by
    intro h
    simpa [h] using hz.2.1
  have hana_ne1 : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ riemannZeta z := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => differentiableAt_riemannZeta hw)
  have ha : AnalyticAt ℂ riemannZeta ρ := hana_ne1 ρ hρ
  have hρc : starRingEnd ℂ ρ ≠ 1 := fun h => hρ (by simpa using congrArg (starRingEnd ℂ) h)
  have hac : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) := hana_ne1 (starRingEnd ℂ ρ) hρc
  have hcon : IsPreconnected {z : ℂ | z ≠ 1} :=
    ((isConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ by norm_num : 1 < Module.rank ℝ ℂ) 1).isPreconnected)
  have hntop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρ (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  have hntop_c : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρc (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  constructor
  · apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨g, _, hg, he⟩ := (ha.analyticOrderNatAt_eq_iff hntop).mp h
    have hv := he.self_of_nhds
    simp [hz.2.2] at hv
    exact hg hv.symm
  set n := analyticOrderNatAt riemannZeta ρ
  obtain ⟨g, hga, hgne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hntop
  let g₁ : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
  have hg1a : AnalyticAt ℂ g₁ (starRingEnd ℂ ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt, Metric.eventually_nhds_iff_ball] at hga
    obtain ⟨r, hr, hdiff⟩ := hga
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (starRingEnd ℂ ρ) hr) fun w hw => ?_
    have hcw : starRingEnd ℂ w ∈ Metric.ball ρ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.norm_conj]
      simpa [map_sub, Complex.conj_conj] using hw
    have hd := (hdiff (starRingEnd ℂ w) hcw).hasDerivAt
    simpa only [g₁, Function.comp_def, Complex.conj_conj] using hd.conj_conj.differentiableAt
  have hg1ne : g₁ (starRingEnd ℂ ρ) ≠ 0 := by
    dsimp [g₁]
    rw [Complex.conj_conj]
    exact (map_ne_zero _).mpr hgne
  have hfg1 : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
      riemannZeta w = (w - starRingEnd ℂ ρ) ^ n • g₁ w := by
    have ht : Filter.Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
      simpa [Complex.conj_conj] using
        (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ ρ)).tendsto
    filter_upwards [ht.eventually hfg] with w hw
    have hconj := congrArg (starRingEnd ℂ) hw
    rw [← riemannZeta_conj, Complex.conj_conj] at hconj
    rw [hconj]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, g₁]
    rfl
  exact ((hac.analyticOrderNatAt_eq_iff hntop_c).mpr ⟨g₁, hg1a, hg1ne, hfg1⟩)

private lemma mul_error (x y : ℂ) :
    ‖x*y-1‖ + 1 ≤ (‖x-1‖+1)*(‖y-1‖+1) := by
  have h : ‖x‖ ≤ ‖x-1‖+1 := by
    simpa using norm_add_le (x-1) 1
  have h₂ := norm_add_le (x*(y-1)) (x-1)
  rw [show x*(y-1)+(x-1) = x*y-1 by ring, norm_mul] at h₂
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (y-1))]

private lemma pow_error (x : ℂ) (n : ℕ) :
    ‖(1-x)^n-1‖ + 1 ≤ Real.exp ((n : ℝ)*‖x‖) := by
  rw [Real.exp_nat_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    apply (mul_error _ _).trans
    apply mul_le_mul ih _ (by positivity) (by positivity)
    rw [show 1-x-1 = -x by ring, norm_neg]
    exact Real.add_one_le_exp _

variable {T : ℝ}
private def factor (a : Root T) (z : ℂ) := (1-spike a.val z)^ord a.val
private def wt (z : ℂ) (a : Root T) := (ord a.val : ℝ) * ‖spike a.val z‖
private def prodB (T : ℝ) (z : ℂ) := ∏' a : Root T, factor a z

private lemma prod_error (z : ℂ) (s : Finset (Root T)) :
    ‖(∏ a ∈ s, factor a z)-1‖ + 1 ≤ Real.exp (∑ a ∈ s, wt z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Real.exp_add]
    exact (mul_error _ _).trans
      (mul_le_mul (pow_error _ _) ih (by positivity) (by positivity))

private lemma denom_bound (a : Root T) (z : ℂ) (hz : z.re < 4) :
    1 ≤ ‖10 + (a.val-1/2) - z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  norm_num
  linarith [a.property.1.1]

private lemma analytic_spike (a : Root T) (z : ℂ) (hz : z.re < 4) :
    AnalyticAt ℂ (fun w => 1 - spike a.val w) z := by
  have hd : 10 + (a.val-1/2) - z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom_bound a z hz))
  exact analyticAt_const.sub
    ((analyticAt_const.div (analyticAt_const.sub analyticAt_id) hd).fun_pow 12)

private lemma wt_local (a : Root T) (w z : ℂ) (hw : w.re < 4) (hz : z.re < 4)
    (hd : dist z w < 1) : wt z a ≤ 2^12 * wt w a := by
  have h₁ := denom_bound a w hw
  have h₂ := denom_bound a z hz
  have hp : 0 < ‖10 + (a.val-1/2) - w‖ := by linarith
  have hq : 0 < ‖10 + (a.val-1/2) - z‖ := by linarith
  have hv := norm_sub_norm_le (10 + (a.val-1/2) - w) (10 + (a.val-1/2) - z)
  rw [show 10 + (a.val-1/2) - w - (10 + (a.val-1/2) - z) = z-w by ring] at hv
  rw [dist_eq_norm] at hd
  unfold wt spike
  rw [mul_left_comm ((2:ℝ)^12), norm_pow, norm_pow, norm_div, norm_div, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ hq hp]
  nlinarith [mul_le_mul_of_nonneg_left (show ‖10 + (a.val-1/2) - w‖ ≤
    2*‖10 + (a.val-1/2) - z‖ by linarith) (norm_nonneg (10:ℂ))]

private lemma regular (f : Root T → ℂ → ℂ) (ha : ∀ a, analyticLeft (f a))
    (hb : ∀ a z, ‖f a z - 1‖ + 1 ≤ Real.exp (wt z a))
    (w : ℂ) (hw : w.re < 4) (hs : Summable (wt (T := T) w)) :
    AnalyticAt ℂ (fun z => ∏' a, f a z) w ∧ Multipliable (fun a => f a w) := by
  let K := {z : ℂ | z.re < 4} ∩ Metric.ball w 1
  have hK : IsOpen K := (isOpen_lt Complex.continuous_re continuous_const).inter Metric.isOpen_ball
  have hmem : w ∈ K := ⟨hw, Metric.mem_ball_self (by norm_num)⟩
  have hdiff : ∀ a, DifferentiableOn ℂ (f a) K :=
    fun a z hz => (ha a z hz.1).differentiableAt.differentiableWithinAt
  let u := fun a : Root T => 2^12 * wt w a
  have hu : Summable u := hs.mul_left _
  have hb' : ∀ᶠ a in cofinite, ∀ z ∈ K, ‖f a z - 1‖ ≤ 2 * u a := by
    filter_upwards [hu.tendsto_cofinite_zero.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with a h
    intro z hz
    have h0 : 0 ≤ u a := by unfold u wt; positivity
    have h1 : |u a| ≤ 1 := by rw [abs_of_nonneg h0]; exact le_of_lt h
    have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_le h1)
    rw [abs_of_nonneg h0] at h2
    have h3 : wt z a ≤ u a := wt_local a w z hw hz.1 hz.2
    linarith [(hb a z).trans (Real.exp_le_exp.mpr h3)]
  have hprod : HasProdLocallyUniformlyOn f (fun z => ∏' a, f a z) K := by
    have h := Summable.hasProdLocallyUniformlyOn_one_add
      (f := fun a z => f a z - 1) hK (hu.mul_left 2) hb'
      (fun a => (hdiff a).continuousOn.sub continuousOn_const)
    simpa only [show ∀ a : ℂ, 1 + (a - 1) = a from fun a => by ring] using h
  refine ⟨?_, (hprod.hasProd hmem).multipliable⟩
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  exact (hprod.differentiableOn (Eventually.of_forall fun _ =>
    DifferentiableOn.fun_finsetProd fun i _ => hdiff i) hK).analyticAt (hK.mem_nhds hmem)

private def flipRoot (a : Root T) : Root T :=
  ⟨conj a.val, ⟨a.property.1.1, a.property.1.2.1, by
    rw [riemannZeta_conj, a.property.1.2.2, map_zero]⟩, by
    simpa only [Complex.conj_im, abs_neg] using a.property.2⟩

private lemma flip_twice (a : Root T) : flipRoot (flipRoot a) = a :=
  Subtype.ext (Complex.conj_conj a.val)

private lemma real_prod (z : ℂ) (hp : Multipliable (fun a : Root T => factor a z)) :
    prodB T (star z) = star (prodB T z) := by
  let e : Root T ≃ Root T := ⟨flipRoot, flipRoot, flip_twice, flip_twice⟩
  change (∏' a : Root T, factor a (conj z)) = conj (∏' a : Root T, factor a z)
  rw [← e.tprod_eq (fun a => factor a (conj z))]
  refine Eq.trans ?_ (hp.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).tprod_eq
  apply tprod_congr
  intro a
  change (1-spike (conj a.val) (conj z))^ord (conj a.val) = conj (factor a z)
  rw [(root_order a.property.1).2]
  simp [factor, spike, map_ofNat]

private lemma divide_prod (hs : ∀ z : ℂ, z.re < 4 → Summable (wt (T := T) z))
    (a : Root T) : divAt (prodB T) (a.val-1/2) (ord a.val) := by
  classical
  let g := fun i : Root T => fun z : ℂ => if i = a then 1 else factor i z
  have hg (i : Root T) : analyticLeft (g i) := by
    by_cases hi : i = a
    · simp only [g, hi, ite_true]
      exact fun _ _ => analyticAt_const
    · simp only [g, hi, ite_false]
      exact fun z hz => (analytic_spike i z hz).fun_pow _
  have hb (i : Root T) (z : ℂ) : ‖g i z - 1‖ + 1 ≤ Real.exp (wt z i) := by
    dsimp [g]
    split
    · rw [sub_self, norm_zero, zero_add]
      apply Real.one_le_exp
      unfold wt
      positivity
    · exact pow_error _ _
  have reg := fun z hz => regular g hg hb z hz (hs z hz)
  let c := a.val-1/2
  let f := fun z => 1-spike a.val z
  have hc : c.re < 4 := by
    norm_num [c]
    linarith [a.property.1.2.1]
  have hzero : f c = 0 := by norm_num [f, c, spike]
  refine ⟨fun z => dslope f c z ^ ord a.val * (∏' i, g i z),
    (((analytic_spike a c hc).dslope _).fun_pow _).mul (reg c hc).1, ?_⟩
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hc] with z hz
  have hupdate : Function.update (fun i : Root T => factor i z) a 1 = fun i => g i z := by
    funext i
    by_cases hi : i = a <;> simp [g, hi]
  have hp : Multipliable (Function.update (fun i : Root T => factor i z) a 1) := by
    rw [hupdate]
    exact (reg z hz).2
  have hsplit : prodB T z = factor a z * ∏' i, g i z :=
    Multipliable.tprod_eq_mul_tprod_ite' a hp
  rw [hsplit, ← mul_assoc, ← mul_pow]
  have he := sub_smul_dslope f c z
  rw [hzero, sub_zero, smul_eq_mul] at he
  change _ = ((z-c)*dslope f c z)^ord a.val * _
  rw [he]
  rfl

private lemma bound_prod (z : ℂ) (hp : Multipliable (fun a : Root T => factor a z))
    (R : ℝ) (hb : ∀ A : Finset (Root T), ∑ a ∈ A, wt z a ≤ R) :
    ‖prodB T z - 1‖ ≤ Real.exp R - 1 := by
  have ht : Tendsto (fun A : Finset (Root T) => ∏ a ∈ A, factor a z)
      atTop (𝓝 (prodB T z)) := hp.hasProd
  exact le_of_tendsto (ht.sub_const 1).norm (Eventually.of_forall fun A =>
    le_sub_iff_add_le.mpr ((prod_error z A).trans (Real.exp_le_exp.mpr (hb A))))

end Zn05NotchAux
open Zn05NotchAux

theorem notch_wide : ∀ T : ℝ, 10 ≤ T → ∀ D : ℝ, 1 ≤ D →
    (∀ z : ℂ, z.re < 4 → ∀ A : Finset (Root T),
       let s := ∑ a ∈ A, (ord a.val : ℝ) * ‖spike a.val z‖
       s ≤ D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2)) ∧
       (|z.im| ≤ 19/20 * T + max 0 (-z.re) / 4 → s ≤ 1/T^8)) →
    ∃ B : ℂ → ℂ, analyticLeft B ∧ realLeft B ∧
      (∀ a : ℂ, zero a → T < |a.im| → 0 < ord a ∧ divAt B (a-1/2) (ord a)) ∧
      ∀ z : ℂ, z.re ≤ 3 →
        ‖B z - 1‖ ≤ 2*Real.exp (D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2))) ∧
        (|z.im| ≤ 19/20 * T + max 0 (-z.re) / 4 → ‖B z - 1‖ ≤ 3/T^8) := by
  intro T hT D _hD h
  have hs (z : ℂ) (hz : z.re < 4) : Summable (wt (T := T) z) :=
    summable_of_sum_le (fun a => by change 0 ≤ wt z a; unfold wt; positivity)
      (fun A => (h z hz A).1)
  have hr (z : ℂ) (hz : z.re < 4) :
      AnalyticAt ℂ (prodB T) z ∧ Multipliable (fun a : Root T => factor a z) :=
    regular factor (fun a w hw => (analytic_spike a w hw).fun_pow _)
      (fun a w => pow_error _ _) z hz (hs z hz)
  refine ⟨prodB T, fun z hz => (hr z hz).1, fun z hz => real_prod z (hr z hz).2,
    fun a ha ht => ⟨(root_order ha).1, divide_prod hs ⟨a, ha, ht⟩⟩, ?_⟩
  intro z hz
  have hz' : z.re < 4 := by linarith
  have hp := (hr z hz').2
  constructor
  · exact (bound_prod z hp _ (fun A => (h z hz' A).1)).trans
      (by linarith [Real.exp_pos (D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2)))])
  · intro hi
    have hpos : 0 < T := by linarith
    have hnn : 0 ≤ 1/T^8 := by positivity
    have h1 : |1/T^8| ≤ 1 := by
      rw [abs_of_nonneg hnn]
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (one_le_pow₀ (by linarith : 1 ≤ T)) |>.trans (by norm_num)
    have he := (le_abs_self _).trans (Real.abs_exp_sub_one_le h1)
    rw [abs_of_nonneg hnn] at he
    apply (bound_prod z hp _ (fun A => (h z hz' A).2 hi)).trans
    calc
      _ ≤ 2*(1/T^8) := he
      _ ≤ 3*(1/T^8) := by gcongr; norm_num
      _ = _ := by ring

end Zn05Notch

namespace Zn05Shift
open MeasureTheory Filter ZE SharpZ Causal
open scoped Real

def gaps (T : ℝ) : Set ℝ :=
  {h : ℝ | 0 ≤ h ∧ ∃ f, fast 2 f ∧ prob f ∧
    (∀ s, zero s → T < |s.im| → kills f s) ∧
    (∀ x : ℝ, x < -h → f x = 0) ∧ (∫ x : ℝ, x * f x) = 0 ∧
    T ^ 2 * ((∫ x : ℝ, Real.cosh (x / 2) * f x) - 1) ≤ 2}

lemma binom_expand (x a : ℂ) : ∀ n : ℕ,
    (x + a) ^ n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * x ^ k * a ^ (n - k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * x ^ k * a ^ (n - k) * (x + a) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * x ^ (k + 1) * a ^ (n - k)) +
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * x ^ k * a ^ (n - k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, pow_succ]
      ring
    rw [hsplit, Finset.sum_range_succ (fun k => (Nat.choose n k : ℂ) * x ^ (k + 1) * a ^ (n - k)),
      Finset.sum_range_succ' (fun k => (Nat.choose n k : ℂ) * x ^ k * a ^ (n - k + 1)),
      Finset.sum_range_succ (fun k => (Nat.choose (n + 1) k : ℂ) * x ^ k * a ^ (n + 1 - k)),
      Finset.sum_range_succ' (fun k => (Nat.choose (n + 1) k : ℂ) * x ^ k * a ^ (n + 1 - k))]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero,
      Nat.cast_one, one_mul, mul_one]
    have hmid : (∑ k ∈ Finset.range n, (Nat.choose n k : ℂ) * x ^ (k + 1) * a ^ (n - k)) +
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℂ) * x ^ (k + 1) * a ^ (n - (k + 1) + 1)) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℂ) * x ^ (k + 1) * a ^ (n + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have he1 : n - (k + 1) + 1 = n - k := by omega
      have he2 : n + 1 - (k + 1) = n - k := by omega
      rw [he1, he2, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linear_combination hmid

lemma shift_fast {f : ℝ → ℝ} (hf : fast 2 f) (a : ℝ) :
    fast 2 (fun x => f (x - a)) := by
  obtain ⟨hc, C, hC, hb⟩ := hf
  refine ⟨hc.comp (continuous_id'.sub continuous_const), C * Real.exp (2 * |a|), by positivity, ?_⟩
  intro x
  refine (hb (x - a)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  have htri : |x| ≤ |x - a| + |a| := by
    have h := abs_add_le (x - a) a
    simpa [sub_add_cancel] using h
  linarith

lemma shift_prob {f : ℝ → ℝ} (hp : prob f) (a : ℝ) :
    prob (fun x => f (x - a)) := by
  refine ⟨fun x => hp.1 (x - a), hp.2.1.comp_sub_right a, ?_⟩
  rw [integral_sub_right_eq_self (μ := volume) f a, hp.2.2]

lemma shift_kills {f : ℝ → ℝ} (hf : fast 2 f) {s : ℂ} (hs : zero s)
    (hk : kills f s) (a : ℝ) :
    kills (fun x => f (x - a)) s := by
  refine ⟨hk.1, fun j hj => ?_⟩
  unfold J
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => ((y + a : ℝ) : ℂ) ^ j * Complex.exp ((s - 1 / 2) * ((y + a : ℝ) : ℂ)) * (f y : ℂ)) a
  have heq : (fun x : ℝ => (x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * (x : ℂ)) * (f (x - a) : ℂ)) =
      (fun x : ℝ => (((x - a) + a : ℝ) : ℂ) ^ j * Complex.exp ((s - 1 / 2) * (((x - a) + a : ℝ) : ℂ)) * (f (x - a) : ℂ)) := by
    funext x
    simp only [sub_add_cancel]
  rw [heq, hshift]
  have hsum : (fun y : ℝ => ((y + a : ℝ) : ℂ) ^ j * Complex.exp ((s - 1 / 2) * ((y + a : ℝ) : ℂ)) * (f y : ℂ)) =
      (fun y : ℝ => ∑ k ∈ Finset.range (j + 1),
        (Complex.exp ((s - 1 / 2) * (a : ℂ)) * (Nat.choose j k : ℂ) * (a : ℂ) ^ (j - k)) *
        ((y : ℂ) ^ k * Complex.exp ((s - 1 / 2) * (y : ℂ)) * (f y : ℂ))) := by
    funext y
    push_cast
    rw [binom_expand (y : ℂ) (a : ℂ) j, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Complex.exp_add]
    ring
  rw [hsum, integral_finsetSum]
  · refine Finset.sum_eq_zero fun k hk_mem => ?_
    rw [integral_const_mul]
    have hkj : k < analyticOrderNatAt riemannZeta s :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)) hj
    change _ * J f s k = 0
    rw [hk.2 k hkj, mul_zero]
  · intro k _
    exact (nMomInt (nSlow (by norm_num) hf) hs k).const_mul _

lemma exp_half_le_cosh (y : ℝ) :
    Real.exp (y / 2) ≤ 1 + y / 2 + 2 * (Real.cosh (y / 2) - 1) := by
  have h1 := Real.add_one_le_exp (-(y / 2))
  have h2 := Real.cosh_eq (y / 2)
  linarith

lemma lin_int {f : ℝ → ℝ} (hf : fast 2 f) : Integrable (fun x : ℝ => x * f x) := by
  obtain ⟨hc, C, hC, hb⟩ := hf
  refine (nExpInt.const_mul C).mono' ((continuous_id'.mul hc).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hx : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have hm := mul_le_mul hx (hb x) (abs_nonneg _) (Real.exp_pos _).le
  refine hm.trans_eq ?_
  dsimp only [nExp]
  rw [mul_left_comm, ← Real.exp_add, show |x| + -(2 * |x|) = -|x| by ring]

lemma exp_half_int {f : ℝ → ℝ} (hf : fast 2 f) :
    Integrable (fun x : ℝ => Real.exp (x / 2) * f x) := by
  obtain ⟨hc, C, hC, hb⟩ := hf
  refine (nExpInt.const_mul C).mono' ((Continuous.mul (by fun_prop) hc).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hx : Real.exp (x / 2) ≤ Real.exp |x| :=
    Real.exp_le_exp.mpr (by linarith [le_abs_self x, abs_nonneg x])
  refine (mul_le_mul hx (hb x) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  dsimp only [nExp]
  rw [mul_left_comm, ← Real.exp_add, show |x| + -(2 * |x|) = -|x| by ring]

theorem zn05_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
    ∀ h ∈ gaps T, c * Real.log T ≤ T * h := by
  obtain ⟨c₀, hc₀, hlow⟩ := Causal.lower
  refine ⟨min (c₀ / 2) 1, lt_min (by positivity) zero_lt_one, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (16 / c₀),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with T hT hT2 hTc hlog1
  change 1 ≤ Real.log T at hlog1
  have hT_pos : 0 < T := by linarith
  have hlog_le_T : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
  rintro h ⟨hh_nn, f, hf_fast, hf_prob, hf_kill, hf_supp, hf_mean, hf_cost⟩
  by_cases hh1 : 1 ≤ h
  · have h1 : min (c₀ / 2) 1 ≤ 1 := min_le_right _ _
    have h2 : min (c₀ / 2) 1 * Real.log T ≤ T := by
      have hm := mul_le_mul h1 hlog_le_T (by linarith) zero_le_one
      linarith
    have h3 : T ≤ T * h := le_mul_of_one_le_right hT_pos.le hh1
    linarith
  · push Not at hh1
    let g := fun x : ℝ => f (x - h)
    have hg_fast : fast 2 g := shift_fast hf_fast h
    have hg_prob : prob g := shift_prob hf_prob h
    have hg_supp : posSupp g := fun x hx => hf_supp (x - h) (by linarith)
    have hg_kill : ∀ s, zero s → T < |s.im| → kills g s :=
      fun s hs hTs => shift_kills hf_fast hs (hf_kill s hs hTs) h
    have hv_mem : (∫ x : ℝ, Real.exp (x / 2) * g x) - 1 ∈ Causal.values T :=
      ⟨g, hg_fast, hg_prob, hg_supp, hg_kill, rfl⟩
    have hv_lo : c₀ * Real.log T ≤ T * ((∫ x : ℝ, Real.exp (x / 2) * g x) - 1) := hT _ hv_mem
    have hf_exp_ub : (∫ y : ℝ, Real.exp (y / 2) * f y) ≤ 1 + 4 / T ^ 2 := by
      have hi1 : Integrable (fun y : ℝ => f y + (1 / 2) * (y * f y)) :=
        hf_prob.2.1.add ((lin_int hf_fast).const_mul (1 / 2))
      have hi2 : Integrable (fun y : ℝ => 2 * (Real.cosh (y / 2) * f y - f y)) :=
        ((nCostInt hf_fast).sub hf_prob.2.1).const_mul 2
      have hmono := integral_mono (exp_half_int hf_fast) (hi1.add hi2) (fun y => by
        have hm := mul_le_mul_of_nonneg_right (exp_half_le_cosh y) (hf_prob.1 y)
        change Real.exp (y / 2) * f y ≤ (f y + 1 / 2 * (y * f y)) + 2 * (Real.cosh (y / 2) * f y - f y)
        linarith)
      dsimp only [Pi.add_apply] at hmono
      have heval : (∫ y : ℝ, (f y + 1 / 2 * (y * f y)) + 2 * (Real.cosh (y / 2) * f y - f y)) =
          1 + 2 * ((∫ y : ℝ, Real.cosh (y / 2) * f y) - 1) := by
        rw [integral_add hi1 hi2, integral_add hf_prob.2.1 ((lin_int hf_fast).const_mul (1 / 2)),
          integral_const_mul, integral_const_mul, integral_sub (nCostInt hf_fast) hf_prob.2.1,
          hf_prob.2.2, hf_mean]
        ring
      have hcosh : (∫ y : ℝ, Real.cosh (y / 2) * f y) - 1 ≤ 2 / T ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [heval] at hmono
      linarith [show 2 * (2 / T ^ 2) = 4 / T ^ 2 by ring]
    have hg_exp_eq : (∫ x : ℝ, Real.exp (x / 2) * g x) =
        Real.exp (h / 2) * ∫ y : ℝ, Real.exp (y / 2) * f y := by
      have heq : (fun x : ℝ => Real.exp (x / 2) * g x) =
          (fun x : ℝ => Real.exp (h / 2) * (Real.exp ((x - h) / 2) * f (x - h))) := by
        funext x
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [heq, integral_const_mul, integral_sub_right_eq_self (μ := volume)
        (fun y => Real.exp (y / 2) * f y) h]
    have hexp_h : Real.exp (h / 2) ≤ 1 + h := by
      have h1 : 1 - h / 2 ≤ Real.exp (-(h / 2)) := by
        linarith [Real.add_one_le_exp (-(h / 2))]
      have h2 : 0 < 1 - h / 2 := by linarith
      have h3 : (1 - h / 2) * Real.exp (h / 2) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (h / 2)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        exact this
      have h4 : Real.exp (h / 2) ≤ 1 / (1 - h / 2) := (le_div_iff₀' h2).mpr h3
      have h5 : 1 / (1 - h / 2) ≤ 1 + h := by
        rw [div_le_iff₀ h2]
        nlinarith
      linarith
    have hprod_ub : (∫ x : ℝ, Real.exp (x / 2) * g x) - 1 ≤ h + 8 / T ^ 2 := by
      rw [hg_exp_eq]
      have h0 : 0 ≤ ∫ y : ℝ, Real.exp (y / 2) * f y :=
        integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hf_prob.1 y)
      have hm := mul_le_mul hexp_h hf_exp_ub h0 (by linarith)
      have h4h : (1 + h) * (1 + 4 / T ^ 2) ≤ 1 + h + 8 / T ^ 2 := by
        have h_pos : 0 ≤ 4 / T ^ 2 := by positivity
        nlinarith [show 4 / T ^ 2 + 4 / T ^ 2 = 8 / T ^ 2 by ring]
      linarith
    have hT_mul : c₀ * Real.log T ≤ T * h + 8 / T := by
      have hm := mul_le_mul_of_nonneg_left hprod_ub hT_pos.le
      have heq : T * (h + 8 / T ^ 2) = T * h + 8 / T := by field_simp
      linarith
    have h8T : 8 / T ≤ (c₀ / 2) * Real.log T := by
      have h1 : 8 / T ≤ c₀ / 2 := by
        rw [div_le_iff₀ hT_pos]
        have := (div_le_iff₀ hc₀).mp hTc
        linarith
      have h2 : c₀ / 2 ≤ (c₀ / 2) * Real.log T := le_mul_of_one_le_right (by positivity) hlog1
      linarith
    have hmin : min (c₀ / 2) 1 ≤ c₀ / 2 := min_le_left _ _
    have hfin := mul_le_mul_of_nonneg_right hmin (by linarith : 0 ≤ Real.log T)
    linarith

end Zn05Shift

namespace Zn05Kernel
open MeasureTheory Filter ZE Set Causal SharpZ
open scoped Real Topology ComplexConjugate

private lemma kernel_le_gen {a : ℂ} (ha : a.re ≤ -1) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ) ^ m * Complex.exp (a * x)‖ ≤ x ^ m * Real.exp (-x) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hx _)

private lemma kernel_int_gen {a : ℂ} (ha : a.re ≤ -1) (m : ℕ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ m * Complex.exp (a * x)) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul, one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) zero_lt_one zero_lt_one
  exact Integrable.mono' h (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => kernel_le_gen ha m (le_of_lt hx))

private lemma kernel_eval_gen {a : ℂ} (ha : a.re ≤ -1) (m : ℕ) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ m * Complex.exp (a * x)) =
      (m.factorial : ℂ) / (-a) ^ (m + 1) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  induction m with
  | zero =>
    simp [div_eq_mul_inv, integral_exp_mul_complex_Ioi (show a.re < 0 by linarith)]
  | succ m ih =>
    let f (k : ℕ) (x : ℝ) := (x : ℂ) ^ k * Complex.exp (a * x)
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (f (m + 1))
        (((m : ℂ) + 1) * f m x + a * f (m + 1) x) x := by
      intro x _
      have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
      convert (h.pow (m + 1)).mul (h.const_mul a).cexp using 1
      simp [f]
      ring
    have ht : Tendsto (f (m + 1)) atTop (𝓝 0) :=
      squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => kernel_le_gen ha _ hx)
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero _)
    have h1 : IntegrableOn (fun x => ((m : ℂ) + 1) * f m x) (Ioi 0) :=
      (kernel_int_gen ha m).const_mul _
    have h2 : IntegrableOn (fun x => a * f (m + 1) x) (Ioi 0) :=
      (kernel_int_gen ha (m + 1)).const_mul _
    have eq := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f' := fun x => ((m : ℂ) + 1) * f m x + a * f (m + 1) x) hd (h1.add h2) ht
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      show f (m + 1) 0 = 0 by simp [f]] at eq
    unfold f at eq
    rw [ih] at eq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (-a) (m + 1)]
    field_simp at eq ⊢
    linear_combination eq

lemma pulse_lap_le {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n)
    (z : ℂ) (hz : z.re ≤ T - 1) : lap (pulse T n) z = gen T n z := by
  have ha : (z - T).re ≤ -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hfact : ((n - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  unfold lap
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)]
  · calc
      _ = ∫ x : ℝ in Ioi 0, ((T : ℂ) ^ n / ((n - 1).factorial : ℂ)) *
          ((x : ℂ) ^ (n - 1) * Complex.exp ((z - T) * x)) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx
            simp only [pulse, ite_eq_left (show 0 ≤ x from le_of_lt hx)]
            push_cast
            rw [sub_mul, sub_eq_add_neg, Complex.exp_add]
            ring
      _ = gen T n z := by
            rw [integral_const_mul, kernel_eval_gen ha, neg_sub,
              Nat.sub_add_cancel (by omega : 1 ≤ n), gen, div_pow]
            field_simp
  · intro x hx
    have hx' : x ≤ 0 := le_of_not_gt hx
    rcases hx'.eq_or_lt with rfl | h
    · simp [pulse, zero_pow (by omega : n - 1 ≠ 0)]
    · simp [pulse, not_le.mpr h]

lemma pulse_exp_int {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : a ≤ T - 1) :
    Integrable (fun x : ℝ => Real.exp (a * x) * pulse T n x) := by
  have ha' : ((a : ℂ) - T).re ≤ -1 := by simp; linarith
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (a * x) * pulse T n x) (Ioi 0) := by
    have hi : IntegrableOn (fun x : ℝ => (T ^ n / ((n - 1).factorial : ℝ)) *
        (x ^ (n - 1) * Real.exp (-x))) (Ioi 0) := by
      have h0 : IntegrableOn (fun x : ℝ => x ^ (n - 1) * Real.exp (-x)) (Ioi 0) := by
        simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul, one_mul] using
          integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((n - 1 : ℕ) : ℝ))
            (by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]) zero_lt_one zero_lt_one
      exact h0.const_mul _
    refine hi.mono' (Continuous.aestronglyMeasurable
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
        (gamma T hT n hn).1.1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ((gamma T hT n hn).2.2.1 x))]
    simp only [pulse, ite_eq_left hx0]
    have hexp : Real.exp (a * x) * Real.exp (-(T * x)) ≤ Real.exp (-x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hfac : 0 ≤ T ^ n / ((n - 1).factorial : ℝ) := by positivity
    have hpow : 0 ≤ x ^ (n - 1) := pow_nonneg hx0 _
    have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg hfac hpow)
    linarith [show Real.exp (a * x) * (T ^ n * x ^ (n - 1) * Real.exp (-(T * x)) / ((n - 1).factorial : ℝ)) =
      (T ^ n / ((n - 1).factorial : ℝ)) * x ^ (n - 1) * (Real.exp (a * x) * Real.exp (-(T * x))) by ring,
      show (T ^ n / ((n - 1).factorial : ℝ)) * (x ^ (n - 1) * Real.exp (-x)) =
      (T ^ n / ((n - 1).factorial : ℝ)) * x ^ (n - 1) * Real.exp (-x) by ring]
  rw [← integrable_indicator_iff measurableSet_Ioi] at hpos
  refine hpos.congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have hx' : x ≤ 0 := le_of_not_gt hx
    rcases hx'.eq_or_lt with rfl | hlt
    · simp [pulse, zero_pow (by omega : n - 1 ≠ 0)]
    · simp [pulse, not_le.mpr hlt]

def b0 : ℝ := 9 / 20
def h0 (T : ℝ) (n : ℕ) : ℝ := ((n : ℝ) - 1) / T
def F0 (T : ℝ) (n : ℕ) (x : ℝ) : ℝ := pulse T n x * SharpZ.K (b0 * T * (x - h0 T n))

abbrev bandK := Ioc (-1 : ℝ) 1
abbrev boxK := (volume.restrict bandK).prod (volume.restrict bandK)
def ampK (p : ℝ × ℝ) : ℂ := (Real.cos (π * p.1 / 2) : ℂ) * (Real.cos (π * p.2 / 2) : ℂ)

lemma ampK_le (p : ℝ × ℝ) : ‖ampK p‖ ≤ 1 := by
  simp only [ampK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)

lemma volume_boxK : boxK.real univ = 4 := by
  unfold boxK Measure.real bandK
  rw [Measure.prod_restrict, Measure.restrict_apply_univ, Measure.prod_prod]
  norm_num [Real.volume_Ioc]

lemma F0_basic {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n) :
    fast 3 (F0 T n) ∧ posSupp (F0 T n) ∧ (∀ x, 0 ≤ F0 T n x) := by
  obtain ⟨hf_p, hs_p, hn_p, _, _, _⟩ := gamma T hT n hn
  obtain ⟨hc_K, hn_K, _, hmax_K, _, _, _, _⟩ := SharpZ.mode
  obtain ⟨hc_p, C, hC, hb_p⟩ := hf_p
  refine ⟨⟨hc_p.mul (hc_K.comp (continuous_const.mul (continuous_id'.sub continuous_const))),
    4 * C, by positivity, fun x => ?_⟩,
    fun x hx => by simp [F0, hs_p x hx],
    fun x => mul_nonneg (hn_p x) (hn_K _)⟩
  rw [F0, abs_mul, abs_of_nonneg (hn_K (b0 * T * (x - h0 T n)))]
  have hm := mul_le_mul (hb_p x) (hmax_K (b0 * T * (x - h0 T n)))
    (hn_K (b0 * T * (x - h0 T n))) (by positivity)
  linarith [show C * Real.exp (-(3 * |x|)) * 4 = 4 * C * Real.exp (-(3 * |x|)) by ring]

private lemma isFiniteMeasure_boxK : IsFiniteMeasure boxK := by
  unfold boxK bandK
  have : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  infer_instance

private def shK (T : ℝ) (p : ℝ × ℝ) : ℂ := ↑(b0 * T * (p.1 - p.2)) * Complex.I
private def phK (T : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T n)))

private lemma cont_ampK : Continuous ampK := by
  unfold ampK
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (((continuous_const (y := π)).mul continuous_fst).div_const 2))).mul
    (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (((continuous_const (y := π)).mul continuous_snd).div_const 2)))

private lemma cont_shK (T : ℝ) : Continuous (shK T) := by
  unfold shK
  exact (Complex.continuous_ofReal.comp
    ((continuous_const (y := b0 * T)).mul (continuous_fst.sub continuous_snd))).mul
    (continuous_const (y := Complex.I))

private lemma cont_phK (T : ℝ) (n : ℕ) : Continuous (phK T n) := by
  unfold phK
  exact cont_ampK.mul (Complex.continuous_exp.comp
    (((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp
      (((continuous_const (y := b0 * T)).mul (continuous_fst.sub continuous_snd)).mul
        (continuous_const (y := h0 T n))))).neg))

private lemma lap_F0_pt {T : ℝ} {n : ℕ} (z : ℂ) (x : ℝ) :
    Complex.exp (z * x) * (F0 T n x : ℂ) =
      ∫ p, ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T n))) *
        (Complex.exp ((z + ↑(b0 * T * (p.1 - p.2)) * Complex.I) * x) * (pulse T n x : ℂ)) ∂boxK := by
  unfold F0 SharpZ.K
  rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
  unfold SharpZ.wave
  rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, ampK]
  push_cast
  have h1 : ∀ u v w a b c : ℂ,
      Complex.exp u * (c * (a * Complex.exp v * (b * Complex.exp w))) =
      a * b * c * Complex.exp (u + v + w) := fun u v w a b c => by
    simp only [Complex.exp_add]; ring
  have h2 : ∀ a b c d e : ℂ,
      a * b * Complex.exp c * (Complex.exp d * e) = a * b * e * Complex.exp (c + d) := fun a b c d e => by
    simp only [Complex.exp_add]; ring
  rw [h1, h2]
  congr 2
  ring

private lemma lap_F0_swap {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z.re < 4) :
    (∫ x : ℝ, ∫ p, ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T n))) *
      (Complex.exp ((z + ↑(b0 * T * (p.1 - p.2)) * Complex.I) * x) * (pulse T n x : ℂ)) ∂boxK) =
      ∫ p, (∫ x : ℝ, ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T n))) *
      (Complex.exp ((z + ↑(b0 * T * (p.1 - p.2)) * Complex.I) * x) * (pulse T n x : ℂ))) ∂boxK := by
  have : IsFiniteMeasure boxK := isFiniteMeasure_boxK
  have hi_x : Integrable (fun x : ℝ => Real.exp (z.re * x) * pulse T n x) :=
    pulse_exp_int hT hn (by linarith)
  rw [integral_integral_swap]
  have hprod := hi_x.comp_fst boxK
  refine hprod.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hc_p : Continuous (fun q : ℝ × ℝ × ℝ => (pulse T n q.1 : ℂ)) :=
      Complex.continuous_ofReal.comp ((gamma T hT n hn).1.1.comp continuous_fst)
    have hc_ph : Continuous (fun q : ℝ × ℝ × ℝ => phK T n q.2) :=
      (cont_phK T n).comp continuous_snd
    have hc_e2 : Continuous (fun q : ℝ × ℝ × ℝ =>
        Complex.exp ((z + shK T q.2) * (q.1 : ℂ))) :=
      Complex.continuous_exp.comp
        (((continuous_const (y := z)).add ((cont_shK T).comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp continuous_fst))
    have heq_f : Function.uncurry (fun (x : ℝ) (p : ℝ × ℝ) =>
        ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T n))) *
        (Complex.exp ((z + ↑(b0 * T * (p.1 - p.2)) * Complex.I) * (x : ℂ)) * (pulse T n x : ℂ))) =
        fun q : ℝ × ℝ × ℝ => phK T n q.2 * (Complex.exp ((z + shK T q.2) * (q.1 : ℂ)) * (pulse T n q.1 : ℂ)) := by
      funext ⟨x, p⟩; rfl
    rw [heq_f]
    exact hc_ph.mul (hc_e2.mul hc_p)
  filter_upwards with q
  simp only [Function.uncurry, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ((gamma T hT n hn).2.2.1 q.1)]
  have hre1 : (-(Complex.I * ↑(b0 * T * (q.2.1 - q.2.2) * h0 T n))).re = 0 := by
    simp [Complex.mul_re]
  have hre2 : ((z + ↑(b0 * T * (q.2.1 - q.2.2)) * Complex.I) * ↑q.1).re = z.re * q.1 := by
    simp [Complex.mul_re]
  rw [hre1, Real.exp_zero, mul_one, hre2]
  exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos (z.re * q.1)).le ((gamma T hT n hn).2.2.1 q.1))
    (ampK_le q.2)

lemma lap_F0 {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z.re < 4) :
    lap (F0 T n) z = ∫ p, ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T n))) *
      gen T n (z + ↑(b0 * T * (p.1 - p.2)) * Complex.I) ∂boxK := by
  unfold lap
  simp_rw [lap_F0_pt (T := T) (n := n) z]
  rw [lap_F0_swap hT hn hz]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [integral_const_mul]
  have hre : (z + ↑(b0 * T * (p.1 - p.2)) * Complex.I).re ≤ T - 1 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith only [hT, hz]
  have hpl := pulse_lap_le hT hn (z + ↑(b0 * T * (p.1 - p.2)) * Complex.I) hre
  unfold lap at hpl
  rw [hpl]

private lemma gen_shift_deriv {T : ℝ} {n : ℕ} (hn : 1 ≤ n) (c u : ℂ) (hne : (T : ℂ) - (u + c) ≠ 0) :
    HasDerivAt (fun s : ℂ => gen T n (s + c))
      ((n : ℂ) * (T : ℂ) ^ n / ((T : ℂ) - (u + c)) ^ (n + 1)) u := by
  have hsub : HasDerivAt (fun s : ℂ => (T : ℂ) - (s + c)) (-1) u := by
    simpa using ((hasDerivAt_id' u).add_const c).const_sub (T : ℂ)
  have hdiv : HasDerivAt (fun s : ℂ => (T : ℂ) / ((T : ℂ) - (s + c)))
      ((T : ℂ) / ((T : ℂ) - (u + c)) ^ 2) u := by
    have h := (hasDerivAt_const u (T : ℂ)).div hsub hne
    convert h using 1
    ring
  have hfun : (fun s : ℂ => gen T n (s + c)) = (fun s : ℂ => (T : ℂ) / ((T : ℂ) - (s + c))) ^ n := by
    funext s; rfl
  rw [hfun]
  convert hdiv.pow n using 1
  rw [div_pow, pow_succ ((T : ℂ) - _)]
  field_simp [hne]
  have h1 : (T : ℂ) ^ n = (T : ℂ) * (T : ℂ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2 : ((T : ℂ) - (u + c)) ^ n = ((T : ℂ) - (u + c)) * ((T : ℂ) - (u + c)) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [h1, h2]
  ring

private def G_K (T : ℝ) (n : ℕ) (u : ℂ) (p : ℝ × ℝ) : ℂ := phK T n p * gen T n (u + shK T p)
private def G'_K (T : ℝ) (n : ℕ) (u : ℂ) (p : ℝ × ℝ) : ℂ :=
  phK T n p * ((n : ℂ) * (T : ℂ) ^ n / ((T : ℂ) - (u + shK T p)) ^ (n + 1))

private lemma phK_norm_le (T : ℝ) (n : ℕ) (p : ℝ × ℝ) : ‖phK T n p‖ ≤ 1 := by
  unfold phK
  rw [norm_mul, Complex.norm_exp]
  have hre1 : (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T n))).re = 0 := by simp [Complex.mul_re]
  rw [hre1, Real.exp_zero, mul_one]
  exact ampK_le p

private lemma denK_ge {T : ℝ} (hT : 10 ≤ T) {u : ℂ} (hu : u.re < 4) (p : ℝ × ℝ) :
    6 ≤ ‖(T : ℂ) - (u + shK T p)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [shK, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  linarith

private lemma cont_div_pow {X : Type*} [TopologicalSpace X] {f : X → ℂ} (c : ℂ) (k : ℕ)
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : Continuous (fun x => c / f x ^ k) :=
  (continuous_const (y := c)).div (hf.pow k) (fun x => pow_ne_zero k (hne x))

private lemma cont_G_K {T : ℝ} (hT : 10 ≤ T) (n : ℕ) {u : ℂ} (hu : u.re < 4) :
    Continuous (G_K T n u) ∧ Continuous (G'_K T n u) := by
  have hne (p : ℝ × ℝ) : (T : ℂ) - (u + shK T p) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denK_ge hT hu p))
  have hcont_den : Continuous (fun p : ℝ × ℝ => (T : ℂ) - (u + shK T p)) :=
    (continuous_const (y := (T : ℂ))).sub ((continuous_const (y := u)).add (cont_shK T))
  refine ⟨?_, ?_⟩
  · unfold G_K gen
    exact (cont_phK T n).mul
      ((Continuous.div (continuous_const (y := (T : ℂ))) hcont_den hne).pow n)
  · unfold G'_K
    exact (cont_phK T n).mul
      (cont_div_pow ((n : ℂ) * (T : ℂ) ^ n) (n + 1) hcont_den hne)

private lemma lap_F0_diffAt {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n)
    {w : ℂ} (hw : w.re < 4) : DifferentiableAt ℂ (lap (F0 T n)) w := by
  have : IsFiniteMeasure boxK := isFiniteMeasure_boxK
  have hne (u : ℂ) (hu : u.re < 4) (p : ℝ × ℝ) : (T : ℂ) - (u + shK T p) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denK_ge hT hu p))
  have hdom : ∀ᵐ p ∂boxK, ∀ u ∈ {u : ℂ | u.re < 4},
      ‖G'_K T n u p‖ ≤ (n : ℝ) * T ^ n / 6 ^ (n + 1) := by
    refine ae_of_all _ fun p u hu => ?_
    unfold G'_K
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_of_nonneg (by linarith : 0 ≤ T)]
    refine (mul_le_of_le_one_left (by positivity) (phK_norm_le T n p)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (denK_ge hT hu p) (n + 1))
  have hbd_G : Integrable (G_K T n w) boxK := by
    refine (integrable_const (T ^ n / 6 ^ n)).mono' (cont_G_K hT n hw).1.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    unfold G_K gen
    rw [norm_mul, norm_pow, norm_div, Complex.norm_of_nonneg (by linarith : 0 ≤ T), div_pow]
    refine (mul_le_of_le_one_left (by positivity) (phK_norm_le T n p)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (denK_ge hT hw p) n)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := boxK)
    (s := {u : ℂ | u.re < 4}) ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw)
    (eventually_of_mem ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw)
      fun u hu => (cont_G_K hT n hu).1.aestronglyMeasurable)
    hbd_G (cont_G_K hT n hw).2.aestronglyMeasurable hdom
    (integrable_const ((n : ℝ) * T ^ n / 6 ^ (n + 1)))
    (ae_of_all _ fun p u hu =>
      (gen_shift_deriv (by omega) (shK T p) u (hne u hu p)).const_mul (phK T n p))).2
  have hev : lap (F0 T n) =ᶠ[𝓝 w] fun u => ∫ p, G_K T n u p ∂boxK := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw] with u hu
    exact lap_F0 hT hn hu
  exact (hderiv.congr_of_eventuallyEq hev).differentiableAt

lemma lap_F0_analytic_real {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n) :
    analyticLeft (lap (F0 T n)) ∧ realLeft (lap (F0 T n)) := by
  constructor
  · intro z hz
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
    exact lap_F0_diffAt hT hn hw
  · intro z _
    unfold lap
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]

private lemma even_gen_norm_k (T : ℝ) (hT : 0 < T) (m : ℕ) (z : ℂ) (hu : 0 < T - z.re) :
    ‖gen T (2 * m) z‖ = (T / (T - z.re)) ^ (2 * m) / (1 + (z.im / (T - z.re)) ^ 2) ^ m := by
  have heq : ‖(T : ℂ) - z‖ ^ 2 = (T - z.re) ^ 2 * (1 + (z.im / (T - z.re)) ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    field_simp
    ring
  rw [gen, norm_pow, norm_div, Complex.norm_of_nonneg hT.le, pow_mul,
    div_pow, heq, div_mul_eq_div_div, div_pow, ← div_pow T (T - z.re) 2, ← pow_mul]

theorem suppress_both (D : ℝ) (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
    ∃ n : ℕ, 500 ≤ n ∧ (n : ℝ) ≤ T ∧ (n : ℝ) ≤ A * Real.log T ∧
      ∀ B : ℂ → ℂ, (∀ z : ℂ, z.re ≤ 3 →
        ‖B z - 1‖ ≤ 2 * Real.exp (D * (Real.log T + Real.log (1 + (z.im / (T - z.re)) ^ 2))) ∧
        (|z.im| ≤ 19 / 20 * T + max 0 (-z.re) / 4 → ‖B z - 1‖ ≤ 3 / T ^ 8)) →
      Bound T n (fun z => (B z - 1) * gen T n z) ∧
      Bound T n (fun z => (B z - 1) * lap (F0 T n) z) := by
  let L0 := Real.log (401 / 400)
  have hL0 : 0 < L0 := Real.log_pos (by norm_num)
  let Kr := 1 + Real.log 361 / L0
  have hKr : 1 ≤ Kr := by
    unfold Kr
    have : 0 ≤ Real.log 361 / L0 := div_nonneg (Real.log_nonneg (by norm_num)) hL0.le
    linarith
  let C1 := (D + 9) / L0
  have hC1 : 0 < C1 := by unfold C1; positivity
  let C2 := (D + 1) * Kr + 300
  have hC2 : 0 < C2 := by unfold C2; positivity
  let A := 2 * (C1 + C2 + 2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.isLittleO_log_id_atTop.bound (show 0 < 1 / A by positivity)] with T hT hl hb
  have ht0 : 0 < T := by linarith
  change 1 ≤ Real.log T at hl
  have hl0 : 0 < Real.log T := by linarith
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hl0] at hb
  have htA : A * Real.log T ≤ T := by
    rw [one_div, inv_mul_eq_div] at hb
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hb
  let m := ⌈C1 * Real.log T + C2⌉₊
  have hm : C1 * Real.log T + C2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm250 : 250 ≤ m := by
    have : (250 : ℝ) ≤ (m : ℝ) := by
      have : 0 ≤ C1 * Real.log T := by positivity
      have : 300 ≤ C2 := by unfold C2; nlinarith
      linarith
    exact_mod_cast this
  have htop : (m : ℝ) < C1 * Real.log T + C2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcap : ((2 * m : ℕ) : ℝ) ≤ A * Real.log T := by
    push_cast
    unfold A
    nlinarith [mul_nonneg (show 0 ≤ C2 + 2 by linarith) (sub_nonneg.mpr hl)]
  refine ⟨2 * m, by omega, hcap.trans htA, hcap, ?_⟩
  intro B hB
  have hcrush (r rw_ : ℝ) (hr1 : 1 ≤ r) (hrw1 : 401 / 400 ≤ rw_) (hrle : r ≤ 361 * rw_) :
      Real.exp (D * (Real.log T + Real.log r)) * r * T ^ 9 ≤ rw_ ^ m := by
    have hr0 : 0 < r := by linarith
    have hrw0 : 0 < rw_ := by linarith
    have hlog_rw : L0 ≤ Real.log rw_ := Real.log_le_log (by norm_num) hrw1
    have hlog_r : Real.log r ≤ Kr * Real.log rw_ := by
      have h1 : Real.log r ≤ Real.log (361 * rw_) := Real.log_le_log hr0 hrle
      rw [Real.log_mul (by norm_num) hrw0.ne'] at h1
      have h2 : Real.log 361 ≤ (Real.log 361 / L0) * Real.log rw_ := by
        have h3 : 1 ≤ Real.log rw_ / L0 := (one_le_div hL0).mpr hlog_rw
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 361))
        linarith [show Real.log 361 * (Real.log rw_ / L0) = (Real.log 361 / L0) * Real.log rw_ by ring]
      unfold Kr
      linarith
    have hprod1 : (D + 9) * Real.log T ≤ C1 * Real.log T * Real.log rw_ := by
      have h1 : (D + 9) * Real.log T = C1 * Real.log T * L0 := by unfold C1; field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hlog_rw (by positivity)
    have hprod2 : (D + 1) * Real.log r ≤ C2 * Real.log rw_ := by
      have h1 := mul_le_mul_of_nonneg_left hlog_r (show 0 ≤ D + 1 by linarith)
      have h2 : (D + 1) * Kr ≤ C2 := by unfold C2; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_trans hL0.le hlog_rw)
      linarith
    have hsum_log : D * (Real.log T + Real.log r) + Real.log r + ((9 : ℕ) : ℝ) * Real.log T ≤
        (m : ℝ) * Real.log rw_ := by
      have hm_mul := mul_le_mul_of_nonneg_right hm (le_trans hL0.le hlog_rw)
      push_cast
      linarith
    have he := Real.exp_le_exp.mpr hsum_log
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log ht0, Real.exp_log hr0, Real.exp_log hrw0] at he
    exact he
  constructor
  · intro z hz
    have hu : 0 < T - z.re := by linarith
    let r := 1 + (z.im / (T - z.re)) ^ 2
    have hr1 : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
    have hr0 : 0 < r := by linarith
    obtain ⟨hbig, hsmall⟩ := hB z hz
    have hbound : ‖B z - 1‖ * r * T ^ 7 ≤ r ^ m := by
      rcases le_total r (17 / 16) with hlow | hhigh
      · have hi : |z.im| ≤ (T - z.re) / 4 := by
          have hi' : (z.im / (T - z.re)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by unfold r at hlow; linarith
          have hi'' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp
            ((sq_abs _).le.trans hi')
          rw [abs_div, abs_of_pos hu] at hi''
          linarith [(div_le_iff₀ hu).mp hi'']
        have hwide : |z.im| ≤ 19 / 20 * T + max 0 (-z.re) / 4 := by
          have hmax : -z.re ≤ max 0 (-z.re) := le_max_right _ _
          linarith
        calc
          ‖B z - 1‖ * r * T ^ 7 ≤ 3 / T ^ 8 * r * T ^ 7 := by gcongr; exact hsmall hwide
          _ = 3 * r / T := by field_simp
          _ ≤ 1 := (div_le_iff₀ ht0).mpr (by linarith)
          _ ≤ r ^ m := one_le_pow₀ hr1
      · have hcr := hcrush r r hr1 (by linarith) (by linarith)
        have h2T : (2 : ℝ) * T ^ 7 ≤ T ^ 9 := by
          have h1 : (2 : ℝ) ≤ T ^ 2 := by nlinarith
          have hm' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T ^ 7 by positivity)
          linarith [show T ^ 2 * T ^ 7 = T ^ 9 by ring]
        calc
          ‖B z - 1‖ * r * T ^ 7 ≤ 2 * Real.exp (D * (Real.log T + Real.log r)) * r * T ^ 7 := by
            gcongr
          _ = Real.exp (D * (Real.log T + Real.log r)) * r * (2 * T ^ 7) := by ring
          _ ≤ Real.exp (D * (Real.log T + Real.log r)) * r * T ^ 9 := by gcongr
          _ ≤ r ^ m := hcr
    rw [norm_mul, even_gen_norm_k T ht0 m z hu]
    change ‖B z - 1‖ * (_ / r ^ m) ≤ _ / r
    have hh := mul_le_mul_of_nonneg_right hbound (show 0 ≤ (T / (T - z.re)) ^ (2 * m) by positivity)
    field_simp
    linarith
  · intro z hz
    have hu : 0 < T - z.re := by linarith
    let r := 1 + (z.im / (T - z.re)) ^ 2
    have hr1 : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
    have hr0 : 0 < r := by linarith
    obtain ⟨hbig, hsmall⟩ := hB z hz
    rw [norm_mul, lap_F0 (by linarith) (by omega) (by linarith)]
    rcases le_or_gt |z.im| (19 / 20 * T + max 0 (-z.re) / 4) with hwide | hout
    · have hlap_bd : ‖∫ p, ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T (2 * m)))) *
          gen T (2 * m) (z + ↑(b0 * T * (p.1 - p.2)) * Complex.I) ∂boxK‖ ≤
          4 * (T / (T - z.re)) ^ (2 * m) := by
        have hpt : ∀ᵐ p ∂boxK, ‖ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T (2 * m)))) *
            gen T (2 * m) (z + ↑(b0 * T * (p.1 - p.2)) * Complex.I)‖ ≤ (T / (T - z.re)) ^ (2 * m) := by
          refine ae_of_all _ fun p => ?_
          rw [norm_mul, norm_mul, Complex.norm_exp]
          have hre1 : (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T (2 * m)))).re = 0 := by
            simp [Complex.mul_re]
          rw [hre1, Real.exp_zero, mul_one]
          refine (mul_le_of_le_one_left (norm_nonneg _) (ampK_le p)).trans ?_
          rw [even_gen_norm_k T ht0 m _ (by simp; linarith)]
          simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
          exact div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
        have hh := norm_integral_le_of_norm_le_const hpt
        rw [volume_boxK] at hh
        linarith
      have hr2 : r ≤ 2 := by
        have hyu : |z.im| ≤ T - z.re := by
          rcases le_or_gt 0 z.re with h0 | h0
          · have hm0 : max 0 (-z.re) = 0 := max_eq_left (by linarith)
            rw [hm0] at hwide
            linarith
          · have hm0 : max 0 (-z.re) = -z.re := max_eq_right (by linarith)
            rw [hm0] at hwide
            linarith
        have hdiv : |z.im / (T - z.re)| ≤ 1 := by
          rw [abs_div, abs_of_pos hu, div_le_one hu]
          exact hyu
        unfold r
        nlinarith [sq_abs (z.im / (T - z.re)), abs_nonneg (z.im / (T - z.re))]
      have hsmall' := hsmall hwide
      have hmul := mul_le_mul hsmall' hlap_bd (norm_nonneg _) (by positivity)
      refine hmul.trans ?_
      rw [le_div_iff₀ hr0]
      have h24 : 3 / T ^ 8 * 4 * r ≤ 1 / T ^ 7 := by
        rw [show 3 / T ^ 8 * 4 * r = 12 * r / T ^ 8 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : 12 * r * T ^ 7 ≤ T * T ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [show T * T ^ 7 = T ^ 8 by ring]
      have hfac := mul_le_mul_of_nonneg_right h24 (show 0 ≤ (T / (T - z.re)) ^ (2 * m) by positivity)
      linarith [show 3 / T ^ 8 * (4 * (T / (T - z.re)) ^ (2 * m)) * r =
        3 / T ^ 8 * 4 * r * (T / (T - z.re)) ^ (2 * m) by ring]
    · have hpt : ∀ᵐ p ∂boxK, ‖ampK p * Complex.exp (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T (2 * m)))) *
          gen T (2 * m) (z + ↑(b0 * T * (p.1 - p.2)) * Complex.I)‖ ≤
          (T / (T - z.re)) ^ (2 * m) / (Real.exp (D * (Real.log T + Real.log r)) * r * T ^ 9) := by
        unfold boxK
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        rw [norm_mul, norm_mul, Complex.norm_exp]
        have hre1 : (-(Complex.I * ↑(b0 * T * (p.1 - p.2) * h0 T (2 * m)))).re = 0 := by
          simp [Complex.mul_re]
        rw [hre1, Real.exp_zero, mul_one]
        refine (mul_le_of_le_one_left (norm_nonneg _) (ampK_le p)).trans ?_
        rw [even_gen_norm_k T ht0 m _ (by simp; linarith)]
        simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
          Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
        have hdiff : |p.1 - p.2| ≤ 2 := abs_le.mpr ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
        have hshift : |b0 * T * (p.1 - p.2)| ≤ 9 / 10 * T := by
          rw [abs_mul, abs_of_pos (by unfold b0; positivity)]
          unfold b0
          linarith [mul_le_mul_of_nonneg_left hdiff (show 0 ≤ (9 / 20 : ℝ) * T by positivity)]
        have hw_im : |z.im| - 9 / 10 * T ≤ |z.im + b0 * T * (p.1 - p.2)| := by
          have htri := abs_sub (z.im + b0 * T * (p.1 - p.2)) (b0 * T * (p.1 - p.2))
          rw [add_sub_cancel_right] at htri
          linarith
        have h19 : |z.im| / 19 ≤ |z.im + b0 * T * (p.1 - p.2)| := by
          have hmax0 : 0 ≤ max 0 (-z.re) := le_max_left _ _
          linarith
        have h20 : (T - z.re) / 20 ≤ |z.im + b0 * T * (p.1 - p.2)| := by
          rcases le_or_gt 0 z.re with h0 | h0
          · have hm0 : max 0 (-z.re) = 0 := max_eq_left (by linarith)
            rw [hm0] at hout
            linarith
          · have hm0 : max 0 (-z.re) = -z.re := max_eq_right (by linarith)
            rw [hm0] at hout
            linarith
        let rw_ := 1 + ((z.im + b0 * T * (p.1 - p.2)) / (T - z.re)) ^ 2
        have hrw_lo : 401 / 400 ≤ rw_ := by
          have hdiv : 1 / 20 ≤ |(z.im + b0 * T * (p.1 - p.2)) / (T - z.re)| := by
            rw [abs_div, abs_of_pos hu, le_div_iff₀ hu]
            linarith
          have hsq := pow_le_pow_left₀ (by norm_num) hdiv 2
          rw [sq_abs] at hsq
          unfold rw_
          linarith [show (1 / 20 : ℝ) ^ 2 = 1 / 400 by norm_num]
        have hr_le : r ≤ 361 * rw_ := by
          have hdiv : |z.im / (T - z.re)| / 19 ≤ |(z.im + b0 * T * (p.1 - p.2)) / (T - z.re)| := by
            rw [abs_div, abs_div, abs_of_pos hu, div_div, div_le_div_iff₀ (by positivity) hu]
            nlinarith
          have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
          rw [div_pow, sq_abs, sq_abs] at hsq
          unfold r rw_
          linarith [show (19 : ℝ) ^ 2 = 361 by norm_num]
        exact div_le_div_of_nonneg_left (show 0 ≤ (T / (T - z.re)) ^ (2 * m) by positivity)
          (by positivity) (hcrush r rw_ hr1 hrw_lo hr_le)
      have hh := norm_integral_le_of_norm_le_const hpt
      rw [volume_boxK] at hh
      have hmul := mul_le_mul hbig hh (norm_nonneg _) (by positivity)
      refine hmul.trans ?_
      have h8T : (8 : ℝ) / T ^ 9 ≤ 1 / T ^ 7 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (8 : ℝ) ≤ T ^ 2 := by nlinarith
        have hm' := mul_le_mul_of_nonneg_right this (show 0 ≤ T ^ 7 by positivity)
        linarith [show T ^ 2 * T ^ 7 = T ^ 9 by ring]
      have hsimp : 2 * Real.exp (D * (Real.log T + Real.log r)) *
          ((T / (T - z.re)) ^ (2 * m) / (Real.exp (D * (Real.log T + Real.log r)) * r * T ^ 9) * 4) =
          (8 / T ^ 9) * (T / (T - z.re)) ^ (2 * m) / r := by
        have he_ne : Real.exp (D * (Real.log T + Real.log r)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
        ring
      rw [hsimp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h8T (by positivity)) hr0.le

lemma pulse_le_mode {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    pulse T n x ≤ pulse T n (h0 T n) := by
  have h1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hh_pos : 0 < h0 T n := div_pos h1 hT
  have hnn : 0 ≤ pulse T n (h0 T n) := by
    unfold pulse
    split
    · positivity
    · exact le_rfl
  rcases le_or_gt x 0 with hx | hx
  · rcases hx.eq_or_lt with rfl | hlt
    · rw [show pulse T n 0 = 0 by simp [pulse, zero_pow (by omega : n - 1 ≠ 0)]]
      exact hnn
    · rw [show pulse T n x = 0 by simp [pulse, not_le.mpr hlt]]
      exact hnn
  · simp only [pulse, ite_eq_left hx.le, ite_eq_left hh_pos.le]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hh_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog h1.le
    have he := Real.exp_le_exp.mpr hmul
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← hcast, Real.exp_nat_mul, Real.exp_log (div_pos hx hh_pos), div_pow] at he
    have hrhs : ((n - 1 : ℕ) : ℝ) * (x / h0 T n - 1) = T * x - T * h0 T n := by
      rw [hcast]
      unfold h0
      field_simp
    rw [hrhs, Real.exp_sub] at he
    have hdiv : x ^ (n - 1) * Real.exp (-(T * x)) ≤ h0 T n ^ (n - 1) * Real.exp (-(T * h0 T n)) := by
      rw [div_le_div_iff₀ (pow_pos hh_pos _) (Real.exp_pos _)] at he
      rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
      linarith
    have hfac : 0 ≤ T ^ n / ((n - 1).factorial : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hdiv hfac
    linarith [show T ^ n * x ^ (n - 1) * Real.exp (-(T * x)) / ((n - 1).factorial : ℝ) =
      (T ^ n / ((n - 1).factorial : ℝ)) * (x ^ (n - 1) * Real.exp (-(T * x))) by ring,
      show T ^ n * h0 T n ^ (n - 1) * Real.exp (-(T * h0 T n)) / ((n - 1).factorial : ℝ) =
      (T ^ n / ((n - 1).factorial : ℝ)) * (h0 T n ^ (n - 1) * Real.exp (-(T * h0 T n))) by ring]

lemma pulse_ge_quad {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    (1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) * pulse T n (h0 T n) ≤ pulse T n x := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  have hh_pos : 0 < h0 T n := div_pos h1 hT
  have hP_nn : 0 ≤ pulse T n (h0 T n) := by unfold pulse; split; positivity; exact le_rfl
  have hx_nn : 0 ≤ pulse T n x := by unfold pulse; split; positivity; exact le_rfl
  by_cases hmid : |x - h0 T n| ≤ h0 T n / 2
  · have hx_pos : 0 < x := by linarith [(abs_le.mp hmid).1]
    let t := (x - h0 T n) / h0 T n
    have ht_abs : |t| ≤ 1 / 2 := by
      unfold t
      rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      linarith
    have h1t : 0 < 1 + t := by linarith [(abs_le.mp ht_abs).1]
    have hpoly : 1 ≤ (1 + t) * (1 - t + 2 * t ^ 2) := by
      have h12 : 0 ≤ 1 + 2 * t := by linarith [(abs_le.mp ht_abs).1]
      have hsq : 0 ≤ t ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg t) h12
      linarith [show (1 + t) * (1 - t + 2 * t ^ 2) = 1 + t ^ 2 * (1 + 2 * t) by ring]
    have hexp_t : Real.exp (t - 2 * t ^ 2) ≤ 1 + t := by
      have hA := Real.add_one_le_exp (-(t - 2 * t ^ 2))
      have hA' : 1 - t + 2 * t ^ 2 ≤ Real.exp (-(t - 2 * t ^ 2)) := by linarith
      have hm := mul_le_mul_of_nonneg_left hA' h1t.le
      have h1' : 1 ≤ (1 + t) * Real.exp (-(t - 2 * t ^ 2)) := hpoly.trans hm
      have hm2 := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (t - 2 * t ^ 2)).le
      rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm2
      exact hm2
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp_t (n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← Real.exp_nat_mul, hcast] at hpow
    have h1t_eq : 1 + t = x / h0 T n := by unfold t; field_simp; ring
    have hpow' : Real.exp (((n : ℝ) - 1) * (t - 2 * t ^ 2)) ≤ x ^ (n - 1) / h0 T n ^ (n - 1) := by
      rw [← div_pow, ← h1t_eq]; exact hpow
    have hmul := mul_le_mul_of_nonneg_right hpow' (mul_nonneg (pow_pos hh_pos (n - 1)).le (Real.exp_pos (-(T * x))).le)
    have hleft_exp : Real.exp (((n : ℝ) - 1) * (t - 2 * t ^ 2)) * Real.exp (-(T * x)) =
        Real.exp (-2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) * Real.exp (-(T * h0 T n)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold t h0
      field_simp
      ring
    have h1sub : 1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2 ≤
        Real.exp (-2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) := by
      have := Real.add_one_le_exp (-2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2)
      linarith [show -2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2 + 1 =
        1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2 by ring]
    have hcore : (1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) *
        (h0 T n ^ (n - 1) * Real.exp (-(T * h0 T n))) ≤ x ^ (n - 1) * Real.exp (-(T * x)) := by
      have hr : x ^ (n - 1) / h0 T n ^ (n - 1) * (h0 T n ^ (n - 1) * Real.exp (-(T * x))) =
          x ^ (n - 1) * Real.exp (-(T * x)) := by field_simp
      have hl : Real.exp (((n : ℝ) - 1) * (t - 2 * t ^ 2)) * (h0 T n ^ (n - 1) * Real.exp (-(T * x))) =
          Real.exp (-2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) *
            (h0 T n ^ (n - 1) * Real.exp (-(T * h0 T n))) := by
        rw [mul_left_comm, hleft_exp, mul_left_comm]
      have hmid2 := mul_le_mul_of_nonneg_right h1sub
        (mul_nonneg (pow_pos hh_pos (n - 1)).le (Real.exp_pos (-(T * h0 T n))).le)
      linarith
    simp only [pulse, ite_eq_left hx_pos.le, ite_eq_left hh_pos.le]
    have hfac : 0 ≤ T ^ n / ((n - 1).factorial : ℝ) := by positivity
    have hfin := mul_le_mul_of_nonneg_left hcore hfac
    linarith [show (1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) *
        (T ^ n * h0 T n ^ (n - 1) * Real.exp (-(T * h0 T n)) / ((n - 1).factorial : ℝ)) =
        (T ^ n / ((n - 1).factorial : ℝ)) *
        ((1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) *
          (h0 T n ^ (n - 1) * Real.exp (-(T * h0 T n)))) by ring,
      show T ^ n * x ^ (n - 1) * Real.exp (-(T * x)) / ((n - 1).factorial : ℝ) =
        (T ^ n / ((n - 1).factorial : ℝ)) * (x ^ (n - 1) * Real.exp (-(T * x))) by ring]
  · push Not at hmid
    have hsq : (h0 T n / 2) ^ 2 ≤ (x - h0 T n) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hmid.le 2
      rwa [sq_abs] at this
    have hge1 : 1 ≤ 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * T ^ 2 / ((n : ℝ) - 1) by positivity)
      have heq : 2 * T ^ 2 / ((n : ℝ) - 1) * (h0 T n / 2) ^ 2 = ((n : ℝ) - 1) / 2 := by
        unfold h0
        field_simp
      linarith
    have hneg : (1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) * pulse T n (h0 T n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hP_nn
    linarith

lemma F0_moments {T : ℝ} (hT : 100 ≤ T) {n : ℕ} (hn : 500 ≤ n) :
    let P := pulse T n (h0 T n)
    let MK := ∫ x, SharpZ.K x
    P * (19 / 20) * (MK / (b0 * T)) ≤ (∫ x, F0 T n x) ∧
    (MK / 100) / (n : ℝ) ≤ (∫ x, F0 T n x) ∧
    (∫ x, (x - h0 T n) ^ 2 * F0 T n x) ≤ P * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) * (MK / (b0 * T)) ∧
    (∫ x, Real.exp ((T / 2) * x) * F0 T n x) ≤ 4 * (2 : ℝ) ^ n := by
  intro P MK
  have hT_pos : 0 < T := by linarith
  have hbT_pos : 0 < b0 * T := by unfold b0; positivity
  obtain ⟨hK_cont, hK_nn, _, hK_max, hK_int, hK2_int, hK_pos, hK2_eq⟩ := SharpZ.mode
  have hF0_fast : fast 3 (F0 T n) := (F0_basic (T := T) (n := n) (by linarith) (by omega)).1
  have hF0_int : Integrable (F0 T n) := SharpZ.nInt (SharpZ.nSlow (by norm_num) hF0_fast)
  have hK_shift : Integrable (fun x => SharpZ.K (b0 * T * (x - h0 T n))) := by
    have h1 : Integrable (fun u => SharpZ.K (b0 * T * u)) := hK_int.comp_mul_left' hbT_pos.ne'
    exact h1.comp_sub_right (h0 T n)
  have hK2_shift : Integrable (fun x => (x - h0 T n) ^ 2 * SharpZ.K (b0 * T * (x - h0 T n))) := by
    have h1 : Integrable (fun u => u ^ 2 * SharpZ.K (b0 * T * u)) := by
      convert (hK2_int.comp_mul_left' hbT_pos.ne').const_mul ((b0 * T) ^ 2)⁻¹ using 1
      ext u
      have hb0 : b0 ≠ 0 := by unfold b0; norm_num
      field_simp
    exact h1.comp_sub_right (h0 T n)
  have hK_eval : (∫ x, SharpZ.K (b0 * T * (x - h0 T n))) = MK / (b0 * T) := by
    rw [integral_sub_right_eq_self (μ := volume) (fun u => SharpZ.K (b0 * T * u)) (h0 T n),
      Measure.integral_comp_mul_left SharpZ.K, abs_of_pos (by positivity), smul_eq_mul,
      inv_mul_eq_div]
  have hK2_eval : (∫ x, (x - h0 T n) ^ 2 * SharpZ.K (b0 * T * (x - h0 T n))) =
      (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) * (MK / (b0 * T)) := by
    rw [integral_sub_right_eq_self (μ := volume) (fun u => u ^ 2 * SharpZ.K (b0 * T * u)) (h0 T n)]
    calc
      (∫ u : ℝ, u ^ 2 * SharpZ.K (b0 * T * u))
          = ((b0 * T) ^ 2)⁻¹ * ∫ u : ℝ, (b0 * T * u) ^ 2 * SharpZ.K (b0 * T * u) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        have hb0 : b0 ≠ 0 := by unfold b0; norm_num
        field_simp
      _ = ((b0 * T) ^ 2)⁻¹ * ((b0 * T)⁻¹ * ((π ^ 2 / 4) * MK)) := by
        rw [Measure.integral_comp_mul_left (fun y => y ^ 2 * SharpZ.K y),
          abs_of_pos (by positivity), smul_eq_mul, hK2_eq]
      _ = (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) * (MK / (b0 * T)) := by ring
  have hP_lo : T / (100 * (n : ℝ)) ≤ P :=
    (gamma T (by linarith) n (by omega)).2.2.2.2.2 (h0 T n) le_rfl (by
      unfold h0
      exact div_le_div_of_nonneg_right (by linarith) hT_pos.le)
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_lo
  have hmass1 : P * (19 / 20) * (MK / (b0 * T)) ≤ ∫ x, F0 T n x := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (500 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hcoeff_nn : 0 ≤ 2 * T ^ 2 / ((n : ℝ) - 1) := by positivity
    have hmono := integral_mono
      ((hK_shift.const_mul P).sub (hK2_shift.const_mul (2 * T ^ 2 / ((n : ℝ) - 1) * P))) hF0_int
      (fun x => by
        change P * SharpZ.K (b0 * T * (x - h0 T n)) -
          2 * T ^ 2 / ((n : ℝ) - 1) * P * ((x - h0 T n) ^ 2 * SharpZ.K (b0 * T * (x - h0 T n))) ≤
          F0 T n x
        unfold F0
        have hq := pulse_ge_quad hT_pos (n := n) (by omega) x
        have hm := mul_le_mul_of_nonneg_right hq (hK_nn (b0 * T * (x - h0 T n)))
        linarith [show (1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (x - h0 T n) ^ 2) * pulse T n (h0 T n) *
            SharpZ.K (b0 * T * (x - h0 T n)) = P * SharpZ.K (b0 * T * (x - h0 T n)) -
            2 * T ^ 2 / ((n : ℝ) - 1) * P * ((x - h0 T n) ^ 2 * SharpZ.K (b0 * T * (x - h0 T n))) by
          unfold P; ring])
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub (hK_shift.const_mul P) (hK2_shift.const_mul _),
      integral_const_mul, integral_const_mul, hK_eval, hK2_eval] at hmono
    have hpi2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hn500 : (500 : ℝ) ≤ n := by exact_mod_cast hn
    have hloss : 2 * T ^ 2 / ((n : ℝ) - 1) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) ≤ 1 / 20 := by
      have heq : 2 * T ^ 2 / ((n : ℝ) - 1) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) =
          π ^ 2 / (2 * b0 ^ 2 * ((n : ℝ) - 1)) := by
        unfold b0; field_simp; ring
      rw [heq, div_le_iff₀ (by unfold b0; positivity)]
      unfold b0
      linarith
    have hfac : P * (MK / (b0 * T)) * (19 / 20) ≤
        P * (MK / (b0 * T)) * (1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show P * (MK / (b0 * T)) * (1 - 2 * T ^ 2 / ((n : ℝ) - 1) * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2))) =
      P * (MK / (b0 * T)) - 2 * T ^ 2 / ((n : ℝ) - 1) * P * ((π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) * (MK / (b0 * T))) by ring]
  have hmass2 : (MK / 100) / (n : ℝ) ≤ ∫ x, F0 T n x := by
    have h1 : (T / (100 * (n : ℝ))) * (19 / 20) * (MK / (b0 * T)) ≤ P * (19 / 20) * (MK / (b0 * T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP_lo (by norm_num)) (by positivity)
    have h2 : (T / (100 * (n : ℝ))) * (19 / 20) * (MK / (b0 * T)) =
        (19 / 900) * (MK / (n : ℝ)) := by unfold b0; field_simp; ring
    have h3 : (MK / 100) / (n : ℝ) ≤ (19 / 900) * (MK / (n : ℝ)) := by
      have : 0 ≤ MK / (n : ℝ) := by positivity
      linarith [show (MK / 100) / (n : ℝ) = (1 / 100) * (MK / (n : ℝ)) by ring]
    linarith
  have hvar : (∫ x, (x - h0 T n) ^ 2 * F0 T n x) ≤
      P * (π ^ 2 / (4 * b0 ^ 2 * T ^ 2)) * (MK / (b0 * T)) := by
    have hF0_nn : ∀ x, 0 ≤ F0 T n x := (F0_basic (T := T) (n := n) (by linarith) (by omega)).2.2
    have hint_lhs : Integrable (fun x => (x - h0 T n) ^ 2 * F0 T n x) := by
      refine (hK2_shift.const_mul P).mono'
        (((continuous_id'.sub continuous_const).pow 2 |>.mul hF0_fast.1).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hF0_nn x))]
      unfold F0
      have hm := mul_le_mul_of_nonneg_right (pulse_le_mode hT_pos (n := n) (by omega) x)
        (hK_nn (b0 * T * (x - h0 T n)))
      have hm2 := mul_le_mul_of_nonneg_left hm (sq_nonneg (x - h0 T n))
      exact hm2.trans_eq (by unfold P; ring)
    have hmono := integral_mono hint_lhs (hK2_shift.const_mul P) (fun x => by
      change (x - h0 T n) ^ 2 * (pulse T n x * SharpZ.K (b0 * T * (x - h0 T n))) ≤
        P * ((x - h0 T n) ^ 2 * SharpZ.K (b0 * T * (x - h0 T n)))
      have hm := mul_le_mul_of_nonneg_right (pulse_le_mode hT_pos (n := n) (by omega) x)
        (hK_nn (b0 * T * (x - h0 T n)))
      have hm2 := mul_le_mul_of_nonneg_left hm (sq_nonneg (x - h0 T n))
      exact hm2.trans_eq (by unfold P; ring))
    rw [integral_const_mul, hK2_eval] at hmono
    linarith
  have htail : (∫ x, Real.exp ((T / 2) * x) * F0 T n x) ≤ 4 * (2 : ℝ) ^ n := by
    have hF0_nn : ∀ x, 0 ≤ F0 T n x := (F0_basic (T := T) (n := n) (by linarith) (by omega)).2.2
    have hi_p : Integrable (fun x => Real.exp ((T / 2) * x) * pulse T n x) :=
      pulse_exp_int (by linarith) (by omega) (by linarith)
    have hi_f : Integrable (fun x => Real.exp ((T / 2) * x) * F0 T n x) := by
      refine (hi_p.const_mul 4).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hF0_fast.1).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF0_nn x))]
      unfold F0
      have hm := mul_le_mul_of_nonneg_left (hK_max (b0 * T * (x - h0 T n)))
        (mul_nonneg (Real.exp_pos ((T / 2) * x)).le ((gamma T (by linarith) n (by omega)).2.2.1 x))
      linarith [show Real.exp (T / 2 * x) * (pulse T n x * SharpZ.K (b0 * T * (x - h0 T n))) =
        Real.exp (T / 2 * x) * pulse T n x * SharpZ.K (b0 * T * (x - h0 T n)) by ring]
    have hmono := integral_mono hi_f (hi_p.const_mul 4) (fun x => by
      change Real.exp ((T / 2) * x) * (pulse T n x * SharpZ.K (b0 * T * (x - h0 T n))) ≤
        4 * (Real.exp ((T / 2) * x) * pulse T n x)
      have hm := mul_le_mul_of_nonneg_left (hK_max (b0 * T * (x - h0 T n)))
        (mul_nonneg (Real.exp_pos ((T / 2) * x)).le ((gamma T (by linarith) n (by omega)).2.2.1 x))
      linarith [show Real.exp (T / 2 * x) * (pulse T n x * SharpZ.K (b0 * T * (x - h0 T n))) =
        Real.exp (T / 2 * x) * pulse T n x * SharpZ.K (b0 * T * (x - h0 T n)) by ring])
    rw [integral_const_mul] at hmono
    have heval : (∫ x, Real.exp ((T / 2) * x) * pulse T n x) = (2 : ℝ) ^ n := by
      have hlap := pulse_lap_le (T := T) (n := n) (by linarith) (by omega) ((T / 2 : ℝ) : ℂ) (by simp; linarith)
      have hlhs : lap (pulse T n) ((T / 2 : ℝ) : ℂ) =
          ((∫ x, Real.exp ((T / 2) * x) * pulse T n x : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        simp [lap, Complex.ofReal_exp]
      have hrhs : gen T n ((T / 2 : ℝ) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
        unfold gen
        push_cast
        congr 1
        have hT_ne : (T : ℂ) ≠ 0 := by exact_mod_cast hT_pos.ne'
        field_simp
        ring
      rw [hlhs, hrhs] at hlap
      exact Complex.ofReal_injective hlap
    rw [heval] at hmono
    exact hmono
  exact ⟨hmass1, hmass2, hvar, htail⟩

end Zn05Kernel
