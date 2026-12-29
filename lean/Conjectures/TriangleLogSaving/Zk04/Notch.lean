import Conjectures.TriangleLogSaving.Zk04.Defs
import Conjectures.TriangleLogSaving.Ze01.ZeroSum

/- Local product convergence and removal of one factor adapted from
allezgavin's ZK01 Repair and ZE01 FilterH. The zeta order argument follows
ZE01 ZeroSum and TriangleLogSaving.SZ4.Base (d9b710262b6794a2e89291401129d57d6ff64ef0). -/
noncomputable section
open MeasureTheory Filter ZE Finset Complex
open scoped Real Topology ComplexConjugate
namespace Causal
namespace NotchAux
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

end NotchAux
open NotchAux

theorem notch : ∀ T : ℝ, 10 ≤ T → ∀ D : ℝ, 1 ≤ D →
    (∀ z : ℂ, z.re < 4 → ∀ A : Finset (Root T),
       let s := ∑ a ∈ A, (ord a.val : ℝ) * ‖spike a.val z‖
       s ≤ D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2)) ∧
       (|z.im| ≤ (T-z.re)/4 → s ≤ 1/T^8)) →
    ∃ B : ℂ → ℂ, analyticLeft B ∧ realLeft B ∧
      (∀ a : ℂ, zero a → T < |a.im| → 0 < ord a ∧ divAt B (a-1/2) (ord a)) ∧
      ∀ z : ℂ, z.re ≤ 3 →
        ‖B z - 1‖ ≤ 2*Real.exp (D*(Real.log T + Real.log (1+(z.im/(T-z.re))^2))) ∧
        (|z.im| ≤ (T-z.re)/4 → ‖B z - 1‖ ≤ 3/T^8) := by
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

end Causal
