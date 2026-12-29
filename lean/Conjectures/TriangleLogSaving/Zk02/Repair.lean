import Conjectures.TriangleLogSaving.Zk02.Defs
import Conjectures.TriangleLogSaving.Ze01.ZeroSum
import Conjectures.TriangleLogSaving.Ze01.Lap
import Conjectures.TriangleLogSaving.Ze01.Inverse
import Conjectures.TriangleLogSaving.Ze01.Convolve

/- Adapted from allezgavin's local ZK01 Repair. The new estimate for the
zero weights is uniform as the clearance shrinks like 1 / log T. -/
/- Adapted from allezgavin's ZE01 ZeroSum, FilterH and Correction.
For arbitrary clearance 1-r, split the exponential decay between a summable
weight on zeros and a uniform gain on the central region. -/
/- Counting by positive ordinate via ZetaZeroCountExplicit.
The local conjugation argument is adapted from TriangleLogSaving.SZ4.Base, L-triangle-log-saving-s-z4,
verified contribution by the author of d9b710262b6794a2e89291401129d57d6ff64ef0. -/
noncomputable section
open Filter Finset Complex ZE
open scoped Topology
namespace StableZ.RepairAux
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach
private lemma analyticOrderNatAt_riemannZeta_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderNatAt riemannZeta ρ := by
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

private abbrev Root := {s : ℂ // zero s}
private def wt (s : ℂ) : ℝ := analyticOrderNatAt riemannZeta s

private lemma root_ne (s : Root) : s.val ≠ 1 := by
  intro h
  have := s.property.2.1
  simp [h] at this

private lemma root_im (s : Root) : s.val.im ≠ 0 := by
  intro h
  have he := (Explicit.xiF_eq_zero_iff s.property.1 s.property.2.1).mpr s.property.2.2
  apply RSBounds.BacklundCountIdentity.xiF_ne_zero_real s.val.re
  rwa [show (s.val.re : ℂ) = s.val from Complex.ext rfl (by simp [h])]

private lemma smallTotal (T : ℝ) (hT : 3 ≤ T) :
    ∃ Z : Finset ℂ, (∀ s : ℂ, zero s → 0 < s.im → s.im ≤ T → s ∈ Z) ∧
      ∑ s ∈ Z, wt s ≤ 10 * T^2 := by
  obtain ⟨Z,hz,hs⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  refine ⟨Z, fun s h hi hu => (hz _).mpr ⟨h.1,h.2.1,hi,hu,h.2.2⟩, ?_⟩
  have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2 : 1 ≤ 2 * Real.pi * Real.exp 1 := one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by norm_num))
  have ha : 0 ≤ T / (2 * Real.pi) := div_nonneg (by linarith) (by linarith)
  have hb := div_le_self (by linarith : 0 ≤ T) h1
  have hc : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ T := by
    linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < T) (by linarith : 0 < 2*Real.pi*Real.exp 1)),
      div_le_self (by linarith : 0 ≤ T) h2]
  have hd : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ T*T :=
    (mul_le_mul_of_nonneg_left hc ha).trans (mul_le_mul_of_nonneg_right hb (by linarith))
  rw [Nat.cast_sum] at hs
  unfold wt
  nlinarith [(abs_le.mp hs).2, Real.log_le_sub_one_of_pos (by linarith : 0 < T)]

private lemma absTotal (A : Finset Root) (T : ℝ) (hT : 3 ≤ T)
    (ha : ∀ s ∈ A, |s.val.im| ≤ T) :
    ∑ s ∈ A, wt s.val ≤ 20*T^2 := by
  classical
  obtain ⟨Z,hz,hb⟩ := smallTotal T hT
  let B := A.filter fun s => 0 < s.val.im
  let C := A.filter fun s => ¬ 0 < s.val.im
  have hp : ∑ s ∈ B, wt s.val ≤ 10*T^2 := by
    rw [← sum_image (f := wt) (g := fun s : Root => s.val) Subtype.val_injective.injOn]
    apply le_trans _ hb
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold wt; positivity)
    intro ρ hρ
    obtain ⟨s,h,rfl⟩ := mem_image.mp hρ
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact hz _ s.property b ((le_abs_self _).trans (ha s a))
  have hn : ∑ s ∈ C, wt s.val ≤ 10*T^2 := by
    let g (s : Root) := starRingEnd ℂ s.val
    have ginj : Function.Injective g := fun _ _ h => Subtype.ext ((starRingEnd ℂ).injective h)
    have e : (∑ s ∈ C, wt s.val) = ∑ s ∈ C.image g, wt s := by
      rw [sum_image ginj.injOn]
      exact sum_congr rfl fun s _ => congrArg Nat.cast (analyticOrderNatAt_riemannZeta_conj (root_ne s)).symm
    rw [e]
    apply le_trans _ hb
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold wt; positivity)
    intro ρ hρ
    obtain ⟨s,h,rfl⟩ := mem_image.mp hρ
    obtain ⟨a,b⟩ := mem_filter.mp h
    have hi : s.val.im < 0 := lt_of_le_of_ne (not_lt.mp b) (root_im s)
    apply hz
    · refine ⟨s.property.1, s.property.2.1, ?_⟩
      simp [g, riemannZeta_conj, s.property.2.2]
    · simpa [g] using hi
    · exact (neg_le_abs s.val.im).trans (ha s a)
  rw [← sum_filter_add_sum_filter_not A (fun s => 0 < s.val.im)]
  change (∑ s ∈ B, wt s.val) + (∑ s ∈ C, wt s.val) ≤ _
  linarith

private def sumConst : ℝ := 480 * Real.exp 1 * (∑' n : ℕ, 1 / (n : ℝ)^2) + 1

private lemma sumConst_pos : 0 < sumConst := by
  have h : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ)^2 := tsum_nonneg (fun n => by positivity)
  unfold sumConst
  positivity

private theorem exp_sum (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1/20) :
    let f := fun s : {s : ℂ // zero s} =>
      (analyticOrderNatAt riemannZeta s.val : ℝ) * Real.exp (-d * |s.val.im|)
    Summable f ∧ (∑' s, f s) ≤ sumConst / d^4 := by
  classical
  let f (s : Root) := wt s.val * Real.exp (-d * |s.val.im|)
  let m (s : Root) := ⌊|s.val.im|⌋₊ + 3
  let w (n : ℕ) := 480 * Real.exp 1 / d^4 * (1 / (n:ℝ)^2)
  have hw : Summable w :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left _
  have hb : (∑' n, w n) ≤ sumConst / d^4 := by
    unfold w sumConst
    rw [tsum_mul_left, div_mul_eq_mul_div]
    gcongr
    linarith
  change Summable f ∧ (∑' s, f s) ≤ _
  suffices h : ∀ A : Finset Root, ∑ s ∈ A, f s ≤ ∑' n, w n by
    have hs := summable_of_sum_le (f := f) (fun s => by unfold f wt; positivity) h
    exact ⟨hs, (hs.tsum_le_of_sum_le h).trans hb⟩
  intro A
  rw [← sum_fiberwise_of_maps_to (g := m) (fun i hi => mem_image_of_mem m hi)]
  apply le_trans _ (hw.sum_le_tsum (A.image m) (by intros; unfold w; positivity))
  refine sum_le_sum fun n hn => ?_
  have h3 : (3 : ℝ) ≤ n := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hn
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌊|s.val.im|⌋₊]
  let B := A.filter fun s => m s = n
  have hc (s : Root) (hs : s ∈ B) :
      (n:ℝ)-3 ≤ |s.val.im| ∧ |s.val.im| ≤ n := by
    rw [← (mem_filter.mp hs).2]
    unfold m
    push_cast
    constructor <;> linarith [Nat.floor_le (abs_nonneg s.val.im), Nat.lt_floor_add_one |s.val.im|]
  calc
    _ ≤ ∑ s ∈ B, wt s.val * Real.exp (-d*((n:ℝ)-3)) := by
      refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
      · nlinarith [(hc s hs).1]
      · unfold wt; positivity
    _ ≤ 20*(n:ℝ)^2 * Real.exp (-d*((n:ℝ)-3)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (absTotal B n h3 fun s hs => (hc s hs).2) (Real.exp_pos _).le
    _ ≤ 20 * (n:ℝ)^2 * (Real.exp 1 * (24 / (d*n)^4)) := by
      have hn : 0 < (n:ℝ) := by linarith
      have he := Real.pow_div_factorial_le_exp (d*n) (by positivity) 4
      norm_num [Nat.factorial] at he
      rw [show -d*((n:ℝ)-3) = 3*d + -(d*(n:ℝ)) by ring, Real.exp_add, Real.exp_neg]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr (by linarith))
        ?_ (by positivity) (by positivity)) (by positivity)
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ = w n := by
      have hn : 0 < (n:ℝ) := by linarith
      unfold w
      field_simp
      ring

end StableZ.RepairAux

open Filter Topology ZE MeasureTheory
open scoped Real
open scoped ComplexConjugate
namespace StableZ.RepairAux

private def notchWave (a z : ℂ) := Complex.cos ((z - a) / (10 : ℂ))
private def notch (a z : ℂ) := 1 - (notchWave a z)⁻¹

private lemma notchWaveLower {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    1/2 ≤ (notchWave a z).re ∧ Real.exp (|(z.im - a.im)| / 10) ≤ 4 * (notchWave a z).re := by
  have h : (notchWave a z).re =
      Real.cos ((z.re-a.re)/10) * Real.cosh ((z.im-a.im)/10) := by
    unfold notchWave
    rw [Complex.cos_eq]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    simp [div_eq_mul_inv]
  rw [h]
  have hc : 1/2 ≤ Real.cos ((z.re-a.re)/10) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    obtain ⟨hl,hr⟩ := abs_le.mp ha
    obtain ⟨h1,h2⟩ := abs_lt.mp hz
    nlinarith [show 0 ≤ (10 - (z.re-a.re)) * (10 + (z.re-a.re)) from
      mul_nonneg (by linarith) (by linarith)]
  have hd := Real.one_le_cosh ((z.im-a.im)/10)
  constructor
  · nlinarith
  · have he : Real.exp (|z.im-a.im| / 10) ≤ 2 * Real.cosh ((z.im-a.im)/10) := by
      rw [Real.cosh_eq]
      rcases le_total 0 (z.im-a.im) with hi|hi
      · rw [abs_of_nonneg hi]
        linarith [Real.exp_pos (-((z.im-a.im)/10))]
      · rw [abs_of_nonpos hi, neg_div]
        linarith [Real.exp_pos ((z.im-a.im)/10)]
    nlinarith

private lemma notchWaveNe {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    notchWave a z ≠ 0 := by
  have h := (notchWaveLower ha hz).1
  intro he
  rw [he, Complex.zero_re] at h
  norm_num at h

private lemma notchAnalytic {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    AnalyticAt ℂ (notch a) z := by
  have hd : Differentiable ℂ (notchWave a) := by unfold notchWave; fun_prop
  exact analyticAt_const.sub ((hd.analyticAt z).inv (notchWaveNe ha hz))

private lemma notchBound {a z : ℂ} (ha : |a.re| ≤ 1) (hz : |z.re| < 3) :
    ‖notch a z‖ ≤ 1 ∧ ‖notch a z - 1‖ ≤ 4 * Real.exp (-|z.im-a.im| / 10) := by
  have hn := notchWaveNe ha hz
  have hp := norm_pos_iff.mpr hn
  obtain ⟨hr,he⟩ := notchWaveLower ha hz
  unfold notch
  constructor
  · rw [show 1 - (notchWave a z)⁻¹ = (notchWave a z - 1) / notchWave a z by field_simp,
      norm_div, div_le_one hp]
    have h : ‖notchWave a z - 1‖ ^ 2 ≤ ‖notchWave a z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm]
      simp only [map_one, mul_one]
      linarith
    nlinarith [norm_nonneg (notchWave a z - 1), norm_nonneg (notchWave a z)]
  · rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_inv, neg_div, Real.exp_neg,
      ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp (Real.exp_pos _)]
    linarith [Complex.re_le_norm (notchWave a z)]

private lemma nearMul {x y : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖x*y-1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  rw [show x*y-1 = (x-1)+x*(y-1) by ring]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

private lemma nearPow {x : ℂ} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖x^n - 1‖ ≤ (n : ℝ) * ‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm ((n:ℝ)*_)]
    exact (nearMul hx).trans (add_le_add le_rfl ih)


private lemma productRegular {ι : Type} {u : ι → ℝ} (hu : Summable u) (f : ι → ℂ → ℂ)
    (ha : ∀ i, Strip (f i))
    (hbound : ∀ i z, |z.re| < 3 →
      ‖f i z - 1‖ ≤ (4 * Real.exp (|z.im| / 10)) * u i)
    (w : ℂ) (hw : |w.re| < 3) :
    AnalyticAt ℂ (fun z => ∏' i, f i z) w ∧ Multipliable (fun i => f i w) := by
  let K := {z : ℂ | |z.re| < 3 ∧ |z.im| < |w.im| + 1}
  have hK : IsOpen K := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hmem : w ∈ K := ⟨hw, by linarith⟩
  have hdiff : ∀ i, DifferentiableOn ℂ (f i) K :=
    fun i z hz => (ha i z hz.1).differentiableAt.differentiableWithinAt
  have hu0 (i : ι) : 0 ≤ u i := by
    have hn := (norm_nonneg _).trans (hbound i w hw)
    exact nonneg_of_mul_nonneg_right hn (by positivity)
  have hprod : HasProdLocallyUniformlyOn f (fun z => ∏' i, f i z) K := by
    have h := Summable.hasProdLocallyUniformlyOn_one_add
      (f := fun i z => f i z - 1) hK (hu.mul_left (4 * Real.exp ((|w.im|+1)/10)))
      (Eventually.of_forall fun i z hz => (hbound i z hz.1).trans
        (mul_le_mul_of_nonneg_right (by gcongr; exact hz.2.le) (hu0 i)))
      (fun i => (hdiff i).continuousOn.sub continuousOn_const)
    simpa only [show ∀ a : ℂ, 1 + (a - 1) = a from fun a => by ring] using h
  refine ⟨?_, (hprod.hasProd hmem).multipliable⟩
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  exact (hprod.differentiableOn (Eventually.of_forall fun _ =>
    DifferentiableOn.fun_finsetProd fun i _ => hdiff i) hK).analyticAt (hK.mem_nhds hmem)


private lemma productEstimate {ι : Type} {u : ι → ℝ} (hu : Summable u)
    {f : ι → ℂ} (hf : Multipliable f) (hn : ∀ i, ‖f i‖ ≤ 1)
    (he : ∀ i, ‖f i - 1‖ ≤ u i) :
    ‖∏' i, f i‖ ≤ 1 ∧ ‖(∏' i, f i) - 1‖ ≤ ∑' i, u i := by
  have hb (s : Finset ι) :
      ‖∏ i ∈ s, f i‖ ≤ 1 ∧ ‖(∏ i ∈ s, f i) - 1‖ ≤ ∑ i ∈ s, u i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact ⟨by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hn i)).trans ih.1,
        (nearMul (hn i)).trans (add_le_add (he i) ih.2)⟩
  have ht : Tendsto (fun s : Finset ι => ∏ i ∈ s, f i) atTop (𝓝 (∏' i, f i)) := hf.hasProd
  exact ⟨le_of_tendsto ht.norm (Eventually.of_forall fun s => (hb s).1),
    le_of_tendsto_of_tendsto (ht.sub_const 1).norm hu.hasSum
      (Eventually.of_forall fun s => (hb s).2)⟩

private abbrev Zeros := {s : ℂ // zero s}
private def centre (s : Zeros) := s.val - 1/2
private def mult (s : Zeros) := analyticOrderNatAt riemannZeta s.val
private def weight (d : ℝ) (s : Zeros) : ℝ := mult s * Real.exp (-d * |s.val.im|)
private def major (s : Zeros) : ℝ := mult s * Real.exp (-|s.val.im| / 40)

private lemma centreBound (s : Zeros) : |(centre s).re| ≤ 1 := by
  have h := s.property
  simp [zero] at h
  simp [centre]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma centreIm (s : Zeros) : (centre s).im = s.val.im := by simp [centre]

private def factorH (T : ℝ) (s : Zeros) (z : ℂ) :=
  if T < |s.val.im| then notch (centre s) z ^ mult s else 1

private lemma factorStrip (T : ℝ) (s : Zeros) : Strip (factorH T s) := by
  intro z hz
  unfold factorH
  by_cases h : T < |s.val.im|
  · simp only [ite_eq_left h]
    exact (notchAnalytic (centreBound s) hz).fun_pow _
  · simp only [ite_eq_right h]
    exact analyticAt_const

private lemma factorBound (T : ℝ) (s : Zeros) (z : ℂ) (hz : |z.re| < 3) :
    ‖factorH T s z‖ ≤ 1 ∧
    ‖factorH T s z - 1‖ ≤ (4 * Real.exp (|z.im| / 10)) * major s ∧
    (∀ d : ℝ, 0 < d → d ≤ 1/20 → |z.im| ≤ (1-20*d)*T →
      ‖factorH T s z - 1‖ ≤ (4 * Real.exp (-d*T)) * weight d s) := by
  unfold factorH
  obtain ⟨hb,he⟩ := notchBound (centreBound s) hz
  rw [centreIm] at he
  unfold major weight
  split_ifs with ht
  · have aux (x y : ℝ) (hx : -|z.im - s.val.im| / 10 ≤ x + y) :
        ‖notch (centre s) z ^ mult s - 1‖ ≤
          (4 * Real.exp x) * (mult s * Real.exp y) := by
      refine (nearPow hb _).trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_)
      have h := Real.exp_le_exp.mpr hx
      rw [Real.exp_add] at h
      calc
        _ ≤ (mult s : ℝ) * (4 * (Real.exp x * Real.exp y)) := by gcongr
        _ = _ := by ring
    have hd : |s.val.im| ≤ |z.im - s.val.im| + |z.im| := by
      simpa only [sub_sub_cancel, add_comm] using abs_sub (z.im) (z.im - s.val.im)
    refine ⟨by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb,
      aux _ _ (by linarith [abs_nonneg s.val.im]), ?_⟩
    intro d hd0 hd1 hi
    apply aux
    linarith [mul_le_mul_of_nonneg_left ht.le (show 0 ≤ 1-10*d by linarith)]
  · simp only [norm_one, sub_self, norm_zero]
    exact ⟨le_rfl, by positivity, fun d _ _ _ => by positivity⟩


private def rawH (T : ℝ) (z : ℂ) := ∏' s, factorH T s z

private lemma rawData (T : ℝ) (z : ℂ) (hz : |z.re| < 3) :
    AnalyticAt ℂ (rawH T) z ∧ ‖rawH T z‖ ≤ 1 ∧
      (∀ d : ℝ, 0 < d → d ≤ 1/20 → |z.im| ≤ (1-20*d)*T →
        ‖rawH T z - 1‖ ≤ (4 * Real.exp (-d*T)) * ∑' s, weight d s) := by
  have hu : Summable major := zeroSum
  have hb := fun i w hw => (factorBound T i w hw).2.1
  have hn := fun i => (factorBound T i z hz).1
  obtain ⟨ha,hp⟩ := productRegular hu (factorH T) (factorStrip T) hb z hz
  refine ⟨ha, (productEstimate (hu.mul_left _) hp hn (fun i => hb i z hz)).1, fun d hd hd1 hi => ?_⟩
  have hu : Summable (weight d) := (exp_sum d hd hd1).1
  rw [← tsum_mul_left]
  exact (productEstimate (hu.mul_left _) hp hn (fun i => (factorBound T i z hz).2.2 d hd hd1 hi)).2

private lemma rawDiv (T : ℝ) (s : Zeros) (ht : T < |s.val.im|) :
    divAt (rawH T) (centre s) (mult s) := by
  classical
  let g := fun i : Zeros => fun z : ℂ => if i = s then 1 else factorH T i z
  have hg (i : Zeros) : Strip (g i) := by
    by_cases hi : i = s
    · simp only [g, ite_eq_left hi]
      exact fun _ _ => analyticAt_const
    · simp only [g, ite_eq_right hi]
      exact factorStrip T i
  have hb (i : Zeros) (z : ℂ) (hz : |z.re| < 3) :
      ‖g i z - 1‖ ≤ (4 * Real.exp (|z.im| / 10)) * major i := by
    dsimp [g]
    split
    · rw [sub_self, norm_zero]
      unfold major
      positivity
    · exact (factorBound T i z hz).2.1
  have reg := productRegular (u := major) zeroSum g hg hb
  have hm : |(centre s).re| < 3 := lt_of_le_of_lt (centreBound s) (by norm_num)
  have hzero : notch (centre s) (centre s) = 0 := by simp [notch, notchWave]
  refine ⟨fun z => dslope (notch (centre s)) (centre s) z ^ mult s * (∏' i, g i z),
    (((notchAnalytic (centreBound s) hm).dslope _).fun_pow _).mul (reg _ hm).1, ?_⟩
  filter_upwards [(isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hm] with z hz
  have hupdate : Function.update (fun i => factorH T i z) s 1 = fun i => g i z := by
    funext i
    by_cases hi : i = s <;> simp [g, hi]
  have hp : Multipliable (Function.update (fun i => factorH T i z) s 1) := by
    rw [hupdate]
    exact (reg z hz).2
  have hsplit : rawH T z = factorH T s z * ∏' i, g i z :=
    Multipliable.tprod_eq_mul_tprod_ite' s hp
  rw [hsplit, show factorH T s z = notch (centre s) z ^ mult s from ite_eq_left ht,
    ← mul_assoc, ← mul_pow]
  have he := sub_smul_dslope (notch (centre s)) (centre s) z
  rw [hzero, sub_zero, smul_eq_mul] at he
  rw [he]


private def bothH (T : ℝ) (z : ℂ) := rawH T z * rawH T (-z)
private def finalH (T : ℝ) (z : ℂ) := bothH T z * conj (bothH T (conj z))

private lemma bothRegular (T : ℝ) : Strip (bothH T) := by
  intro z hz
  have hn := (rawData T (-z) (by simpa using hz)).1
  exact (rawData T z hz).1.mul (hn.comp (f := fun w => -w) analyticAt_id.neg)

private lemma conjRegular (T : ℝ) : Strip (fun z => conj (bothH T (conj z))) := by
  intro z hz
  have hd : DifferentiableOn ℂ (conj ∘ bothH T ∘ conj) {w : ℂ | |w.re| < 3} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_conj_conj_iff]
    exact (bothRegular T (conj w) hw).differentiableAt
  exact hd.analyticAt ((isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hz)

private lemma finalEven (T : ℝ) : RealEven (finalH T) := by
  have he (z : ℂ) : bothH T (-z) = bothH T z := by simp [bothH, mul_comm]
  constructor
  · intro z _
    simp only [finalH, map_neg, he]
  · intro z _
    change finalH T (conj z) = conj (finalH T z)
    simp [finalH, mul_comm]

private lemma bothNorm (T : ℝ) (z : ℂ) (hz : |z.re| < 3) :
    ‖bothH T z‖ ≤ 1 := by
  rw [bothH, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rawData T z hz).2.1).trans
    (rawData T (-z) (by simpa using hz)).2.1

private lemma bothClose (T : ℝ) (z : ℂ) (hz : |z.re| < 3)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1/20) (hi : |z.im| ≤ (1-20*d)*T) :
    ‖bothH T z - 1‖ ≤ 8 * Real.exp (-d*T) * ∑' s, weight d s := by
  refine (nearMul (rawData T z hz).2.1 (y := rawH T (-z))).trans ?_
  have h := (rawData T z hz).2.2 d hd hd1 hi
  have k := (rawData T (-z) (by simpa using hz)).2.2 d hd hd1 (by simpa using hi)
  linarith

private lemma finalClose (T : ℝ) (z : ℂ) (hz : |z.re| < 3)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1/20) (hi : |z.im| ≤ (1-20*d)*T) :
    ‖finalH T z - 1‖ ≤ 16 * Real.exp (-d*T) * ∑' s, weight d s := by
  refine (nearMul (bothNorm T z hz) (y := conj (bothH T (conj z)))).trans ?_
  have h := bothClose T z hz d hd hd1 hi
  have k := bothClose T (conj z) hz d hd hd1 (by simpa using hi)
  rw [show conj (bothH T (conj z)) - 1 = conj (bothH T (conj z) - 1) by simp,
    Complex.norm_conj]
  linarith

private lemma finalDiv (T : ℝ) (s : Zeros) (ht : T < |s.val.im|) :
    divAt (finalH T) (centre s) (mult s) := by
  obtain ⟨g,hg,he⟩ := rawDiv T s ht
  have hm : |(centre s).re| < 3 := lt_of_le_of_lt (centreBound s) (by norm_num)
  have hn := (rawData T (-centre s) (by simpa using hm)).1
  refine ⟨fun z => g z * rawH T (-z) * conj (bothH T (conj z)),
    (hg.mul (hn.comp (f := fun w => -w) analyticAt_id.neg)).mul (conjRegular T _ hm), ?_⟩
  filter_upwards [he] with z hz
  unfold finalH
  simp only [bothH, hz, mul_assoc]


private theorem filterH : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∃ B : ℂ → ℂ, Strip B ∧ RealEven B ∧ (∀ z : ℂ, |z.re| < 3 → ‖B z‖ ≤ 1) ∧
      (∀ z : ℂ, |z.re| < 3 → |z.im| ≤ rho T * T → ‖B z - 1‖ ≤ C / T^6) ∧
      ∀ s : ℂ, zero s → T < |s.im| → divAt B (s-1/2) (analyticOrderNatAt riemannZeta s) := by
  have hc := sumConst_pos
  refine ⟨16 * 40320 * sumConst * 20^12 * (Nat.factorial 12 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T ht
  have hp := (Real.exp_pos 1).trans_le ht
  have hL : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) ht
  have hpL : 0 < Real.log T := by linarith
  let d := 1 / (20 * Real.log T)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/20 := by unfold d; gcongr; linarith
  have hρ : 1 - 20*d = rho T := by unfold d rho; field_simp
  refine ⟨finalH T, fun z hz => (bothRegular T z hz).mul (conjRegular T z hz),
    finalEven T, ?_, ?_, fun s h hT => finalDiv T ⟨s,h⟩ hT⟩
  · intro z hz
    rw [finalH, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bothNorm T z hz)).trans
      (bothNorm T (conj z) hz)
  · intro z hz hi
    refine (finalClose T z hz d hd hd1 (by rwa [hρ])).trans ?_
    have he := Real.pow_div_factorial_le_exp (d*T) (by positivity) 8
    norm_num [Nat.factorial] at he
    have hk : Real.exp (-d*T) ≤ 40320 / (d*T)^8 := by
      rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have hs : (∑' s, weight d s) ≤ sumConst / d^4 := (exp_sum d hd hd1).2
    have hlog : Real.log T ^ 12 ≤ (Nat.factorial 12 : ℝ) * T^2 := by
      have h := Real.pow_div_factorial_le_exp (Real.log T) hpL.le 12
      rw [Real.exp_log hp, div_le_iff₀ (by positivity), mul_comm T] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)])
        (by positivity))
    calc
      _ ≤ 16 * (40320 / (d*T)^8) * (sumConst / d^4) := by
        have h0 : 0 ≤ ∑' s, weight d s := tsum_nonneg fun s => by unfold weight; positivity
        gcongr
      _ = 16 * 40320 * sumConst * 20^12 * (Real.log T)^12 / T^8 := by
        unfold d
        field_simp
      _ ≤ 16 * 40320 * sumConst * 20^12 * ((Nat.factorial 12 : ℝ) * T^2) / T^8 := by
        gcongr
      _ = _ := by field_simp

private lemma size_bound {C K T y r : ℝ} (hr : r < 1) (hC : 0 < C) (hK : 0 < K) (ht : 2 ≤ T)
    {b f : ℂ} (hb : ‖b‖ ≤ 1) (hf : ‖f‖ ≤ C) (hl : |y| ≤ r*T → ‖b-1‖ ≤ K/T^6)
    (hh : r*T ≤ |y| → ‖f‖ ≤ C/T^4/(1+y^2)) :
    ‖(b-1)*f‖ ≤ ((2*K+2)*C / T^4)/(1+y^2) := by
  have ht' : 0 < T := by linarith
  rw [norm_mul]
  rcases le_total |y| (r*T) with h|h
  · refine (mul_le_mul (hl h) hf (norm_nonneg f) (by positivity)).trans ?_
    have hs : 1+y^2 ≤ 2*T^2 := by
      have h : |y| ≤ T := h.trans (mul_le_of_le_one_left ht'.le hr.le)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ K / T^6 * C * (2*T^2) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2*K*C/T^4 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have h2 : ‖b-1‖ ≤ 2 := by linarith [norm_sub_le b 1, norm_one (α := ℂ)]
    refine (mul_le_mul h2 (hh h) (norm_nonneg f) (by norm_num)).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc]
    gcongr
    linarith

private lemma corrected_kill {f r : ℝ → ℝ} (hf : fast 4 f) (hr : fast 2 r)
    {B : ℂ → ℂ} (hl : ∀ z : ℂ, |z.re| < 1 → lap r z = (B z-1)*lap f z)
    {s : ℂ} (hs : zero s) (ho : 0 < analyticOrderNatAt riemannZeta s)
    (hb : divAt B (s-1/2) (analyticOrderNatAt riemannZeta s)) :
    kills (fun x => f x + r x) s := by
  have hp : fast 2 (fun x => f x + r x) := by
    obtain ⟨C,hc,hcf⟩ := hf.2
    obtain ⟨D,hd,hdr⟩ := hr.2
    refine ⟨hf.1.add hr.1, C+D, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add ((hcf x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg x])) hc.le)) (hdr x)
  refine yields hp hs ho ?_
  obtain ⟨g,hg,he⟩ := hb
  have hz : |(s-1/2).re| < 1 := by
    rw [show (s-1/2).re = s.re - 1/2 by norm_num]
    exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
  refine ⟨fun z => g z * lap f z, hg.mul (lap_analytic hf (by linarith)), ?_⟩
  filter_upwards [he, (isOpen_lt Complex.continuous_re.abs
    (continuous_const (y := (1:ℝ)))).mem_nhds hz] with z hze hz'
  change |z.re| < 1 at hz'
  have hsum : lap (fun x => f x + r x) z = lap f z + lap r z := by
    simp only [lap, Complex.ofReal_add, mul_add]
    exact integral_add (lap_int hf (by linarith : |z.re| < 4-1))
      (lap_int hr (by linarith : |z.re| < 2-1))
  rw [hsum,hl z hz',hze]
  ring

end StableZ.RepairAux

namespace StableZ
open RepairAux

theorem repair : ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → ℝ, fast 4 f → sym f →
    (∀ z : ℂ, |z.re| ≤ 2 → ‖lap f z‖ ≤ C ∧
    (rho T * T ≤ |z.im| → ‖lap f z‖ ≤ C/T^4/(1+z.im^2))) →
    ∃ g : ℝ → ℝ, fast 2 g ∧ sym g ∧ (∀ x, |g x| ≤ (D/T^4)*Real.exp (-(2*|x|))) ∧
      ∀ s : ℂ, zero s → T < |s.im| → kills (fun x => f x + g x) s := by
  intro C hC
  obtain ⟨K,hK,hb⟩ := filterH
  obtain ⟨A,hA,ha⟩ := invert
  obtain ⟨_,_,_,_,_,hkill,_⟩ := ZE.filler
  refine ⟨A*((2*K+2)*C),by positivity,?_⟩
  filter_upwards [hb, eventually_ge_atTop (2:ℝ)] with T hB ht
  intro f hf he hbound
  have hr1 : rho T < 1 := sub_lt_self _ (one_div_pos.mpr (Real.log_pos (by linarith)))
  have ht' : 0 < T := by linarith
  obtain ⟨B,hst,hbe,hsize,hcen,hd⟩ := hB
  let H (z : ℂ) := (B z-1)*lap f z
  have hH : Strip H := fun z hz => ((hst z hz).sub analyticAt_const).mul
    (lap_analytic hf (by linarith))
  have hsym : RealEven H := by
    have hf' := lap_even hf he
    constructor
    · intro z hz
      unfold H
      rw [hbe.1 z hz,hf'.1 z hz]
    · intro z hz
      unfold H
      rw [hbe.2 z hz,hf'.2 z hz,star_mul',star_sub,star_one]
  obtain ⟨g,hg,heg,hgb,hl⟩ := ha H ((2*K+2)*C/T^4) (by positivity) hH hsym
    (fun z hz => size_bound hr1 hC hK ht (hsize z (by linarith)) (hbound z hz).1
      (hcen z (by linarith)) (hbound z hz).2)
  have hgf : fast 2 g := ⟨hg,_,by exact mul_pos hA (by positivity),hgb⟩
  refine ⟨g,hgf,heg,?_,?_⟩
  · simpa only [mul_div_assoc] using hgb
  · exact fun s hz hi => corrected_kill hf hgf hl hz (hkill s hz).1 (hd s hz hi)

end StableZ
