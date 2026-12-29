import Mathlib
import Conjectures.TriangleLogSaving.Zk02.Upper
import Conjectures.TriangleLogSaving.Zk02.High
import Conjectures.TriangleLogSaving.Zk03.Edge
import Conjectures.TriangleLogSaving.Zk03.SmScale
import Conjectures.TriangleLogSaving.Zk03.Lift
import Conjectures.TriangleLogSaving.Ze01.ZeroSum
import Conjectures.TriangleLogSaving.Ze01.Lap
import Conjectures.TriangleLogSaving.Ze01.Inverse
import Conjectures.TriangleLogSaving.Ze01.Convolve

noncomputable section
open Filter Finset Complex ZE
open scoped Topology

namespace Zn03RepairAux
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

end Zn03RepairAux

open Filter Topology ZE MeasureTheory
open scoped Real
open scoped ComplexConjugate
namespace Zn03RepairAux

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
      (∀ z : ℂ, |z.re| < 3 → |z.im| ≤ StableZ.rho T * T → ‖B z - 1‖ ≤ C / T^8) ∧
      ∀ s : ℂ, zero s → T < |s.im| → divAt B (s-1/2) (analyticOrderNatAt riemannZeta s) := by
  have hc := sumConst_pos
  refine ⟨16 * (Nat.factorial 10 : ℝ) * sumConst * 20^14 * (Nat.factorial 14 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T ht
  have hp := (Real.exp_pos 1).trans_le ht
  have hL : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) ht
  have hpL : 0 < Real.log T := by linarith
  let d := 1 / (20 * Real.log T)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/20 := by unfold d; gcongr; linarith
  have hρ : 1 - 20*d = StableZ.rho T := by unfold d StableZ.rho; field_simp
  refine ⟨finalH T, fun z hz => (bothRegular T z hz).mul (conjRegular T z hz),
    finalEven T, ?_, ?_, fun s h hT => finalDiv T ⟨s,h⟩ hT⟩
  · intro z hz
    rw [finalH, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bothNorm T z hz)).trans
      (bothNorm T (conj z) hz)
  · intro z hz hi
    refine (finalClose T z hz d hd hd1 (by rwa [hρ])).trans ?_
    have he := Real.pow_div_factorial_le_exp (d*T) (by positivity) 10
    have hfac10 : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
    have hk : Real.exp (-d*T) ≤ (Nat.factorial 10 : ℝ) / (d*T)^10 := by
      rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      exact ((div_le_iff₀ hfac10).mp he).trans_eq (mul_comm _ _)
    have hs : (∑' s, weight d s) ≤ sumConst / d^4 := (exp_sum d hd hd1).2
    have hlog : Real.log T ^ 14 ≤ (Nat.factorial 14 : ℝ) * T^2 := by
      have h := Real.pow_div_factorial_le_exp (Real.log T) hpL.le 14
      rw [Real.exp_log hp, div_le_iff₀ (by positivity), mul_comm T] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)])
        (by positivity))
    calc
      _ ≤ 16 * ((Nat.factorial 10 : ℝ) / (d*T)^10) * (sumConst / d^4) := by
        have h0 : 0 ≤ ∑' s, weight d s := tsum_nonneg fun s => by unfold weight; positivity
        gcongr
      _ = 16 * (Nat.factorial 10 : ℝ) * sumConst * 20^14 * (Real.log T)^14 / T^10 := by
        unfold d
        field_simp
      _ ≤ 16 * (Nat.factorial 10 : ℝ) * sumConst * 20^14 * ((Nat.factorial 14 : ℝ) * T^2) / T^10 := by
        gcongr
      _ = _ := by field_simp

private lemma size_bound {C K T y r : ℝ} (hr : r < 1) (hC : 0 < C) (hK : 0 < K) (ht : 2 ≤ T)
    {b f : ℂ} (hb : ‖b‖ ≤ 1) (hf : ‖f‖ ≤ C) (hl : |y| ≤ r*T → ‖b-1‖ ≤ K/T^8)
    (hh : r*T ≤ |y| → ‖f‖ ≤ C/T^6/(1+y^2)) :
    ‖(b-1)*f‖ ≤ ((2*K+2)*C / T^6)/(1+y^2) := by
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
      _ ≤ K / T^8 * C * (2*T^2) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2*K*C/T^6 := by field_simp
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

end Zn03RepairAux

namespace Zn03Repair
open Zn03RepairAux

theorem repair6 : ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → ℝ, fast 4 f → sym f →
    (∀ z : ℂ, |z.re| ≤ 2 → ‖lap f z‖ ≤ C ∧
    (StableZ.rho T * T ≤ |z.im| → ‖lap f z‖ ≤ C/T^6/(1+z.im^2))) →
    ∃ g : ℝ → ℝ, fast 2 g ∧ sym g ∧ (∀ x, |g x| ≤ (D/T^6)*Real.exp (-(2*|x|))) ∧
      ∀ s : ℂ, zero s → T < |s.im| → kills (fun x => f x + g x) s := by
  intro C hC
  obtain ⟨K,hK,hb⟩ := filterH
  obtain ⟨A,hA,ha⟩ := invert
  obtain ⟨_,_,_,_,_,hkill,_⟩ := ZE.filler
  refine ⟨A*((2*K+2)*C),by positivity,?_⟩
  filter_upwards [hb, eventually_ge_atTop (2:ℝ)] with T hB ht
  intro f hf he hbound
  have hr1 : StableZ.rho T < 1 := sub_lt_self _ (one_div_pos.mpr (Real.log_pos (by linarith)))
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
  obtain ⟨g,hg,heg,hgb,hl⟩ := ha H ((2*K+2)*C/T^6) (by positivity) hH hsym
    (fun z hz => size_bound hr1 hC hK ht (hsize z (by linarith)) (hbound z hz).1
      (hcen z (by linarith)) (hbound z hz).2)
  have hgf : fast 2 g := ⟨hg,_,by exact mul_pos hA (by positivity),hgb⟩
  refine ⟨g,hgf,heg,?_,?_⟩
  · simpa only [mul_div_assoc] using hgb
  · exact fun s hz hi => corrected_kill hf hgf hl hz (hkill s hz).1 (hd s hz hi)

end Zn03Repair

namespace Zn03Spread
open MeasureTheory ZE Set Filter QuartZ
open scoped Real ComplexConjugate

private abbrev band := Ioc (-1 : ℝ) 1
private abbrev boxMeasure := (volume.restrict band).prod (volume.restrict band)
private def amp (p : ℝ × ℝ) : ℂ :=
  (Real.cos (π * p.1 / 2) : ℂ) * (Real.cos (π * p.2 / 2) : ℂ)
private def shift (a : ℝ) (p : ℝ × ℝ) (z : ℂ) : ℂ :=
  z + ↑(a * (p.1 - p.2)) * Complex.I
private def gauss (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-1 * (x : ℂ) ^ 2 + z * x + 0)

private lemma amp_le (p : ℝ × ℝ) : ‖amp p‖ ≤ 1 := by
  simp only [amp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)

private lemma gauss_norm (a : ℝ) (p : ℝ × ℝ) (z : ℂ) (x : ℝ) :
    ‖gauss (shift a p z) x‖ = ‖gauss z x‖ := by
  simp [gauss, shift, Complex.norm_exp, Complex.mul_re]

private lemma expand_raw (a : ℝ) (z : ℂ) (x : ℝ) :
    Complex.exp (z * x) * (raw a x : ℂ) =
      ∫ p, amp p * gauss (shift a p z) x ∂boxMeasure := by
  unfold raw K
  rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
  unfold wave
  rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_exp, amp, gauss, shift]
  push_cast
  rw [show ∀ u v w t c d : ℂ, Complex.exp u * (Complex.exp v *
      (c * Complex.exp w * (d * Complex.exp t))) =
      c * d * Complex.exp (u + v + w + t) by
        intros; simp only [Complex.exp_add]; ring]
  ring_nf

private def scaleK : ℝ := ‖(↑π / -(-1 : ℂ)) ^ (1 / 2 : ℂ)‖

private lemma g_bound (z : ℂ) (hz : |z.re| ≤ 2) (w : ℝ) (hw : 0 ≤ w) (hi : w ≤ |z.im|) :
    ‖∫ x, gauss z x‖ ≤ scaleK * Real.exp (1 - w ^ 2 / 4) := by
  unfold gauss
  rw [integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0), norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hsq' := pow_le_pow_left₀ hw hi 2
  rw [sq_abs] at hsq hsq'
  rw [show (0 : ℂ) - z ^ 2 / (4 * -1) = z * z / ↑(4 : ℝ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.mul_re]
  linarith

private def B : ℝ := 4 * scaleK * Real.exp 1

private lemma sinc_wave (u : ℝ) :
    (∫ t in band, Complex.exp (↑(t * u) * Complex.I)) = 2 * (Real.sinc u : ℂ) := by
  by_cases hu : u = 0
  · norm_num [hu, band, Measure.real, Real.volume_Ioc]
  unfold band
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_right (fun x : ℝ => Complex.exp (x * Complex.I)) hu,
    neg_one_mul, one_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  field_simp

private lemma sinc_expand (c : ℝ) (z : ℂ) (x : ℝ) :
    4 * (gauss z x * (Real.sinc (c * x) : ℂ) ^ 2) =
      ∫ p, gauss (shift c p z) x ∂boxMeasure := by
  have h : 4 * (gauss z x * (Real.sinc (c * x) : ℂ) ^ 2) =
      gauss z x * ((2 * (Real.sinc (c * x) : ℂ)) * conj (2 * (Real.sinc (c * x) : ℂ))) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal]
    ring
  rw [h, ← sinc_wave, ← integral_conj, ← integral_prod_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp only [gauss, shift, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma sinc_integral (c : ℝ) (z : ℂ) :
    4 * (∫ x, gauss z x * (Real.sinc (c * x) : ℂ) ^ 2) =
      ∫ p, (∫ x, gauss (shift c p z) x) ∂boxMeasure := by
  rw [← integral_const_mul]
  simp_rw [sinc_expand]
  rw [integral_integral_swap]
  have hi := (integrable_cexp_quadratic' (by norm_num : (-1 : ℂ).re < 0) z 0).comp_fst boxMeasure
  refine hi.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : ℝ × ℝ × ℝ => gauss (shift c p.2 z) p.1)
    unfold gauss shift
    fun_prop
  filter_upwards with p
  simp only [Function.uncurry, gauss_norm]
  exact le_rfl

private lemma lap_smooth (a c : ℝ) (z : ℂ) :
    lap (smooth a c) z =
      ∫ p, amp p * (∫ x, gauss (shift a p z) x * (Real.sinc (c * x) : ℂ) ^ 2) ∂boxMeasure := by
  have h (x : ℝ) : Complex.exp (z * x) * (smooth a c x : ℂ) =
      ∫ p, amp p * (gauss (shift a p z) x * (Real.sinc (c * x) : ℂ) ^ 2) ∂boxMeasure := by
    unfold smooth
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc, expand_raw, ← integral_mul_const]
    simp_rw [mul_assoc]
  unfold lap
  simp_rw [h, ← integral_const_mul]
  rw [integral_integral_swap]
  have hi := (integrable_cexp_quadratic' (by norm_num : (-1 : ℂ).re < 0) z 0).comp_fst boxMeasure
  refine hi.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : ℝ × ℝ × ℝ =>
      amp p.2 * (gauss (shift a p.2 z) p.1 * (Real.sinc (c * p.1) : ℂ) ^ 2))
    unfold amp gauss shift
    fun_prop
  filter_upwards with p
  simp only [Function.uncurry, norm_mul, gauss_norm, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) (amp_le _)).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))

private lemma volume_box : boxMeasure.real univ = 4 := by
  unfold boxMeasure Measure.real band
  rw [Measure.prod_restrict, Measure.restrict_apply_univ, Measure.prod_prod]
  norm_num [Real.volume_Ioc]

private lemma keep_shift {a : ℝ} (ha : 0 ≤ a) (z : ℂ) {w : ℝ} (hi : w + 2 * a ≤ |z.im|) :
    ∀ᵐ p ∂boxMeasure, w ≤ |(shift a p z).im| := by
  unfold boxMeasure
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  simp only [shift, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
  have hd : |p.1 - p.2| ≤ 2 := by
    have h1' : -1 < p.1 ∧ p.1 ≤ 1 := hp.1
    have h2' : -1 < p.2 ∧ p.2 ≤ 1 := hp.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht := mul_le_mul_of_nonneg_left hd ha
  have hh := abs_sub (z.im + a * (p.1 - p.2)) (a * (p.1 - p.2))
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg ha] at hh
  linarith

private lemma sinc_bound {c : ℝ} (hc : 0 ≤ c) (z : ℂ) (hz : |z.re| ≤ 2)
    (w : ℝ) (hw : 0 ≤ w) (hi : w = 0 ∨ w + 2 * c ≤ |z.im|) :
    ‖∫ x, gauss z x * (Real.sinc (c * x) : ℂ) ^ 2‖ ≤ scaleK * Real.exp (1 - w ^ 2 / 4) := by
  have h : ∀ᵐ p ∂boxMeasure, ‖∫ x, gauss (shift c p z) x‖ ≤ scaleK * Real.exp (1 - w ^ 2 / 4) := by
    have h' : ∀ᵐ p ∂boxMeasure, w ≤ |(shift c p z).im| := by
      rcases hi with rfl | hi
      · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
      exact keep_shift hc z hi
    filter_upwards [h'] with p hp
    exact g_bound _ (by simpa [shift]) w hw hp
  have hh := norm_integral_le_of_norm_le_const h
  rw [volume_box, ← sinc_integral, norm_mul, Complex.norm_ofNat] at hh
  linarith

private lemma spread_bound {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (z : ℂ) (hz : |z.re| ≤ 2)
    (w : ℝ) (hw : 0 ≤ w) (hi : w = 0 ∨ w + 2 * (a + c) ≤ |z.im|) :
    ‖lap (smooth a c) z‖ ≤ B / Real.exp (w ^ 2 / 4) := by
  have h : ∀ᵐ p ∂boxMeasure, ‖amp p *
      (∫ x, gauss (shift a p z) x * (Real.sinc (c * x) : ℂ) ^ 2)‖ ≤
      scaleK * Real.exp (1 - w ^ 2 / 4) := by
    have h' : ∀ᵐ p ∂boxMeasure, w = 0 ∨ w + 2 * c ≤ |(shift a p z).im| := by
      rcases hi with h0 | hi
      · exact Filter.Eventually.of_forall fun _ => .inl h0
      exact (keep_shift ha z (w := w + 2 * c) (by linarith)).mono fun _ hp => .inr hp
    filter_upwards [h'] with p hp
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (amp_le p)).trans
      (sinc_bound hc _ (by simpa [shift]) w hw hp)
  have hh := norm_integral_le_of_norm_le_const h
  rw [lap_smooth]
  rw [volume_box, Real.exp_sub] at hh
  unfold B
  convert hh using 1
  ring

private lemma absorb6 {L w T y : ℝ} (hL : 1 ≤ L) (ht : 2 ≤ T)
    (hlarge : L ^ 5 ≤ T) (htw : T ≤ w * L) (hyw : |y| ≤ 2 * w * L) :
    T ^ 6 * (1 + y ^ 2) ≤ 614400 * Real.exp (w ^ 2 / 4) := by
  have hLp : 0 < L := by linarith
  have hwL : 1 ≤ w * L := by linarith
  have hw_pos : 0 < w := by
    by_contra h
    push Not at h
    nlinarith
  have hw4 : L ^ 4 ≤ w := by
    apply (mul_le_mul_iff_left₀ hLp).mp
    rw [← pow_succ]
    exact hlarge.trans htw
  have hy := pow_le_pow_left₀ (abs_nonneg _) hyw 2
  rw [sq_abs] at hy
  have hu : 1 ≤ (w * L) ^ 2 := one_le_pow₀ hwL
  have h1y : 1 + y ^ 2 ≤ 5 * (w * L) ^ 2 := by
    have h4 : (2 * w * L) ^ 2 = 4 * (w * L) ^ 2 := by ring
    linarith
  have he := Real.pow_div_factorial_le_exp (w ^ 2 / 4) (by positivity) 5
  norm_num [Nat.factorial] at he
  calc
    T ^ 6 * (1 + y ^ 2) ≤ (w * L) ^ 6 * (5 * (w * L) ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) htw 6) h1y (by positivity) (by positivity)
    _ = 5 * w ^ 8 * (L ^ 4) ^ 2 := by ring
    _ ≤ 5 * w ^ 8 * w ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw4 2) (by positivity)
    _ = 614400 * ((w ^ 2 / 4) ^ 5 / 120) := by ring
    _ ≤ 614400 * Real.exp (w ^ 2 / 4) := mul_le_mul_of_nonneg_left he (by positivity)

lemma large_log5 : ∀ᶠ T : ℝ in atTop, 1000 ≤ Real.log T ∧ Real.log T ^ 5 ≤ T := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1000 : ℝ))] with T hT hL
  change 1000 ≤ Real.log T at hL
  have hl : 0 < Real.log T := by linarith
  have he := Real.pow_div_factorial_le_exp (Real.log T) hl.le 6
  rw [Real.exp_log hT] at he
  norm_num [Nat.factorial] at he
  refine ⟨hL, le_trans ?_ he⟩
  have h5 : 0 ≤ Real.log T ^ 5 := by positivity
  have hm := mul_le_mul_of_nonneg_right hL h5
  rw [show Real.log T * Real.log T ^ 5 = Real.log T ^ 6 by ring] at hm
  linarith

theorem smspread_unif : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ b e : ℝ, 0 < b → 0 < e → 2 * b + 2 * e + 1 / Real.log T ≤ StableZ.rho T →
    ∀ z : ℂ, |z.re| ≤ 2 →
    ‖lap (smooth (b * T) (e * T)) z‖ ≤ C ∧
    (StableZ.rho T * T ≤ |z.im| → ‖lap (smooth (b * T) (e * T)) z‖ ≤ C / T ^ 6 / (1 + z.im ^ 2)) := by
  have hB : 0 ≤ B := by unfold B scaleK; positivity
  refine ⟨1 + B + B * 614400, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), large_log5] with T hT hlogT
  obtain ⟨hL, hlarge⟩ := hlogT
  have hlog : 0 < Real.log T := by linarith
  have ht : 0 < T := by linarith
  intro b e hb he hgap z hz
  have ha : 0 ≤ b * T := by positivity
  have hc : 0 ≤ e * T := by positivity
  constructor
  · have h := spread_bound ha hc z hz 0 le_rfl (.inl rfl)
    norm_num at h
    exact h.trans (by linarith [show 0 ≤ B * 614400 by positivity])
  intro hi
  let w := |z.im| - 2 * ((b + e) * T)
  have hρ_le : StableZ.rho T ≤ 1 := sub_le_self 1 (by positivity)
  have hbe_lt : 2 * b + 2 * e ≤ 1 := by
    have h1 : 0 ≤ 1 / Real.log T := by positivity
    linarith
  have hw_lo : T / Real.log T ≤ w := by
    have h1 : 1 / Real.log T ≤ StableZ.rho T - (2 * b + 2 * e) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    have h3 : (1 / Real.log T) * T = T / Real.log T := by ring
    have h4 : (StableZ.rho T - (2 * b + 2 * e)) * T =
        StableZ.rho T * T - 2 * ((b + e) * T) := by ring
    unfold w
    linarith
  have htw : T ≤ w * Real.log T := (div_le_iff₀ hlog).mp hw_lo
  have hw_nn : 0 ≤ w := le_trans (by positivity) hw_lo
  have hyw : |z.im| ≤ 2 * w * Real.log T := by
    have h1 : |z.im| = w + (2 * b + 2 * e) * T := by unfold w; ring
    have h2 : (2 * b + 2 * e) * T ≤ T := mul_le_of_le_one_left ht.le hbe_lt
    have h3 : w ≤ w * Real.log T := le_mul_of_one_le_right hw_nn (by linarith)
    linarith
  have hs := spread_bound ha hc z hz w hw_nn (.inr (by unfold w; linarith))
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_assoc,
    mul_comm (1 + z.im ^ 2)]
  calc
    ‖lap (smooth (b * T) (e * T)) z‖ * (T ^ 6 * (1 + z.im ^ 2))
        ≤ B / Real.exp (w ^ 2 / 4) * (614400 * Real.exp (w ^ 2 / 4)) :=
      mul_le_mul hs (absorb6 (by linarith) hT hlarge htw hyw) (by positivity) (by positivity)
    _ = B * 614400 := by field_simp
    _ ≤ 1 + B + B * 614400 := by linarith

end Zn03Spread

namespace Zn03Upper
open MeasureTheory ZE Filter QuartZ
open scoped Real

private lemma b_budget {b ε : ℝ} (hb : 2 / 5 ≤ b) (he : 0 < ε) (he1 : ε ≤ 1)
    (hb' : b = (1 - ε / 100) / 2) (hp : π ^ 2 ≤ 16) :
    π ^ 2 / (32 * b ^ 2) + ε / 100 ≤ (π ^ 2 / 8 + ε / 2) * (1 - ε / 50) := by
  have hsq : 4 / 25 ≤ b ^ 2 := by nlinarith
  have hdef : 1 - 4 * b ^ 2 ≤ ε / 50 := by rw [hb']; nlinarith [sq_nonneg ε]
  have aux : π ^ 2 / (32 * b ^ 2) ≤ π ^ 2 / 8 + ε / 8 := by
    rw [div_le_iff₀ (by linarith : 0 < 32 * b ^ 2)]
    linarith only [mul_le_mul_of_nonneg_left hdef (sq_nonneg π),
      mul_le_mul_of_nonneg_right hp he.le, mul_le_mul_of_nonneg_left hsq he.le, he]
  linarith only [aux, mul_le_mul_of_nonneg_right hp he.le,
    mul_le_mul_of_nonneg_left he1 he.le, he]

private lemma d_budget {b d ε : ℝ} (hb : 2 / 5 ≤ b) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : d = ε / 500) (hp : π ^ 2 ≤ 16) :
    π ^ 2 * d ^ 2 / b ^ 2 ≤ ε / 100 := by
  have hsq : 4 / 25 ≤ b ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith : 0 < b ^ 2), hd]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ε),
    mul_le_mul_of_nonneg_left he1 he.le, mul_le_mul_of_nonneg_left hsq he.le, he]

private lemma sizes_unif (M K₀ H : ℝ) (hM : 0 < M) (hK : 0 < K₀) (hH : 0 < H) :
    ∀ᶠ T : ℝ in atTop,
    ∀ ε : ℝ, 1000 / Real.log T ≤ ε → ε ≤ 1 →
    let b := (1 - ε / 100) / 2
    let d := ε / 500
    0 < b ∧ 0 < d ∧ 2 * b + 2 * d + 1 / Real.log T ≤ StableZ.rho T ∧
    ∀ m : ℝ, (1 - π ^ 2 / (4 * (b * T) ^ 2) - π ^ 2 * (d * T) ^ 2 / (b * T) ^ 2) * (M / (b * T)) ≤ m →
      0 < m ∧
      (∀ y : ℝ, y * m ≤ (π ^ 2 / (32 * (b * T) ^ 2)) * (M / (b * T)) + H / T ^ 6 →
        T ^ 2 * y ≤ π ^ 2 / 8 + ε / 2) ∧
      (∀ z : ℝ, z * m ≤ K₀ / ((b * T) ^ 4 * (d * T)) + H / T ^ 6 →
        ε * (T ^ 4 * z) ≤ 10 ^ 6 * (K₀ + 1) / M) := by
  filter_upwards [eventually_ge_atTop (10 : ℝ), eventually_ge_atTop H,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (H / (10 * M))),
    Zn03Spread.large_log5] with T hT hTH hHM hlog5
  obtain ⟨hL, hL5⟩ := hlog5
  change H / (10 * M) ≤ Real.log T at hHM
  have ht : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := by linarith
  have hlog_le_T : Real.log T ≤ T := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  have hlog_le_sq : Real.log T ^ 2 ≤ T := by
    have h1 : Real.log T ^ 2 ≤ Real.log T ^ 5 := by
      have h3 : 1 ≤ Real.log T ^ 3 := one_le_pow₀ (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.log T ^ 2 by positivity)
      linarith [show Real.log T ^ 2 * Real.log T ^ 3 = Real.log T ^ 5 by ring]
    linarith
  have hH_log : H * Real.log T ≤ 10 * M * T := by
    have h1 : H ≤ 10 * M * Real.log T := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * M)).mp hHM
      linarith
    have h2 : H * Real.log T ≤ 10 * M * Real.log T ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      linarith [show 10 * M * Real.log T * Real.log T = 10 * M * Real.log T ^ 2 by ring]
    have h3 := mul_le_mul_of_nonneg_left hlog_le_sq (show 0 ≤ 10 * M by positivity)
    linarith
  intro ε hε_lo hε1
  let b := (1 - ε / 100) / 2
  let d := ε / 500
  have he : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hb : 2 / 5 ≤ b := by unfold b; linarith
  have hb1 : b ≤ 1 := by unfold b; linarith
  have hb0 : 0 < b := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hgap : 2 * b + 2 * d + 1 / Real.log T ≤ StableZ.rho T := by
    unfold b d StableZ.rho
    have h1 : 2 / Real.log T ≤ 3 * ε / 500 := by
      have h3 : (3 / 500) * (1000 / Real.log T) = 6 * (1 / Real.log T) := by ring
      have h4 : 0 ≤ 1 / Real.log T := by positivity
      linarith [show 2 / Real.log T = 2 * (1 / Real.log T) by ring]
    linarith [show 2 / Real.log T = 2 * (1 / Real.log T) by ring]
  refine ⟨hb0, hd, hgap, ?_⟩
  have herr : H / T ≤ M * (ε / 100) := by
    have h1 : 10 / Real.log T ≤ ε / 100 := by
      linarith [show 10 / Real.log T = (1000 / Real.log T) / 100 by ring]
    have h2 : H / T ≤ 10 * M / Real.log T := by
      rw [div_le_div_iff₀ ht hlog_pos]
      exact hH_log
    have h3 : 10 * M / Real.log T = M * (10 / Real.log T) := by ring
    have h4 := mul_le_mul_of_nonneg_left h1 hM.le
    linarith
  have hp : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hfirst : π ^ 2 / (4 * (b * T) ^ 2) ≤ ε / 100 := by
    have hsq : 4 / 25 ≤ b ^ 2 := by nlinarith
    have h25 : π ^ 2 / (4 * (b * T) ^ 2) ≤ 25 / T ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 16 * T ^ 2 ≤ 25 * (4 * (4 / 25) * T ^ 2) := by ring_nf; linarith
      have h2 : 4 * (4 / 25) * T ^ 2 ≤ 4 * (b * T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 4 * T ^ 2 by positivity)
        linarith
      nlinarith
    have hT2 : 25 / T ^ 2 ≤ 10 / Real.log T := by
      rw [div_le_div_iff₀ (by positivity) hlog_pos]
      nlinarith
    linarith [show 10 / Real.log T = (1000 / Real.log T) / 100 by ring]
  have hsecond : π ^ 2 * (d * T) ^ 2 / (b * T) ^ 2 ≤ ε / 100 := by
    rw [show π ^ 2 * (d * T) ^ 2 / (b * T) ^ 2 = π ^ 2 * d ^ 2 / b ^ 2 by field_simp]
    exact d_budget hb he hε1 rfl hp
  intro m hm
  have hl : (1 - ε / 50) * M ≤ m * (b * T) := by
    rw [← div_le_iff₀ (by positivity : 0 < b * T), mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hfirst, hsecond])
      (show 0 ≤ M / (b * T) by positivity)) hm
  have hl' : M / 2 ≤ m * (b * T) := by
    linarith only [hl, mul_le_mul_of_nonneg_right hε1 hM.le, hM]
  have hm' : 0 < m * (b * T) := by linarith
  refine ⟨pos_of_mul_pos_left hm' (by positivity), ?_, ?_⟩
  · intro y hy
    apply le_of_mul_le_mul_right _ hm'
    have hbt : b / T ^ 2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    calc
      T ^ 2 * y * (m * (b * T)) = (y * m) * (T ^ 2 * (b * T)) := by ring
      _ ≤ (π ^ 2 / (32 * (b * T) ^ 2) * (M / (b * T)) + H / T ^ 6) * (T ^ 2 * (b * T)) :=
        mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ T ^ 2 * (b * T))
      _ = π ^ 2 / (32 * b ^ 2) * M + (H / T) * (b / T ^ 2) := by field_simp
      _ ≤ (π ^ 2 / (32 * b ^ 2) + ε / 100) * M := by
        linarith only [(mul_le_of_le_one_right (by positivity : 0 ≤ H / T) hbt).trans herr]
      _ ≤ ((π ^ 2 / 8 + ε / 2) * (1 - ε / 50)) * M :=
        mul_le_mul_of_nonneg_right (b_budget hb he hε1 rfl hp) hM.le
      _ ≤ (π ^ 2 / 8 + ε / 2) * (m * (b * T)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
  · intro z hz
    apply le_of_mul_le_mul_right _ hm'
    have hcube : (2 / 5 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
    have hk : 500 * K₀ / b ^ 3 ≤ 10000 * K₀ := by
      rw [div_le_iff₀ (by positivity : 0 < b ^ 3)]
      linarith only [mul_le_mul_of_nonneg_right hcube hK.le, hK]
    have htail : ε * b * (H / T) ≤ 1 := by
      have hh : H / T ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ ε * b) hh).trans
        ((mul_le_of_le_one_right he.le hb1).trans hε1)
    calc
      ε * (T ^ 4 * z) * (m * (b * T)) = (z * m) * (ε * T ^ 4 * (b * T)) := by ring
      _ ≤ (K₀ / ((b * T) ^ 4 * (d * T)) + H / T ^ 6) * (ε * T ^ 4 * (b * T)) :=
        mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ ε * T ^ 4 * (b * T))
      _ = 500 * K₀ / b ^ 3 + ε * b * (H / T) := by unfold d; field_simp
      _ ≤ 10 ^ 6 * (K₀ + 1) / M * (M / 2) := by
        rw [show 10 ^ 6 * (K₀ + 1) / M * (M / 2) = 10 ^ 6 * (K₀ + 1) / 2 by field_simp]
        linarith only [hk, htail, hK]
      _ ≤ 10 ^ 6 * (K₀ + 1) / M * (m * (b * T)) := mul_le_mul_of_nonneg_left hl' (by positivity)

theorem upper_unif : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ ε : ℝ, 1000 / Real.log T ≤ ε → ε ≤ 1 →
    ∃ k : ℝ → ℝ, Tail T k ∧ Y T k ≤ π ^ 2 / 8 + ε / 2 ∧ ε * (T ^ 4 * m4 k) ≤ C := by
  obtain ⟨K₀, hK₀, hs⟩ := smscale
  obtain ⟨_, _, _, _, _, _, hM, _⟩ := mode
  obtain ⟨A, hA, ha⟩ := Zn03Spread.smspread_unif
  obtain ⟨D, hD, hg⟩ := Zn03Repair.repair6 A hA
  obtain ⟨H, hH, hk⟩ := lift D hD
  refine ⟨10 ^ 6 * (K₀ + 1) / (∫ x, K x), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), ha, hg,
    sizes_unif (∫ x, K x) K₀ H hM hK₀ hH] with T hT haT hgT hsz
  have hT0 : 0 < T := by linarith
  intro ε hε_lo hε1
  obtain ⟨hb0, hd0, hgap, hmain⟩ := hsz ε hε_lo hε1
  let b := (1 - ε / 100) / 2
  let d := ε / 500
  obtain ⟨hf, he, hp, hm, hy, hz⟩ := hs (b * T) (d * T) (by positivity) (by positivity)
  obtain ⟨hm0, h₁, h₂⟩ := hmain _ hm
  obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ := hgT _ hf he (haT b d hb0 hd0 hgap)
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := hk T hT _ g hf he hp hm0 hg₁ hg₂ hg₃ hg₄
  exact ⟨k, hk₁, h₁ _ (hk₂.trans (by gcongr)), h₂ _ (hk₃.trans (by gcongr))⟩

end Zn03Upper

namespace Zn03Grid
open MeasureTheory ZE Finset Filter QuartZ
open scoped Real

private def node (L j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * (π / L)

private lemma node_orth {L k : ℕ} (hk : 0 < k) (h : k < L) :
    ∑ j ∈ range L, Real.cos ((k : ℝ) * node L j) = 0 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast hk.trans h
  let t : ℝ := (k : ℝ) * (π / L)
  have ht : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold t
      positivity
    · unfold t
      rw [← mul_div_assoc, div_lt_iff₀ hL, mul_comm π]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos
  apply mul_left_cancel₀ (show 2 * Real.sin t ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  let f := fun j : ℕ => Real.sin (2 * (j : ℝ) * t)
  calc
    _ = ∑ j ∈ range L, (f (j + 1) - f j) := by
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [Real.sin_sub_sin]
      unfold node t
      push_cast
      ring_nf
    _ = 0 := by
      rw [sum_range_sub]
      unfold f t
      rw [show 2 * (L : ℝ) * (k * (π / L)) = ((2 * k : ℕ) : ℝ) * π by
        push_cast
        field_simp]
      rw [Real.sin_nat_mul_pi]
      simp

private def wt (L j : ℕ) : ℝ := Real.cos (π / L) - Real.cos (node L j)

private lemma wt_pos {L j : ℕ} (hL : 4 ≤ L) (hj : j ∈ range L) : 0 ≤ wt L j := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : (j : ℝ) + 1 ≤ L := by exact_mod_cast (mem_range.mp hj)
  have hπ : 0 ≤ π / (L : ℝ) := by positivity
  unfold wt
  apply sub_nonneg.mpr
  by_cases h : node L j ≤ π
  · apply Real.cos_le_cos_of_nonneg_of_le_pi hπ h
    unfold node
    exact le_mul_of_one_le_left hπ (by simp)
  · rw [← Real.cos_two_pi_sub (node L j)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi hπ (by linarith)
    unfold node
    have he : (L : ℝ) * (π / L) = π := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh hπ]

private def coeff (L k : ℕ) : ℝ :=
  ∑ j ∈ range L, wt L j * Real.cos ((k : ℝ) * node L j)

private lemma wt_sum {L : ℕ} (hL : 4 ≤ L) :
    ∑ j ∈ range L, wt L j = (L : ℝ) * Real.cos (π / L) := by
  have he := node_orth (k := 1) (L := L) (by decide) (by omega)
  simp only [Nat.cast_one, one_mul] at he
  simp [wt, sum_sub_distrib, he]

private lemma coeff_low {L k : ℕ} (hk : k + 2 < L) :
    2 * coeff L (k + 1) = - ∑ j ∈ range L, Real.cos ((k : ℝ) * node L j) := by
  unfold coeff
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range L, (2 * Real.cos (π / L) * Real.cos (((k + 1 : ℕ) : ℝ) * node L j) -
        Real.cos (((k + 2 : ℕ) : ℝ) * node L j) - Real.cos ((k : ℝ) * node L j)) := by
      refine sum_congr rfl fun j _ => ?_
      unfold wt
      push_cast
      have H := Real.cos_add_cos ((k + 2 : ℝ) * node L j) ((k : ℝ) * node L j)
      rw [show ((k + 2 : ℝ) * node L j + k * node L j) / 2 = (k + 1 : ℝ) * node L j by ring,
        show ((k + 2 : ℝ) * node L j - k * node L j) / 2 = node L j by ring] at H
      linarith
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, node_orth (Nat.succ_pos k) (by omega),
        node_orth (by omega) hk]
      ring

private lemma fejer_aux (x : ℝ) (M : ℕ) :
    (∑ j ∈ range (M + 1), Real.cos ((j : ℝ) * x)) ^ 2 +
    (∑ j ∈ range (M + 1), Real.sin ((j : ℝ) * x)) ^ 2 =
    (M : ℝ) + 1 + 2 * ∑ k ∈ range M,
      ((M : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have cross :
        (∑ j ∈ range (M + 1), Real.cos ((j : ℝ) * x)) * Real.cos (((M + 1 : ℕ) : ℝ) * x) +
        (∑ j ∈ range (M + 1), Real.sin ((j : ℝ) * x)) * Real.sin (((M + 1 : ℕ) : ℝ) * x) =
        ∑ k ∈ range (M + 1), Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib,
        ← sum_range_reflect (fun k => Real.cos (((k + 1 : ℕ) : ℝ) * x)) (M + 1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_comm, mul_comm (Real.sin _), ← Real.cos_sub]
      have h : j ≤ M := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_add, Nat.cast_sub h]
      congr 1
      ring
    have weights :
        (∑ k ∈ range (M + 1), (((M + 1 : ℕ) : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
        (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) +
        ∑ k ∈ range (M + 1), Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
      rw [sum_range_succ, sum_range_succ (fun k => Real.cos (((k + 1 : ℕ) : ℝ) * x))]
      have hcomb : (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) +
          (∑ k ∈ range M, Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
          ∑ k ∈ range M, (((M + 1 : ℕ) : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        push_cast
        ring
      have hlast : (((M + 1 : ℕ) : ℝ) - (M : ℝ)) * Real.cos (((M + 1 : ℕ) : ℝ) * x) =
          Real.cos (((M + 1 : ℕ) : ℝ) * x) := by
        push_cast
        ring
      linarith
    rw [weights, sum_range_succ (fun j => Real.cos ((j : ℝ) * x)) (M + 1),
      sum_range_succ (fun j => Real.sin ((j : ℝ) * x)) (M + 1)]
    have hh := Real.cos_sq_add_sin_sq (((M + 1 : ℕ) : ℝ) * x)
    rw [Nat.cast_succ] at cross hh ⊢
    linarith

private lemma fejer_pair (x θ : ℝ) (M : ℕ) :
    0 ≤ (M : ℝ) + 1 + ∑ k ∈ range M, 2 * ((M : ℝ) - k) *
      Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
  have aux (t : ℝ) :
      0 ≤ (M : ℝ) + 1 + 2 * ∑ k ∈ range M,
        ((M : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
    rw [← fejer_aux t M]
    have h1 : 0 ≤ (∑ j ∈ range (M + 1), Real.cos ((j : ℝ) * t)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (∑ j ∈ range (M + 1), Real.sin ((j : ℝ) * t)) ^ 2 := sq_nonneg _
    linarith
  have he :
      (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * (x + θ))) +
      (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k + 1 : ℕ) : ℝ) * (x - θ))) =
      ∑ k ∈ range M, 2 * ((M : ℝ) - k) *
        Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [← he]
  linarith [aux (x + θ), aux (x - θ)]

private def amp (L M n : ℕ) : ℝ := 2 * coeff L n * ((M : ℝ) + 1 - n)

private lemma average {L : ℕ} (hL : 4 ≤ L) (M : ℕ) (θ : ℝ) :
    0 ≤ ((M : ℝ) + 1) * ((L : ℝ) * Real.cos (π / L)) +
      ∑ k ∈ range M, amp L M (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
  have hp := sum_nonneg (s := range L) (fun j hj =>
    mul_nonneg (wt_pos hL hj) (fejer_pair (node L j) θ M))
  simp only [mul_add _ ((M : ℝ) + 1), mul_sum, sum_add_distrib] at hp
  rw [← sum_mul, wt_sum hL, sum_comm, mul_comm (_ * Real.cos _)] at hp
  convert hp using 2
  refine sum_congr rfl fun k _ => ?_
  unfold amp coeff
  rw [mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma drop_low {L M : ℕ} (hL : 4 ≤ L) (hM : L ≤ M) (θ : ℝ) :
    (∑ k ∈ range M, amp L M (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
    -(L : ℝ) * M * Real.cos θ +
      ∑ n ∈ Icc (L - 1) M, amp L M n * Real.cos ((n : ℝ) * θ) := by
  let f := fun n : ℕ => amp L M n * Real.cos ((n : ℝ) * θ)
  change (∑ k ∈ range M, f (k + 1)) = _ + ∑ n ∈ Icc (L - 1) M, f n
  rw [← sum_range_add_sum_Ico (fun k => f (k + 1)) (show L - 2 ≤ M by omega),
    sum_Ico_add' f, show L - 2 + 1 = L - 1 by omega,
    show Ico (L - 1) (M + 1) = Icc (L - 1) M by ext; simp]
  congr 1
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · unfold f amp
    rw [coeff_low (by omega)]
    simp
  · intro k hk hne
    have hk' := mem_range.mp hk
    unfold f amp
    rw [coeff_low (by omega), node_orth (by omega) (by omega)]
    ring

private lemma coeff_bound {L : ℕ} (hL : 4 ≤ L) (k : ℕ) : |coeff L k| ≤ L := by
  unfold coeff
  calc
    _ ≤ ∑ j ∈ range L, |wt L j * Real.cos ((k : ℝ) * node L j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range L, wt L j := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_of_nonneg (wt_pos hL hj)]
      exact mul_le_of_le_one_right (wt_pos hL hj) (Real.abs_cos_le_one _)
    _ ≤ (L : ℝ) := by
      rw [wt_sum hL]
      exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)

private lemma grid_quant {L M : ℕ} (hL : 4 ≤ L) (hM : L ≤ M) :
    ∃ a : ℕ → ℝ, (∀ n ∈ Icc (L - 1) M, |a n| ≤ 6) ∧
    ∀ θ : ℝ, Real.cos θ ≤
      Real.cos (π / (L : ℝ)) + 1 / (M : ℝ) + ∑ k ∈ Icc (L - 1) M, a k * Real.cos ((k : ℝ) * θ) := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  refine ⟨fun n => amp L M n / ((L : ℝ) * M), ?_, fun θ => ?_⟩
  · intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hk2 : (k : ℝ) ≤ M := by exact_mod_cast hhi
    unfold amp
    rw [abs_div, abs_of_pos (mul_pos hLp hMp), div_le_iff₀ (mul_pos hLp hMp),
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (show (0 : ℝ) ≤ M + 1 - k by linarith)]
    have h := mul_le_mul (coeff_bound hL k) (show (M : ℝ) + 1 - k ≤ M by linarith)
      (by linarith) hLp.le
    linarith only [h, mul_pos hLp hMp]
  have h := average hL M θ
  rw [drop_low hL hM] at h
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  apply le_of_mul_le_mul_right _ (mul_pos hLp hMp)
  rw [add_mul, div_mul_cancel₀ _ (mul_pos hLp hMp).ne']
  have hcos : Real.cos (π / L) * (L : ℝ) ≤ (L : ℝ) :=
    mul_le_of_le_one_left hLp.le (Real.cos_le_one _)
  have h1M : 1 / (M : ℝ) * ((L : ℝ) * M) = (L : ℝ) := by field_simp
  linarith

private lemma grid_integral {f : ℝ → ℝ} (hf : prob f) (t c : ℝ)
    (s : Finset ℕ) (a : ℕ → ℝ)
    (h : ∀ θ : ℝ, Real.cos θ ≤ c + ∑ k ∈ s, a k * Real.cos ((k : ℝ) * θ)) :
    cf f t ≤ c + ∑ k ∈ s, a k * cf f (k * t) := by
  let g := fun (k : ℕ) (x : ℝ) => a k * (Real.cos ((k * t) * x) * f x)
  have hg : ∀ k ∈ s, Integrable (g k) := fun k _ => (cfInt hf (k * t)).const_mul (a k)
  have hsum := integrable_finsetSum s hg
  have hc : Integrable (fun x => c * f x) := hf.2.1.const_mul c
  calc
    cf f t ≤ ∫ x, (c * f x + ∑ k ∈ s, g k x) := by
      apply integral_mono (cfInt hf t) (hc.add hsum)
      intro x
      change Real.cos (t * x) * f x ≤ c * f x + ∑ k ∈ s, g k x
      apply (mul_le_mul_of_nonneg_right (h (t * x)) (hf.1 x)).trans
      rw [add_mul, sum_mul]
      simp only [g, mul_assoc]
      exact le_rfl
    _ = _ := by
      rw [integral_add hc hsum, integral_const_mul, hf.2.2, mul_one, integral_finsetSum s hg]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      unfold g cf
      rw [integral_const_mul]

private lemma cos_budget (n : ℝ) (hn : 0 < n) :
    π ^ 2 / (2 * n ^ 2) - 12 / n ^ 4 ≤ 1 - Real.cos (π / n) := by
  let u := π / (2 * n)
  have hu : 0 ≤ u := by unfold u; positivity
  have hsin : u ^ 2 - u ^ 4 / 3 ≤ Real.sin u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (Real.sin_ge_sub_cube hu) hu,
      sq_nonneg (Real.sin u - u)]
  have hp : π ^ 4 ≤ 256 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 4
    norm_num at h
    exact h
  rw [show π / n = 2 * u by unfold u; ring, Real.cos_two_mul_eq_one_sub]
  refine le_trans (b := 2 * (u ^ 2 - u ^ 4 / 3)) ?_ (by linarith)
  unfold u
  field_simp
  linarith

private lemma budget (n y : ℝ) (hn : 100 ≤ n) (hy : y ≤ π ^ 2 / 8 + 1 / (4 * n)) :
    4 * y / (n + 1) ^ 2 + 2 / n ^ 3 ≤ π ^ 2 / (2 * n ^ 2) := by
  have hnp : 0 < n := by linarith
  have hp : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  refine le_trans (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg (n + 1))) (2 / n ^ 3)) ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg n),
    mul_le_mul_of_nonneg_right hp hnp.le]

private lemma forced (n y m : ℝ) (hn : 100 ≤ n)
    (hy : y ≤ π ^ 2 / 8 + 1 / (4 * n))
    (h : 1 - 4 * y / (n + 1) ^ 2 ≤ Real.cos (π / n) + 1 / (2 * n ^ 3) + 256 * m / n ^ 4) :
    n ≤ 256 * m := by
  have hnp : 0 < n := by linarith
  have hh : 1 / n ^ 3 ≤ 256 * m / n ^ 4 := by
    have he : 12 / n ^ 4 + 1 / (2 * n ^ 3) ≤ 1 / n ^ 3 := by field_simp; linarith
    linarith [cos_budget n hnp, budget n y hn hy, show 2 / n ^ 3 = 2 * (1 / n ^ 3) by ring]
  field_simp at hh
  exact hh

theorem lower_unif : ∀ᶠ T : ℝ in atTop,
    ∀ y ∈ QuartZ.levels T, π ^ 2 / 8 - 10 / Real.log T ≤ y := by
  have hpi1 : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    StableZ.high (π ^ 2) hpi1] with T hT hlog hhigh
  change 100 ≤ Real.log T at hlog
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := by linarith
  rintro _ ⟨f, hf, rfl⟩
  by_cases hY : QuartZ.Y T f ≤ π ^ 2
  · let L := ⌊Real.log T⌋₊
    have hL100 : 100 ≤ L := Nat.le_floor (by exact_mod_cast hlog)
    have hL_le : (L : ℝ) ≤ Real.log T := Nat.floor_le hlog_pos.le
    have hL_gt : Real.log T < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLr : (100 : ℝ) ≤ L := by exact_mod_cast hL100
    have hLp : (0 : ℝ) < L := by linarith
    have hLm1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    let M := L ^ 3
    have hM_ge : L ≤ M := by
      have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
      have h2 := Nat.mul_le_mul_left L h1
      simpa [M, pow_succ, mul_comm] using h2
    obtain ⟨a, ha_bd, hgrid⟩ := grid_quant (show 4 ≤ L by omega) hM_ge
    let t := T / ((L : ℝ) - 1)
    have htp : 0 < t := div_pos hT_pos hLm1
    have hcf_hi : ∀ k ∈ Icc (L - 1) M, |cf f (k * t)| ≤ 1 / (L : ℝ) ^ 16 := by
      intro k hk
      have hk_lo : L - 1 ≤ k := (mem_Icc.mp hk).1
      have hkr : (L : ℝ) - 1 ≤ (k : ℝ) := by
        have h1 : (L - 1 : ℕ) ≤ k := hk_lo
        have h2 : ((L - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at h2
        exact h2
      have hkt : T ≤ (k : ℝ) * t := by
        unfold t
        rw [mul_div_assoc', le_div_iff₀ hLm1]
        nlinarith
      exact hhigh L (by omega) hL_le f hf hY ((k : ℝ) * t) hkt
    have hsum_bd : ∑ k ∈ Icc (L - 1) M, a k * cf f (k * t) ≤ 1 / (L : ℝ) ^ 3 := by
      have hcard : ((Icc (L - 1) M).card : ℝ) ≤ (L : ℝ) ^ 3 := by
        have hc : (Icc (L - 1) M).card ≤ M := by
          rw [Nat.card_Icc]
          omega
        exact_mod_cast hc
      have h1 : ∑ k ∈ Icc (L - 1) M, a k * cf f (k * t) ≤
          ∑ _k ∈ Icc (L - 1) M, (6 / (L : ℝ) ^ 16) := by
        refine sum_le_sum fun k hk => (le_abs_self _).trans ?_
        rw [abs_mul]
        have hm := mul_le_mul (ha_bd k hk) (hcf_hi k hk) (abs_nonneg _) (by norm_num)
        linarith [show 6 * (1 / (L : ℝ) ^ 16) = 6 / (L : ℝ) ^ 16 by ring]
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : ((Icc (L - 1) M).card : ℝ) * (6 / (L : ℝ) ^ 16) ≤ (L : ℝ) ^ 3 * (6 / (L : ℝ) ^ 16) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      have h3 : (L : ℝ) ^ 3 * (6 / (L : ℝ) ^ 16) ≤ 1 / (L : ℝ) ^ 3 := by
        have hL10 : (6 : ℝ) ≤ (L : ℝ) ^ 10 := by
          have h1' : (100 : ℝ) ^ 10 ≤ (L : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hLr 10
          linarith [show (6 : ℝ) ≤ (100 : ℝ) ^ 10 by norm_num]
        rw [show (L : ℝ) ^ 3 * (6 / (L : ℝ) ^ 16) = 6 * (L : ℝ) ^ 3 / (L : ℝ) ^ 16 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have heq : 6 * (L : ℝ) ^ 3 * (L : ℝ) ^ 3 = 6 * (L : ℝ) ^ 6 := by ring
        have heq2 : (L : ℝ) ^ 16 = (L : ℝ) ^ 10 * (L : ℝ) ^ 6 := by ring
        have hm := mul_le_mul_of_nonneg_right hL10 (show 0 ≤ (L : ℝ) ^ 6 by positivity)
        linarith
      linarith
    have hlow_cf : 1 - 4 * QuartZ.Y T f / ((L : ℝ) - 1) ^ 2 ≤ cf f t := by
      have h1 := cfLow hf t
      convert h1 using 1
      unfold t QuartZ.Y
      rw [div_pow]
      ring
    have hup_cf : cf f t ≤ Real.cos (π / (L : ℝ)) + 2 / (L : ℝ) ^ 3 := by
      have hg := grid_integral hf.2.1 t (Real.cos (π / (L : ℝ)) + 1 / (M : ℝ)) (Icc (L - 1) M) a hgrid
      have hM_cast : (M : ℝ) = (L : ℝ) ^ 3 := by unfold M; push_cast; ring
      rw [hM_cast] at hg
      linarith [show 2 / (L : ℝ) ^ 3 = 1 / (L : ℝ) ^ 3 + 1 / (L : ℝ) ^ 3 by ring]
    have hcos := cos_budget (L : ℝ) hLp
    have h12 : 12 / (L : ℝ) ^ 4 ≤ 1 / (L : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have heq : (L : ℝ) ^ 4 = (L : ℝ) * (L : ℝ) ^ 3 := by ring
      nlinarith [show 0 ≤ (L : ℝ) ^ 3 by positivity]
    have hY_main : π ^ 2 / (2 * (L : ℝ) ^ 2) - 3 / (L : ℝ) ^ 3 ≤
        4 * QuartZ.Y T f / ((L : ℝ) - 1) ^ 2 := by
      linarith [show 3 / (L : ℝ) ^ 3 = 2 / (L : ℝ) ^ 3 + 1 / (L : ℝ) ^ 3 by ring]
    have hY_L : π ^ 2 / 8 - 5 / (L : ℝ) ≤ QuartZ.Y T f := by
      have hmul := mul_le_mul_of_nonneg_right hY_main (show 0 ≤ ((L : ℝ) - 1) ^ 2 / 4 by positivity)
      have hR : 4 * QuartZ.Y T f / ((L : ℝ) - 1) ^ 2 * (((L : ℝ) - 1) ^ 2 / 4) = QuartZ.Y T f := by
        field_simp
      rw [hR] at hmul
      have hpi2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
      have halg : (π ^ 2 / (2 * (L : ℝ) ^ 2) - 3 / (L : ℝ) ^ 3) * (((L : ℝ) - 1) ^ 2 / 4) =
          π ^ 2 / 8 - (π ^ 2 * (2 * (L : ℝ) - 1) / (8 * (L : ℝ) ^ 2) +
            3 * ((L : ℝ) - 1) ^ 2 / (4 * (L : ℝ) ^ 3)) := by
        field_simp
        ring
      have hb1 : π ^ 2 * (2 * (L : ℝ) - 1) / (8 * (L : ℝ) ^ 2) ≤ 4 / (L : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hLp]
        nlinarith [show 0 ≤ (L : ℝ) ^ 2 by positivity]
      have hb2 : 3 * ((L : ℝ) - 1) ^ 2 / (4 * (L : ℝ) ^ 3) ≤ 1 / (L : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hLp]
        nlinarith [show 0 ≤ (L : ℝ) ^ 2 by positivity]
      linarith [show 5 / (L : ℝ) = 4 / (L : ℝ) + 1 / (L : ℝ) by ring]
    have hlog_cmp : 5 / (L : ℝ) ≤ 10 / Real.log T := by
      rw [div_le_div_iff₀ hLp hlog_pos]
      linarith
    linarith
  · push Not at hY
    have hpi : 0 ≤ π ^ 2 := sq_nonneg π
    have h0 : 0 ≤ 10 / Real.log T := by positivity
    linarith

theorem sharp_edge_unif : ∀ᶠ T : ℝ in atTop,
    ∀ ε : ℝ, 1 / Real.log T ≤ ε → ε ≤ 1 / 1000 →
    ∀ f : ℝ → ℝ, QuartZ.Tail T f → QuartZ.Y T f ≤ π ^ 2 / 8 + 2 * ε →
    1 / 4096 ≤ ε * (T ^ 4 * QuartZ.m4 f) := by
  have hpi1 : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000 : ℝ)),
    StableZ.high (π ^ 2) hpi1] with T hT hlog hhigh
  change 1000 ≤ Real.log T at hlog
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := by linarith
  intro ε hε_lo hε1 f hf hy
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hsmall : QuartZ.Y T f ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  let L := ⌊1 / (8 * ε)⌋₊
  have he8 : 0 < 8 * ε := by positivity
  have h100_le : (100 : ℝ) ≤ 1 / (8 * ε) := by
    rw [le_div_iff₀ he8]
    linarith
  have hL100 : 100 ≤ L := Nat.le_floor h100_le
  have hLn : (L : ℝ) ≤ 1 / (8 * ε) := Nat.floor_le (by positivity)
  have hLhh : 1 / (8 * ε) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLr : (100 : ℝ) ≤ L := by exact_mod_cast hL100
  have hLp : (0 : ℝ) < L := by linarith
  have hL_log : (L : ℝ) ≤ Real.log T := by
    have h1 : 1 / (8 * ε) ≤ Real.log T / 8 := by
      have h2 : 1 ≤ ε * Real.log T := (div_le_iff₀ hlog_pos).mp hε_lo
      rw [div_le_div_iff₀ he8 (by norm_num)]
      linarith
    linarith
  have hht : ∀ y : ℝ, T ≤ y → |cf f y| ≤ 1 / (L : ℝ) ^ 16 :=
    hhigh L (by omega) hL_log f hf hsmall
  let M := 8 * L ^ 3
  have hM_ge : L ≤ M := by
    have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
    have h2 := Nat.mul_le_mul_left L h1
    have h3 : L ≤ L ^ 3 := by simpa [pow_succ, mul_comm] using h2
    omega
  obtain ⟨a, ha_bd, hgrid⟩ := grid_quant (show 4 ≤ L by omega) hM_ge
  let t := T / ((L : ℝ) + 1)
  have htp : 0 < t := div_pos hT_pos (by positivity)
  have he_t : ((L : ℝ) + 1) * t = T := mul_div_cancel₀ _ (by positivity)
  have hm4_nn : 0 ≤ m4 f := fourNonneg hf.2.1.1
  let s := Icc (L + 1) M
  have hsum_s : ∑ k ∈ s, a k * cf f (k * t) ≤ 1 / (8 * (L : ℝ) ^ 3) := by
    have hcard : (s.card : ℝ) ≤ 8 * (L : ℝ) ^ 3 := by
      have hc : s.card ≤ M := by
        unfold s
        rw [Nat.card_Icc]
        omega
      have hc' : (s.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hc
      simpa [M] using hc'
    have h1 : ∑ k ∈ s, a k * cf f (k * t) ≤ ∑ _k ∈ s, (6 / (L : ℝ) ^ 16) := by
      refine sum_le_sum fun k hk => (le_abs_self _).trans ?_
      rw [abs_mul]
      have hk_lo : (L : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      have hkt : T ≤ (k : ℝ) * t := he_t.ge.trans (mul_le_mul_of_nonneg_right hk_lo htp.le)
      have hm := mul_le_mul (ha_bd k (mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega, (mem_Icc.mp hk).2⟩))
        (hht _ hkt) (abs_nonneg _) (by norm_num)
      linarith [show 6 * (1 / (L : ℝ) ^ 16) = 6 / (L : ℝ) ^ 16 by ring]
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 6 / (L : ℝ) ^ 16 by positivity)
    have h3 : (8 * (L : ℝ) ^ 3) * (6 / (L : ℝ) ^ 16) ≤ 1 / (8 * (L : ℝ) ^ 3) := by
      have hL10 : (384 : ℝ) ≤ (L : ℝ) ^ 10 := by
        have h1' : (100 : ℝ) ^ 10 ≤ (L : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hLr 10
        linarith [show (384 : ℝ) ≤ (100 : ℝ) ^ 10 by norm_num]
      rw [show (8 * (L : ℝ) ^ 3) * (6 / (L : ℝ) ^ 16) = 48 * (L : ℝ) ^ 3 / (L : ℝ) ^ 16 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have heq : 48 * (L : ℝ) ^ 3 * (8 * (L : ℝ) ^ 3) = 384 * (L : ℝ) ^ 6 := by ring
      have heq2 : (L : ℝ) ^ 16 = (L : ℝ) ^ 10 * (L : ℝ) ^ 6 := by ring
      have hm := mul_le_mul_of_nonneg_right hL10 (show 0 ≤ (L : ℝ) ^ 6 by positivity)
      linarith
    linarith
  have hband (k : ℕ) (hlo : L - 1 ≤ k) (hhi : k ≤ L) :
      a k * cf f (k * t) ≤ 90 / (L : ℝ) ^ 16 + 96 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 := by
    have hk_mem : k ∈ Icc (L - 1) M := mem_Icc.mpr ⟨hlo, hhi.trans hM_ge⟩
    have hl : (L : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show L ≤ k + 1 by omega)
    have hu : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hhi
    have hk_le : (k : ℝ) * t ≤ T :=
      (mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_right zero_le_one)) htp.le).trans_eq he_t
    have hgap : T - (k : ℝ) * t ≤ 2 * T / (L : ℝ) := by
      have h1 : T - (k : ℝ) * t ≤ 2 * t := by
        linarith only [he_t, mul_le_mul_of_nonneg_right hl htp.le]
      refine h1.trans ?_
      rw [le_div_iff₀ hLp]
      linarith only [he_t, htp]
    have hed := QuartZ.edge T hT_pos f hf (1 / (L : ℝ) ^ 16) (by positivity) hht ((k : ℝ) * t) hk_le
    have hpow : (T - (k : ℝ) * t) ^ 4 * m4 f ≤ 16 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hk_le) hgap 4) hm4_nn).trans_eq (by ring)
    have hcf_b : |cf f (k * t)| ≤ 15 / (L : ℝ) ^ 16 + 16 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 := by
      linarith [show 15 * (1 / (L : ℝ) ^ 16) = 15 / (L : ℝ) ^ 16 by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hm := mul_le_mul (ha_bd k hk_mem) hcf_b (abs_nonneg _) (by norm_num)
    linarith [show 6 * (15 / (L : ℝ) ^ 16 + 16 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4) =
      90 / (L : ℝ) ^ 16 + 96 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 by ring]
  have hs_eq : Icc (L - 1) M = insert (L - 1) (insert L s) := by
    ext k
    simp only [s, mem_insert, mem_Icc]
    omega
  have hgrid_cf := grid_integral hf.2.1 t (Real.cos (π / (L : ℝ)) + 1 / (M : ℝ)) (Icc (L - 1) M) a hgrid
  rw [hs_eq, sum_insert (by simp only [s, mem_insert, mem_Icc]; omega),
    sum_insert (by simp only [s, mem_Icc]; omega)] at hgrid_cf
  have h180 : 180 / (L : ℝ) ^ 16 ≤ 1 / (4 * (L : ℝ) ^ 3) := by
    have hL13 : (720 : ℝ) ≤ (L : ℝ) ^ 13 := by
      have h1' : (100 : ℝ) ^ 13 ≤ (L : ℝ) ^ 13 := pow_le_pow_left₀ (by norm_num) hLr 13
      linarith [show (720 : ℝ) ≤ (100 : ℝ) ^ 13 by norm_num]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have heq : 180 * (4 * (L : ℝ) ^ 3) = 720 * (L : ℝ) ^ 3 := by ring
    have heq2 : (L : ℝ) ^ 16 = (L : ℝ) ^ 13 * (L : ℝ) ^ 3 := by ring
    have hm := mul_le_mul_of_nonneg_right hL13 (show 0 ≤ (L : ℝ) ^ 3 by positivity)
    linarith
  have hM_cast : (M : ℝ) = 8 * (L : ℝ) ^ 3 := by unfold M; push_cast; ring
  have hcf_low : 1 - 4 * QuartZ.Y T f / ((L : ℝ) + 1) ^ 2 ≤ cf f t := by
    have h1 := cfLow hf t
    convert h1 using 1
    unfold t QuartZ.Y
    rw [div_pow]
    ring
  have hmain_in : 1 - 4 * QuartZ.Y T f / ((L : ℝ) + 1) ^ 2 ≤
      Real.cos (π / (L : ℝ)) + 1 / (2 * (L : ℝ) ^ 3) + 256 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 := by
    have hbA := hband (L - 1) le_rfl (by omega)
    have hbB := hband L (by omega) le_rfl
    have h192 : 192 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 ≤ 256 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 := by
      have h0 : 0 ≤ (T ^ 4 * m4 f) / (L : ℝ) ^ 4 := by positivity
      linarith [show 192 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 = 192 * ((T ^ 4 * m4 f) / (L : ℝ) ^ 4) by ring,
        show 256 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 = 256 * ((T ^ 4 * m4 f) / (L : ℝ) ^ 4) by ring]
    have hhalf : 1 / (8 * (L : ℝ) ^ 3) + 1 / (8 * (L : ℝ) ^ 3) + 1 / (4 * (L : ℝ) ^ 3) =
        1 / (2 * (L : ℝ) ^ 3) := by field_simp; ring
    rw [hM_cast] at hgrid_cf
    linarith [show 90 / (L : ℝ) ^ 16 + 90 / (L : ℝ) ^ 16 = 180 / (L : ℝ) ^ 16 by ring,
      show 96 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 + 96 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 =
        192 * (T ^ 4 * m4 f) / (L : ℝ) ^ 4 by ring]
  have hu : 2 * ε ≤ 1 / (4 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ he8).mp hLn
    linarith
  have hk := forced (L : ℝ) (QuartZ.Y T f) (T ^ 4 * m4 f) hLr (by linarith) hmain_in
  have h1 := (div_lt_iff₀ he8).mp hLhh
  have hL_ge : 1 / (16 * ε) ≤ (L : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h16 : 1 / 16 ≤ ε * (L : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * ε)).mp hL_ge
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hk hε.le]

end Zn03Grid

theorem Conjectures.TriangleLogSaving.Zn03 : (open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ MeasureTheory.Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let V := fun f : ℝ → ℝ => ∫ x : ℝ, Real.cosh (x/2) * f x
let tail := fun (T : ℝ) f =>
 fast f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kill f s
let Y := fun (T : ℝ) f => T^2*(V f - 1)
let levels := fun T : ℝ => {y : ℝ | ∃ f, tail T f ∧ Y T f = y}
∃ c C A ε₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < A ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
∀ ε : ℝ, A/Real.log T ≤ ε → ε ≤ ε₀ →
let Q := {m : ℝ | ∃ f, tail T f ∧ Y T f ≤ b + ε ∧
 m = T^4 * (∫ x : ℝ, x^4 * f x)}
Q.Nonempty ∧ ∃ M : ℝ, IsGLB Q M ∧ c ≤ ε*M ∧ ε*M ≤ C) := by
  classical
  intro zero J kill sym prob fast V tail Y levels
  obtain ⟨A₀, hA₀, hup_b⟩ := StableZ.upper
  obtain ⟨C_up, hC_up, hup4⟩ := Zn03Upper.upper_unif
  let c : ℝ := 1 / 4096
  let C : ℝ := max C_up 1
  let A : ℝ := max 1000 (max (4 * A₀) 40)
  let ε₀ : ℝ := 1 / 1000
  have hc : 0 < c := by unfold c; norm_num
  have hcC : c ≤ C := le_trans (by unfold c; norm_num) (le_max_right _ _)
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hε₀ : 0 < ε₀ := by unfold ε₀; norm_num
  have hε₀1 : ε₀ ≤ 1 := by unfold ε₀; norm_num
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1
    ((((Filter.eventually_ge_atTop (2 : ℝ)).and
      (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ)))).and
      (hup_b.and Zn03Grid.lower_unif)).and
      (hup4.and Zn03Grid.sharp_edge_unif))
  refine ⟨c, C, A, ε₀, hc, hcC, hA, hε₀, hε₀1, max 2 T₀, le_max_left _ _, ?_⟩
  intro T hT
  obtain ⟨⟨⟨hT2, hlog1⟩, ⟨⟨y₀, hy₀_mem, hy₀_le⟩, hlow_b⟩⟩, ⟨hup4_T, hsharp_T⟩⟩ :=
    hT₀ T ((le_max_right _ _).trans hT)
  change 1 ≤ Real.log T at hlog1
  have hlog_pos : 0 < Real.log T := by linarith
  have hnonempty : (QuartZ.levels T).Nonempty := ⟨y₀, hy₀_mem⟩
  have hbdd : BddBelow (QuartZ.levels T) :=
    ⟨Real.pi ^ 2 / 8 - 10 / Real.log T, fun _ hy => hlow_b _ hy⟩
  let b := sInf (QuartZ.levels T)
  have hglb : IsGLB (QuartZ.levels T) b := isGLB_csInf hnonempty hbdd
  have hb_lo : Real.pi ^ 2 / 8 - 10 / Real.log T ≤ b :=
    hglb.2 (show Real.pi ^ 2 / 8 - 10 / Real.log T ∈ lowerBounds (QuartZ.levels T) from
      fun _ hy => hlow_b _ hy)
  have hb_hi : b ≤ Real.pi ^ 2 / 8 + A₀ / Real.log T := (hglb.1 hy₀_mem).trans hy₀_le
  refine ⟨b, hnonempty, hglb, ?_⟩
  intro ε hε_lo hε_hi
  have h1000 : 1000 / Real.log T ≤ ε :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hlog_pos.le).trans hε_lo
  have h1_log : 1 / Real.log T ≤ ε :=
    (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 1000) hlog_pos.le).trans h1000
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) h1_log
  have hA0_le : A₀ / Real.log T ≤ ε / 4 := by
    have h4A0 : 4 * A₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have h1 := (div_le_div_of_nonneg_right h4A0 hlog_pos.le).trans hε_lo
    linarith [show 4 * A₀ / Real.log T = 4 * (A₀ / Real.log T) by ring]
  have h10_le : 10 / Real.log T ≤ ε / 4 := by
    have h40 : (40 : ℝ) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have h1 := (div_le_div_of_nonneg_right h40 hlog_pos.le).trans hε_lo
    linarith [show (40 : ℝ) / Real.log T = 4 * (10 / Real.log T) by ring]
  have hε_le1 : ε ≤ 1 := hε_hi.trans hε₀1
  obtain ⟨k, hk_tail, hk_Y, hk_m4⟩ := hup4_T ε h1000 hε_le1
  have hk_in : T ^ 4 * QuartZ.m4 k ∈ QuartZ.Q T b ε :=
    ⟨k, hk_tail, by linarith, rfl⟩
  have hQ_ne : (QuartZ.Q T b ε).Nonempty := ⟨_, hk_in⟩
  have hQ_low : c / ε ∈ lowerBounds (QuartZ.Q T b ε) := by
    rintro _ ⟨g, hg, hgy, rfl⟩
    rw [div_le_iff₀ hε_pos, mul_comm]
    exact hsharp_T ε h1_log hε_hi g hg (by linarith)
  have hM := isGLB_csInf hQ_ne ⟨_, hQ_low⟩
  refine ⟨hQ_ne, _, hM, ?_, ?_⟩
  · have hh := (div_le_iff₀ hε_pos).mp (hM.2 hQ_low)
    rwa [mul_comm] at hh
  · exact (mul_le_mul_of_nonneg_left (hM.1 hk_in) hε_pos.le).trans
      (hk_m4.trans (le_max_left _ _))
