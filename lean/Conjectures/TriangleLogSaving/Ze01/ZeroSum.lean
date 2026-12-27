import Conjectures.TriangleLogSaving.Ze01.Defs
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- Counting by positive ordinate via ZetaZeroCountExplicit.
The local conjugation argument is adapted from TriangleLogSaving.SZ4.Base, L-triangle-log-saving-s-z4,
verified contribution by the author of d9b710262b6794a2e89291401129d57d6ff64ef0. -/
noncomputable section
open Filter Finset Complex
open scoped Topology
namespace ZE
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

theorem zeroSum : Summable (fun s : {s : ℂ // zero s} =>
    (analyticOrderNatAt riemannZeta s.val : ℝ) * Real.exp (-|s.val.im| / 40)) := by
  classical
  let f (s : Root) := wt s.val * Real.exp (-|s.val.im| / 40)
  let m (s : Root) := ⌊|s.val.im|⌋₊ + 3
  let w (n : ℕ) := 20 * Real.exp (3/40) * ((n:ℝ)^2 * Real.exp (-(1/40)*(n:ℝ)))
  have hw : Summable w :=
    (Real.summable_pow_mul_exp_neg_nat_mul 2 (by norm_num : (0:ℝ)<1/40)).mul_left _
  change Summable f
  apply summable_of_sum_le (c := ∑' n, w n) (fun s => by unfold f wt; positivity)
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
    _ ≤ ∑ s ∈ B, wt s.val * Real.exp (-((n:ℝ)-3)/40) := by
      refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
      · linarith [(hc s hs).1]
      · unfold wt; positivity
    _ ≤ 20*(n:ℝ)^2 * Real.exp (-((n:ℝ)-3)/40) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (absTotal B n h3 fun s hs => (hc s hs).2) (Real.exp_pos _).le
    _ = w n := by
      rw [show -((n:ℝ)-3)/40 = 3/40 + -(1/40)*(n:ℝ) by ring, Real.exp_add]
      unfold w
      ring

end ZE
