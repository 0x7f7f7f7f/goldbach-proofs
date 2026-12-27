import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Probe

/-! Stable deterministic sampling of a band-limited function with j missing samples.

The frequency cutoff is constant throughout the inner band, even after averaging.
Its transform localizes the integral to a linear interval. Within that interval
we approximate by a degree j Taylor polynomial on each short block, using a
fixed convolution operator for differentiation. A factorial bound controls
interpolation from any surviving j+1 grid nodes in the block. -/

noncomputable section
namespace Annulus.Sampling

section FourierKernels

open MeasureTheory Filter Topology SchwartzMap FourierTransform
open scoped Real ContDiff

/-- The positive phase uses angular frequencies. -/
def spec (g : ℝ → ℂ) (z : ℝ) : ℂ := ∫ s : ℝ, g s * e (s*z)

lemma spec_eq_inv (g : ℝ → ℂ) (z : ℝ) :
    spec g z = 𝓕⁻ g (z / (2*π)) := by
  rw [spec, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have heq : 2 * π * inner ℝ s (z / (2*π)) = s * z := by
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    field_simp
  dsimp only
  rw [heq, smul_eq_mul, mul_comm (g s), e, mul_comm Complex.I]

lemma spec_eq_fourier (g : ℝ → ℂ) (z : ℝ) :
    spec g z = 𝓕 g (-(z / (2*π))) := by
  rw [spec_eq_inv, Real.fourierInv_eq_fourier_neg]

lemma continuous_spec {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (spec g) := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  simp_rw [funext (spec_eq_fourier g)]
  exact hc.comp (by fun_prop : Continuous fun z : ℝ => -(z / (2*π)))

lemma norm_spec_le (g : ℝ → ℂ) (z : ℝ) :
    ‖spec g z‖ ≤ ∫ s : ℝ, ‖g s‖ := by
  rw [spec_eq_fourier]
  exact Real.norm_fourier_le_integral_norm _ _

/-- Smooth multipliers give kernels with all the required moments. -/
lemma exists_kernel {m : ℝ → ℂ} (hc : HasCompactSupport m) (hd : ContDiff ℝ ∞ m) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ z, spec g z = m z := by
  let h : 𝓢(ℝ, ℂ) := (hc.comp_smul (show 2 * π ≠ 0 by positivity)).toSchwartzMap
    (hd.comp (contDiff_const.mul contDiff_id))
  refine ⟨𝓕 h, fun z => ?_⟩
  rw [spec_eq_inv, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  change m (2 * π * (z / (2*π))) = m z
  rw [mul_div_cancel₀ _ (show 2 * π ≠ 0 by positivity)]

lemma schwartz_decay (g : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, ‖g s‖ * (1 + s^2) ≤ B := by
  let B := SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 2 0 g
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s => ?_⟩
  apply le_trans _ (le_max_right _ _)
  have hs := norm_pow_mul_le_seminorm ℝ g 2 s
  rw [Real.norm_eq_abs, sq_abs] at hs
  dsimp only [B]
  nlinarith [norm_le_seminorm ℝ g s]

lemma schwartz_moment (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun s : ℝ => (1 + s^2) * ‖g s‖) := by
  simpa only [add_mul, one_mul, Real.norm_eq_abs, sq_abs, Pi.add_def] using!
    g.integrable.norm.add (g.integrable_pow_mul volume 2)

lemma integrable_phase {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ)
    {u : ℝ → ℝ} (hu : Continuous u) :
    Integrable (fun x => g x * e (u x)) μ := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul
    (e_cont.comp hu).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, e_norm, mul_one, le_refl]

/-- One Fubini identity for both frequency averaging and differentiation. -/
lemma spec_pair {μ : Measure ℝ} [SFinite μ] {g A : ℝ → ℂ} {u : ℝ → ℝ}
    (hg : Integrable g) (hA : Integrable A μ) (hu : Continuous u) :
    (∫ s : ℝ, g s * ∫ z : ℝ, A z * e (s * u z) ∂μ) =
      ∫ z : ℝ, A z * spec g (u z) ∂μ := by
  let f (s z : ℝ) := g s * (A z * e (s * u z))
  have h : Integrable (Function.uncurry f) (volume.prod μ) := by
    have hc : Continuous (fun x : ℝ × ℝ => e (x.1 * u x.2)) :=
      e_cont.comp (continuous_fst.mul (hu.comp continuous_snd))
    refine (hg.norm.mul_prod hA.norm).mono' (hg.1.comp_fst.mul
      (hA.1.comp_snd.mul hc.aestronglyMeasurable)) (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry, f, norm_mul, e_norm, mul_one, le_refl]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [f]
  rw [spec, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s => mul_left_comm _ _ _)

lemma weight_shift (x s : ℝ) :
    1 + (x + s)^2 ≤ 2 * (1 + x^2) * (1 + s^2) := by
  nlinarith [sq_nonneg (x - s), sq_nonneg (x*s)]

end FourierKernels

section ProbeConstruction

open MeasureTheory Filter Topology SchwartzMap FourierTransform
open scoped Real ContDiff

/- Averaging a fixed flat multiplier j times costs a fixed total bandwidth.
The j-th power of the resulting time factor gives exponential suppression. -/

def pulse (x : ℝ) : ℂ := ∫ t in Set.Icc (0 : ℝ) 1, e (t * x)

lemma pulse_spec :
    pulse = spec ((Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℂ)) := by
  funext x
  rw [pulse, spec, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]

lemma continuous_pulse : Continuous pulse := by
  rw [pulse_spec]
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc 0 1) :=
    continuous_const.integrableOn_Icc
  exact continuous_spec (hi.integrable_indicator measurableSet_Icc)

lemma norm_pulse (x : ℝ) : ‖pulse x‖ ≤ 1 := by
  unfold pulse
  apply (norm_integral_le_integral_norm _).trans
  simp [e_norm, Real.volume_real_Icc]

lemma pulse_tail : ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, T < |x| → ‖pulse x‖ ≤ 1 / 2^50 := by
  let f := (Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℂ)
  have ht := (Real.zero_at_infty_fourier f).norm
  rw [norm_zero] at ht
  have he := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2^50 by positivity))
  obtain ⟨S, hS, hsc⟩ := mem_cocompact.mp he
  obtain ⟨B, hB⟩ := hS.isBounded.exists_norm_le
  refine ⟨max 1 B * (2*π), by positivity, fun x hx => ?_⟩
  rw [pulse_spec, spec_eq_fourier]
  have hnot : -(x / (2*π)) ∉ S := by
    intro h
    have hle := hB _ h
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (show 0 < 2 * π by positivity)] at hle
    exact hx.not_ge ((div_le_iff₀ (by positivity)).mp (hle.trans (le_max_right 1 _)))
  exact le_of_lt (hsc hnot)

def damp (g : ℝ → ℂ) (h : ℝ) (n : ℕ) (s : ℝ) : ℂ := g s * pulse (s*h)^n

lemma norm_damp (g : ℝ → ℂ) (h : ℝ) (n : ℕ) (s : ℝ) :
    ‖damp g h n s‖ ≤ ‖g s‖ := by
  rw [damp, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_pulse _))

lemma continuous_damp {g : ℝ → ℂ} (hg : Continuous g) (h : ℝ) (n : ℕ) :
    Continuous (damp g h n) :=
  hg.mul ((continuous_pulse.comp (continuous_id.mul continuous_const)).pow n)

lemma integrable_damp (g : 𝓢(ℝ, ℂ)) (h : ℝ) (n : ℕ) :
    Integrable (damp g h n) :=
  g.integrable.norm.mono' (continuous_damp g.continuous h n).aestronglyMeasurable
    (Eventually.of_forall (norm_damp g h n))

def avg (w : ℝ → ℝ) (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => w
  | n+1 => fun z => ∫ t in Set.Icc (0 : ℝ) 1, avg w h n (z + h*t)

lemma spec_avg (g : 𝓢(ℝ, ℂ)) (w : ℝ → ℝ) (hw : ∀ z, spec g z = w z)
    (h : ℝ) (n : ℕ) (z : ℝ) :
    spec (damp g h n) z = avg w h n z := by
  induction n generalizing z with
  | zero =>
    have he : damp g h 0 = g := by funext s; simp [damp]
    rw [he, hw]
    rfl
  | succ n ih =>
    have hp := spec_pair (integrable_phase (integrable_damp g h n)
        (show Continuous (fun s : ℝ => s * z) by fun_prop))
      (show IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc 0 1) from
        continuous_const.integrableOn_Icc)
      (show Continuous (fun t : ℝ => h * t) by fun_prop)
    refine Eq.trans ?_ (hp.trans ?_)
    · unfold spec
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have hpulse : (∫ t in Set.Icc (0 : ℝ) 1, (1:ℂ) * e (s * (h*t))) = pulse (s*h) := by
        unfold pulse
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [one_mul, show s * (h*t) = t * (s*h) by ring]
      dsimp only
      rw [hpulse, damp, damp, pow_succ]
      ring
    · simp only [avg, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [one_mul, ← ih, spec, spec]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [mul_add, e_add, mul_assoc]

lemma avg_fixed (w : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (z c : ℝ)
    (hc : ∀ y ∈ Set.Icc z (z + n*h), w y = c) :
    avg w h n z = c := by
  induction n generalizing z with
  | zero => exact hc z (by simp)
  | succ n ih =>
    simp only [avg]
    have he : ∀ t ∈ Set.Icc (0 : ℝ) 1, avg w h n (z + h*t) = c := by
      intro t ht
      apply ih
      intro y hy
      apply hc
      rw [Nat.cast_succ]
      exact ⟨by linarith [hy.1, mul_nonneg hh ht.1],
        by linarith [hy.2, mul_le_of_le_one_right hh ht.2]⟩
    rw [setIntegral_congr_fun measurableSet_Icc
      (show Set.EqOn (fun t => avg w h n (z + h*t)) (fun _ => c) (Set.Icc 0 1) from he)]
    rw [setIntegral_const, Real.volume_real_Icc]
    norm_num

def step (j : ℕ) : ℝ := 0.0002 / (j + 1 : ℝ)

lemma step_nonneg (j : ℕ) : 0 ≤ step j := by
  unfold step
  positivity

lemma span_le (j : ℕ) : (j : ℝ) * step j ≤ 0.0002 := by
  unfold step
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

lemma pulse_scaled_tail :
    ∃ R : ℝ, 0 < R ∧ ∀ j : ℕ, 1 ≤ j → ∀ s : ℝ, R*j < |s| →
      ‖pulse (s*step j)‖ ≤ 1 / 2^50 := by
  obtain ⟨T, hT, hp⟩ := pulse_tail
  refine ⟨10000*T, by positivity, fun j hj s hs => hp _ ?_⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [abs_mul, abs_of_nonneg (step_nonneg _), step, ← mul_div_assoc,
    lt_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hj' hT.le]

lemma exists_probe :
    ∃ (P : Probe) (R : ℝ), 0 < R ∧ ∀ j : ℕ, 1 ≤ j → ∀ s : ℝ, R*j < |s| →
      ‖P.g j s‖ ≤ P.cost / (1 + s^2) * (1 / 2^50)^j := by
  let b : ContDiffBump (0.5 : ℝ) := ⟨0.0004, 0.0006, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (fun z : ℝ => (b z : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ (fun z : ℝ => (b z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  obtain ⟨g,hg⟩ := exists_kernel hc hd
  obtain ⟨B,hB,hdec⟩ := schwartz_decay g
  let C := max B (∫ s, ‖g s‖)
  have hdec' (s : ℝ) : ‖g s‖ ≤ C / (1 + s^2) :=
    (le_div_iff₀ (by positivity)).mpr ((hdec s).trans (le_max_left _ _))
  let G (j : ℕ) := damp g (step j) j
  let W (j : ℕ) := avg b (step j) j
  have hspec (j : ℕ) (z : ℝ) : spec (G j) z = (W j z : ℂ) :=
    spec_avg g b hg _ _ _
  have hG (j : ℕ) : Integrable (G j) := integrable_damp g _ _
  have hW (j : ℕ) : Continuous (W j) := by
    have heq : W j = fun z => (spec (G j) z).re := by
      funext z
      rw [hspec, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp (continuous_spec (hG j))
  have hbound (j : ℕ) (z : ℝ) : |W j z| ≤ C := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hspec]
    apply (norm_spec_le _ _).trans
    exact (integral_mono (hG j).norm g.integrable.norm
      (norm_damp g (step j) j)).trans (le_max_right _ _)
  have hsupp (j : ℕ) : Function.support (W j) ⊆ subband := by
    intro z hz
    by_contra h
    apply hz
    apply avg_fixed b (step_nonneg j) j z 0
    intro y hy
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    change (0.0006 : ℝ) ≤ |y - 0.5|
    simp only [subband, Set.mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact le_trans (by linarith [hy.2, span_le j]) (neg_le_abs _)
    · exact le_trans (by linarith [hy.1]) (le_abs_self _)
  have hlower (j : ℕ) (z : ℝ) (hz : z ∈ innerBand) : 1 ≤ W j z := by
    apply le_of_eq
    symm
    apply avg_fixed b (step_nonneg j) j z 1
    intro y hy
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |y - 0.5| ≤ (0.0004 : ℝ)
    simp only [innerBand, Set.mem_Icc] at hz
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2, span_le j]⟩
  obtain ⟨R, hR, hp⟩ := pulse_scaled_tail
  let P : Probe := {
    g := G
    w := W
    cost := C
    cost_pos := lt_of_lt_of_le hB (le_max_left _ _)
    continuous_g := fun j => continuous_damp g.continuous _ _
    continuous_w := hW
    decay := fun j s => (norm_damp g _ j s).trans (hdec' s)
    bound := hbound
    supp := hsupp
    lower := hlower
    transform := hspec }
  refine ⟨P, R, hR, fun j hj s hs => ?_⟩
  change ‖g s * pulse (s*step j)^j‖ ≤ C / (1 + s^2) * (1 / 2^50)^j
  rw [norm_mul, norm_pow]
  exact mul_le_mul (hdec' s) (pow_le_pow_left₀ (norm_nonneg _) (hp j hj s hs) _)
    (by positivity) ((norm_nonneg _).trans (hdec' s))

end ProbeConstruction

section BandEstimates

open MeasureTheory Filter Topology SchwartzMap
open scoped ContDiff

def synth (A : ℝ → ℂ) (x : ℝ) : ℂ := ∫ z in Set.Icc (-1 : ℝ) 1, A z * e (x*z)

def diffSymbol (z : ℝ) : ℂ := Complex.I * (z : ℂ)

lemma diff_integrable {A : ℝ → ℂ} (hA : IntegrableOn A (Set.Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun z => A z * diffSymbol z) (Set.Icc (-1 : ℝ) 1) := by
  have hc : Continuous diffSymbol := by unfold diffSymbol; fun_prop
  refine hA.norm.mono' (hA.1.mul hc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [norm_mul, diffSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr hz)

lemma hasDeriv_synth {A : ℝ → ℂ} (hA : IntegrableOn A (Set.Icc (-1 : ℝ) 1)) (x : ℝ) :
    HasDerivAt (synth A) (synth (fun z => A z * diffSymbol z) x) x := by
  have hAi (u : ℝ) : IntegrableOn (fun z => A z * e (u*z)) (Set.Icc (-1 : ℝ) 1) :=
    integrable_phase hA (continuous_const.mul continuous_id)
  have hDi (u : ℝ) :
      IntegrableOn (fun z => A z * diffSymbol z * e (u*z)) (Set.Icc (-1 : ℝ) 1) :=
    integrable_phase (diff_integrable hA) (continuous_const.mul continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => A z * e (u*z)) (F' := fun u z => A z * diffSymbol z * e (u*z))
    (x₀ := x) (s := Set.univ) univ_mem (Eventually.of_forall fun u => (hAi u).1)
    (hAi x) (hDi x).1 ?_ (diff_integrable hA).norm ?_).2
  · exact Eventually.of_forall fun z u _ => by rw [norm_mul, e_norm, mul_one]
  · refine Eventually.of_forall fun z u _ => ?_
    have hu : HasDerivAt (fun t : ℝ => t * z) z u := by
      simpa using (hasDerivAt_id' u).mul_const z
    have he := ((hu.ofReal_comp.const_mul Complex.I).cexp).const_mul (A z)
    simpa only [e, diffSymbol, mul_assoc, mul_comm, mul_left_comm] using he

lemma band_deriv {F : ℝ → ℂ} (hF : bandLimited F) :
    Differentiable ℝ F ∧ bandLimited (deriv F) := by
  obtain ⟨A, hA, he⟩ := hF
  have h : F = synth A := funext he
  rw [h]
  exact ⟨fun x => (hasDeriv_synth hA x).differentiableAt,
    _, diff_integrable hA, fun x => (hasDeriv_synth hA x).deriv⟩

lemma band_iter {F : ℝ → ℂ} (hF : bandLimited F) (k : ℕ) :
    bandLimited (iteratedDeriv k F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (band_deriv ih).2

lemma band_smooth {F : ℝ → ℂ} (hF : bandLimited F) (k : ℕ) :
    ContDiff ℝ k F := by
  induction k generalizing F with
  | zero => simpa using (band_deriv hF).1.continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    exact ⟨(band_deriv hF).1, by simp, ih (band_deriv hF).2⟩

lemma band_weighted {F : ℝ → ℂ} (hF : bandLimited F) :
    Integrable (fun s : ℝ => ‖F s‖ / (1+s^2)) := by
  have hc := (band_deriv hF).1.continuous
  obtain ⟨A, hA, he⟩ := hF
  let B := ∫ z in Set.Icc (-1 : ℝ) 1, ‖A z‖
  have hb (s : ℝ) : ‖F s‖ ≤ B := by
    rw [he]
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul, e_norm, mul_one, B, le_refl]
  have hden : Continuous (fun s : ℝ => 1+s^2) := by fun_prop
  have hn : ∀ s : ℝ, 1+s^2 ≠ 0 := fun _ => by positivity
  refine (integrable_inv_one_add_sq.const_mul B).mono'
    (hc.norm.div hden hn).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hb _) (by positivity)

/-- Convolve with one fixed multiplier at a time. -/
lemma synth_multiplier {A g m : ℝ → ℂ} (hA : IntegrableOn A (Set.Icc (-1 : ℝ) 1))
    (hg : Integrable g) (hm : ∀ z ∈ Set.Icc (-1 : ℝ) 1, spec g z = m z) (x : ℝ) :
    (∫ s : ℝ, g s * synth A (x+s)) = synth (fun z => A z * m z) x := by
  have hp := spec_pair (u := fun z => z) hg
    (integrable_phase hA (show Continuous (fun z : ℝ => x * z) by fun_prop)) continuous_id
  refine Eq.trans ?_ (hp.trans ?_)
  · unfold synth
    simp_rw [add_mul, e_add, mul_assoc]
  · refine setIntegral_congr_fun measurableSet_Icc (fun z hz => ?_)
    dsimp only
    rw [hm z hz]
    ring

lemma band_multiplier (m : ℝ → ℂ) (hd : ContDiff ℝ ∞ m) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ z ∈ Set.Icc (-1 : ℝ) 1, spec g z = m z := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (fun z : ℝ => (b z : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hb : ContDiff ℝ ∞ (fun z : ℝ => (b z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  obtain ⟨g,hg⟩ := exists_kernel (hc.mul_right (f' := m)) (hb.mul hd)
  refine ⟨g, fun z hz => ?_⟩
  have h1 : b z = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact abs_le.mpr hz)
  rw [hg, Pi.mul_apply, h1, Complex.ofReal_one, one_mul]

lemma reproducing_kernel :
    ∃ g : 𝓢(ℝ, ℂ), ∀ F : ℝ → ℂ, bandLimited F →
      ∀ x : ℝ, (∫ s : ℝ, g s * F (x+s)) = F x := by
  obtain ⟨g, hg⟩ := band_multiplier (fun _ => 1) contDiff_const
  refine ⟨g, fun F hF x => ?_⟩
  obtain ⟨A,hA,he⟩ := hF
  rw [show F = synth A from funext he, synth_multiplier hA g.integrable hg]
  simp only [mul_one]

lemma differentiating_kernel :
    ∃ g : 𝓢(ℝ, ℂ), ∀ F : ℝ → ℂ, bandLimited F →
      ∀ x : ℝ, (∫ s : ℝ, g s * F (x+s)) = deriv F x := by
  have hd : ContDiff ℝ ∞ diffSymbol := by
    exact contDiff_const.mul Complex.ofRealCLM.contDiff
  obtain ⟨g, hg⟩ := band_multiplier diffSymbol hd
  refine ⟨g, fun F hF x => ?_⟩
  obtain ⟨A,hA,he⟩ := hF
  rw [show F = synth A from funext he, synth_multiplier hA g.integrable hg]
  exact (hasDeriv_synth hA x).deriv.symm

lemma initial_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ F : ℝ → ℂ, bandLimited F → ∀ D : ℝ,
      (∫ s : ℝ, ‖F s‖ / (1 + s^2)) ≤ D →
      ∀ x : ℝ, ‖F x‖ ≤ B * D * (1 + x^2) := by
  obtain ⟨g, hg⟩ := reproducing_kernel
  obtain ⟨B, hB, hdec⟩ := schwartz_decay g
  refine ⟨2*B, by positivity, fun F hF D hD x => ?_⟩
  let M := 2*B * (1+x^2)
  have hM : 0 ≤ M := by unfold M; positivity
  have h (s : ℝ) : ‖g s * F (x+s)‖ ≤ M * (‖F (x+s)‖ / (1+(x+s)^2)) := by
    have hs : ‖g s‖ * (1 + (x+s)^2) ≤ M := by
      calc
        _ ≤ ‖g s‖ * (2 * (1+x^2) * (1+s^2)) :=
          mul_le_mul_of_nonneg_left (weight_shift x s) (norm_nonneg _)
        _ = 2 * (‖g s‖ * (1+s^2)) * (1+x^2) := by ring
        _ ≤ M := by unfold M; gcongr; exact hdec s
    rw [norm_mul, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  calc
    ‖F x‖ = ‖∫ s : ℝ, g s * F (x+s)‖ := by rw [hg F hF]
    _ ≤ ∫ s : ℝ, M * (‖F (x+s)‖ / (1+(x+s)^2)) :=
      norm_integral_le_of_norm_le (((band_weighted hF).comp_add_left x).const_mul M)
        (Eventually.of_forall h)
    _ = M * (∫ s : ℝ, ‖F s‖ / (1+s^2)) := by
      rw [integral_const_mul, integral_add_left_eq_self (fun s : ℝ => ‖F s‖ / (1+s^2)) x]
    _ ≤ M * D := mul_le_mul_of_nonneg_left hD hM
    _ = 2*B * D * (1+x^2) := by unfold M; ring

lemma derivative_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ F : ℝ → ℂ, bandLimited F → ∀ M : ℝ, 0 ≤ M →
      (∀ x : ℝ, ‖F x‖ ≤ M * (1 + x^2)) →
      ∀ x : ℝ, ‖deriv F x‖ ≤ L * M * (1 + x^2) := by
  obtain ⟨g,hg⟩ := differentiating_kernel
  let I := ∫ s : ℝ, (1 + s^2) * ‖g s‖
  refine ⟨max 1 (2*I), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun F hF M hM h x => ?_⟩
  let A := 2 * M * (1+x^2)
  have hs (s : ℝ) : ‖g s * F (x+s)‖ ≤ A * ((1+s^2) * ‖g s‖) := by
    rw [norm_mul]
    calc
      _ ≤ ‖g s‖ * (M * (2 * (1+x^2) * (1+s^2))) :=
        mul_le_mul_of_nonneg_left
          ((h (x+s)).trans (mul_le_mul_of_nonneg_left (weight_shift _ _) hM))
          (norm_nonneg _)
      _ = _ := by unfold A; ring
  calc
    ‖deriv F x‖ = ‖∫ s : ℝ, g s * F (x+s)‖ := by rw [hg F hF]
    _ ≤ ∫ s : ℝ, A * ((1+s^2)*‖g s‖) :=
      norm_integral_le_of_norm_le ((schwartz_moment g).const_mul A) (Eventually.of_forall hs)
    _ = 2 * I * M * (1+x^2) := by
      rw [integral_const_mul]
      change A * I = _
      unfold A
      ring
    _ ≤ max 1 (2*I) * M * (1+x^2) := by gcongr; exact le_max_right _ _

/-- The constants do not depend on the representing spectral amplitude. -/
lemma bernstein :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F : ℝ → ℂ, bandLimited F → ∀ D : ℝ, 0 ≤ D →
      (∫ s : ℝ, ‖F s‖ / (1 + s^2)) ≤ D →
      ∀ (k : ℕ) (x : ℝ), ‖iteratedDeriv k F x‖ ≤ C^(k+1) * D * (1+x^2) := by
  obtain ⟨B,hB,h0⟩ := initial_bound
  obtain ⟨L,hL,h1⟩ := derivative_bound
  let C := max 1 (max B L)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hLC : L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,fun F hF D hD h k => ?_⟩
  induction k with
  | zero =>
    intro x
    rw [iteratedDeriv_zero, zero_add, pow_one]
    exact (h0 F hF D h x).trans (by gcongr)
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, pow_succ' C (k+1), mul_assoc C _ D]
    exact (h1 _ (band_iter hF k) (C^(k+1) * D) (by positivity) ih x).trans (by gcongr)

end BandEstimates

section SamplingGrid

open Finset

/-- Traverse a uniform lattice from the left endpoint, with space to the right
of each point of interest for a whole interpolation block. -/
def grid (R h : ℝ) (j i : ℕ) : ℝ := i * h - R*j

lemma grid_distance (R h : ℝ) (hh : 0 < h) (j i k : ℕ) :
    |grid R h j i - grid R h j k| = h * |(i : ℝ)-k| := by
  have he : grid R h j i - grid R h j k = h * ((i : ℝ)-k) := by
    unfold grid
    ring
  rw [he, abs_mul, abs_of_pos hh]

lemma grid_block (R h : ℝ) (hh : 0 < h) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ, |x| ≤ R*j →
      ∃ a : ℕ, a+2*j < K*j ∧
        ∀ i ∈ Icc a (a+2*j), grid R h j i ∈ Set.Icc x (x + 3*h*j) := by
  let N := ⌈2*R / h⌉₊
  have hN : 2*R ≤ (N:ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  refine ⟨N + 4, by omega, fun j hj x hx => ?_⟩
  let a := ⌈(x + R*j) / h⌉₊
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hx' := abs_le.mp hx
  have hl : x + R*j ≤ (a : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hu : (a : ℝ) * h < x + R*j + h := by
    have hh' : 0 ≤ (x + R*j) / h := div_nonneg (by linarith) hh.le
    have hceil : (a : ℝ) < (x + R*j) / h + 1 := Nat.ceil_lt_add_one hh'
    have hh'' := (lt_div_iff₀ hh).mp (show (a : ℝ)-1 < (x+R*j)/h by linarith)
    linarith
  refine ⟨a, ?_, fun i hi => ?_⟩
  · have hlt : ((a : ℝ) + 2*j) < ((N : ℝ)+4)*j := by
      apply lt_of_mul_lt_mul_right _ hh.le
      linarith [mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_left hj' hh.le]
    exact_mod_cast hlt
  · obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    have hi₁' : (a : ℝ) ≤ i := by exact_mod_cast hi₁
    have hi₂' : (i : ℝ) ≤ a + 2*j := by exact_mod_cast hi₂
    unfold grid
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hi₁' hh.le],
      by linarith [mul_le_mul_of_nonneg_right hi₂' hh.le,
        mul_le_mul_of_nonneg_left hj' hh.le]⟩

lemma select_good {j K a : ℕ} (ha : a+2*j < K*j)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hb : ((range (K*j)).filter bad).card ≤ j) :
    ∃ s : Finset ℕ, s.card = j+1 ∧ ∀ i ∈ s, i ∈ Icc a (a+2*j) ∧ ¬bad i := by
  let u := Icc a (a+2*j)
  have hsub : u ⊆ range (K*j) := fun i hi =>
    mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hi).2 ha)
  have hbad : (u.filter bad).card ≤ j := (card_le_card (filter_subset_filter bad hsub)).trans hb
  have hcard : u.card = 2*j + 1 := by unfold u; rw [Nat.card_Icc]; omega
  have hc : j+1 ≤ (u.filter fun i => ¬bad i).card := by
    have h := card_filter_add_card_filter_not (s := u) bad
    omega
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq hc
  exact ⟨s,he,fun i hi => mem_filter.mp (hs hi)⟩

end SamplingGrid

section Interpolation

open Finset Polynomial

/- The two sides of each node contribute separate factorials. -/

lemma power_over_factorial (j k : ℕ) :
    (j : ℝ)^k / k.factorial ≤ 3^j := by
  calc
    _ ≤ Real.exp j := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3:ℝ)^j := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

lemma factorial_product (s : Finset ℕ) (d : ℕ → ℕ)
    (hinj : Set.InjOn d s) (hpos : ∀ k ∈ s, 0 < d k) :
    s.card.factorial ≤ ∏ k ∈ s, d k := by
  induction s using Finset.induction_on_max_value d with
  | empty => simp
  | insert a s ha hmax ih =>
    have hc : (insert a s).card ≤ (Icc 1 (d a)).card := by
      apply card_le_card_of_injOn d _ hinj
      intro k hk
      refine mem_Icc.mpr ⟨hpos k hk, ?_⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · exact hmax _ hk
    rw [card_insert_of_notMem ha, Nat.card_Icc] at hc
    rw [card_insert_of_notMem ha, Nat.factorial_succ, prod_insert ha]
    exact Nat.mul_le_mul (by omega)
      (ih (hinj.mono (fun _ hk => mem_insert_of_mem hk))
        (fun k hk => hpos k (mem_insert_of_mem hk)))

lemma ratio_product (s : Finset ℕ) (d : ℕ → ℕ)
    (hinj : Set.InjOn d s) (hpos : ∀ k ∈ s, 0 < d k) (j : ℕ) :
    (∏ k ∈ s, ((j : ℝ) / d k)) ≤ 3^j := by
  have h : (s.card.factorial : ℝ) ≤ ∏ k ∈ s, (d k : ℝ) := by
    exact_mod_cast factorial_product s d hinj hpos
  rw [prod_div_distrib, prod_const]
  apply le_trans _ (power_over_factorial j s.card)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h

lemma distances_product (s : Finset ℕ) (i j : ℕ) (hi : i ∉ s) :
    (∏ k ∈ s, ((j : ℝ) / |(i : ℝ) - k|)) ≤ 9^j := by
  let l := s.filter fun k => k < i
  let r := s.filter fun k => ¬ k < i
  have hl (k : ℕ) (hk : k ∈ l) : k < i := (mem_filter.mp hk).2
  have hr (k : ℕ) (hk : k ∈ r) : i < k := by
    have hne : i ≠ k := fun e => hi (e.symm ▸ (mem_filter.mp hk).1)
    exact lt_of_le_of_ne (not_lt.mp (mem_filter.mp hk).2) hne
  have left : (∏ k ∈ l, ((j : ℝ) / |(i : ℝ) - k|)) ≤ 3^j := by
    have hinj : Set.InjOn (fun k => i-k) l := by
      intro a ha b hb he
      change i-a = i-b at he
      have := hl a ha
      have := hl b hb
      omega
    apply le_trans _ (ratio_product l (fun k => i-k) hinj
      (fun k hk => Nat.sub_pos_of_lt (hl k hk)) j)
    apply le_of_eq
    refine prod_congr rfl fun k hk => ?_
    rw [Nat.cast_sub (hl k hk).le, abs_of_nonneg
      (sub_nonneg.mpr (by exact_mod_cast (hl k hk).le))]
  have right : (∏ k ∈ r, ((j : ℝ) / |(i : ℝ) - k|)) ≤ 3^j := by
    have hinj : Set.InjOn (fun k => k-i) r := by
      intro a ha b hb he
      change a-i = b-i at he
      have := hr a ha
      have := hr b hb
      omega
    apply le_trans _ (ratio_product r (fun k => k-i) hinj
      (fun k hk => Nat.sub_pos_of_lt (hr k hk)) j)
    apply le_of_eq
    refine prod_congr rfl fun k hk => ?_
    rw [Nat.cast_sub (hr k hk).le, abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (by exact_mod_cast (hr k hk).le))]
  rw [← prod_filter_mul_prod_filter_not s (fun k => k < i),
    show (9:ℝ) = 3*3 by norm_num, mul_pow]
  exact mul_le_mul left right (prod_nonneg (fun _ _ => by positivity)) (by positivity)

lemma basis_bound (j : ℕ) (s : Finset ℕ) (hs : s.card = j+1)
    (v : ℕ → ℝ) (x h : ℝ) (hh : 0 < h)
    (hsep : ∀ i k, |v i - v k| = h * |(i : ℝ) - k|)
    (hne : ∀ k ∈ s, |x - v k| ≤ 3*h*j)
    (i : ℕ) (hi : i ∈ s) :
    ‖(Lagrange.basis s (fun k => (v k : ℂ)) i).eval (x : ℂ)‖ ≤ 27^j := by
  have hc : (s.erase i).card = j := by simp [card_erase_of_mem hi, hs]
  rw [Lagrange.basis, eval_prod, norm_prod]
  calc
    _ ≤ ∏ k ∈ s.erase i, (3 * ((j : ℝ) / |(i : ℝ) - k|)) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro k hk
      have hnorm : |(i : ℝ) - k| ≠ 0 := by
        apply abs_ne_zero.mpr
        exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hk).1.symm)
      rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
        norm_mul, norm_inv, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hsep]
      calc
        _ ≤ (h * |(i : ℝ) - k|)⁻¹ * (3*h*j) :=
          mul_le_mul_of_nonneg_left (hne k (mem_erase.mp hk).2) (by positivity)
        _ = _ := by field_simp
    _ = 3^j * (∏ k ∈ s.erase i, ((j : ℝ) / |(i : ℝ) - k|)) := by
      rw [prod_mul_distrib, prod_const, hc]
    _ ≤ 3^j * 9^j :=
      mul_le_mul_of_nonneg_left (distances_product _ i j (notMem_erase _ _)) (by positivity)
    _ = (27:ℝ)^j := by rw [← mul_pow]; norm_num

lemma interpolate_bound (j : ℕ) (s : Finset ℕ) (hs : s.card = j+1)
    (v : ℕ → ℝ) (x h : ℝ) (hh : 0 < h)
    (hsep : ∀ i k, |v i - v k| = h * |(i : ℝ) - k|)
    (hne : ∀ k ∈ s, |x - v k| ≤ 3*h*j)
    (p : ℂ[X]) (hp : p.natDegree ≤ j)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ k ∈ s, ‖p.eval (v k : ℂ)‖ ≤ M) :
    ‖p.eval (x : ℂ)‖ ≤ 64^j * M := by
  have hinj : Set.InjOn (fun k => (v k : ℂ)) s := by
    intro i _ k _ he
    have he' : v i = v k := Complex.ofReal_injective he
    have hz : h * |(i : ℝ) - k| = 0 := by rw [← hsep, he', sub_self, abs_zero]
    have hsub := abs_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hh.ne' hz)
    exact_mod_cast sub_eq_zero.mp hsub
  have hdeg : p.degree < (s.card : WithBot ℕ) := by
    rw [hs]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hcard : (s.card : ℝ) ≤ 2^j := by
    rw [hs]
    exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply, eval_finsetSum]
  calc
    _ ≤ ∑ _k ∈ s, M * 27^j := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro k hk
      rw [eval_mul, eval_C, norm_mul]
      exact mul_le_mul (hb k hk) (basis_bound j s hs v x h hh hsep hne k hk)
        (norm_nonneg _) hM
    _ = (s.card : ℝ) * (M * 27^j) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2^j * (M * 27^j) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2*27)^j * M := by rw [mul_pow]; ring
    _ ≤ (64:ℝ)^j * M := by gcongr; norm_num

end Interpolation

section LocalTaylor

open MeasureTheory Polynomial
open scoped ContDiff

lemma taylor_polynomial (F : ℝ → ℂ) (n : ℕ) (s : Set ℝ) (x : ℝ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ y : ℝ, p.eval (y : ℂ) = taylorWithinEval F n s x y := by
  induction n with
  | zero => exact ⟨Polynomial.C (F x), by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih
    let c : ℂ := ((((n + 1 : ℝ) * n.factorial)⁻¹ : ℝ) : ℂ) *
      iteratedDerivWithin (n+1) F s x
    refine ⟨p + Polynomial.C c * (X - Polynomial.C (x : ℂ))^(n+1), ?_, fun y => ?_⟩
    · apply (natDegree_add_le _ _).trans
      apply max_le (Nat.le_succ_of_le hp)
      exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by
        rw [natDegree_X_sub_C, mul_one]))
    · rw [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, he,
        taylorWithinEval_succ, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_sub]
      unfold c
      ring

lemma mesh_size {C R : ℝ} (hC : 1 ≤ C) (hR : 0 < R) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      3 * C^2 * (1 + (R+3)^2) * h ≤ 1 ∧ 144*C*h ≤ 1 / 2^50 := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  let B := 3 * C^2 * (1 + (R+3)^2)
  have hB : 0 < B := by unfold B; positivity
  let h := min 1 (min (1 / B) ((1 / 2^50) / (144*C)))
  refine ⟨h, by unfold h; positivity, min_le_left _ _, ?_, ?_⟩
  · change B*h ≤ 1
    rw [mul_comm, ← le_div_iff₀ hB]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)

lemma taylor_numeric {C D h : ℝ} (hc : 0 < C) (_hd : 0 < D) (hh : 0 < h)
    (ha : 3 * C^2 * D * h ≤ 1) (hb : 144*C*h ≤ 1 / 2^50) (j : ℕ) :
    C^(j+1+1) * 2^j * (D * (j : ℝ)^2) * (3*h*j)^(j+1) / j.factorial ≤
      (1 / (2:ℝ)^50)^j := by
  have hj : (j : ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hj3 : (j : ℝ)^3 ≤ 8^j := by
    calc
      _ ≤ ((2:ℝ)^j)^3 := pow_le_pow_left₀ (by positivity) hj 3
      _ = (8:ℝ)^j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc
    _ = (3 * C^2 * D * h) * (6*C*h)^j * (j : ℝ)^3 *
        ((j : ℝ)^j / j.factorial) := by
      rw [pow_succ C, pow_succ C, pow_succ (3*h*j), show (6:ℝ) = 2*3 by norm_num]
      simp only [mul_pow]
      ring
    _ ≤ 1 * (6*C*h)^j * 8^j * 3^j := by
      have hf := power_over_factorial j j
      gcongr
    _ = (144*C*h)^j := by
      rw [one_mul, ← mul_pow, ← mul_pow]
      ring_nf
    _ ≤ (1 / (2:ℝ)^50)^j := pow_le_pow_left₀ (by positivity) hb j

lemma local_weight {x y R h : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hh : h ≤ 1) (hx : |x| ≤ R*j) (hy : y ∈ Set.Icc x (x+3*h*j)) :
    1+y^2 ≤ (1 + (R+3)^2) * (j : ℝ)^2 := by
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj2 : 1 ≤ (j : ℝ)^2 := one_le_pow₀ hj'
  have hy' : |y| ≤ (R+3)*j := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    refine abs_le.mpr ⟨by linarith [hy.1], ?_⟩
    linarith [hy.2, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) j)]
  have hy2 := pow_le_pow_left₀ (abs_nonneg y) hy' 2
  rw [sq_abs, mul_pow] at hy2
  linarith

lemma local_approximation (R : ℝ) (hR : 0 < R) :
    ∃ h : ℝ, 0 < h ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : ℝ → ℂ, bandLimited F →
      (∫ s : ℝ, ‖F s‖ / (1+s^2)) ≤ (2:ℝ)^j →
      ∀ x : ℝ, |x| ≤ R*j →
      ∃ p : ℂ[X], p.natDegree ≤ j ∧ p.eval (x : ℂ) = F x ∧
        ∀ y ∈ Set.Icc x (x+3*h*j), ‖F y - p.eval (y : ℂ)‖ ≤ (1 / (2:ℝ)^50)^j := by
  obtain ⟨C, hC, hb⟩ := bernstein
  obtain ⟨h, hh, hle, ha, hb'⟩ := mesh_size hC hR
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨h, hh, fun j hj F hF hD x hx => ?_⟩
  let b := x + 3*h*j
  let D := 1 + (R+3)^2
  have hD' : 0 < D := by unfold D; positivity
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
  have hxb : x < b := by unfold b; exact lt_add_of_pos_right x (by positivity)
  obtain ⟨p,hp,he⟩ := taylor_polynomial F j (Set.Icc x b) x
  refine ⟨p,hp,(he x).trans (taylorWithinEval_self _ _ _ _),fun y hy => ?_⟩
  have hd : ContDiff ℝ (j+1 : ℕ) F := band_smooth hF _
  have hder (z : ℝ) (hz : z ∈ Set.Icc x b) :
      ‖iteratedDerivWithin (j+1) F (Set.Icc x b) z‖ ≤
        C^(j+1+1) * 2^j * (D * (j : ℝ)^2) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hxb) hd.contDiffAt hz]
    exact (hb F hF (2^j) (by positivity) hD (j+1) z).trans
      (mul_le_mul_of_nonneg_left (local_weight hj hle hx hz) (by positivity))
  have hcont : ContDiffOn ℝ ((j : ℕ∞ω)+1) F (Set.Icc x b) := by
    rw [Nat.cast_succ] at hd
    exact hd.contDiffOn
  have hy' : y-x ≤ 3*h*j := by linarith [hy.2]
  have hyn : 0 ≤ y-x := sub_nonneg.mpr hy.1
  rw [he]
  apply (taylor_mean_remainder_bound hcont hy hder).trans
  apply le_trans _ (taylor_numeric hc hD' hh ha hb' j)
  gcongr

end LocalTaylor

section Integration

open MeasureTheory Filter
open scoped Real

lemma central_sampling (R : ℝ) (hR : 0 < R) :
    ∃ (K : ℕ) (v : ℕ → ℕ → ℝ), 1 ≤ K ∧
      ∀ j : ℕ, 1 ≤ j → ∀ F : ℝ → ℂ, bandLimited F →
      (∫ s : ℝ, ‖F s‖ / (1+s^2)) ≤ (2:ℝ)^j →
      ((Finset.range (K*j)).filter (fun i => (2:ℝ)^(50*j) * ‖F (v j i)‖ > 1)).card ≤ j →
      ∀ x : ℝ, |x| ≤ R*j → ‖F x‖ ≤ 2 * (1 / 2^44)^j := by
  obtain ⟨h, hh, happ⟩ := local_approximation R hR
  obtain ⟨K, hK, hb⟩ := grid_block R h hh
  refine ⟨K, grid R h, hK, fun j hj F hF hD hbad x hx => ?_⟩
  obtain ⟨a, ha, hblock⟩ := hb j hj x hx
  obtain ⟨s, hcard, hs⟩ := select_good ha _ hbad
  obtain ⟨p, hp, he, herr⟩ := happ j hj F hF hD x hx
  have hnear (k : ℕ) (hk : k ∈ s) : |x - grid R h j k| ≤ 3*h*j := by
    have hmem := hblock k (hs k hk).1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
    linarith [hmem.2]
  have hval (k : ℕ) (hk : k ∈ s) :
      ‖p.eval (grid R h j k : ℂ)‖ ≤ 2 * (1 / 2^50)^j := by
    have hgood : ‖F (grid R h j k)‖ ≤ (1 / 2^50)^j := by
      have hk' := le_of_not_gt (hs k hk).2
      rw [div_pow, one_pow, ← pow_mul, le_div_iff₀' (by positivity)]
      exact hk'
    have he' := herr _ (hblock k (hs k hk).1)
    calc
      _ ≤ ‖F (grid R h j k)‖ + ‖F (grid R h j k) - p.eval (grid R h j k : ℂ)‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (F (grid R h j k))
          (F (grid R h j k) - p.eval (grid R h j k : ℂ))
      _ ≤ _ := by linarith
  rw [← he]
  apply (interpolate_bound j s hcard (grid R h j) x h hh (grid_distance R h hh j) hnear
    p hp _ (by positivity) hval).trans
  rw [mul_left_comm, ← mul_pow]
  norm_num

set_option maxHeartbeats 1000000 in
/-- Integrate a single majorant across the two regions. -/
lemma localized_integral (P : Probe) (R : ℝ) (j : ℕ) (F : ℝ → ℂ) (hF : bandLimited F)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcenter : ∀ s : ℝ, |s| ≤ R*j → ‖F s‖ ≤ u)
    (htail : ∀ s : ℝ, R*j < |s| → ‖P.g j s‖ ≤ P.cost / (1 + s^2) * v) :
    ‖∫ s : ℝ, P.g j s * F s‖ ≤
      P.cost * u * π + P.cost * v * (∫ s : ℝ, ‖F s‖ / (1+s^2)) := by
  have hc := P.cost_pos
  let A := P.cost * u
  let B := P.cost * v
  have hi := integrable_inv_one_add_sq.const_mul A
  have hi' := (band_weighted hF).const_mul B
  have hab : Integrable (fun s : ℝ => A * (1+s^2)⁻¹ + B * (‖F s‖ / (1+s^2))) := hi.add hi'
  have h (s : ℝ) :
      ‖P.g j s * F s‖ ≤ A * (1+s^2)⁻¹ + B * (‖F s‖ / (1+s^2)) := by
    rw [norm_mul]
    rcases le_or_gt |s| (R*j) with hs | hs
    · apply le_add_of_le_of_nonneg _ (by unfold B; positivity)
      apply (mul_le_mul (P.decay j s) (hcenter s hs) (norm_nonneg _) (by positivity)).trans
      unfold A
      rw [div_eq_mul_inv]
      exact le_of_eq (by ring)
    · apply le_add_of_nonneg_of_le (by unfold A; positivity)
      apply (mul_le_mul_of_nonneg_right (htail s hs) (norm_nonneg _)).trans
      unfold B
      exact le_of_eq (by ring)
  calc
    _ ≤ ∫ s : ℝ, A * (1+s^2)⁻¹ + B * (‖F s‖ / (1+s^2)) :=
      norm_integral_le_of_norm_le hab (Eventually.of_forall h)
    _ = A * π + B * (∫ s : ℝ, ‖F s‖ / (1+s^2)) := by
      rw [integral_add hi hi', integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]

set_option maxHeartbeats 1000000 in
lemma probe_integral_bound (P : Probe) (R : ℝ) (j : ℕ) (F : ℝ → ℂ) (hF : bandLimited F)
    (hD : (∫ s : ℝ, ‖F s‖ / (1+s^2)) ≤ (2:ℝ)^j)
    (hcenter : ∀ s : ℝ, |s| ≤ R*j → ‖F s‖ ≤ 2 * (1 / 2^44)^j)
    (htail : ∀ s : ℝ, R*j < |s| → ‖P.g j s‖ ≤ P.cost / (1 + s^2) * (1 / 2^50)^j) :
    ‖∫ s : ℝ, P.g j s * F s‖ ≤ (2 * P.cost * π + P.cost) * (1 / 2^44)^j := by
  have hc := P.cost_pos
  let A := P.cost * (2 * (1 / 2^44)^j)
  let B := P.cost * (1 / 2^50)^j
  calc
    _ ≤ A * π + B * (∫ s : ℝ, ‖F s‖ / (1+s^2)) :=
      localized_integral P R j F hF (2 * (1 / 2^44)^j) ((1 / 2^50)^j)
        (by positivity) (by positivity) hcenter htail
    _ ≤ A * π + B * 2^j := add_le_add_right
      (mul_le_mul_of_nonneg_left hD (by unfold B; positivity)) _
    _ ≤ _ := by
      have htail' : B * 2^j ≤ P.cost * (1 / 2^44)^j := by
        unfold B
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) j) hc.le
      rw [add_mul]
      refine add_le_add ?_ htail'
      unfold A
      exact le_of_eq (by ring)

end Integration

end Annulus.Sampling

namespace Annulus
open Sampling MeasureTheory Filter
open scoped Real

theorem stable_probe :
    ∃ (P : Probe) (K : ℕ) (grid : ℕ → ℕ → ℝ), 1 ≤ K ∧
    ∀ᶠ j : ℕ in Filter.atTop, ∀ F : ℝ → ℂ, bandLimited F →
     (∫ s : ℝ, ‖F s‖ / (1+s^2)) ≤ (2:ℝ)^j →
     ((Finset.range (K*j)).filter (fun i => (2:ℝ)^(50*j) * ‖F (grid j i)‖ > 1)).card ≤ j →
     (2:ℝ)^(35*j+6*j) * ‖∫ s : ℝ, P.g j s * F s‖ ≤ 1 := by
  obtain ⟨P, R, hR, ht⟩ := exists_probe
  obtain ⟨K, v, hK, hs⟩ := central_sampling R hR
  refine ⟨P, K, v, hK, ?_⟩
  have ha : ∀ᶠ j : ℕ in atTop, 2 * P.cost * π + P.cost ≤ (8:ℝ)^j :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 8)).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, ha] with j hj hA
  intro F hF hD hbad
  have hb := probe_integral_bound P R j F hF hD (hs j hj F hF hD hbad) (ht j hj)
  calc
    _ ≤ (2:ℝ)^(35*j+6*j) * (8^j * (1 / 2^44)^j) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hA (by positivity)))
        (by positivity)
    _ = 1 := by
      rw [← Nat.add_mul, pow_mul, ← mul_pow, ← mul_pow]
      norm_num

end Annulus
