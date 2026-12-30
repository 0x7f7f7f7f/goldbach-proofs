import Conjectures.EdgePublic.GeoPotentialRangeGeometry.GaussianBounds

noncomputable section
open Filter Topology MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Real
namespace PotentialRange
variable {d : ℕ}

namespace GaussianPair

def phase (v ξ : Flat d) : ℝ := (Real.fourierChar ⟪ξ,v⟫ : ℂ).re

def gauss (t : ℝ) (z : Flat d) : ℝ := Real.exp (-t * ‖z‖^2)

def hat (t : ℝ) (ξ : Flat d) : ℝ :=
  (π / t)^((d:ℝ)/2) * Real.exp (-π^2 * ‖ξ‖^2 / t)

theorem phase_bound (v ξ : Flat d) : |phase v ξ| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (by simp)

theorem phase_cont {X : Type*} [TopologicalSpace X] {f g : X → Flat d}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => phase (f x) (g x)) :=
  Complex.continuous_re.comp (continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (hg.inner hf)))

theorem gauss_int {t : ℝ} (ht : 0 < t) : Integrable (gauss t : Flat d → ℝ) := by
  apply Integrable.of_integral_ne_zero
  unfold gauss
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
  positivity

theorem gauss_fourier {t : ℝ} (ht : 0 < t) (ξ : Flat d) :
    𝓕 (fun z : Flat d => (gauss t z : ℂ)) ξ = (hat t ξ : ℂ) := by
  have e : (fun z : Flat d => (gauss t z : ℂ)) =
      fun z : Flat d => Complex.exp (-(t : ℂ) * ‖z‖^2) := by
    ext1 z
    simp [gauss]
  rw [e, fourier_gaussian_innerProductSpace (b := (t : ℂ)) (by simpa)]
  unfold hat
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
  simp [Flat]

theorem phase_gauss {t : ℝ} (ht : 0 < t) (v ξ : Flat d) :
    (∫ z, phase (v-z) ξ * gauss t z) = phase v ξ * hat t ξ := by
  have hi := (Real.fourierIntegral_convergent_iff (f := fun z : Flat d => (gauss t z : ℂ)) ξ).2
    (gauss_int ht).ofReal
  let c : ℂ := Real.fourierChar ⟪ξ,v⟫
  have he := Complex.reCLM.integral_comp_comm (hi.const_mul c)
  rw [integral_const_mul, ← Real.fourier_eq, gauss_fourier ht] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    simp only [Complex.reCLM_apply, Circle.smul_def, smul_eq_mul, ← mul_assoc, c,
      ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, phase, inner_sub_right,
      real_inner_comm ξ z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · simp [c, phase]

theorem phase_inv (H : Flat d → ℝ) (hH : Integrable H) (v : Flat d) :
    (𝓕⁻ (fun ξ => (H ξ : ℂ)) v).re = ∫ ξ, phase v ξ * H ξ := by
  have hi : Integrable (fun ξ => Real.fourierChar ⟪ξ,v⟫ • (H ξ : ℂ)) := by
    simpa only [inner_neg_right, neg_neg] using
      ((Real.fourierIntegral_convergent_iff (f := fun ξ => (H ξ : ℂ)) (-v)).2 hH.ofReal)
  rw [Real.fourierInv_eq]
  exact (Complex.reCLM.integral_comp_comm hi).symm.trans (by
    apply integral_congr_ae
    filter_upwards with ξ
    simp [phase, Circle.smul_def])

theorem conv_gauss {t : ℝ} (ht : 0 < t) {H K : Flat d → ℝ} (hH : Integrable H)
    (hK : ∀ z, K z = (𝓕⁻ (fun ξ => (H ξ : ℂ)) z).re) (v : Flat d) :
    (∫ z, K (v-z) * gauss t z) = ∫ ξ, phase v ξ * H ξ * hat t ξ := by
  let f (z ξ : Flat d) := phase (v-z) ξ * H ξ * gauss t z
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine ((gauss_int ht).norm.mul_prod hH.norm).mono ?_ ?_
    · exact ((phase_cont (continuous_const.sub continuous_fst) continuous_snd).aestronglyMeasurable.mul
        hH.1.comp_snd).mul (gauss_int ht).1.comp_fst
    filter_upwards with ⟨z, ξ⟩
    simp only [Function.uncurry_apply_pair, f, norm_mul, Real.norm_eq_abs, abs_abs]
    rw [mul_comm |gauss t z|]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (phase_bound _ _)
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    simp only [f, hK, phase_inv H hH, integral_mul_const]
  · apply integral_congr_ae
    filter_upwards with ξ
    simp only [f, mul_right_comm _ (H ξ), integral_mul_const, phase_gauss ht]

def mix (a b c t : ℝ) : ℝ :=
  t^(a-1) * (Real.exp (-(b*t)) - c * Real.exp (-t))

def direct (a b t : ℝ) : ℝ := t^(a-1) * Real.exp (-(b*t))

def flux (a b L : ℝ) (ξ : Flat d) (t : ℝ) : ℝ := direct a b t * hat (L*t) ξ

def SameSign (F : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 ≤ F t) ∨ (∀ t : ℝ, 0 < t → F t ≤ 0)

theorem sameSign_mix (a b c : ℝ) (hc : c = 0 ∨ c = 1) : SameSign (mix a b c) := by
  rcases hc with rfl | rfl
  · left
    intro t ht
    simp only [mix, zero_mul, sub_zero]
    positivity
  by_cases hb : b ≤ 1
  · left
    intro t ht
    simp only [mix, one_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  · right
    intro t ht
    simp only [mix, one_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))

theorem sameSign_abs {F : ℝ → ℝ} (h : SameSign F) :
    (∫ t in Ioi (0:ℝ), ‖F t‖) = ‖∫ t in Ioi (0:ℝ), F t‖ := by
  rcases h with h | h
  · have he : 0 ≤ᵐ[volume.restrict (Ioi 0)] F :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae he)]
    exact integral_congr_ae (he.mono fun _ ht => Real.norm_of_nonneg ht)
  · have he : F ≤ᵐ[volume.restrict (Ioi 0)] 0 :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht
    rw [Real.norm_of_nonpos (integral_nonpos_of_ae he), ← integral_neg]
    exact integral_congr_ae (he.mono fun _ ht => Real.norm_of_nonpos ht)

theorem weighted_swap {B : Flat d → ℝ} {F : Flat d → ℝ → ℝ} (hB : Measurable B)
    (hF : Measurable (Function.uncurry F)) (hs : ∀ x, SameSign (F x))
    (hi : ∀ᵐ x, IntegrableOn (F x) (Ioi 0))
    (hp : Integrable (fun x => B x * ∫ t in Ioi (0:ℝ), F x t)) :
    (∫ x, B x * ∫ t in Ioi (0:ℝ), F x t) =
      ∫ t in Ioi (0:ℝ), ∫ x, B x * F x t := by
  let W (x : Flat d) (t : ℝ) := B x * F x t
  have hw : Integrable (Function.uncurry W) (volume.prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable (Function.uncurry W) := (hB.comp measurable_fst).mul hF
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hi] with x hx
      exact (Integrable.const_mul hx (B x))
    · refine hp.norm.congr ?_
      filter_upwards with x
      simp only [Function.uncurry_apply_pair, W, norm_mul, integral_const_mul, sameSign_abs (hs x)]
  simpa only [W, integral_const_mul] using integral_integral_swap hw

theorem point_mix {a b L c : ℝ} (hL : 0 < L) {H K : Flat d → ℝ}
    (hH : Integrable H) (hK : ∀ z, K z = (𝓕⁻ (fun ξ => (H ξ : ℂ)) z).re)
    (hKi : Integrable K) (hm : c * (∫ z, K z) = 0) (v : Flat d) {t : ℝ} (ht : 0 < t) :
    (∫ z, K (v-z) * mix a (b + L*‖z‖^2) c t) =
      ∫ ξ, phase v ξ * H ξ * flux a b L ξ t := by
  have hkt : Integrable (fun z => K (v-z)) :=
    (volume.measurePreserving_sub_left v).integrable_comp_of_integrable hKi
  have hg : Integrable (fun z => K (v-z) * gauss (L*t) z) := by
    refine hkt.mono (hkt.1.mul (gauss_int (mul_pos hL ht)).1) ?_
    filter_upwards with z
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [gauss, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp [mul_nonneg hL.le ht.le]) (sq_nonneg _)
  let D := t^(a-1) * Real.exp (-t)
  calc
    _ = ∫ z, direct a b t * (K (v-z) * gauss (L*t) z) - D * c * K (v-z) := by
      apply integral_congr_ae
      filter_upwards with z
      unfold mix direct gauss D
      rw [show -((b + L*‖z‖^2)*t) = -(b*t) + -(L*t)*‖z‖^2 by ring, Real.exp_add]
      ring
    _ = direct a b t * (∫ z, K (v-z) * gauss (L*t) z) := by
      rw [integral_sub (hg.const_mul _) (hkt.const_mul _), integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self K volume v, mul_assoc, hm, mul_zero, sub_zero]
    _ = _ := by
      rw [conv_gauss (mul_pos hL ht) hH hK v, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      unfold flux
      ring

theorem radial_pair {a b L c m k : ℝ} (hc : c = 0 ∨ c = 1) (hL : 0 < L)
    (hm : 0 < m) {H K f T : Flat d → ℝ} (v : Flat d)
    (hH : Integrable H) (hHc : Continuous H)
    (hK : ∀ z, K z = (𝓕⁻ (fun ξ => (H ξ : ℂ)) z).re)
    (hKi : Integrable K) (hKc : Continuous K)
    (hmc : c * (∫ z, K z) = 0) (hmk : k * (∫ z, K z) = 0)
    (hi : Integrable (fun z => K (v-z)*f z))
    (hF : ∀ᵐ z : Flat d, IntegrableOn (mix a (b + L*‖z‖^2) c) (Ioi 0) ∧
      f z - k = m * ∫ t in Ioi (0:ℝ), mix a (b + L*‖z‖^2) c t)
    (hT : Integrable T)
    (hS : ∀ᵐ ξ : Flat d, IntegrableOn (flux a b L ξ) (Ioi 0) ∧
      H ξ * (∫ t in Ioi (0:ℝ), flux a b L ξ t) = T ξ) :
    frConv K f v = m * ∫ ξ, phase v ξ * T ξ := by
  let B (z : Flat d) := K (v-z)
  let F (z : Flat d) := mix a (b + L*‖z‖^2) c
  have hB : Integrable B :=
    (volume.measurePreserving_sub_left v).integrable_comp_of_integrable hKi

  have he : (fun z => B z * ∫ t in Ioi (0:ℝ), F z t) =ᵐ[volume]
      (fun z => (K (v-z)*f z - k * B z)/m) := by
    filter_upwards [hF] with z hz
    rw [eq_div_iff hm.ne']
    change K (v-z) * (∫ t in Ioi (0:ℝ), mix a (b + L*‖z‖^2) c t) * m = _
    rw [mul_assoc, mul_comm _ m, ← hz.2]
    unfold B
    ring
  have hp := ((hi.sub (hB.const_mul k)).div_const m).congr he.symm
  have hp' := weighted_swap (B := B) (F := F) (by unfold B; fun_prop)
    (by unfold Function.uncurry F mix; fun_prop) (fun z => sameSign_mix _ _ _ hc)
    (hF.mono fun _ h => h.1) hp
  let R (ξ : Flat d) := phase v ξ * H ξ
  have he' : (fun ξ => R ξ * ∫ t in Ioi (0:ℝ), flux a b L ξ t) =ᵐ[volume]
      (fun ξ => phase v ξ * T ξ) := by
    filter_upwards [hS] with ξ hξ
    simp only [R, mul_assoc, hξ.2]
  have hi' : Integrable (fun ξ => phase v ξ * T ξ) := by
    refine hT.mono ((phase_cont continuous_const continuous_id).aestronglyMeasurable.mul hT.1) ?_
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (phase_bound _ _)

  have hR : Measurable R := ((phase_cont continuous_const continuous_id).mul hHc).measurable
  have hs' : ∀ ξ : Flat d, SameSign (flux a b L ξ) := by
    intro ξ
    left
    intro t ht
    unfold flux hat direct
    positivity
  have hq := weighted_swap (F := flux a b L) hR
    (by unfold Function.uncurry flux direct hat; fun_prop) hs'
    (hS.mono fun _ h => h.1) (hi'.congr he'.symm)
  rw [← integral_congr_ae he', hq]
  have heq : frConv K f v = m * ∫ z, B z * ∫ t in Ioi (0:ℝ), F z t := by
    rw [integral_congr_ae he, integral_div, integral_sub hi (hB.const_mul k),
      integral_const_mul, show (∫ z, B z) = ∫ z, K z from integral_sub_left_eq_self K volume v,
      hmk, sub_zero, mul_div_cancel₀ _ hm.ne']
    rfl
  rw [heq, hp']
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => point_mix hL hH hK hKi hmc v ht

def profile (a u : ℝ) :=
  ∫ t in Ioi (0:ℝ), direct a 1 t * Real.exp (-u/t)

theorem direct_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), direct a b t) = (1/b)^a * Real.Gamma a :=
  Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb

theorem direct_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (direct a b) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [direct_eval ha hb]
  positivity

theorem profile_zero {a : ℝ} (ha : 0 < a) : profile a 0 = Real.Gamma a := by
  simp [profile, direct_eval ha zero_lt_one]

theorem profile_bounds {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    0 < profile a u ∧ profile a u ≤ Real.Gamma a := by
  let F (t : ℝ) := direct a 1 t * Real.exp (-u/t)
  have hF (t : ℝ) (ht : 0 < t) : 0 < F t := by unfold F direct; positivity
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] F :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hF t ht).le
  have hle : F ≤ᵐ[volume.restrict (Ioi 0)] direct a 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : 0 < t := ht
    apply mul_le_of_le_one_right (show 0 ≤ direct a 1 t by unfold direct; positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) h.le)
  have hi : IntegrableOn F (Ioi 0) := by
    refine (direct_int ha zero_lt_one).mono' (by unfold F direct; fun_prop) ?_
    filter_upwards [hpos, hle] with t ht ht'
    rwa [Real.norm_of_nonneg ht]
  constructor
  · have he : Function.support F ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun t ht => (hF t ht).ne'
    exact (setIntegral_pos_iff_support_of_nonneg_ae hpos hi).mpr (by simp [he])
  · have he := integral_mono_ae hi (direct_int ha zero_lt_one) hle
    rw [direct_eval ha zero_lt_one, div_one, Real.one_rpow, one_mul] at he
    exact he

theorem flux_eval (a b : ℝ) {L : ℝ} (hL : 0 < L) (ξ : Flat d) :
    (∫ t in Ioi (0:ℝ), flux a b L ξ t) = (π/L)^((d:ℝ)/2) *
      ∫ t in Ioi (0:ℝ), direct (a-(d:ℝ)/2) b t * Real.exp (-(π^2*‖ξ‖^2/L)/t) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht'
  have ht : 0 < t := ht'
  dsimp only
  unfold flux direct hat
  rw [show π/(L*t) = π/L/t by field_simp,
    Real.div_rpow (show 0 ≤ π/L by positivity) ht.le,
    show a - (d:ℝ)/2 - 1 = (a-1) - (d:ℝ)/2 by ring,
    Real.rpow_sub ht (a-1) ((d:ℝ)/2),
    show -π^2 * ‖ξ‖^2 / (L*t) = -(π^2*‖ξ‖^2/L)/t by field_simp]
  ring

def responseDensity (a b L : ℝ) (H : Flat d → ℝ) (ξ : Flat d) : ℝ :=
  H ξ * ((π/L)^((d:ℝ)/2) * profile a (b*(π^2*‖ξ‖^2/L)))

theorem density_int {a b L : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hL : 0 < L) {H : Flat d → ℝ}
    (hH : Integrable H) : Integrable (responseDensity a b L H) := by
  have hmeas : StronglyMeasurable (fun ξ : Flat d => profile a (b*(π^2*‖ξ‖^2/L))) := by
    apply StronglyMeasurable.integral_prod_right
    unfold Function.uncurry direct
    exact Measurable.stronglyMeasurable (by fun_prop)
  refine (hH.norm.mul_const ((π/L)^((d:ℝ)/2) * Real.Gamma a)).mono' ?_ ?_
  · exact hH.1.mul (aestronglyMeasurable_const.mul hmeas.aestronglyMeasurable)
  filter_upwards with ξ
  obtain ⟨hp, hb'⟩ := profile_bounds ha (show 0 ≤ b*(π^2*‖ξ‖^2/L) by positivity)
  rw [responseDensity, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤
    (π/L)^((d:ℝ)/2) * profile a (b*(π^2*‖ξ‖^2/L)))]
  gcongr

theorem flux_symbol {s b L : ℝ} (hsd : s < (d:ℝ)) (hb : 0 ≤ b) (hL : 0 < L)
    (χ : Window d) (j : ℕ) {ξ : Flat d} (hξ : ξ ≠ 0) :
    IntegrableOn (flux (s/2) b L ξ) (Ioi 0) ∧
    χ.symbol s j ξ * (∫ t in Ioi (0:ℝ), flux (s/2) b L ξ t) =
      (L/π^2)^(((d:ℝ)-s)/2) * responseDensity (((d:ℝ)-s)/2) b L (χ.low j) ξ := by
  let n := ((d:ℝ)-s)/2
  let u := π^2*‖ξ‖^2/L
  have hn : 0 < n := by unfold n; linarith
  have hr := norm_pos_iff.mpr hξ
  have hu : 0 < u := by unfold u; positivity
  have he : (∫ t in Ioi (0:ℝ), flux (s/2) b L ξ t) =
      (π/L)^((d:ℝ)/2) * ((1/u)^n * profile n (b*u)) := by
    rw [flux_eval _ _ hL, show s/2 - (d:ℝ)/2 = -n by unfold n; ring]
    exact congrArg (fun r => (π/L)^((d:ℝ)/2) * r) (flip_tail n b hu)
  constructor
  · apply Integrable.of_integral_ne_zero
    rw [he]
    have hp := (profile_bounds hn (mul_nonneg hb hu.le)).1
    positivity
  · have hk : ‖ξ‖^((d:ℝ)-s) * (1/u)^n = (L/π^2)^n := by
      rw [show (d:ℝ) - s = 2 * n by unfold n; ring, Real.rpow_mul hr.le, Real.rpow_two,
        ← Real.mul_rpow (sq_nonneg _) (by positivity), show ‖ξ‖^2 * (1/u) = L/π^2 by
          unfold u; field_simp]
    rw [he, Window.symbol, responseDensity, ← hk]
    unfold n u
    ring

theorem flux_density {s L : ℝ} (hsd : s < (d:ℝ)) (hL : 0 < L)
    (χ : Window d) (j : ℕ) (ξ : Flat d) :
    IntegrableOn (flux ((d:ℝ)-s/2) 1 L ξ) (Ioi 0) ∧
    χ.low j ξ * (∫ t in Ioi (0:ℝ), flux ((d:ℝ)-s/2) 1 L ξ t) =
      responseDensity (((d:ℝ)-s)/2) 1 L (χ.low j) ξ := by
  have hn : 0 < ((d:ℝ)-s)/2 := by linarith
  have he : (∫ t in Ioi (0:ℝ), flux ((d:ℝ)-s/2) 1 L ξ t) =
      (π/L)^((d:ℝ)/2) * profile (((d:ℝ)-s)/2) (π^2*‖ξ‖^2/L) := by
    rw [flux_eval _ _ hL, show (d:ℝ)-s/2 - (d:ℝ)/2 = ((d:ℝ)-s)/2 by ring]
    rfl
  constructor
  · apply Integrable.of_integral_ne_zero
    rw [he]
    have hp := (profile_bounds hn (show 0 ≤ π^2*‖ξ‖^2/L by positivity)).1
    positivity
  · rw [he, responseDensity, one_mul]

def KernelFormula (s m : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → IntegrableOn (mix (s/2) (r^2) 1) (Ioi 0) ∧
    kernel s r - kernel s 1 = m * ∫ t in Ioi (0:ℝ), mix (s/2) (r^2) 1 t

theorem kernel_formula {s : ℝ} (hs : -2 < s) :
    ∃ m : ℝ, 0 < m ∧ KernelFormula s m := by
  obtain ⟨m, hm, hf⟩ := kernel_gamma hs
  refine ⟨m, hm, fun r hr => ?_⟩
  unfold mix
  simpa only [one_mul] using hf r hr

open WindowDecay

theorem kernel_response [NeZero d] {s m b L : ℝ} (hsd : s < (d:ℝ))
    (hm : 0 < m) (hf : KernelFormula s m) (χ : Window d) (decay : Decay s χ)
    (j : ℕ) (v : Flat d) (hb : 0 ≤ b) (hL : 0 < L)
    (R : Flat d → ℝ) (hR : ∀ᵐ z, 0 < R z ∧ (R z)^2 = b + L*‖z‖^2)
    (hi : Integrable (fun z => χ.A s j (v-z) * kernel s (R z))) :
    frConv (χ.A s j) (fun z => kernel s (R z)) v =
      m * (L/π^2)^(((d:ℝ)-s)/2) *
        ∫ ξ, phase v ξ * responseDensity (((d:ℝ)-s)/2) b L (χ.low j) ξ := by
  let n := ((d:ℝ)-s)/2
  have hn : 0 < n := by unfold n; linarith
  let T := responseDensity n b L (χ.low j)
  have hT : Integrable T := density_int hn hb hL (low_int χ j)

  have hF : ∀ᵐ z : Flat d, IntegrableOn (mix (s/2) (b + L*‖z‖^2) 1) (Ioi 0) ∧
      kernel s (R z) - kernel s 1 = m * ∫ t in Ioi (0:ℝ), mix (s/2) (b + L*‖z‖^2) 1 t := by
    filter_upwards [hR] with z hz
    rw [← hz.2]
    exact hf _ hz.1
  have hS : ∀ᵐ ξ : Flat d, IntegrableOn (flux (s/2) b L ξ) (Ioi 0) ∧
      χ.symbol s j ξ * (∫ t in Ioi (0:ℝ), flux (s/2) b L ξ t) = (L/π^2)^n * T ξ :=
    (volume.ae_ne 0).mono fun _ hξ => flux_symbol hsd hb hL χ j hξ
  have he := radial_pair (K := χ.A s j) (c := 1) (k := kernel s 1) (f := fun z => kernel s (R z))
    (Or.inr rfl) hL hm v (symbol_int hsd χ j) (symbol_cont hsd χ j) (fun _ => rfl)
    (decay.intA j) (decay.contA j) (by rw [decay.massA, mul_zero])
    (by rw [decay.massA, mul_zero]) hi hF (hT.const_mul ((L/π^2)^n)) hS
  rw [he, mul_assoc m]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  exact mul_left_comm _ _ _

theorem bias_sq (h : ℝ) (z : Flat d) : (bias h z)^2 = 1 + h^2/4 * ‖z‖^2 := by
  rw [bias, Real.sq_sqrt (by positivity)]
  ring

theorem bias_ge (h : ℝ) (z : Flat d) : 1 ≤ bias h z := by
  have hb : 0 ≤ bias h z := Real.sqrt_nonneg _
  nlinarith [bias_sq h z, show 0 ≤ h^2/4 * ‖z‖^2 by positivity]

theorem rho_formula {s : ℝ} (hsd : s < (d:ℝ)) (h : ℝ) (z : Flat d) :
    IntegrableOn (mix ((d:ℝ)-s/2) (1 + h^2/4 * ‖z‖^2) 0) (Ioi 0) ∧
      frRho s h z - 0 = (1/Real.Gamma ((d:ℝ)-s/2)) *
        ∫ t in Ioi (0:ℝ), mix ((d:ℝ)-s/2) (1 + h^2/4 * ‖z‖^2) 0 t := by
  have ha : 0 < (d:ℝ)-s/2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hp := lt_of_lt_of_le zero_lt_one (bias_ge h z)
  have hG := Real.Gamma_pos_of_pos ha
  have hm (a b : ℝ) : mix a b 0 = direct a b := by ext t; simp [mix, direct]
  rw [hm, ← bias_sq]
  refine ⟨direct_int ha (by positivity), ?_⟩
  rw [direct_eval ha (by positivity), one_div ((bias h z)^2), ← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_two, ← Real.rpow_mul hp.le, show 2 * -((d:ℝ)-s/2) = s-2*(d:ℝ) by ring,
    frRho, sub_zero, mul_left_comm, one_div, inv_mul_cancel₀ hG.ne', mul_one]

theorem rho_pair_int {s h : ℝ} (hsd : s < (d:ℝ))
    {K : Flat d → ℝ} (hK : Integrable K) (v : Flat d)
    (hRho : Integrable (frRho s h : Flat d → ℝ)) :
    Integrable (fun z => K (v-z) * frRho s h z) := by
  have hkm : Integrable (fun z => K (v-z)) :=
    (volume.measurePreserving_sub_left v).integrable_comp_of_integrable hK
  have hi : Integrable (fun z => K (v-z) * frRho s h z) := by
    refine hkm.mono (hkm.1.mul hRho.1) ?_
    filter_upwards with z
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    have hp := lt_of_lt_of_le zero_lt_one (bias_ge h z)
    rw [frRho, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (bias_ge h z)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact hi

theorem rho_response {s h : ℝ} (hsd : s < (d:ℝ)) (hh : 0 < h)
    (χ : Window d) (decay : Decay s χ) (j : ℕ) (v : Flat d)
    (hRho : Integrable (frRho s h : Flat d → ℝ)) :
    frConv (χ.J j) (frRho s h) v =
      (1/Real.Gamma ((d:ℝ)-s/2)) *
        ∫ ξ, phase v ξ * responseDensity (((d:ℝ)-s)/2) 1 (h^2/4) (χ.low j) ξ := by
  have ha : 0 < (d:ℝ)-s/2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hn : 0 < ((d:ℝ)-s)/2 := by linarith
  have hL : 0 < h^2/4 := by positivity
  have hi := rho_pair_int hsd (decay.intJ j) v hRho
  have he := radial_pair (K := χ.J j) (H := χ.low j) (f := frRho s h)
    (T := responseDensity (((d:ℝ)-s)/2) 1 (h^2/4) (χ.low j))
    (c := 0) (k := 0) (a := (d:ℝ)-s/2) (b := 1) (Or.inl rfl) hL
    (show 0 < 1/Real.Gamma ((d:ℝ)-s/2) by positivity) v (low_int χ j) (low_cont χ j)
    (fun _ => rfl) (decay.intJ j) (decay.contJ j) (zero_mul _) (zero_mul _) hi
    (ae_of_all _ (rho_formula hsd h)) (density_int hn zero_le_one hL (low_int χ j))
    (ae_of_all _ (flux_density hsd hL χ j))
  exact he

theorem point_response [NeZero d] {s m : ℝ} (hsd : s < (d:ℝ))
    (hm : 0 < m) (hf : KernelFormula s m) (χ : Window d) (decay : Decay s χ)
    (j : ℕ) (v : Flat d) (hi : Integrable (fun z => χ.A s j (v-z) * frKernel s z)) :
    frConv (χ.A s j) (frKernel s) v =
      m * (1/π^2)^(((d:ℝ)-s)/2) * (π^((d:ℝ)/2) * Real.Gamma (((d:ℝ)-s)/2)) * χ.J j v := by
  have hR : ∀ᵐ z : Flat d, 0 < ‖z‖ ∧ ‖z‖^2 = 0 + 1*‖z‖^2 :=
    (volume.ae_ne 0).mono fun _ hz => ⟨norm_pos_iff.mpr hz, by ring⟩
  have hk := kernel_response hsd hm hf χ decay j v le_rfl zero_lt_one (fun z => ‖z‖) hR hi
  have hn : 0 < ((d:ℝ)-s)/2 := by linarith
  have hj : χ.J j v = ∫ ξ, phase v ξ * χ.low j ξ := phase_inv _ (low_int χ j) _
  have he : (∫ ξ, phase v ξ * responseDensity (((d:ℝ)-s)/2) 0 1 (χ.low j) ξ) =
      (π^((d:ℝ)/2) * Real.Gamma (((d:ℝ)-s)/2)) * χ.J j v := by
    rw [hj, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [responseDensity, zero_mul, div_one, profile_zero hn]
    ring
  exact hk.trans (by rw [he, mul_assoc _ (_ * Real.Gamma _)])

theorem back_scale {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (h^2/4/π^2)^(x/2) = ((1:ℝ)/4/π^2)^(x/2) * h^x := by
  rw [show h^2/4/π^2 = (1/4/π^2)*h^2 by ring, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_two h, ← Real.rpow_mul hh.le, show (2:ℝ)*(x/2) = x by ring]

theorem back_response [NeZero d] {s m : ℝ} (hsd : s < (d:ℝ))
    (hm : 0 < m) (hf : KernelFormula s m) (χ : Window d) (decay : Decay s χ)
    (j : ℕ) (v : Flat d) {h : ℝ} (hh : 0 < h)
    (hi : Integrable (fun z => χ.A s j (v-z) * frBack s h z))
    (hRho : Integrable (frRho s h : Flat d → ℝ)) :
    frConv (χ.A s j) (frBack s h) v =
      m * ((1:ℝ)/4/π^2)^(((d:ℝ)-s)/2) * Real.Gamma ((d:ℝ)-s/2) * h^((d:ℝ)-s) *
        frConv (χ.J j) (frRho s h) v := by
  have hR : ∀ᵐ z : Flat d, 0 < bias h z ∧ (bias h z)^2 = 1 + h^2/4 * ‖z‖^2 :=
    ae_of_all _ fun z => ⟨lt_of_lt_of_le zero_lt_one (bias_ge h z), bias_sq h z⟩
  have hk := kernel_response hsd hm hf χ decay j v zero_le_one
    (show 0 < h^2/4 by positivity) (bias h) hR hi
  have hG := Real.Gamma_pos_of_pos (show 0 < (d:ℝ)-s/2 by
    linarith [Nat.cast_nonneg (α := ℝ) d])
  have hc (a b c e f : ℝ) (he : 0 < e) :
      a * (b * c) * f = a * b * e * c * (1/e * f) := by field_simp
  exact hk.trans (by
    rw [back_scale hh, rho_response hsd hh χ decay j v hRho]
    exact hc _ _ _ _ _ hG)

end GaussianPair

open GaussianPair in
theorem response_general {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s)
    (hsd : s < (d:ℝ)) (χ : Window d) (decay : Decay s χ) : Response s χ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨m, hm, hf⟩ := kernel_formula hs
  have hn : 0 < ((d:ℝ)-s)/2 := by linarith
  have ha : 0 < (d:ℝ)-s/2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨m * (1/π^2)^(((d:ℝ)-s)/2) * (π^((d:ℝ)/2) * Real.Gamma (((d:ℝ)-s)/2)),
    m * ((1:ℝ)/4/π^2)^(((d:ℝ)-s)/2) * Real.Gamma ((d:ℝ)-s/2),
    by positivity, by positivity, ?_⟩
  intro j v
  obtain ⟨hi, hb⟩ := response_integrable hd hs hsd χ decay j v
  refine ⟨hi, point_response hsd hm hf χ decay j v hi, ?_⟩
  intro h hh
  obtain ⟨hi', hrho⟩ := hb h hh
  exact ⟨hi', back_response hsd hm hf χ decay j v hh hi' hrho⟩

end PotentialRange
end
