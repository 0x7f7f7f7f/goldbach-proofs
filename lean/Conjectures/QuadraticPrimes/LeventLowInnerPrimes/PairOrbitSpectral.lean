import Conjectures.QuadraticPrimes.LpfBaseline.LpfAutomorphicKernel
import Conjectures.QuadraticPrimes.LpfBaseline.LpfAnalyticRemainder
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.ProjectivePhysicalLift
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.CorrelationReference

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Matrix MeasureTheory Set
open scoped MatrixGroups ComplexConjugate ContDiff

local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

section Covolume

open MeasureTheory.Measure
open scoped ENNReal Pointwise Topology

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h :=
    (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable
    (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

local instance : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

local instance (q : ℕ) : MulAction (CongruenceSubgroup.Gamma0 q) RealSL2 :=
  gamma0_frame_action q

theorem gamma0_frame_covolume_eq_half_pub (q : ℕ) [NeZero q] :
    (realSL2FrameHaar (gamma0FrameDomain q)).toReal =
      (volume (gamma0CuspDomain q)).toReal / 2 := by
  let p (g : RealSL2) := g • UpperHalfPlane.I
  let P := p ⁻¹' gamma0CuspDomain q
  have hp : MeasurePreserving p realSL2FrameHaar (volume : Measure UpperHalfPlane) :=
    gamma0_frame_projection_measurePreserving
  have hm : MeasurableSet P :=
    (gamma0_cusp_domain_measurable q).preimage hp.measurable
  have hP : realSL2FrameHaar P = volume (gamma0CuspDomain q) := by
    rw [← Measure.map_apply hp.measurable (gamma0_cusp_domain_measurable q), hp.map_eq]
  have hs : gamma0FrameEffective q (gamma0FrameSign q) = 1 :=
    Subtype.ext effective_modular_neg_one
  have hn : MeasurePreserving (fun g : RealSL2 => -g)
      realSL2FrameHaar realSL2FrameHaar := by
    simpa only [neg_mul, one_mul] using
      measurePreserving_mul_left realSL2FrameHaar (-1 : RealSL2)
  have hN : (fun g : RealSL2 => -g) ⁻¹' gamma0FrameDomain q =
      P \ halfPositiveFrames := by
    ext g
    have h := gamma0_frame_projection_action q (gamma0FrameSign q) g
    rw [gamma0_frame_sign_action, hs, one_smul] at h
    change ((-g) • UpperHalfPlane.I ∈ gamma0CuspDomain q ∧
      -g ∈ halfPositiveFrames) ↔
      (g • UpperHalfPlane.I ∈ gamma0CuspDomain q ∧ g ∉ halfPositiveFrames)
    rw [h, half_positive_frames_neg]
  have he := hn.measure_preimage (s := gamma0FrameDomain q)
    (hm.inter half_positive_frames_measurable).nullMeasurableSet
  rw [hN] at he
  have ht := measure_inter_add_sdiff
    (μ := realSL2FrameHaar) P half_positive_frames_measurable
  change realSL2FrameHaar (gamma0FrameDomain q) +
    realSL2FrameHaar (P \ halfPositiveFrames) = realSL2FrameHaar P at ht
  rw [he, hP] at ht
  have hf := (gamma0_frame_fundamental_domain q).2.ne
  have hr := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_add hf hf] at hr
  linarith only [hr]

theorem gamma0_frame_covolume_real_lower_pub (q : ℕ) [NeZero q] :
    (q : ℝ) / 32 ≤ (realSL2FrameHaar (gamma0FrameDomain q)).toReal := by
  obtain ⟨E, hE, hl⟩ := effective_gamma0_covolume_lower (NeZero.pos q)
  obtain ⟨hD, hf⟩ := gamma0_cusp_domain_fundamental q
  rw [hE.measure_eq hD] at hl
  have h := ENNReal.toReal_mono hf.ne hl
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h
  rw [gamma0_frame_covolume_eq_half_pub]
  linarith only [h]

theorem gamma0_frame_reciprocal_le (q : ℕ) [NeZero q] :
    1 / (realSL2FrameHaar (gamma0FrameDomain q)).toReal ≤ 32 / (q : ℝ) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  refine (one_div_le_one_div_of_le (by positivity)
    (gamma0_frame_covolume_real_lower_pub q)).trans_eq ?_
  field_simp <;> ring

end Covolume

/-! ## 标准光滑测试窗与谱常数 -/

def standardEdge (b x : ℝ) : ℝ :=
  Real.smoothTransition (4 * x - 1) * Real.smoothTransition (b - x)

theorem standardEdge_smooth (b : ℝ) : ContDiff ℝ ∞ (standardEdge b) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => 4 * x - 1) := by fun_prop
  have k : ContDiff ℝ ∞ (fun x : ℝ => b - x) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp h).mul
    (Real.smoothTransition.contDiff.comp k)

theorem standardEdge_range (b x : ℝ) : standardEdge b x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem standardEdge_support {b x : ℝ} (hx : standardEdge b x ≠ 0) :
    x ∈ Icc (1 / 5 : ℝ) b := by
  unfold standardEdge at hx
  have h := mul_ne_zero_iff.mp hx
  have h₁ : 0 < 4 * x - 1 :=
    lt_of_not_ge (fun he => h.1 (Real.smoothTransition.zero_of_nonpos he))
  have h₂ : 0 < b - x :=
    lt_of_not_ge (fun he => h.2 (Real.smoothTransition.zero_of_nonpos he))
  constructor <;> linarith only [h₁, h₂]

theorem standardEdge_one {b x : ℝ} (hx : 1 / 2 ≤ x) (hb : x ≤ b - 1) :
    standardEdge b x = 1 := by
  unfold standardEdge
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hx] : 1 ≤ 4 * x - 1),
    Real.smoothTransition.one_of_one_le (by linarith only [hb] : 1 ≤ b - x),
    one_mul]

def standardWindowTest2D (p : ℝ × ℝ) : ℂ :=
  ((standardEdge 4 p.1 * standardEdge 2 p.2 : ℝ) : ℂ)

def standardUnskewedTest (p : UnskewCoordinates) : ℂ :=
  standardWindowTest2D (p.2.1, p.2.2)

theorem standardWindowTest2D_smooth : ContDiff ℝ ∞ standardWindowTest2D := by
  have h : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => standardEdge 4 p.1 * standardEdge 2 p.2) :=
    ((standardEdge_smooth 4).comp contDiff_fst).mul
      ((standardEdge_smooth 2).comp contDiff_snd)
  exact Complex.ofRealCLM.contDiff.comp h

theorem standardUnskewedTest_smooth : ContDiff ℝ ∞ standardUnskewedTest :=
  standardWindowTest2D_smooth.comp contDiff_snd

theorem standardWindowTest2D_support :
    Function.support standardWindowTest2D ⊆
      Icc (1 / 5 : ℝ) 4 ×ˢ Icc (1 / 5 : ℝ) 2 := by
  intro p hp
  change ((standardEdge 4 p.1 * standardEdge 2 p.2 : ℝ) : ℂ) ≠ 0 at hp
  have h := mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp hp)
  exact ⟨standardEdge_support h.1, standardEdge_support h.2⟩

theorem standardUnskewedTest_support :
    Function.support standardUnskewedTest ⊆ unskewedWindowStrip := by
  intro p hp
  have h : p.2 ∈ Function.support standardWindowTest2D := hp
  exact ⟨mem_univ _, standardWindowTest2D_support h⟩

theorem standardWindowTest2D_core {s t : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Icc (1 / 2 : ℝ) 1) : standardWindowTest2D (s, t) = 1 := by
  have h₁ : standardEdge 4 s = 1 :=
    standardEdge_one hs.1 (by linarith only [hs.2])
  have h₂ : standardEdge 2 t = 1 :=
    standardEdge_one ht.1 (by linarith only [ht.2])
  simp [standardWindowTest2D, h₁, h₂]

theorem standardWindowTest2D_range (p : ℝ × ℝ) :
    0 ≤ (standardWindowTest2D p).re ∧ (standardWindowTest2D p).im = 0 ∧
      ‖standardWindowTest2D p‖ ≤ 1 := by
  have ha := standardEdge_range 4 p.1
  have hb := standardEdge_range 2 p.2
  have h := mul_nonneg ha.1 hb.1
  refine ⟨h, rfl, ?_⟩
  rw [standardWindowTest2D, Complex.norm_real, Real.norm_of_nonneg h]
  exact mul_le_one₀ ha.2 hb.1 hb.2

def standardDerivativeBound (j k : ℕ) : ℝ :=
  (bounded_unskewed_weight_derivatives standardUnskewedTest_smooth j k).choose

def standardWindowBound : ℝ :=
  1 + standardDerivativeBound 0 32 + standardDerivativeBound 16 0

theorem standardWindowBound_spec :
    0 ≤ standardWindowBound ∧ ∀ p ∈ normalizedWindowRectangle,
      ‖standardUnskewedTest p‖ ≤ standardWindowBound ∧
      ‖(unskewedAngular^[32]) standardUnskewedTest p‖ ≤ standardWindowBound ∧
      ‖(unskewedLaplacian^[16]) standardUnskewedTest p‖ ≤ standardWindowBound := by
  have h :=
    (bounded_unskewed_weight_derivatives standardUnskewedTest_smooth 0 32).choose_spec
  have k :=
    (bounded_unskewed_weight_derivatives standardUnskewedTest_smooth 16 0).choose_spec
  have ha : 0 ≤ standardDerivativeBound 0 32 := h.1
  have hb : 0 ≤ standardDerivativeBound 16 0 := k.1
  unfold standardWindowBound
  refine ⟨by positivity, fun p hp => ?_⟩
  exact ⟨(standardWindowTest2D_range p.2).2.2.trans (by linarith only [ha, hb]),
    (show ‖(unskewedAngular^[32]) standardUnskewedTest p‖ ≤
      standardDerivativeBound 0 32 from h.2 p hp).trans (by linarith only [hb]),
    (show ‖(unskewedLaplacian^[16]) standardUnskewedTest p‖ ≤
      standardDerivativeBound 16 0 from k.2 p hp).trans (by linarith only [ha])⟩

def standardFrameWindow (Y : ℝ) : RealSL2 → ℂ :=
  unskewedFrameTest Y standardUnskewedTest

def pairSpectralFactor (C η Y Z₀ Z₁ Z₂ : ℝ) : ℝ :=
  C * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ η

def StandardAutomorphicBound (C η : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] {Y Z₀ Z₁ Z₂ : ℝ},
    1 ≤ Y → 1 ≤ Z₀ → 1 ≤ Z₁ → 1 ≤ Z₂ → Y ≤ Z₀ * Z₁ * Z₂ →
    ∀ {ι κ : Type} (I : Finset ι) (J : Finset κ)
      (x : ι → RealSL2) (y : κ → RealSL2) (a : ι → ℂ) (b : κ → ℂ),
    ‖finiteKernelPair (centeredFrameTestKernel q (standardFrameWindow Y))
      I J x y a b‖ ≤
      pairSpectralFactor C η Y Z₀ Z₁ Z₂ *
        (Real.sqrt (finitePointReferenceEnergy q Z₁ I x a) *
         Real.sqrt (finitePointReferenceEnergy q Z₂ J y b))

theorem uniform_standard_automorphic_normalized_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ StandardAutomorphicBound C η := by
  obtain ⟨hB, h⟩ := standardWindowBound_spec
  obtain ⟨C, hC, hmain⟩ := uniform_finite_automorphic_normalized_test
    (fun _ : Unit => standardUnskewedTest)
    (fun _ => standardUnskewedTest_smooth)
    (fun _ => standardUnskewedTest_support) hB hη
    (fun _ p hp => (h p hp).1)
    (fun _ p hp => (h p hp).2.1)
    (fun _ p hp => (h p hp).2.2)
  refine ⟨C, hC, ?_⟩
  intro q _ Y Z₀ Z₁ Z₂ hY h₀ h₁ h₂ hZ ι κ I J x y a b
  exact hmain q () hY h₀ h₁ h₂ hZ I J x y a b

def standardWindowMass (Y : ℝ) : ℂ :=
  ∫ g, standardFrameWindow Y g ∂realSL2FrameHaar

theorem standardWindowMass_le {Y : ℝ} (hY : 1 ≤ Y) :
    ‖standardWindowMass Y‖ ≤ 40 * Y := by
  have hy := zero_lt_one.trans_le hY
  let E := frameHorizontalStrip 0 4 (1 / (10 * Y))
  have hv : realSL2FrameHaar E = ENNReal.ofReal (40 * Y) := by
    unfold E
    rw [real_sl2_frame_horizontal_strip_volume (by positivity),
      one_div, one_div, inv_inv,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 - 0)]
    congr 1
    ring
  letI : IsFiniteMeasure (realSL2FrameHaar.restrict E) :=
    isFiniteMeasure_restrict.mpr (by rw [hv]; exact ENNReal.ofReal_ne_top)
  have hz (g : RealSL2) (hg : g ∉ E) : standardFrameWindow Y g = 0 := by
    by_contra hn
    let z := g • UpperHalfPlane.I
    have hm : (z.re, Y * z.im) ∈ Icc (1 / 5 : ℝ) 4 ×ˢ Icc (1 / 5 : ℝ) 2 :=
      standardWindowTest2D_support
        (show (z.re, Y * z.im) ∈ Function.support standardWindowTest2D from hn)
    have ht : 1 / 5 ≤ Y * z.im := hm.2.1
    apply hg
    refine ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 5).trans hm.1.1, hm.1.2⟩, ?_⟩
    change 1 / (10 * Y) < z.im
    exact (div_lt_iff₀ (by positivity : 0 < 10 * Y)).mpr
      (by nlinarith only [ht])
  have hnorm (g : RealSL2) : ‖standardFrameWindow Y g‖ ≤ 1 :=
    (standardWindowTest2D_range
      ((g • UpperHalfPlane.I).re, Y * (g • UpperHalfPlane.I).im)).2.2
  have h : ‖∫ g, standardFrameWindow Y g ∂(realSL2FrameHaar.restrict E)‖ ≤
      1 * (realSL2FrameHaar.restrict E).real univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hnorm)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, one_mul, measureReal_def,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hv,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-! ## 平方自由模数与整数稳定子 -/

abbrev pairLcm (q₁ q₂ : ℕ) := Nat.lcm q₁ q₂

abbrev pairGcd (q₁ q₂ : ℕ) := Nat.gcd q₁ q₂

theorem pairGcd_dvd_pairLcm (a b : ℕ) : pairGcd a b ∣ pairLcm a b :=
  (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

theorem pairLcm_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (pairLcm a b) := by
  have hn := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have h (n : ℕ) (hs : Squarefree n) (hd : n ∣ pairLcm a b) :
      n ∣ ∏ p ∈ (pairLcm a b).primeFactors, p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn)
  exact Squarefree.squarefree_of_dvd
    (Nat.lcm_dvd (h a ha (Nat.dvd_lcm_left a b)) (h b hb (Nat.dvd_lcm_right a b)))
    (Nat.squarefree_prod_primeFactors (pairLcm a b))

theorem pair_level_eq {a b s : ℕ} (hs : s ∣ pairGcd a b) :
    pairLcm a b * (pairGcd a b / s) = a * b / s := by
  rw [← Nat.mul_div_assoc _ hs, mul_comm, Nat.gcd_mul_lcm]

theorem pair_det (g : SL2Z) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

def pairDelta (L e : ℕ) : Subgroup SL2Z where
  carrier := {g | (L : ℤ) ∣ g 1 0 ∧ (e : ℤ) ∣ g 0 1}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (L : ℤ) ∣ g 1 0 ∧ (e : ℤ) ∣ g 0 1 at hg
    change (L : ℤ) ∣ h 1 0 ∧ (e : ℤ) ∣ h 0 1 at hh
    change (L : ℤ) ∣ (g * h) 1 0 ∧ (e : ℤ) ∣ (g * h) 0 1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨dvd_add (dvd_mul_of_dvd_left hg.1 _) (dvd_mul_of_dvd_right hh.1 _),
      dvd_add (dvd_mul_of_dvd_right hh.2 _) (dvd_mul_of_dvd_left hg.2 _)⟩
  inv_mem' := by
    intro g hg
    change (L : ℤ) ∣ g 1 0 ∧ (e : ℤ) ∣ g 0 1 at hg
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact ⟨dvd_neg.mpr hg.1, dvd_neg.mpr hg.2⟩

theorem mem_pairDelta {L e : ℕ} {g : SL2Z} :
    g ∈ pairDelta L e ↔ (L : ℤ) ∣ g 1 0 ∧ (e : ℤ) ∣ g 0 1 := Iff.rfl

theorem pair_gamma_dvd {L e : ℕ} (g : CongruenceSubgroup.Gamma0 (L * e)) :
    (e : ℤ) * (L : ℤ) ∣ g.val 1 0 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  rwa [Nat.cast_mul, mul_comm (L : ℤ)] at h

def deltaToGamma {L e : ℕ} (g : pairDelta L e) :
    CongruenceSubgroup.Gamma0 (L * e) := by
  have h := mem_pairDelta.mp g.property
  let m : SL2Z := ⟨!![g.val 0 0, g.val 0 1 / (e : ℤ);
    (e : ℤ) * g.val 1 0, g.val 1 1], by
      rw [Matrix.det_fin_two_of, ← mul_assoc _ (e : ℤ), Int.ediv_mul_cancel h.2]
      exact pair_det g.val⟩
  refine ⟨m, ?_⟩
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul, mul_comm (L : ℤ)]
  exact mul_dvd_mul (dvd_refl (e : ℤ)) h.1

def gammaToDelta {L e : ℕ} [NeZero e]
    (g : CongruenceSubgroup.Gamma0 (L * e)) : pairDelta L e := by
  have h := pair_gamma_dvd g
  have hc : (e : ℤ) ∣ g.val 1 0 := (dvd_mul_right _ _).trans h
  refine ⟨⟨!![g.val 0 0, (e : ℤ) * g.val 0 1;
    g.val 1 0 / (e : ℤ), g.val 1 1], ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of, mul_comm (e : ℤ), mul_assoc, Int.mul_ediv_cancel' hc]
    exact pair_det g.val
  · refine mem_pairDelta.mpr ⟨?_, dvd_mul_right _ _⟩
    change (L : ℤ) ∣ g.val 1 0 / (e : ℤ)
    obtain ⟨k, hk⟩ := h
    rw [hk, mul_assoc, Int.mul_ediv_cancel_left _
      (Int.natCast_ne_zero.mpr (NeZero.ne e))]
    exact dvd_mul_right _ _

def pairDeltaEquiv (L e : ℕ) [NeZero e] :
    pairDelta L e ≃ CongruenceSubgroup.Gamma0 (L * e) where
  toFun := deltaToGamma
  invFun := gammaToDelta
  left_inv g := by
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact Int.mul_ediv_cancel' (mem_pairDelta.mp g.property).2
    · exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne e))
    · rfl
  right_inv g := by
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne e))
    · exact Int.mul_ediv_cancel'
        ((dvd_mul_right (e : ℤ) (L : ℤ)).trans (pair_gamma_dvd g))
    · rfl

theorem pairDeltaEquiv_matrix {L e : ℕ} [NeZero e] (g : pairDelta L e) :
    ((pairDeltaEquiv L e g).val : Matrix (Fin 2) (Fin 2) ℤ) =
      !![g.val 0 0, g.val 0 1 / (e : ℤ);
        (e : ℤ) * g.val 1 0, g.val 1 1] := rfl

theorem pairDeltaEquiv_symm_matrix {L e : ℕ} [NeZero e]
    (g : CongruenceSubgroup.Gamma0 (L * e)) :
    (((pairDeltaEquiv L e).symm g).val : Matrix (Fin 2) (Fin 2) ℤ) =
      !![g.val 0 0, (e : ℤ) * g.val 0 1;
        g.val 1 0 / (e : ℤ), g.val 1 1] := rfl

/-! ## 实矩阵共轭 -/

def pairReal : SL2Z →* RealSL2 :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

def pairDiagonal (e : ℕ) [NeZero e] : RealSL2 :=
  ⟨!![Real.sqrt (e : ℝ), 0; 0, (Real.sqrt (e : ℝ))⁻¹], by
    have h : 0 < (e : ℝ) := Nat.cast_pos.mpr (NeZero.pos e)
    simp [Matrix.det_fin_two, mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne']⟩

-- R4 (26) 的正向共轭将右上元除以 e，将左下元乘以 e。
def pairScale (e : ℕ) [NeZero e] : RealSL2 := (pairDiagonal e)⁻¹

theorem pairScale_matrix (e : ℕ) [NeZero e] :
    (pairScale e : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(Real.sqrt (e : ℝ))⁻¹, 0; 0, Real.sqrt (e : ℝ)] := by
  rw [pairScale, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [pairDiagonal]

def pairScaledMatrix (e : ℕ) [NeZero e] (g : RealSL2) : RealSL2 :=
  ⟨!![g 0 0, g 0 1 / (e : ℝ); (e : ℝ) * g 1 0, g 1 1], by
    have he : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
    have h : g 0 1 / (e : ℝ) * ((e : ℝ) * g 1 0) = g 0 1 * g 1 0 := by
      field_simp
    rw [Matrix.det_fin_two_of, h]
    simpa only [Matrix.det_fin_two] using g.property⟩

theorem pairScale_conjugate (e : ℕ) [NeZero e] (g : RealSL2) :
    pairScale e * g * (pairScale e)⁻¹ = pairScaledMatrix e g := by
  have he : 0 < (e : ℝ) := Nat.cast_pos.mpr (NeZero.pos e)
  have hd := Real.sqrt_pos.mpr he
  have hs := Real.sq_sqrt he.le
  have h₁ (b : ℝ) : Real.sqrt e * (b / (e : ℝ)) =
      b * (Real.sqrt e)⁻¹ := by
    field_simp [hd.ne', he.ne']
    linear_combination b * hs
  have h₂ (c : ℝ) : (Real.sqrt e)⁻¹ * ((e : ℝ) * c) =
      c * Real.sqrt e := by
    field_simp [hd.ne']
    linear_combination -c * hs
  have h : pairDiagonal e * pairScaledMatrix e g = g * pairDiagonal e := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairDiagonal, pairScaledMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, h₁, h₂, mul_comm]
  rw [pairScale, inv_inv, mul_assoc, ← h, ← mul_assoc, inv_mul_cancel, one_mul]

theorem pairDeltaEquiv_real {L e : ℕ} [NeZero e] (g : pairDelta L e) :
    pairScale e * pairReal g.val * (pairScale e)⁻¹ =
      gamma0RealMatrix (L * e) (pairDeltaEquiv L e g) := by
  rw [pairScale_conjugate]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · change (g.val 0 1 : ℝ) / e = ((g.val 0 1 / (e : ℤ) : ℤ) : ℝ)
    rw [Int.cast_div_charZero (mem_pairDelta.mp g.property).2, Int.cast_natCast]
  · change (e : ℝ) * (g.val 1 0 : ℝ) = (((e : ℤ) * g.val 1 0 : ℤ) : ℝ)
    rw [Int.cast_mul, Int.cast_natCast]
  · rfl

theorem pairDeltaEquiv_real_symm {L e : ℕ} [NeZero e]
    (g : CongruenceSubgroup.Gamma0 (L * e)) :
    pairDiagonal e * gamma0RealMatrix (L * e) g * (pairDiagonal e)⁻¹ =
      pairReal ((pairDeltaEquiv L e).symm g).val := by
  have h := pairDeltaEquiv_real ((pairDeltaEquiv L e).symm g)
  rw [Equiv.apply_symm_apply, pairScale] at h
  rw [← h]
  group

/-! ## 联合射影空间与 CRT 提升 -/

abbrev PairPrime (L : ℕ) := ↥(Nat.primeFactors L)

abbrev ProjectiveTuple (q : ℕ) := (p : PairPrime q) → ProjLine p.val

-- 非公共素数处把唯一的线重复一次。
def PairPoint (L : ℕ) := (p : PairPrime L) → ProjLine p.val × ProjLine p.val

theorem pairPrime_prime {L : ℕ} (p : PairPrime L) : p.val.Prime :=
  Nat.prime_of_mem_primeFactors p.property

instance pairPointFinite (L : ℕ) : Finite (PairPoint L) := by
  unfold PairPoint
  letI (p : PairPrime L) : Finite (ProjLine p.val × ProjLine p.val) := by
    letI : NeZero p.val := ⟨(pairPrime_prime p).ne_zero⟩
    infer_instance
  infer_instance

def pairLineAct (p : ℕ) (g : SL2Z) : ProjLine p → ProjLine p :=
  sl2ActP p (g 0 0) (g 0 1) (g 1 0) (g 1 1)

theorem pairLineAct_mul (p : ℕ) [Fact p.Prime] (g h : SL2Z) (x : ProjLine p) :
    pairLineAct p (g * h) x = pairLineAct p g (pairLineAct p h x) := by
  simpa only [pairLineAct, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two] using
    sl2ActP_mul p (pair_det g) (pair_det h) x

instance pairPointAction (L : ℕ) : MulAction SL2Z (PairPoint L) where
  smul g z p := (pairLineAct p.val g (z p).1, pairLineAct p.val g (z p).2)
  one_smul z := by
    funext p
    letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
    exact Prod.ext (sl2ActP_one p.val (z p).1) (sl2ActP_one p.val (z p).2)
  mul_smul g h z := by
    funext p
    letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
    exact Prod.ext (pairLineAct_mul p.val g h (z p).1)
      (pairLineAct_mul p.val g h (z p).2)

def pairBase (L e : ℕ) : PairPoint L :=
  fun p => (none, if p.val ∣ e then some 0 else none)

def pairOrbit (L e : ℕ) : Set (PairPoint L) :=
  MulAction.orbit SL2Z (pairBase L e)

def orbitIndices (L e : ℕ) : Finset ↥(pairOrbit L e) := by
  letI := Fintype.ofFinite ↥(pairOrbit L e)
  exact Finset.univ

theorem mem_orbitIndices {L e : ℕ} (u : ↥(pairOrbit L e)) :
    u ∈ orbitIndices L e := by
  unfold orbitIndices
  letI := Fintype.ofFinite ↥(pairOrbit L e)
  exact Finset.mem_univ u

theorem pair_crt_lift {L : ℕ} (v : (p : PairPrime L) → ZMod p.val) :
    ∃ j : ℤ, ∀ p : PairPrime L, (j : ZMod p.val) = v p := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset
    (fun p => (v p).val) (fun p => p.val)
    Finset.univ (fun p _ => (pairPrime_prime p).ne_zero)
    (fun p _ r _ h => (Nat.coprime_primes (pairPrime_prime p)
      (pairPrime_prime r)).mpr (fun he => h (Subtype.ext he)))
  refine ⟨(k : ℤ), fun p => ?_⟩
  letI : NeZero p.val := ⟨(pairPrime_prime p).ne_zero⟩
  rw [Int.cast_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (hk p (Finset.mem_univ _))).trans (ZMod.natCast_zmod_val (v p))

theorem pairLineAct_T_inf (p : ℕ) (j : ℤ) :
    pairLineAct p (ModularGroup.T ^ j) none = none := by
  simp [pairLineAct, ModularGroup.coe_T_zpow, sl2ActP]

theorem pairLineAct_T_some (p : ℕ) [Fact p.Prime] (j : ℤ) (x : ZMod p) :
    pairLineAct p (ModularGroup.T ^ j) (some x) = some (x + (j : ZMod p)) := by
  simp [pairLineAct, ModularGroup.coe_T_zpow, sl2ActP]

theorem pair_crt_first {L : ℕ} (x : ProjectiveTuple L) :
    ∃ g : SL2Z, ∀ p : PairPrime L, pairLineAct p.val g none = x p := by
  let a (p : PairPrime L) : ZMod p.val := (x p).getD 0 + 1
  let b (p : PairPrime L) : ZMod p.val := if (x p).isSome then 1 else 0
  obtain ⟨j, hj⟩ := pair_crt_lift a
  obtain ⟨k, hk⟩ := pair_crt_lift b
  refine ⟨ModularGroup.T ^ j *
    (ModularGroup.S * (ModularGroup.T ^ k * ModularGroup.S)), ?_⟩
  intro p
  letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
  have hiS : pairLineAct p.val ModularGroup.S none = some 0 := by
    simp [pairLineAct, sl2ActP]
  have h₀ : pairLineAct p.val ModularGroup.S (some 0) = none := by
    simp [pairLineAct, sl2ActP]
  have h₁ : pairLineAct p.val ModularGroup.S (some 1) = some (-1) := by
    simp [pairLineAct, sl2ActP]
  rw [pairLineAct_mul, pairLineAct_mul, pairLineAct_mul, hiS,
    pairLineAct_T_some, zero_add, hk p]
  cases hx : x p with
  | none =>
    have hb : b p = 0 := by simp [b, hx]
    rw [hb, h₀, pairLineAct_T_inf]
  | some t =>
    have hb : b p = 1 := by simp [b, hx]
    have ha : a p = t + 1 := by simp [a, hx]
    rw [hb, h₁, pairLineAct_T_some, hj p, ha]
    congr 1
    abel

theorem pair_orbit_iff {L e : ℕ} {z : PairPoint L} :
    z ∈ pairOrbit L e ↔
      ∀ p : PairPrime L, ((z p).1 ≠ (z p).2 ↔ p.val ∣ e) := by
  change z ∈ MulAction.orbit SL2Z (pairBase L e) ↔ _
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩ p
    letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
    have hinj : Function.Injective (pairLineAct p.val g) :=
      (sl2ActP_bijective p.val (pair_det g)).1
    change (pairLineAct p.val g none ≠
      pairLineAct p.val g (if p.val ∣ e then some 0 else none)) ↔ _
    by_cases hp : p.val ∣ e <;> simp [hp, ne_eq, hinj.eq_iff]
  · intro hz
    obtain ⟨g, hg⟩ := pair_crt_first (L := L) (fun p => (z p).1)
    have hs (p : PairPrime L) :
        ∃ y, pairLineAct p.val g y = (z p).2 := by
      letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
      exact (sl2ActP_bijective p.val (pair_det g)).2 _
    choose y hy using hs
    obtain ⟨j, hj⟩ := pair_crt_lift (L := L) (fun p => (y p).getD 0)
    refine ⟨g * ModularGroup.T ^ j, ?_⟩
    funext p
    letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
    change (pairLineAct p.val (g * ModularGroup.T ^ j) none,
      pairLineAct p.val (g * ModularGroup.T ^ j)
        (if p.val ∣ e then some 0 else none)) = z p
    apply Prod.ext
    · change pairLineAct p.val (g * ModularGroup.T ^ j) none = (z p).1
      rw [pairLineAct_mul, pairLineAct_T_inf, hg]
    · change pairLineAct p.val (g * ModularGroup.T ^ j)
        (if p.val ∣ e then some 0 else none) = (z p).2
      rw [pairLineAct_mul]
      by_cases hp : p.val ∣ e
      · have hne : y p ≠ none := by
          intro he
          exact (hz p).mpr hp
            ((hg p).symm.trans ((congrArg (pairLineAct p.val g) he.symm).trans (hy p)))
        have hsome : some ((y p).getD 0) = y p := by
          cases h : y p with
          | none => exact (hne h).elim
          | some t => rfl
        rw [if_pos hp, pairLineAct_T_some, zero_add, hj p, hsome, hy]
      · rw [if_neg hp, pairLineAct_T_inf, hg]
        exact not_ne_iff.mp (mt (hz p).mp hp)

theorem pair_squarefree_dvd_iff {n : ℕ} (hn : Squarefree n) (x : ℤ) :
    (n : ℤ) ∣ x ↔ ∀ p : PairPrime n, (x : ZMod p.val) = 0 := by
  constructor
  · intro hx p
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((Int.natCast_dvd_natCast.mpr
        (Nat.dvd_of_mem_primeFactors p.property)).trans hx)
  · intro hx
    rw [Int.natCast_dvd]
    by_cases h0 : x.natAbs = 0
    · rw [h0]
      exact dvd_zero _
    have hsub : n.primeFactors ⊆ x.natAbs.primeFactors := by
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
        (Int.natCast_dvd.mp
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hx ⟨p, hp⟩))) h0
    have h := (Nat.prod_primeFactors_dvd_iff (n := n) h0).mpr hsub
    rwa [Nat.prod_primeFactors_of_squarefree hn] at h

theorem pairLineAct_fix_inf (p : ℕ) (g : SL2Z) :
    pairLineAct p g none = none ↔ (g 1 0 : ZMod p) = 0 := by
  by_cases h : (g 1 0 : ZMod p) = 0 <;> simp [pairLineAct, sl2ActP, h]

theorem pairLineAct_fix_zero (p : ℕ) [Fact p.Prime] (g : SL2Z)
    (hc : (g 1 0 : ZMod p) = 0) :
    pairLineAct p g (some 0) = some 0 ↔ (g 0 1 : ZMod p) = 0 := by
  have hd : (g 1 1 : ZMod p) ≠ 0 := by
    intro h
    have hm := congrArg (Int.cast (R := ZMod p)) (pair_det g)
    simp [hc, h] at hm
  simp [pairLineAct, sl2ActP, hd, mul_eq_zero]

theorem pair_stabilizer_eq {L e : ℕ} (hL : Squarefree L) (he : e ∣ L) :
    MulAction.stabilizer SL2Z (pairBase L e) = pairDelta L e := by
  have hE := Squarefree.squarefree_of_dvd he hL
  apply SetLike.ext
  intro g
  rw [MulAction.mem_stabilizer_iff, mem_pairDelta,
    pair_squarefree_dvd_iff hL, pair_squarefree_dvd_iff hE]
  constructor
  · intro hg
    have hc (p : PairPrime L) : (g 1 0 : ZMod p.val) = 0 :=
      (pairLineAct_fix_inf p.val g).mp (congrArg Prod.fst (congrFun hg p))
    refine ⟨hc, fun p => ?_⟩
    let r : PairPrime L :=
      ⟨p.val, Nat.primeFactors_mono he hL.ne_zero p.property⟩
    letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
    have hs : pairLineAct p.val g (if p.val ∣ e then some 0 else none) =
        (if p.val ∣ e then some 0 else none) :=
      congrArg Prod.snd (congrFun hg r)
    rw [if_pos (Nat.dvd_of_mem_primeFactors p.property)] at hs
    exact (pairLineAct_fix_zero p.val g (hc r)).mp hs
  · rintro ⟨hc, hb⟩
    funext p
    letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
    have hi := (pairLineAct_fix_inf p.val g).mpr (hc p)
    change (pairLineAct p.val g none,
      pairLineAct p.val g (if p.val ∣ e then some 0 else none)) =
      (none, if p.val ∣ e then some 0 else none)
    by_cases hp : p.val ∣ e
    · have h0 := (pairLineAct_fix_zero p.val g (hc p)).mpr
        (hb ⟨p.val, (pairPrime_prime p).mem_primeFactors hp hE.ne_zero⟩)
      rw [if_pos hp, hi, h0]
    · rw [if_neg hp, hi]

/-! ## 轨道陪集计数与两个射影空间的分拆 -/

private theorem pair_fiber_card (p : ℕ) [NeZero p] (P : Prop) [Decidable P] :
    Nat.card {z : ProjLine p × ProjLine p // z.1 ≠ z.2 ↔ P} =
      (p + 1) * (if P then p else 1) := by
  classical
  let d : {z : ProjLine p × ProjLine p // z.1 = z.2} ≃ ProjLine p :=
    { toFun := fun z => z.val.1
      invFun := fun x => ⟨(x, x), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl z.property)
      right_inv := fun _ => rfl }
  have hd : Fintype.card {z : ProjLine p × ProjLine p // z.1 = z.2} =
      p + 1 := by
    rw [Fintype.card_congr d, Fintype.card_option, ZMod.card]
  by_cases h : P
  · simp only [h, iff_true, if_true]
    change Nat.card {z : ProjLine p × ProjLine p // ¬ z.1 = z.2} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hd,
      Fintype.card_prod, Fintype.card_option, ZMod.card]
    rw [Nat.mul_succ, Nat.add_sub_cancel]
  · simp only [h, iff_false, not_ne_iff, if_false, mul_one]
    rw [Nat.card_eq_fintype_card, hd]

theorem pair_orbit_card {L e : ℕ} (hL : Squarefree L) (he : e ∣ L) :
    Nat.card ↥(pairOrbit L e) = (∏ p ∈ L.primeFactors, (p + 1)) * e := by
  let A (p : PairPrime L) :=
    {z : ProjLine p.val × ProjLine p.val // z.1 ≠ z.2 ↔ p.val ∣ e}
  let E : ↥(pairOrbit L e) ≃ ((p : PairPrime L) → A p) :=
    { toFun := fun z p => ⟨z.val p, pair_orbit_iff.mp z.property p⟩
      invFun := fun z =>
        ⟨fun p => (z p).val, pair_orbit_iff.mpr (fun p => (z p).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hE := Squarefree.squarefree_of_dvd he hL
  have hfilter : L.primeFactors.filter (fun p => p ∣ e) = e.primeFactors := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h =>
      (Nat.prime_of_mem_primeFactors h.1).mem_primeFactors h.2 hE.ne_zero,
      fun h => ⟨Nat.primeFactors_mono he hL.ne_zero h,
        Nat.dvd_of_mem_primeFactors h⟩⟩
  rw [Nat.card_congr E, Nat.card_pi]
  calc
    _ = ∏ p ∈ L.primeFactors, (p + 1) * (if p ∣ e then p else 1) := by
      rw [Finset.prod_subtype (p := fun p => p ∈ L.primeFactors)
        L.primeFactors (fun _ => Iff.rfl)]
      apply Finset.prod_congr rfl
      intro p _
      letI : NeZero p.val := ⟨(pairPrime_prime p).ne_zero⟩
      exact pair_fiber_card p.val (p.val ∣ e)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, hfilter,
        Nat.prod_primeFactors_of_squarefree hE]

theorem pair_coset_count {L e : ℕ} (hL : Squarefree L) (he : e ∣ L) :
    (pairDelta L e).index = (∏ p ∈ L.primeFactors, (p + 1)) * e := by
  rw [← pair_stabilizer_eq hL he, Subgroup.index_eq_card]
  exact (Nat.card_congr
    (MulAction.orbitEquivQuotientStabilizer SL2Z (pairBase L e))).symm.trans
      (pair_orbit_card hL he)

def pairGlue {a b : ℕ} (z : ProjectiveTuple a × ProjectiveTuple b) :
    PairPoint (pairLcm a b) :=
  fun p =>
    let x := if h : p.val ∈ a.primeFactors then z.1 ⟨p.val, h⟩ else none
    let y := if h : p.val ∈ b.primeFactors then z.2 ⟨p.val, h⟩ else none
    (if p.val ∈ a.primeFactors then x else y,
      if p.val ∈ b.primeFactors then y else x)

abbrev JointPoint (a b : ℕ) :=
  {z : PairPoint (pairLcm a b) // ∀ p : PairPrime (pairLcm a b),
    ¬ p.val ∣ pairGcd a b → (z p).1 = (z p).2}

theorem pairGlue_valid {a b : ℕ} (z : ProjectiveTuple a × ProjectiveTuple b)
    (p : PairPrime (pairLcm a b)) (hp : ¬ p.val ∣ pairGcd a b) :
    (pairGlue z p).1 = (pairGlue z p).2 := by
  by_cases ha : p.val ∈ a.primeFactors
  · have hb : p.val ∉ b.primeFactors := fun h => hp
      (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors ha)
        (Nat.dvd_of_mem_primeFactors h))
    simp [pairGlue, ha, hb]
  · by_cases hb : p.val ∈ b.primeFactors <;> simp [pairGlue, ha, hb]

def jointCRTEquiv {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (ProjectiveTuple a × ProjectiveTuple b) ≃ JointPoint a b := by
  have hn := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  let l (p : PairPrime a) : PairPrime (pairLcm a b) :=
    ⟨p.val, Nat.primeFactors_mono (Nat.dvd_lcm_left a b) hn p.property⟩
  let r (p : PairPrime b) : PairPrime (pairLcm a b) :=
    ⟨p.val, Nat.primeFactors_mono (Nat.dvd_lcm_right a b) hn p.property⟩
  refine ⟨fun z => ⟨pairGlue z, pairGlue_valid z⟩,
    fun z => (fun p => (z.val (l p)).1, fun p => (z.val (r p)).2), ?_, ?_⟩
  · intro z
    apply Prod.ext
    · funext p
      simp [pairGlue, l, p.property]
    · funext p
      simp [pairGlue, r, p.property]
  · intro z
    apply Subtype.ext
    funext p
    have hp := pairPrime_prime p
    have h := hp.dvd_or_dvd_of_dvd_lcm (a := a) (b := b)
      (Nat.dvd_of_mem_primeFactors p.property)
    by_cases h₁ : p.val ∈ a.primeFactors
    · by_cases h₂ : p.val ∈ b.primeFactors
      · simp [pairGlue, l, r, h₁, h₂]
      · have he := z.property p (fun hd =>
          h₂ (hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_right a b)) hb.ne_zero))
        exact Prod.ext
          (by simp [pairGlue, l, r, h₁, h₂])
          (by simpa [pairGlue, l, r, h₁, h₂] using he)
    · have h₂ := hp.mem_primeFactors
        (h.resolve_left (fun hd => h₁ (hp.mem_primeFactors hd ha.ne_zero)))
        hb.ne_zero
      have he := z.property p (fun hd =>
        h₁ (hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_left a b)) ha.ne_zero))
      exact Prod.ext
        (by simpa [pairGlue, l, r, h₁, h₂] using he.symm)
        (by simp [pairGlue, l, r, h₁, h₂])

theorem pair_orbit_unique {L e f : ℕ} (hL : Squarefree L)
    (he : e ∣ L) (hf : f ∣ L) {z : PairPoint L}
    (hz : z ∈ pairOrbit L e) (hw : z ∈ pairOrbit L f) : e = f := by
  have hE := Squarefree.squarefree_of_dvd he hL
  have hF := Squarefree.squarefree_of_dvd hf hL
  have eq : e.primeFactors = f.primeFactors := by
    ext p
    by_cases hp : p ∈ L.primeFactors
    · have hi := (pair_orbit_iff.mp hz ⟨p, hp⟩).symm.trans
        (pair_orbit_iff.mp hw ⟨p, hp⟩)
      rw [Nat.mem_primeFactors_of_ne_zero hE.ne_zero,
        Nat.mem_primeFactors_of_ne_zero hF.ne_zero]
      exact and_congr Iff.rfl hi
    · exact iff_of_false
        (fun h => hp (Nat.primeFactors_mono he hL.ne_zero h))
        (fun h => hp (Nat.primeFactors_mono hf hL.ne_zero h))
  calc
    e = ∏ p ∈ e.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hE).symm
    _ = ∏ p ∈ f.primeFactors, p := by rw [eq]
    _ = f := Nat.prod_primeFactors_of_squarefree hF

theorem joint_orbit_partition {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (z : JointPoint a b) :
    ∃! e : ℕ, e ∣ pairGcd a b ∧ z.val ∈ pairOrbit (pairLcm a b) e := by
  classical
  let h := pairGcd a b
  let L := pairLcm a b
  have hL := pairLcm_squarefree ha hb
  have hh : Squarefree h :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left a b) ha
  let S := L.primeFactors.filter (fun p => ∃ hp : p ∈ L.primeFactors,
    (z.val ⟨p, hp⟩).1 ≠ (z.val ⟨p, hp⟩).2)
  have hs : S ⊆ h.primeFactors := by
    intro p hp
    obtain ⟨hp', hm, hne⟩ := Finset.mem_filter.mp hp
    exact (Nat.prime_of_mem_primeFactors hp').mem_primeFactors
      (Classical.byContradiction fun hd => hne (z.property ⟨p, hm⟩ hd))
      hh.ne_zero
  let e := ∏ p ∈ S, p
  have he : e ∣ h :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
      h.prod_primeFactors_dvd
  have hE : e.primeFactors = S :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))
  have hz : z.val ∈ pairOrbit L e := by
    apply pair_orbit_iff.mpr
    intro p
    have hi : p.val ∣ e ↔ p.val ∈ S := by
      rw [← hE, Nat.mem_primeFactors_of_ne_zero
        (ne_zero_of_dvd_ne_zero hh.ne_zero he),
        and_iff_right (pairPrime_prime p)]
    rw [hi, Finset.mem_filter]
    exact ⟨fun hn => ⟨p.property, p.property, hn⟩, fun ⟨_, _, hn⟩ => hn⟩
  refine ⟨e, ⟨he, hz⟩, ?_⟩
  intro f hf
  exact pair_orbit_unique hL (hf.1.trans (pairGcd_dvd_pairLcm a b))
    (he.trans (pairGcd_dvd_pairLcm a b)) hf.2 hz

/-! ## 搬运矩阵、中心核与两个参考核 -/

def orbitRep {L e : ℕ} (u : ↥(pairOrbit L e)) : SL2Z :=
  (show ∃ g : SL2Z, g • pairBase L e = u.val from u.property).choose

theorem orbitRep_spec {L e : ℕ} (u : ↥(pairOrbit L e)) :
    orbitRep u • pairBase L e = u.val :=
  (show ∃ g : SL2Z, g • pairBase L e = u.val from u.property).choose_spec

theorem pair_transport_iff {L e : ℕ} (hL : Squarefree L) (he : e ∣ L)
    (u v : ↥(pairOrbit L e)) (g : SL2Z) :
    g • v.val = u.val ↔ (orbitRep u)⁻¹ * g * orbitRep v ∈ pairDelta L e := by
  rw [← pair_stabilizer_eq hL he, MulAction.mem_stabilizer_iff, mul_smul,
    mul_smul, inv_smul_eq_iff, orbitRep_spec, orbitRep_spec]

def pairTransportEquiv {L e : ℕ} [NeZero e] (hL : Squarefree L) (he : e ∣ L)
    (u v : ↥(pairOrbit L e)) :
    CongruenceSubgroup.Gamma0 (L * e) ≃ {g : SL2Z // g • v.val = u.val} :=
  (pairDeltaEquiv L e).symm.trans
    { toFun := fun d =>
        ⟨orbitRep u * d.val * (orbitRep v)⁻¹,
          (pair_transport_iff hL he u v
            (orbitRep u * d.val * (orbitRep v)⁻¹)).mpr (by
              rw [show (orbitRep u)⁻¹ *
                (orbitRep u * d.val * (orbitRep v)⁻¹) * orbitRep v =
                  d.val by group]
              exact d.property)⟩
      invFun := fun g => ⟨(orbitRep u)⁻¹ * g.val * orbitRep v,
        (pair_transport_iff hL he u v g.val).mp g.property⟩
      left_inv := by
        intro d
        apply Subtype.ext
        change (orbitRep u)⁻¹ *
          (orbitRep u * d.val * (orbitRep v)⁻¹) * orbitRep v = d.val
        group
      right_inv := by
        intro g
        apply Subtype.ext
        change orbitRep u *
          ((orbitRep u)⁻¹ * g.val * orbitRep v) * (orbitRep v)⁻¹ = g.val
        group }

def orbitY {L e : ℕ} [NeZero e] (u : ↥(pairOrbit L e)) : RealSL2 :=
  pairScale e * (pairReal (orbitRep u))⁻¹

def orbitX {L e : ℕ} [NeZero e] (j : ℤ) (u : ↥(pairOrbit L e)) : RealSL2 :=
  orbitY u * (pairReal (ModularGroup.T ^ j))⁻¹

theorem orbitX_zero {L e : ℕ} [NeZero e] (u : ↥(pairOrbit L e)) :
    orbitX 0 u = orbitY u := by
  simp [orbitX]

section Kernels

variable {L e : ℕ} [NeZero e] (hL : Squarefree L) (he : e ∣ L)
  (u v : ↥(pairOrbit L e))

theorem pair_kernel_yy (γ : CongruenceSubgroup.Gamma0 (L * e)) :
    (orbitY u)⁻¹ * gamma0RealMatrix (L * e) γ * orbitY v =
      pairReal (pairTransportEquiv hL he u v γ).val := by
  let d := (pairDeltaEquiv L e).symm γ
  have h := pairDeltaEquiv_real ((pairDeltaEquiv L e).symm γ)
  rw [Equiv.apply_symm_apply] at h
  change _ = pairReal (orbitRep u * d.val * (orbitRep v)⁻¹)
  rw [← h]
  simp only [orbitY, d, map_mul, map_inv]
  group

theorem pair_kernel_xx (j : ℤ) (γ : CongruenceSubgroup.Gamma0 (L * e)) :
    (orbitX j u)⁻¹ * gamma0RealMatrix (L * e) γ * orbitX j v =
      pairReal (ModularGroup.T ^ j * (pairTransportEquiv hL he u v γ).val *
        (ModularGroup.T ^ j)⁻¹) := by
  simp only [orbitX, map_mul, map_inv]
  rw [← pair_kernel_yy hL he u v γ]
  group

theorem pair_kernel_xy (j : ℤ) (γ : CongruenceSubgroup.Gamma0 (L * e)) :
    (orbitX j u)⁻¹ * gamma0RealMatrix (L * e) γ * orbitY v =
      pairReal (ModularGroup.T ^ j * (pairTransportEquiv hL he u v γ).val) := by
  rw [map_mul, ← pair_kernel_yy hL he u v γ]
  unfold orbitX
  group

def orbitEntry (j : ℤ) (Y : ℝ) (w z : ↥(pairOrbit L e)) : ℂ :=
  ∑' g : {g : SL2Z // g • z.val = w.val},
    standardFrameWindow Y (pairReal (ModularGroup.T ^ j * g.val))

def standardMean (q : ℕ) (Y : ℝ) : ℂ :=
  standardWindowMass Y / ((realSL2FrameHaar (gamma0FrameDomain q)).toReal : ℂ)

include hL he in
theorem orbit_entry_centered (j : ℤ) (Y : ℝ) :
    centeredFrameTestKernel (L * e) (standardFrameWindow Y)
      (orbitX j u, orbitY v) =
      orbitEntry j Y u v - standardMean (L * e) Y := by
  unfold centeredFrameTestKernel centeredAutomorphicKernel
  change (∑' γ : CongruenceSubgroup.Gamma0 (L * e),
    standardFrameWindow Y ((orbitX j u)⁻¹ * gamma0RealMatrix (L * e) γ * orbitY v)) -
    standardMean (L * e) Y = _
  congr 1
  refine Eq.trans ?_ ((pairTransportEquiv hL he u v).tsum_eq
    (fun g => standardFrameWindow Y (pairReal (ModularGroup.T ^ j * g.val))))
  exact tsum_congr fun γ =>
    congrArg (standardFrameWindow Y) (pair_kernel_xy hL he u v j γ)

theorem periodized_reference_sum_pub (q : ℕ) (R : ℝ) (x y : RealSL2) :
    periodizedReferenceEnvelope q R (x, y) =
      ∑' γ : CongruenceSubgroup.Gamma0 q,
        dyadicReferenceSmoothEnvelope R (x⁻¹ * gamma0RealMatrix q γ * y) := by
  simp only [periodizedReferenceEnvelope, centeredAutomorphicKernel, sub_zero,
    ← Complex.ofReal_tsum, Complex.ofReal_re]

include hL he in
theorem orbit_reference_x (j : ℤ) (R : ℝ) :
    periodizedReferenceEnvelope (L * e) R (orbitX j u, orbitX j v) =
      ∑' g : {g : SL2Z // g • v.val = u.val},
        dyadicReferenceSmoothEnvelope R
          (pairReal (ModularGroup.T ^ j * g.val * (ModularGroup.T ^ j)⁻¹)) := by
  rw [periodized_reference_sum_pub]
  refine Eq.trans ?_ ((pairTransportEquiv hL he u v).tsum_eq (fun g =>
    dyadicReferenceSmoothEnvelope R
      (pairReal (ModularGroup.T ^ j * g.val * (ModularGroup.T ^ j)⁻¹))))
  exact tsum_congr fun γ =>
    congrArg (dyadicReferenceSmoothEnvelope R) (pair_kernel_xx hL he u v j γ)

include hL he in
theorem orbit_reference_y (R : ℝ) :
    periodizedReferenceEnvelope (L * e) R (orbitY u, orbitY v) =
      ∑' g : {g : SL2Z // g • v.val = u.val},
        dyadicReferenceSmoothEnvelope R (pairReal g.val) := by
  simpa only [orbitX_zero, zpow_zero, one_mul, inv_one, mul_one] using
    orbit_reference_x hL he u v 0 R

end Kernels

theorem pair_reference_nonneg {ι : Type*} (q : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (I : Finset ι) (x : ι → RealSL2) (a : ι → ℂ) :
    0 ≤ finitePointReferenceEnergy q R I x a := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro k _
  change 0 ≤ ‖a i‖ * ‖a k‖ * periodizedReferenceEnvelope q R (x i, x k)
  rw [periodized_reference_sum_pub]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (tsum_nonneg fun γ =>
      ((dyadic_reference_smooth_envelope_properties hR).2.2 _).1)

/-! ## 移位求和、平方和与 Möbius 反演 -/

section Shifts

def shiftT {q : ℕ} [NeZero q] (F : ZMod q → ℝ) (d : ℕ) (j : ZMod d) : ℝ :=
  ∑ y : ZMod q with (y.val : ZMod d) = j, F y

private theorem pair_cast_fiber_card {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    (j : ZMod d) :
    d * (Finset.univ.filter
      (fun y : ZMod q => ZMod.castHom hd (ZMod d) y = j)).card = q := by
  let π := ZMod.castHom hd (ZMod d)
  have hs : Function.Surjective π := ZMod.castHom_surjective hd
  have he (i : ZMod d) :
      (Finset.univ.filter (fun y : ZMod q => π y = i)).card =
        (Finset.univ.filter (fun y : ZMod q => π y = j)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range π (hs i) (hs j)
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (ZMod q)))
    (t := (Finset.univ : Finset (ZMod d))) (f := π)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.sum_const_nat (fun i _ => he i), Finset.card_univ,
    Finset.card_univ, ZMod.card, ZMod.card] at h
  exact h.symm

theorem shiftT_physWindow {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    (H : ℝ) (f : ℤ → ℝ) (S : Finset ℤ) (j : ZMod d) :
    shiftT (physWindow q H f S) d j = physWindow d H f S j := by
  let π := ZMod.castHom hd (ZMod d)
  let U := Finset.univ.filter (fun y : ZMod q => π y = j)
  have hπ (y : ZMod q) : π y = (y.val : ZMod d) := by
    rw [← map_natCast π y.val, ZMod.natCast_zmod_val]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdp : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcard : d * U.card = q := pair_cast_fiber_card hd j
  have hc : (U.card : ℝ) * (1 / (q : ℝ)) = 1 / (d : ℝ) := by
    rw [← mul_div_assoc, mul_one, div_eq_div_iff hq hdp, one_mul, mul_comm]
    exact_mod_cast hcard
  have hf : (∑ y ∈ U, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), f k) =
      ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod d) = -j), f k := by
    have he (y : ZMod q) : S.filter (fun k : ℤ => (k : ZMod q) = -y) =
        S.filter (fun k : ℤ => -(k : ZMod q) = y) := by
      ext k
      simp only [Finset.mem_filter, neg_eq_iff_eq_neg]
    simp_rw [he]
    rw [Finset.sum_fiberwise_eq_sum_filter S U (fun k : ℤ => -(k : ZMod q)) f]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, map_neg,
      map_intCast, neg_eq_iff_eq_neg]
  unfold shiftT
  simp_rw [← hπ]
  change (∑ y ∈ U, physWindow q H f S y) = _
  unfold physWindow
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hf, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc (U.card : ℝ), hc]

theorem shiftT_sq_small {q d : ℕ} [NeZero q] [NeZero d] (F : ZMod q → ℝ)
    {A : ℝ} (h : ∀ j, |shiftT F d j| ≤ A) :
    ∑ j : ZMod d, shiftT F d j ^ 2 ≤ (d : ℝ) * A ^ 2 := by
  calc
    _ ≤ ∑ _ : ZMod d, A ^ 2 := Finset.sum_le_sum fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

theorem shiftT_sq_physWindow {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    {H M : ℝ} {K : ℕ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (f : ℤ → ℝ) (S : Finset ℤ)
    (hf : ∀ k ∈ S, |f k| ≤ M)
    (hk : ∀ j : ZMod d, (S.filter (fun k : ℤ => (k : ZMod d) = -j)).card ≤ K) :
    ∑ j : ZMod d, shiftT (physWindow q H f S) d j ^ 2 ≤
      H ^ 2 * (K : ℝ) * M * ∑ k ∈ S, |f k| := by
  simp_rw [shiftT_physWindow hd]
  exact sum_sq_physWindow_le hH hM f S hf hk

def pairAffineIndex (h x y : ℕ) :=
  h / Nat.gcd h ((x : ℤ) - (y : ℤ)).natAbs

theorem pairAffineIndex_dvd (h x y : ℕ) : pairAffineIndex h x y ∣ h :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem pairAffineIndex_dvd_iff {h n : ℕ} (hh : 0 < h) (hn : n ∣ h)
    (x y : ℕ) :
    pairAffineIndex h x y ∣ n ↔ (x : ZMod (h / n)) = (y : ZMod (h / n)) := by
  have hd := Nat.div_dvd_of_dvd hn
  have ht := Nat.div_dvd_div_iff_left hh
    (Nat.gcd_dvd_left h ((x : ℤ) - (y : ℤ)).natAbs) hd
  rw [Nat.div_div_self hn hh.ne', Nat.dvd_gcd_iff, and_iff_right hd,
    ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at ht
  exact ht

variable {a b : ℕ} [NeZero a] [NeZero b]
  (F : ZMod a → ℝ) (G : ZMod b → ℝ)

def residuePair (d : ℕ) : ℝ :=
  ∑ x : ZMod a, ∑ y : ZMod b,
    if (x.val : ZMod d) = (y.val : ZMod d) then F x * G y else 0

def affineOrbitMass (h e : ℕ) : ℝ :=
  ∑ x : ZMod a, ∑ y : ZMod b,
    if pairAffineIndex h x.val y.val = e then F x * G y else 0

theorem residuePair_eq (d : ℕ) [NeZero d] :
    residuePair F G d = ∑ j : ZMod d, shiftT F d j * shiftT G d j := by
  let f (x : ZMod a) := ∑ y : ZMod b,
    if (x.val : ZMod d) = (y.val : ZMod d) then F x * G y else 0
  change (∑ x : ZMod a, f x) = _
  rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod a => (x.val : ZMod d)) f]
  apply Finset.sum_congr rfl
  intro j _
  unfold shiftT
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  unfold f
  rw [(Finset.mem_filter.mp hx).2, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => if_congr eq_comm rfl rfl

theorem shiftT_cauchy (d : ℕ) [NeZero d] :
    |residuePair F G d| ≤ Real.sqrt (∑ j : ZMod d, shiftT F d j ^ 2) *
      Real.sqrt (∑ j : ZMod d, shiftT G d j ^ 2) := by
  rw [residuePair_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j => |shiftT F d j|) (fun j => |shiftT G d j|)

theorem affineOrbitMass_divisor_sum {h n : ℕ} (hh : 0 < h) (hn : n ∣ h) :
    (∑ i ∈ n.divisors, affineOrbitMass F G h i) = residuePair F G (h / n) := by
  have hn0 := ne_zero_of_dvd_ne_zero hh.ne' hn
  unfold affineOrbitMass residuePair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]
  refine if_congr ?_ rfl rfl
  rw [Nat.mem_divisors, and_iff_left hn0, pairAffineIndex_dvd_iff hh hn]

theorem affineOrbitMass_moebius {h e : ℕ} (hh : 0 < h) (he : e ∣ h) :
    affineOrbitMass F G h e =
      ∑ k ∈ e.divisors,
        (ArithmeticFunction.moebius k : ℝ) * residuePair F G (h / e * k) := by
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := affineOrbitMass F G h) (g := fun n => residuePair F G (h / n))
    {n : ℕ | n ∣ h} (fun _ _ hd hn => hd.trans hn)).mp
      (fun _ _ hn => affineOrbitMass_divisor_sum F G hh hn)
  have h0 := ne_zero_of_dvd_ne_zero hh.ne' he
  have hm := hi e (Nat.pos_of_ne_zero h0) he
  rw [Nat.sum_divisorsAntidiagonal
    (fun k n => (ArithmeticFunction.moebius k : ℝ) *
      residuePair F G (h / n))] at hm
  refine hm.symm.trans (Finset.sum_congr rfl fun k hk => ?_)
  have hd := Nat.dvd_of_mem_divisors hk
  have hd' := Nat.div_mul_div he (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd h0] at hd'
  rw [hd']

theorem affineOrbitMass_le {h e : ℕ} (hh : 0 < h) (he : e ∣ h) {B : ℝ}
    (hB : ∀ d, d ∣ h → |residuePair F G d| ≤ B) :
    |affineOrbitMass F G h e| ≤ (e.divisors.card : ℝ) * B := by
  rw [affineOrbitMass_moebius F G hh he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ e.divisors, B := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hd : h / e * k ∣ h := by
        exact (mul_dvd_mul (dvd_refl (h / e))
          (Nat.dvd_of_mem_divisors hk)).trans (dvd_of_eq (Nat.div_mul_cancel he))
      have hm : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hB _ hd)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Shifts

/-! ## 仿射剩余类与射影轨道权和 -/

def pairAffine (a b x y : ℕ) : PairPoint (pairLcm a b) :=
  pairGlue (a := a) (b := b)
    (fun p => some (x : ZMod p.val), fun p => some (y : ZMod p.val))

private theorem pair_prime_complement {h s p : ℕ} (hh : Squarefree h)
    (hs : s ∣ h) (hp : p.Prime) : p ∣ h / s ↔ p ∣ h ∧ ¬ p ∣ s := by
  constructor
  · intro hd
    refine ⟨hd.trans (Nat.div_dvd_of_dvd hs), fun ht => ?_⟩
    exact hp.not_isUnit
      (hh p ((mul_dvd_mul hd ht).trans (dvd_of_eq (Nat.div_mul_cancel hs))))
  · rintro ⟨hd, ht⟩
    exact (hp.dvd_mul.mp
      (hd.trans (dvd_of_eq (Nat.div_mul_cancel hs).symm))).resolve_right ht

theorem pairAffine_mem {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (x y : ℕ) :
    pairAffine a b x y ∈
      pairOrbit (pairLcm a b) (pairAffineIndex (pairGcd a b) x y) := by
  have hh : Squarefree (pairGcd a b) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left a b) ha
  apply pair_orbit_iff.mpr
  intro p
  have hp := pairPrime_prime p
  unfold pairAffineIndex
  rw [pair_prime_complement hh (Nat.gcd_dvd_left _ _) hp]
  by_cases hd : p.val ∣ pairGcd a b
  · have h₁ := hp.mem_primeFactors
      (hd.trans (Nat.gcd_dvd_left a b)) ha.ne_zero
    have h₂ := hp.mem_primeFactors
      (hd.trans (Nat.gcd_dvd_right a b)) hb.ne_zero
    rw [and_iff_right hd, Nat.dvd_gcd_iff, and_iff_right hd,
      ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
    simp [pairAffine, pairGlue, h₁, h₂]
  · have he : (pairAffine a b x y p).1 = (pairAffine a b x y p).2 :=
      pairGlue_valid (a := a) (b := b)
        (fun t => some (x : ZMod t.val), fun t => some (y : ZMod t.val)) p hd
    exact iff_of_false (fun hn => hn he) (fun h => hd h.1)

section Affine

variable {a b : ℕ} [NeZero a] [NeZero b]
  (F : ZMod a → ℝ) (G : ZMod b → ℝ)

def pairAffineWeight (e : ℕ) (z : ↥(pairOrbit (pairLcm a b) e)) : ℝ := by
  classical
  exact ∑ x : ZMod a, ∑ y : ZMod b,
    if pairAffine a b x.val y.val = z.val then F x * G y else 0

theorem pairAffineWeight_sum (ha : Squarefree a) (hb : Squarefree b) {e : ℕ}
    (he : e ∣ pairGcd a b) :
    (∑ z ∈ orbitIndices (pairLcm a b) e, pairAffineWeight F G e z) =
      affineOrbitMass F G (pairGcd a b) e := by
  classical
  unfold pairAffineWeight affineOrbitMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hw := pairAffine_mem ha hb x.val y.val
  have hv : pairAffine a b x.val y.val ∈ pairOrbit (pairLcm a b) e ↔
      pairAffineIndex (pairGcd a b) x.val y.val = e := by
    constructor
    · intro hz
      exact pair_orbit_unique (pairLcm_squarefree ha hb)
        ((pairAffineIndex_dvd _ _ _).trans (pairGcd_dvd_pairLcm a b))
        (he.trans (pairGcd_dvd_pairLcm a b)) hw hz
    · intro h
      rwa [← h]
  by_cases h : pairAffineIndex (pairGcd a b) x.val y.val = e
  · let z : ↥(pairOrbit (pairLcm a b) e) := ⟨_, hv.mpr h⟩
    rw [if_pos h, Finset.sum_eq_single z]
    · exact if_pos rfl
    · intro t _ ht
      exact if_neg (fun h' => ht (Subtype.ext h'.symm))
    · exact fun h' => (h' (mem_orbitIndices z)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t _
    apply if_neg
    intro ht
    exact h (hv.mp (ht.symm ▸ t.property))

end Affine

/-! ## 单轨道中心化配对与 Haar 主项 -/

def pairMain (q : ℕ) (Y : ℝ) (z : ℂ) : ℂ :=
  conj z * z * standardMean q Y

theorem pairMain_le (q : ℕ) [NeZero q] {Y : ℝ} (hY : 1 ≤ Y) (z : ℂ) :
    ‖pairMain q Y z‖ ≤ 40 * Y * (‖z‖ ^ 2 * (32 / (q : ℝ))) := by
  have hy := zero_lt_one.trans_le hY
  unfold pairMain standardMean
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ = ‖standardWindowMass Y‖ *
        (‖z‖ ^ 2 * (1 / (realSL2FrameHaar (gamma0FrameDomain q)).toReal)) := by
      ring
    _ ≤ _ := mul_le_mul (standardWindowMass_le hY)
      (mul_le_mul_of_nonneg_left (gamma0_frame_reciprocal_le q) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (one_div_nonneg.mpr ENNReal.toReal_nonneg))
      (by positivity)

private theorem pair_constant_sum {ι : Type*} (I : Finset ι) (a : ι → ℂ) (c : ℂ) :
    (∑ i ∈ I, ∑ k ∈ I, conj (a i) * a k * c) =
      conj (∑ i ∈ I, a i) * (∑ i ∈ I, a i) * c := by
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

structure PairOrbitData where
  q₁ : ℕ
  q₂ : ℕ
  e : ℕ
  sq₁ : Squarefree q₁
  sq₂ : Squarefree q₂
  divides : e ∣ pairGcd q₁ q₂
  weight : ↥(pairOrbit (pairLcm q₁ q₂) e) → ℂ

namespace PairOrbitData

variable (D : PairOrbitData)

abbrev L := pairLcm D.q₁ D.q₂

def level := D.L * D.e

theorem squarefree : Squarefree D.L := pairLcm_squarefree D.sq₁ D.sq₂

theorem e_dvd : D.e ∣ D.L := D.divides.trans (pairGcd_dvd_pairLcm _ _)

instance eNe : NeZero D.e :=
  ⟨ne_zero_of_dvd_ne_zero D.squarefree.ne_zero D.e_dvd⟩

instance levelNe : NeZero D.level :=
  ⟨mul_ne_zero D.squarefree.ne_zero (NeZero.ne D.e)⟩

def weightSum : ℂ :=
  ∑ u ∈ orbitIndices D.L D.e, D.weight u

def haarCost : ℝ :=
  ‖D.weightSum‖ ^ 2 * (32 / (D.level : ℝ))

def energy (j : ℤ) (R : ℝ) : ℝ :=
  finitePointReferenceEnergy D.level R (orbitIndices D.L D.e) (orbitX j) D.weight

def raw (j : ℤ) (Y : ℝ) : ℂ :=
  ∑ u ∈ orbitIndices D.L D.e, ∑ v ∈ orbitIndices D.L D.e,
    conj (D.weight u) * D.weight v * orbitEntry j Y u v

theorem energy_nonneg (j : ℤ) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ D.energy j R :=
  pair_reference_nonneg D.level hR (orbitIndices D.L D.e) (orbitX j) D.weight

theorem centered_eq (j : ℤ) (Y : ℝ) :
    D.raw j Y - pairMain D.level Y D.weightSum =
      finiteKernelPair (centeredFrameTestKernel D.level (standardFrameWindow Y))
        (orbitIndices D.L D.e) (orbitIndices D.L D.e)
        (orbitX j) (orbitX 0) D.weight D.weight := by
  have hk (u v : ↥(pairOrbit D.L D.e)) :
      centeredFrameTestKernel D.level (standardFrameWindow Y)
        (orbitX j u, orbitX 0 v) =
        orbitEntry j Y u v - standardMean D.level Y := by
    rw [orbitX_zero]
    exact orbit_entry_centered D.squarefree D.e_dvd u v j Y
  simp only [finiteKernelPair, hk, mul_sub, Finset.sum_sub_distrib]
  rw [pair_constant_sum] <;> rfl

theorem centered_le {C η Y Z₀ Z₁ Z₂ : ℝ} (hs : StandardAutomorphicBound C η)
    (j : ℤ) (hY : 1 ≤ Y) (h₀ : 1 ≤ Z₀) (h₁ : 1 ≤ Z₁) (h₂ : 1 ≤ Z₂)
    (hZ : Y ≤ Z₀ * Z₁ * Z₂) :
    ‖D.raw j Y - pairMain D.level Y D.weightSum‖ ≤
      pairSpectralFactor C η Y Z₀ Z₁ Z₂ *
        (Real.sqrt (D.energy j Z₁) * Real.sqrt (D.energy 0 Z₂)) := by
  rw [D.centered_eq]
  exact hs D.level hY h₀ h₁ h₂ hZ
    (orbitIndices D.L D.e) (orbitIndices D.L D.e)
    (orbitX j) (orbitX 0) D.weight D.weight

theorem raw_le {C η Y Z₀ Z₁ Z₂ : ℝ} (hs : StandardAutomorphicBound C η)
    (j : ℤ) (hY : 1 ≤ Y) (h₀ : 1 ≤ Z₀) (h₁ : 1 ≤ Z₁) (h₂ : 1 ≤ Z₂)
    (hZ : Y ≤ Z₀ * Z₁ * Z₂) :
    ‖D.raw j Y‖ ≤ pairSpectralFactor C η Y Z₀ Z₁ Z₂ *
      (Real.sqrt (D.energy j Z₁) * Real.sqrt (D.energy 0 Z₂)) +
      40 * Y * D.haarCost := by
  have h := norm_add_le
    (D.raw j Y - pairMain D.level Y D.weightSum)
    (pairMain D.level Y D.weightSum)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (D.centered_le hs j hY h₀ h₁ h₂ hZ)
    (pairMain_le D.level hY D.weightSum))

end PairOrbitData

def affineOrbitData {a b : ℕ} [NeZero a] [NeZero b]
    (ha : Squarefree a) (hb : Squarefree b)
    {e : ℕ} (he : e ∣ pairGcd a b)
    (F : ZMod a → ℝ) (G : ZMod b → ℝ) (c : ℂ) : PairOrbitData where
  q₁ := a
  q₂ := b
  e := e
  sq₁ := ha
  sq₂ := hb
  divides := he
  weight z := c * (pairAffineWeight F G e z : ℂ)

theorem affineOrbitData_weightSum {a b : ℕ} [NeZero a] [NeZero b]
    (ha : Squarefree a) (hb : Squarefree b) {e : ℕ} (he : e ∣ pairGcd a b)
    (F : ZMod a → ℝ) (G : ZMod b → ℝ) (c : ℂ) :
    (affineOrbitData ha hb he F G c).weightSum =
      c * (affineOrbitMass F G (pairGcd a b) e : ℂ) := by
  change (∑ z ∈ orbitIndices (pairLcm a b) e,
    c * (pairAffineWeight F G e z : ℂ)) = _
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, pairAffineWeight_sum F G ha hb he]

/-! ## 跨模数对的参考能量合并 -/

theorem pairSpectralFactor_nonneg {C η Y Z₀ Z₁ Z₂ : ℝ}
    (hC : 0 ≤ C) (hY : 1 ≤ Y) (h₀ : 1 ≤ Z₀) (h₁ : 1 ≤ Z₁) (h₂ : 1 ≤ Z₂) :
    0 ≤ pairSpectralFactor C η Y Z₀ Z₁ Z₂ := by
  have hl := Real.log_nonneg hY
  have hz := zero_le_one.trans h₀
  have ha := zero_le_one.trans h₁
  have hb := zero_le_one.trans h₂
  unfold pairSpectralFactor
  positivity

theorem pair_orbit_family_bound {ι : Type*} (I : Finset ι)
    (D : ι → PairOrbitData) {C η Y Z₀ Z₁ Z₂ : ℝ}
    (hC : 0 ≤ C) (hs : StandardAutomorphicBound C η)
    (j : ℤ) (hY : 1 ≤ Y) (h₀ : 1 ≤ Z₀) (h₁ : 1 ≤ Z₁) (h₂ : 1 ≤ Z₂)
    (hZ : Y ≤ Z₀ * Z₁ * Z₂) :
    ‖∑ i ∈ I, (D i).raw j Y‖ ≤
      pairSpectralFactor C η Y Z₀ Z₁ Z₂ *
        (Real.sqrt (∑ i ∈ I, (D i).energy j Z₁) *
          Real.sqrt (∑ i ∈ I, (D i).energy 0 Z₂)) +
      40 * Y * ∑ i ∈ I, (D i).haarCost := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => (D i).raw_le hs j hY h₀ h₁ h₂ hZ)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcs := Real.sum_sqrt_mul_sqrt_le I
    (fun i => (D i).energy_nonneg j h₁)
    (fun i => (D i).energy_nonneg 0 h₂)
  exact add_le_add (mul_le_mul_of_nonneg_left hcs
    (pairSpectralFactor_nonneg (η := η) hC hY h₀ h₁ h₂)) le_rfl

private theorem pair_factor_at_scale {G H : ℝ} (hG : 0 < G) (hH : 0 < H)
    (C η A : ℝ) :
    pairSpectralFactor C η (G ^ 2) (G ^ 2 / H ^ 4) (H ^ 2) (H ^ 2) *
      (A * H ^ 2) =
      C * (1 + Real.log (G ^ 2)) * (H ^ 2 * H ^ 2) ^ η *
        A * G ^ (3 / 2 : ℝ) * H := by
  have hp : (G ^ 2 / H ^ 4) ^ (1 / 4 : ℝ) = G ^ (1 / 2 : ℝ) / H := by
    rw [Real.div_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul hG.le, ← Real.rpow_natCast_mul hH.le]
    norm_num
  have hg : G ^ (3 / 2 : ℝ) = G * G ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hG, Real.rpow_one]
  rw [pairSpectralFactor, Real.sqrt_sq hG.le, hp, hg]
  field_simp [hH.ne'] <;> ring

-- 权中可吸收每个模数对的归一化系数。
-- 两侧能量在跨轨道求和后才取平方根。
theorem lemma2_pair_orbit_bound {ι : Type*} (I : Finset ι)
    (D : ι → PairOrbitData) {C η G H Q A B : ℝ}
    (hC : 0 ≤ C) (hs : StandardAutomorphicBound C η)
    (j : ℤ) (hH : 1 ≤ H) (hG : H ^ 2 ≤ G) (hA : 0 ≤ A)
    (hx : (∑ i ∈ I, (D i).energy j (H ^ 2)) ≤ A * H ^ 2)
    (hy : (∑ i ∈ I, (D i).energy 0 (H ^ 2)) ≤ A * H ^ 2)
    (hm : (∑ i ∈ I, (D i).haarCost) ≤ B * H ^ 2 / Q ^ 2) :
    ‖∑ i ∈ I, (D i).raw j (G ^ 2)‖ ≤
      C * (1 + Real.log (G ^ 2)) * (H ^ 2 * H ^ 2) ^ η *
        A * G ^ (3 / 2 : ℝ) * H +
      40 * B * (G ^ 2 * H ^ 2 / Q ^ 2) := by
  have hh := zero_lt_one.trans_le hH
  have h₂ : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hg := zero_lt_one.trans_le (h₂.trans hG)
  have hY : 1 ≤ G ^ 2 := one_le_pow₀ (h₂.trans hG)
  have h₀ : 1 ≤ G ^ 2 / H ^ 4 := by
    apply (one_le_div (by positivity : 0 < H ^ 4)).mpr
    rw [show H ^ 4 = (H ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg H) hG 2
  have hZ : G ^ 2 ≤ G ^ 2 / H ^ 4 * H ^ 2 * H ^ 2 := by
    apply le_of_eq
    field_simp [hh.ne'] <;> ring
  refine (pair_orbit_family_bound I D hC hs j hY h₀ h₂ h₂ hZ).trans ?_
  apply add_le_add
  · have hroot := mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← pow_two, Real.sq_sqrt (by positivity : 0 ≤ A * H ^ 2)] at hroot
    exact (mul_le_mul_of_nonneg_left hroot
      (pairSpectralFactor_nonneg (η := η) hC hY h₀ h₂ h₂)).trans_eq
        (pair_factor_at_scale hg hh C η A)
  · exact (mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ 40 * G ^ 2)).trans_eq (by ring)

/-! ## 引理 2 的有限窗覆盖接口 -/

def pairWindowWeight (j : ℤ) (R : ℝ) (g : SL2Z) : ℝ :=
  (standardFrameWindow (R ^ 2) (pairReal (ModularGroup.T ^ j * g))).re

theorem pairWindowWeight_nonneg (j : ℤ) (R : ℝ) (g : SL2Z) :
    0 ≤ pairWindowWeight j R g := by
  let z := pairReal (ModularGroup.T ^ j * g) • UpperHalfPlane.I
  exact (standardWindowTest2D_range (z.re, R ^ 2 * z.im)).1

theorem lemma2_of_finite_cover {ι κ : Type*}
    (I : Finset ι) (D : ι → PairOrbitData)
    (W : Finset κ) (j : κ → ℤ) (R : κ → ℝ)
    (S U : Finset SL2Z) (f : SL2Z → ℝ) (hSU : S ⊆ U)
    {C η H Q A B : ℝ} (hC : 0 ≤ C) (hs : StandardAutomorphicBound C η)
    (hH : 1 ≤ H) (hR : ∀ k ∈ W, H ^ 2 ≤ R k) (hA : 0 ≤ A)
    (hc : ∀ g ∈ S, 1 ≤ ∑ k ∈ W, pairWindowWeight (j k) (R k) g)
    (hexp : ∀ k ∈ W,
      (∑ g ∈ U, pairWindowWeight (j k) (R k) g * f g ^ 2) =
        (∑ i ∈ I, (D i).raw (j k) (R k ^ 2)).re)
    (hx : ∀ k ∈ W,
      (∑ i ∈ I, (D i).energy (j k) (H ^ 2)) ≤ A * H ^ 2)
    (hy : (∑ i ∈ I, (D i).energy 0 (H ^ 2)) ≤ A * H ^ 2)
    (hm : (∑ i ∈ I, (D i).haarCost) ≤ B * H ^ 2 / Q ^ 2) :
    (∑ g ∈ S, f g ^ 2) ≤ ∑ k ∈ W,
      (C * (1 + Real.log (R k ^ 2)) * (H ^ 2 * H ^ 2) ^ η *
        A * R k ^ (3 / 2 : ℝ) * H +
        40 * B * (R k ^ 2 * H ^ 2 / Q ^ 2)) := by
  let w (g : SL2Z) := ∑ k ∈ W, pairWindowWeight (j k) (R k) g
  have hw (g : SL2Z) : 0 ≤ w g :=
    Finset.sum_nonneg fun _ _ => pairWindowWeight_nonneg _ _ _
  calc
    _ ≤ ∑ g ∈ S, w g * f g ^ 2 := Finset.sum_le_sum fun g hg =>
      le_mul_of_one_le_left (sq_nonneg _) (hc g hg)
    _ ≤ ∑ g ∈ U, w g * f g ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSU
        (fun g _ _ => mul_nonneg (hw g) (sq_nonneg _))
    _ = ∑ k ∈ W, ∑ g ∈ U, pairWindowWeight (j k) (R k) g * f g ^ 2 := by
      simp only [w, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [hexp k hk]
      exact (Complex.re_le_norm _).trans
        (lemma2_pair_orbit_bound I D hC hs (j k) hH (hR k hk) hA (hx k hk) hy hm)

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end
