import Mathlib
import Conjectures.Goldbach.CosetBlockMostPositive
import Conjectures.Goldbach.ThetaOrthogonalResidual
import Conjectures.Goldbach.CosetNormalizedEuler
import Conjectures.Goldbach.Shimura1975PositiveLogDerivative
import Conjectures.Goldbach.Ogp01AnglesFixed.Book001Engine
import Conjectures.Goldbach.Ogp01AnglesFixed.RangeSize
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup002
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BetaIoi
import Conjectures.Goldbach.Shimura1975LocalZeroContribution
import Conjectures.Goldbach.Shimura1975BoundaryNonvanishing
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.QuadraticPrimes.LpfBaseline.LpfAutomorphicKernel, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Conjectures.QuadraticPrimes.LpfBaselineMatrices

open Matrix

abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

open MeasureTheory
open scoped ENNReal NNReal

theorem sl2_real_upperHalfPlane_measurePreserving (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    MeasurePreserving (fun z : UpperHalfPlane => g • z) := by
  change MeasurePreserving (fun z : UpperHalfPlane => g.toGL • z)
  exact measurePreserving_smul g.toGL volume

noncomputable def upperHalfPlaneDensity (y : ℝ) : ℝ≥0∞ :=
  ↑((1 / ‖y‖₊) ^ 2 : ℝ≥0)

theorem upper_half_plane_density_of_pos {y : ℝ} (hy : 0 < y) :
    upperHalfPlaneDensity y = ENNReal.ofReal (y ^ (-2 : ℝ)) := by
  unfold upperHalfPlaneDensity
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rw [Real.rpow_neg hy.le, Real.rpow_two, Real.norm_eq_abs, abs_of_pos hy, one_div, inv_pow]

theorem upper_half_plane_density_integral {y : ℝ} (hy : 0 < y) :
    (∫⁻ t in Set.Ioi y, upperHalfPlaneDensity t) = ENNReal.ofReal (1 / y) := by
  have hEq : (∫⁻ t in Set.Ioi y, upperHalfPlaneDensity t) =
      ∫⁻ t in Set.Ioi y, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    exact fun t ht => upper_half_plane_density_of_pos (hy.trans ht)
  have hI : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi y) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hy
  have h₀ : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi y)] (fun t : ℝ => t ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hy.trans ht).le _
  rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hI h₀,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hy]
  congr 1
  norm_num [Real.rpow_neg hy.le, Real.rpow_one, one_div]

theorem volume_modular_fundamental_domain_le_two :
    (volume : Measure UpperHalfPlane) ModularGroup.fd ≤ 2 := by
  let X := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let Y := Set.Ioi (1 / 2 : ℝ)
  let T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (X ×ˢ Y)
  have hContain : (UpperHalfPlane.coe '' ModularGroup.fd) ⊆ T := by
    rintro ζ ⟨z, hz, rfl⟩
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    have hi : (1 / 2 : ℝ) < z.im := by
      by_contra! h'
      have hsq := pow_le_pow_left₀ z.im_pos.le h' 2
      nlinarith only [h, hsq]
    change ((z : ℂ).re, (z : ℂ).im) ∈ X ×ˢ Y
    exact ⟨by simpa [X, neg_div] using abs_le.mp hz.2, hi⟩
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine (lintegral_mono_set hContain).trans ?_
  have hTrans :
      (∫⁻ z : ℂ in T, ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0)) =
      ∫⁻ p : ℝ × ℝ in X ×ˢ Y, upperHalfPlaneDensity p.2 := by
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      (Complex.measurableEquivRealProd.measurableEmbedding) (fun p => upperHalfPlaneDensity p.2) _
  rw [hTrans, Measure.volume_eq_prod]
  have hMeas : Measurable (fun p : ℝ × ℝ => upperHalfPlaneDensity p.2) := by
    unfold upperHalfPlaneDensity
    fun_prop
  rw [setLIntegral_prod _ hMeas.aemeasurable]
  change (∫⁻ _ : ℝ in X, ∫⁻ y : ℝ in Set.Ioi (1 / 2), upperHalfPlaneDensity y) ≤ 2
  rw [upper_half_plane_density_integral (by norm_num : (0 : ℝ) < 1 / 2), setLIntegral_const]
  unfold X
  rw [Real.volume_Icc]
  norm_num

theorem measurePreserving_modular_matrix (g : SL2Z) :
    MeasurePreserving (fun z : UpperHalfPlane => g • z) := by
  let gR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g
  change MeasurePreserving (fun z : UpperHalfPlane => gR • z)
  exact sl2_real_upperHalfPlane_measurePreserving gR

theorem volume_real_graph_eq_zero (f : ℝ → ℝ) (hf : Continuous f) :
    (volume : Measure (ℝ × ℝ)) {p | p.2 = f p.1} = 0 := by
  have hG : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} :=
    (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hG]
  have hs (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = f p.1} = {f x} := by
    ext y
    rfl
  simp only [hs, measure_singleton, lintegral_zero]

theorem volume_real_vertical_eq_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) ({c} ×ˢ Set.univ) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

theorem volume_modular_domain_boundary_zero :
    (volume : Measure UpperHalfPlane) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  let f (x : ℝ) := Real.sqrt (1 - x ^ 2)
  let S : Set (ℝ × ℝ) := {p | p.2 = f p.1} ∪
    ({(1 / 2 : ℝ)} ×ˢ Set.univ) ∪ ({(-1 / 2 : ℝ)} ×ˢ Set.univ)
  have hf : Continuous f := by unfold f; fun_prop
  have hS : (volume : Measure (ℝ × ℝ)) S = 0 :=
    measure_union_null (measure_union_null (volume_real_graph_eq_zero f hf)
      (volume_real_vertical_eq_zero _)) (volume_real_vertical_eq_zero _)
  have hT : (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹' S) = 0 :=
    (Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv S).trans hS
  have hsub : UpperHalfPlane.coe '' (ModularGroup.fd \ ModularGroup.fdo) ⊆
      Complex.measurableEquivRealProd ⁻¹' S := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzfd, hzfdo⟩ := hz
    change 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ 1 / 2 at hzfd
    change ¬(1 < Complex.normSq (z : ℂ) ∧ |z.re| < 1 / 2) at hzfdo
    change (((z : ℂ).re, (z : ℂ).im) : ℝ × ℝ) ∈ S
    by_cases hcircle : Complex.normSq (z : ℂ) = 1
    · apply Or.inl
      apply Or.inl
      change z.im = Real.sqrt (1 - z.re ^ 2)
      rw [Complex.normSq_apply] at hcircle
      change z.re * z.re + z.im * z.im = 1 at hcircle
      rw [show 1 - z.re ^ 2 = z.im ^ 2 by nlinarith only [hcircle],
        Real.sqrt_sq z.im_pos.le]
    · have hinside : 1 < Complex.normSq (z : ℂ) := lt_of_le_of_ne hzfd.1 (Ne.symm hcircle)
      have hside : |z.re| = 1 / 2 := le_antisymm hzfd.2
        (le_of_not_gt (fun h => hzfdo ⟨hinside, h⟩))
      by_cases hpos : 0 ≤ z.re
      · rw [abs_of_nonneg hpos] at hside
        exact Or.inl (Or.inr ⟨hside, Set.mem_univ _⟩)
      · rw [abs_of_neg (lt_of_not_ge hpos)] at hside
        exact Or.inr ⟨(show z.re = -1 / 2 by linarith only [hside]), Set.mem_univ _⟩
  rw [UpperHalfPlane.volume_eq_lintegral]
  exact setLIntegral_measure_zero _ _ (measure_mono_null hsub hT)

noncomputable def effectiveModularGroup : Subgroup (Equiv.Perm UpperHalfPlane) :=
  (MulAction.toPermHom SL2Z UpperHalfPlane).range

noncomputable def toEffectiveModularMatrix : SL2Z →* effectiveModularGroup :=
  (MulAction.toPermHom SL2Z UpperHalfPlane).rangeRestrict

theorem to_effective_modular_matrix_surjective : Function.Surjective toEffectiveModularMatrix :=
  MonoidHom.rangeRestrict_surjective _

@[simp] private theorem to_effective_modular_matrix_smul (g : SL2Z) (z : UpperHalfPlane) :
    toEffectiveModularMatrix g • z = g • z := rfl

theorem measurePreserving_effective_modular_matrix (g : effectiveModularGroup) :
    MeasurePreserving (fun z : UpperHalfPlane => g • z) := by
  obtain ⟨a, rfl⟩ := to_effective_modular_matrix_surjective g
  simpa using measurePreserving_modular_matrix a

theorem effective_modular_fundamental_domain :
    IsFundamentalDomain effectiveModularGroup ModularGroup.fdo (volume : Measure UpperHalfPlane) := by
  let coords (g : SL2Z) : (ℤ × ℤ) × (ℤ × ℤ) := ((g.1 0 0, g.1 0 1), (g.1 1 0, g.1 1 1))
  have hInj : Function.Injective coords := by
    intro g h he
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrArg (fun p => p.1.1) he
    · exact congrArg (fun p => p.1.2) he
    · exact congrArg (fun p => p.2.1) he
    · exact congrArg (fun p => p.2.2) he
  let _ : Countable SL2Z := hInj.countable
  apply IsFundamentalDomain.mk'' ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet ?_ ?_
    (fun g => (measurePreserving_effective_modular_matrix g).quasiMeasurePreserving)
  · have hn : ∀ᵐ z : UpperHalfPlane ∂volume, z ∉ ModularGroup.fd \ ModularGroup.fdo := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using volume_modular_domain_boundary_zero
    have hall : ∀ᵐ z : UpperHalfPlane ∂volume,
        ∀ g : SL2Z, g • z ∉ ModularGroup.fd \ ModularGroup.fdo :=
      ae_all_iff.2 fun g => (measurePreserving_modular_matrix g).quasiMeasurePreserving.ae hn
    filter_upwards [hall] with z hz
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
    refine ⟨toEffectiveModularMatrix g, ?_⟩
    rw [to_effective_modular_matrix_smul]
    by_contra h
    exact hz g ⟨hg, h⟩
  · intro g hg
    obtain ⟨a, rfl⟩ := to_effective_modular_matrix_surjective g
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun z hz hzo => hg ?_)
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hz
    rw [to_effective_modular_matrix_smul] at hzo
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hu hzo with rfl | ha
    · exact map_one _
    · rw [ha]
      apply Subtype.ext
      apply Equiv.ext
      intro u'
      change (-1 : SL2Z) • u' = u'
      simp

noncomputable def effectiveGamma0 (q : ℕ) : Subgroup effectiveModularGroup :=
  (CongruenceSubgroup.Gamma0 q).map toEffectiveModularMatrix

def interiorModularPoint : UpperHalfPlane := ⟨⟨0, 2⟩, by norm_num⟩

theorem interior_modular_point_mem : interiorModularPoint ∈ ModularGroup.fdo := by
  change 1 < Complex.normSq (⟨0, 2⟩ : ℂ) ∧ |(0 : ℝ)| < 1 / 2
  norm_num [Complex.normSq_apply]

theorem effective_modular_neg_one : toEffectiveModularMatrix (-1 : SL2Z) = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  change (-1 : SL2Z) • z = z
  simp

theorem effective_modular_eq_one_iff (g : SL2Z) :
    toEffectiveModularMatrix g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have he := congrArg (fun k : effectiveModularGroup => k • interiorModularPoint) h
    have he' : g • interiorModularPoint = interiorModularPoint := by
      simpa only [to_effective_modular_matrix_smul, one_smul] using he
    have hF : g • interiorModularPoint ∈ ModularGroup.fdo := he'.symm ▸ interior_modular_point_mem
    exact ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo interior_modular_point_mem hF
  · rintro (rfl | rfl)
    · exact map_one _
    · exact effective_modular_neg_one

open Filter Function MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Pointwise Topology MatrixGroups
theorem upper_half_plane_periodization_integral {Γ : Type*} [Group Γ] [Countable Γ]
    [MulAction Γ UpperHalfPlane] [MeasurableConstSMul Γ UpperHalfPlane]
    [SMulInvariantMeasure Γ UpperHalfPlane volume] {D : Set UpperHalfPlane}
    (hD : IsFundamentalDomain Γ D (volume : Measure UpperHalfPlane)) (f : UpperHalfPlane → ℂ)
    (hf : Integrable f) :
    (∫ z in D, ∑' γ : Γ, f (γ • z)) = ∫ z, f z := by
  have hMeas (γ : Γ) : AEStronglyMeasurable (fun z : UpperHalfPlane => f (γ • z))
      (volume.restrict D) :=
    ((measurePreserving_smul γ volume).integrable_comp_of_integrable hf).restrict.aestronglyMeasurable
  have hSum : (∑' γ : Γ, ∫⁻ z in D, ‖f (γ • z)‖ₑ) ≠ ∞ := by
    rw [← hD.lintegral_eq_tsum'' (fun z => ‖f z‖ₑ)]
    exact ne_of_lt hf.hasFiniteIntegral
  rw [integral_tsum hMeas hSum, ← hD.integral_eq_tsum'' f hf]

theorem sl2_det_coordinates (g : SL2Z) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

local instance : MeasurableConstSMul effectiveModularGroup UpperHalfPlane where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

local instance : SMulInvariantMeasure effectiveModularGroup UpperHalfPlane volume where
  measure_preimage_smul g _ h := (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

def halfPlanePoint (x y : ℝ) (hy : 0 < y) : UpperHalfPlane :=
  ⟨⟨x, y⟩, hy⟩

theorem gamma0_bottom_row_characterization (q : ℕ) (c d : ℤ) :
    (∃ g : SL2Z, g ∈ CongruenceSubgroup.Gamma0 q ∧ g 1 0 = c ∧ g 1 1 = d) ↔
      (q : ℤ) ∣ c ∧ IsCoprime d c := by
  constructor
  · rintro ⟨g, hg, rfl, rfl⟩
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hg), ?_⟩
    refine ⟨g 0 0, -(g 0 1), ?_⟩
    linarith only [sl2_det_coordinates g]
  · rintro ⟨hq, a, b, hab⟩
    let g : SL2Z := ⟨!![a, -b; c, d], by
      rw [Matrix.det_fin_two_of]
      linarith only [hab]⟩
    exact ⟨g, CongruenceSubgroup.Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq), rfl, rfl⟩

theorem sl2_same_bottom_row_iff_translation (g h : SL2Z) :
    (g 1 0 = h 1 0 ∧ g 1 1 = h 1 1) ↔ ∃ k : ℤ, g = ModularGroup.T ^ k * h := by
  constructor
  · intro ⟨hc, hd⟩
    let v := g * h⁻¹
    have hv₀ : v 1 0 = 0 := by
      change (g.val * (h⁻¹).val) 1 0 = 0
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl h, Matrix.mul_apply, Fin.sum_univ_two, hc, hd] <;> ring
    have hv₁ : v 1 1 = 1 := by
      change (g.val * (h⁻¹).val) 1 1 = 1
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl h, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
      linarith only [sl2_det_coordinates h]
    have huv := sl2_det_coordinates v
    rw [hv₀, hv₁, mul_one, mul_zero, sub_zero] at huv
    let k := v 0 1
    have ht : v = ModularGroup.T ^ k := by
      apply Subtype.ext
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [huv, hv₀, hv₁, k]
    refine ⟨k, ?_⟩
    rw [← ht]
    simp [v]
  · rintro ⟨k, rfl⟩
    exact ⟨congrFun (ModularGroup.T_pow_mul_apply_one k h) 0,
      congrFun (ModularGroup.T_pow_mul_apply_one k h) 1⟩

theorem gamma0_right_translate_iff (q : ℕ) (g h : SL2Z) :
    h * g⁻¹ ∈ CongruenceSubgroup.Gamma0 q ↔
      (q : ℤ) ∣ h 1 0 * g 1 1 - h 1 1 * g 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hRow : (h * g⁻¹) 1 0 = h 1 0 * g 1 1 - h 1 1 * g 1 0 := by
    change (h.val * (g⁻¹).val) 1 0 = _
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl g, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [hRow]

theorem gamma0_translated_bottom_row_characterization (q : ℕ) (g : SL2Z) (c d : ℤ) :
    (∃ γ ∈ CongruenceSubgroup.Gamma0 q, (γ * g) 1 0 = c ∧ (γ * g) 1 1 = d) ↔
      (q : ℤ) ∣ c * g 1 1 - d * g 1 0 ∧ IsCoprime d c := by
  constructor
  · rintro ⟨γ, hγ, hc, hd⟩
    have hh : γ * g * g⁻¹ ∈ CongruenceSubgroup.Gamma0 q := by
      simpa only [mul_inv_cancel_right] using hγ
    have hQ := (gamma0_right_translate_iff q g (γ * g)).mp hh
    have hDet := sl2_det_coordinates (γ * g)
    rw [hc, hd] at hQ hDet
    exact ⟨hQ, (γ * g) 0 0, -(γ * g) 0 1, by linarith only [hDet]⟩
  · rintro ⟨hQ, hC⟩
    obtain ⟨h, _, hc, hd⟩ := (gamma0_bottom_row_characterization 1 c d).mpr (by simp [hC])
    have hh : h * g⁻¹ ∈ CongruenceSubgroup.Gamma0 q :=
      (gamma0_right_translate_iff q g h).mpr (by simpa only [hc, hd] using hQ)
    exact ⟨h * g⁻¹, hh, by simpa only [inv_mul_cancel_right] using hc,
      by simpa only [inv_mul_cancel_right] using hd⟩

def upperHalfPlaneXY (z : UpperHalfPlane) : ℝ × ℝ := (z.re, z.im)

theorem measurableEmbedding_upperHalfPlaneXY : MeasurableEmbedding upperHalfPlaneXY :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

theorem int_mem_unit_strip_iff (x : ℝ) (k : ℤ) :
    x + (k : ℝ) ∈ Set.Ico 0 1 ↔ k = -⌊x⌋ := by
  have he : x + (k : ℝ) ∈ Set.Ico 0 1 ↔ ⌊x + (k : ℝ)⌋ = 0 := by
    change (0 ≤ x + (k : ℝ) ∧ x + (k : ℝ) < 1) ↔ ⌊x + (k : ℝ)⌋ = 0
    simpa only [Int.cast_zero, zero_add] using
      (Int.floor_eq_iff (a := x + (k : ℝ)) (z := 0)).symm
  rw [he, Int.floor_add_intCast]
  omega

noncomputable def leftCosetPeriodizationEquiv {G : Type*} [Group G] (H : Subgroup G) :
    ((G ⧸ H) × H) ≃ G := by
  let mk (g : G) : G ⧸ H := QuotientGroup.mk g
  have hOut (q : G ⧸ H) : mk q.out = q := QuotientGroup.out_eq' q
  have hSub (g : G) : (mk g).out⁻¹ * g ∈ H := QuotientGroup.eq.mp (hOut (mk g))
  let base : G ≃ (G ⧸ H) × H := {
    toFun := fun g => (mk g, ⟨(mk g).out⁻¹ * g, hSub g⟩)
    invFun := fun j => j.1.out * (j.2 : G)
    left_inv := fun g => by simp [mul_assoc]
    right_inv := fun j => by
      have hq : mk (j.1.out * (j.2 : G)) = j.1 := by
        refine Eq.trans (QuotientGroup.eq.mpr ?_) (hOut j.1)
        have h : (j.1.out * (j.2 : G))⁻¹ * j.1.out = (j.2 : G)⁻¹ := by group
        rw [h]
        exact H.inv_mem j.2.property
      refine Prod.ext hq (Subtype.ext ?_)
      change (mk (j.1.out * (j.2 : G))).out⁻¹ * (j.1.out * (j.2 : G)) = (j.2 : G)
      simp [hq, ← mul_assoc]
  }
  exact base.symm.trans (Equiv.inv G)

theorem left_coset_periodization_equiv_apply {G : Type*} [Group G]
    (H : Subgroup G) (j : (G ⧸ H) × H) :
    leftCosetPeriodizationEquiv H j = ((j.2 : G)⁻¹) * j.1.out⁻¹ := by
  change (j.1.out * (j.2 : G))⁻¹ = _
  group

theorem tsum_left_quotient_periodization {G α : Type*} [Group G] [MulAction G α]
    (H : Subgroup G) (F W : α → ℂ) (z : α)
    (hAbs : Summable fun g : G => F (g • z))
    (hPeriod : ∀ v : α, (∑' k : H, F ((k : G) • v)) = W v) :
    (∑' g : G, F (g • z)) = ∑' q : G ⧸ H, W (q.out⁻¹ • z) := by
  let e := leftCosetPeriodizationEquiv H
  have hE (j : (G ⧸ H) × H) : e j = ((j.2 : G)⁻¹) * j.1.out⁻¹ :=
    left_coset_periodization_equiv_apply H j
  have hs : Summable (fun j : (G ⧸ H) × H => F (e j • z)) := e.summable_iff.mpr hAbs
  calc
    _ = ∑' j : (G ⧸ H) × H, F (e j • z) := (e.tsum_eq (fun g : G => F (g • z))).symm
    _ = ∑' q : G ⧸ H, ∑' k : H, F (e (q, k) • z) :=
      hs.tsum_prod' (fun _ => hs.comp_injective (fun _ _ he => congrArg Prod.snd he))
    _ = _ := by
      apply tsum_congr
      intro q
      simp only [hE, mul_smul]
      exact ((Equiv.inv H).tsum_eq (fun k : H => F ((k : G) • (q.out⁻¹ • z)))).trans (hPeriod _)

theorem poincare_coset_unfold_integral {Γ : Type*} [Group Γ] [Countable Γ]
    [MulAction Γ UpperHalfPlane] [MeasurableConstSMul Γ UpperHalfPlane]
    [SMulInvariantMeasure Γ UpperHalfPlane volume] {D : Set UpperHalfPlane}
    (hD : IsFundamentalDomain Γ D (volume : Measure UpperHalfPlane))
    (H : Subgroup Γ) (F W : UpperHalfPlane → ℂ) (hF : Integrable F)
    (hAbs : ∀ᵐ z : UpperHalfPlane ∂(volume.restrict D), Summable fun g : Γ => F (g • z))
    (hPeriod : ∀ z : UpperHalfPlane, (∑' k : H, F ((k : Γ) • z)) = W z) :
    (∫ z in D, ∑' q : Γ ⧸ H, W (q.out⁻¹ • z)) = ∫ z, F z := by
  rw [← upper_half_plane_periodization_integral hD F hF]
  apply integral_congr_ae
  filter_upwards [hAbs] with z hz
  exact (tsum_left_quotient_periodization H F W z hz hPeriod).symm

local instance : Countable SL2Z := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

noncomputable def effectiveUnitTranslation (q : ℕ) : effectiveGamma0 q := by
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 q := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    simp [ModularGroup.T]
  exact ⟨toEffectiveModularMatrix ModularGroup.T, ⟨ModularGroup.T, hT, rfl⟩⟩

noncomputable def unitTranslationSubgroup (q : ℕ) : Subgroup (effectiveGamma0 q) :=
  Subgroup.zpowers (effectiveUnitTranslation q)

theorem effective_unit_translation_pow_smul (q : ℕ) (k : ℤ) (z : UpperHalfPlane) :
    ((effectiveUnitTranslation q) ^ k) • z = (k : ℝ) +ᵥ z := by
  have hPower : (((effectiveUnitTranslation q) ^ k : effectiveGamma0 q) : effectiveModularGroup) =
      toEffectiveModularMatrix (ModularGroup.T ^ k) := by
    rw [Subgroup.coe_zpow, map_zpow]
    rfl
  change ((((effectiveUnitTranslation q) ^ k : effectiveGamma0 q) : effectiveModularGroup) • z) = _
  rw [hPower, to_effective_modular_matrix_smul, UpperHalfPlane.modular_T_zpow_smul]

noncomputable def unitTranslationPower (q : ℕ) (k : ℤ) : unitTranslationSubgroup q :=
  ⟨(effectiveUnitTranslation q) ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩

noncomputable def unitTranslationEquiv (q : ℕ) : ℤ ≃ unitTranslationSubgroup q :=
  Equiv.ofBijective (unitTranslationPower q) (by
    constructor
    · intro j k he
      let z := interiorModularPoint
      have hAct := congrArg (fun t : unitTranslationSubgroup q => ((t : effectiveGamma0 q) • z).re) he
      change (((effectiveUnitTranslation q) ^ j) • z).re = (((effectiveUnitTranslation q) ^ k) • z).re at hAct
      rw [effective_unit_translation_pow_smul, effective_unit_translation_pow_smul,
        UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_re] at hAct
      exact_mod_cast (add_right_cancel hAct)
    · intro h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.property
      exact ⟨k, Subtype.ext hk⟩)

def unitHorocycleStrip : Set UpperHalfPlane := {z | z.re ∈ Set.Ico 0 1}

theorem unit_translation_equiv_mem_strip (q : ℕ) (k : ℤ) (z : UpperHalfPlane) :
    unitTranslationEquiv q k • z ∈ unitHorocycleStrip ↔ k = -⌊z.re⌋ := by
  change (((effectiveUnitTranslation q) ^ k) • z).re ∈ Set.Ico 0 1 ↔ _
  rw [effective_unit_translation_pow_smul, UpperHalfPlane.vadd_re, add_comm (k : ℝ) z.re]
  exact int_mem_unit_strip_iff z.re k

theorem gamma0_unit_horocycle_periodization (q : ℕ) (W : UpperHalfPlane → ℂ)
    (hW : ∀ u : unitTranslationSubgroup q, ∀ z : UpperHalfPlane, W (u • z) = W z)
    (z : UpperHalfPlane) :
    (∑' u : unitTranslationSubgroup q, unitHorocycleStrip.indicator W (u • z)) = W z := by
  rw [← (unitTranslationEquiv q).tsum_eq]
  rw [tsum_eq_single (-⌊z.re⌋)]
  · rw [Set.indicator_of_mem ((unit_translation_equiv_mem_strip q _ z).mpr rfl), hW]
  · intro k hk
    exact Set.indicator_of_notMem (fun h => hk ((unit_translation_equiv_mem_strip q k z).mp h)) _

theorem gamma0_unit_horocycle_unfold (q : ℕ) {D : Set UpperHalfPlane}
    (hD : IsFundamentalDomain (effectiveGamma0 q) D volume) (W : UpperHalfPlane → ℂ)
    (hW : ∀ u : unitTranslationSubgroup q, ∀ z : UpperHalfPlane, W (u • z) = W z)
    (hInt : IntegrableOn W unitHorocycleStrip)
    (hAbs : ∀ᵐ z ∂(volume.restrict D), Summable fun u : effectiveGamma0 q =>
      unitHorocycleStrip.indicator W (u • z)) :
    (∫ z in D, ∑' r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q, W (r.out⁻¹ • z)) =
      ∫ z in unitHorocycleStrip, W z := by
  have hStrip : MeasurableSet unitHorocycleStrip := UpperHalfPlane.continuous_re.measurable measurableSet_Ico
  haveI : Countable effectiveModularGroup := to_effective_modular_matrix_surjective.countable
  have hF : Integrable (unitHorocycleStrip.indicator W) :=
    (integrable_indicator_iff hStrip).mpr hInt
  rw [← integral_indicator hStrip]
  exact poincare_coset_unfold_integral hD (unitTranslationSubgroup q) (unitHorocycleStrip.indicator W)
    W hF hAbs (gamma0_unit_horocycle_periodization q W hW)

theorem neg_one_mul_sl2_entry (g : SL2Z) (i j : Fin 2) :
    ((-1 : SL2Z) * g) i j = -g i j := by
  change ((-(1 : Matrix (Fin 2) (Fin 2) ℤ)) * (g : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  simp [neg_mul]

theorem effective_modular_eq_iff (g h : SL2Z) :
    toEffectiveModularMatrix g = toEffectiveModularMatrix h ↔ g = h ∨ g = (-1 : SL2Z) * h := by
  constructor
  · intro he
    have hk : toEffectiveModularMatrix (g * h⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    rcases (effective_modular_eq_one_iff (g * h⁻¹)).mp hk with h₁ | h₂
    · exact Or.inl (by simpa [mul_assoc] using congrArg (fun x : SL2Z => x * h) h₁)
    · exact Or.inr (by simpa [mul_assoc] using congrArg (fun x : SL2Z => x * h) h₂)
  · rintro (rfl | rfl)
    · rfl
    · rw [map_mul, effective_modular_neg_one, one_mul]

def hasPositiveProjectiveRow (g : SL2Z) : Prop :=
  0 < g 1 0 ∨ g 1 0 = 0 ∧ g 1 1 = 1

noncomputable def positiveProjectiveRepresentative (g : SL2Z) : SL2Z :=
  if g 1 0 < 0 ∨ g 1 0 = 0 ∧ g 1 1 < 0 then (-1 : SL2Z) * g else g

theorem zero_left_projective_row_right_eq_one_or_neg {g : SL2Z} (hg : g 1 0 = 0) :
    g 1 1 = 1 ∨ g 1 1 = -1 := by
  have hd := sl2_det_coordinates g
  rw [hg, mul_zero, sub_zero] at hd
  have hUnit : IsUnit (g 1 1) := isUnit_iff_exists_inv.mpr ⟨g 0 0, by simpa only [mul_comm] using hd⟩
  exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (Int.isUnit_iff_abs_eq.mp hUnit)

theorem positive_projective_representative_has_positive_row (g : SL2Z) :
    hasPositiveProjectiveRow (positiveProjectiveRepresentative g) := by
  rcases lt_trichotomy (g 1 0) 0 with hc | hc | hc
  · refine Or.inl ?_
    rw [positiveProjectiveRepresentative, if_pos (Or.inl hc), neg_one_mul_sl2_entry]
    exact neg_pos.mpr hc
  · rcases zero_left_projective_row_right_eq_one_or_neg hc with hd | hd
    · exact Or.inr (by simp [positiveProjectiveRepresentative, hc, hd])
    · have hd₀ : g 1 1 < 0 := by omega
      exact Or.inr (by simp [positiveProjectiveRepresentative, hc, hd, hd₀, neg_one_mul_sl2_entry])
  · exact Or.inl (by simpa [positiveProjectiveRepresentative, not_lt.mpr hc.le, hc.ne'] using hc)

theorem effective_positive_projective_representative (g : SL2Z) :
    toEffectiveModularMatrix (positiveProjectiveRepresentative g) = toEffectiveModularMatrix g := by
  unfold positiveProjectiveRepresentative
  split_ifs
  · rw [map_mul, effective_modular_neg_one, one_mul]
  · rfl

theorem positive_projective_row_eq_of_effective {g h : SL2Z}
    (hg : hasPositiveProjectiveRow g) (hh : hasPositiveProjectiveRow h)
    (he : toEffectiveModularMatrix g = toEffectiveModularMatrix h) : g = h := by
  rcases (effective_modular_eq_iff g h).mp he with h | hNeg
  · exact h
  · subst g
    unfold hasPositiveProjectiveRow at hg hh
    simp only [neg_one_mul_sl2_entry] at hg
    rcases hg with h | ⟨h, h'⟩ <;> rcases hh with h₁ | ⟨h₁, h₂⟩ <;> omega

noncomputable def gamma0ToEffective (q : ℕ) : CongruenceSubgroup.Gamma0 q →* effectiveGamma0 q :=
  (toEffectiveModularMatrix.comp (CongruenceSubgroup.Gamma0 q).subtype).codRestrict
    (effectiveGamma0 q) (fun g => ⟨g, g.property, rfl⟩)

theorem gamma0_to_effective_surjective (q : ℕ) : Function.Surjective (gamma0ToEffective q) := by
  intro u
  obtain ⟨g, hg, he⟩ := u.property
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

theorem gamma0_positive_projective_row_translation (g h : SL2Z)
    (hg : hasPositiveProjectiveRow g) (hh : hasPositiveProjectiveRow h) :
    (g 1 0 = h 1 0 ∧ g 1 1 = h 1 1) ↔
      ∃ k : ℤ, toEffectiveModularMatrix g = toEffectiveModularMatrix (ModularGroup.T ^ k * h) := by
  constructor
  · rintro he
    obtain ⟨k, hk⟩ := (sl2_same_bottom_row_iff_translation g h).mp he
    exact ⟨k, congrArg toEffectiveModularMatrix hk⟩
  · rintro ⟨k, hk⟩
    let w := ModularGroup.T ^ k * h
    have hr := (sl2_same_bottom_row_iff_translation w h).mpr ⟨k, rfl⟩
    have hw : hasPositiveProjectiveRow w := by simpa only [hasPositiveProjectiveRow, hr.1, hr.2] using hh
    exact (positive_projective_row_eq_of_effective hg hw hk).symm ▸ hr

def gamma0CuspBottomRows (q : ℕ) (g : SL2Z) :=
  {p : ℤ × ℤ // (q : ℤ) ∣ p.1 * g 1 1 - p.2 * g 1 0 ∧ IsCoprime p.2 p.1 ∧
    (0 < p.1 ∨ p.1 = 0 ∧ p.2 = 1)}

noncomputable def gamma0CuspRepresentative (q : ℕ) (g : SL2Z)
    (r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q) : SL2Z :=
  let γ : CongruenceSubgroup.Gamma0 q := Classical.choose (gamma0_to_effective_surjective q r.out⁻¹)
  positiveProjectiveRepresentative ((γ : SL2Z) * g)

theorem gamma0_cusp_representative_positive (q : ℕ) (g : SL2Z)
    (r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q) :
    hasPositiveProjectiveRow (gamma0CuspRepresentative q g r) :=
  positive_projective_representative_has_positive_row _

theorem gamma0_cusp_representative_effective (q : ℕ) (g : SL2Z)
    (r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q) :
    toEffectiveModularMatrix (gamma0CuspRepresentative q g r) =
      ((r.out⁻¹ : effectiveGamma0 q) : effectiveModularGroup) * toEffectiveModularMatrix g := by
  unfold gamma0CuspRepresentative
  rw [effective_positive_projective_representative, map_mul]
  congr 1
  exact congrArg Subtype.val (Classical.choose_spec (gamma0_to_effective_surjective q r.out⁻¹))

theorem gamma0_cusp_representative_right_translate (q : ℕ) (g : SL2Z)
    (r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q) :
    ∃ γ ∈ CongruenceSubgroup.Gamma0 q, γ * g = gamma0CuspRepresentative q g r := by
  let γ := Classical.choose (gamma0_to_effective_surjective q r.out⁻¹)
  change ∃ δ ∈ CongruenceSubgroup.Gamma0 q, δ * g = positiveProjectiveRepresentative ((γ : SL2Z) * g)
  unfold positiveProjectiveRepresentative
  split_ifs
  · have hNeg : (-1 : SL2Z) ∈ CongruenceSubgroup.Gamma0 q := by
      apply CongruenceSubgroup.Gamma0_mem.mpr
      simp
    exact ⟨(-1 : SL2Z) * γ, (CongruenceSubgroup.Gamma0 q).mul_mem hNeg γ.property, mul_assoc _ _ _⟩
  · exact ⟨γ, γ.property, rfl⟩

noncomputable def gamma0CuspRow (q : ℕ) (g : SL2Z)
    (r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q) : gamma0CuspBottomRows q g := by
  let h := gamma0CuspRepresentative q g r
  refine ⟨(h 1 0, h 1 1), ?_⟩
  obtain ⟨γ, hγ, hγg⟩ := gamma0_cusp_representative_right_translate q g r
  have hRow := (gamma0_translated_bottom_row_characterization q g (h 1 0) (h 1 1)).mp
    ⟨γ, hγ, by rw [hγg], by rw [hγg]⟩
  exact ⟨hRow.1, hRow.2, gamma0_cusp_representative_positive q g r⟩

theorem gamma0_cusp_row_bijective (q : ℕ) (g : SL2Z) : Function.Bijective (gamma0CuspRow q g) := by
  let H := unitTranslationSubgroup q
  let Q := (effectiveGamma0 q) ⧸ H
  let a := effectiveUnitTranslation q
  constructor
  · intro r₁ r₂ he
    let g₁ := gamma0CuspRepresentative q g r₁
    let g₂ := gamma0CuspRepresentative q g r₂
    have h₁ : hasPositiveProjectiveRow g₁ := gamma0_cusp_representative_positive q g r₁
    have h₂ : hasPositiveProjectiveRow g₂ := gamma0_cusp_representative_positive q g r₂
    have hr : g₁ 1 0 = g₂ 1 0 ∧ g₁ 1 1 = g₂ 1 1 :=
      ⟨congrArg (fun p : gamma0CuspBottomRows q g => p.1.1) he,
        congrArg (fun p : gamma0CuspBottomRows q g => p.1.2) he⟩
    obtain ⟨k, hk⟩ := (gamma0_positive_projective_row_translation g₁ g₂ h₁ h₂).mp hr
    change toEffectiveModularMatrix (gamma0CuspRepresentative q g r₁) =
      toEffectiveModularMatrix (ModularGroup.T ^ k * gamma0CuspRepresentative q g r₂) at hk
    rw [map_mul, map_zpow, gamma0_cusp_representative_effective, gamma0_cusp_representative_effective,
      ← mul_assoc] at hk
    have hΓ : r₁.out⁻¹ = a ^ k * r₂.out⁻¹ := by
      apply Subtype.ext
      simpa only [Subgroup.coe_mul, Subgroup.coe_zpow, a, effectiveUnitTranslation] using mul_right_cancel hk
    have hQ : (QuotientGroup.mk r₁.out : Q) = QuotientGroup.mk r₂.out := by
      apply QuotientGroup.eq.mpr
      rw [hΓ, mul_assoc, inv_mul_cancel, mul_one]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    simpa only [QuotientGroup.out_eq'] using hQ
  · intro p
    obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := (gamma0_translated_bottom_row_characterization q g p.1.1 p.1.2).mpr
      ⟨p.property.1, p.property.2.1⟩
    let u := gamma0ToEffective q ⟨γ, hγ⟩
    let r : Q := QuotientGroup.mk u⁻¹
    let h := gamma0CuspRepresentative q g r
    have hPos : hasPositiveProjectiveRow (γ * g) := by
      unfold hasPositiveProjectiveRow
      rw [hγ₀, hγ₁]
      exact p.property.2.2
    have hh : hasPositiveProjectiveRow h := gamma0_cusp_representative_positive q g r
    have hH : r.out⁻¹ * u⁻¹ ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' r)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hH
    have hu : r.out⁻¹ = a ^ k * u := by rw [hk, mul_assoc, inv_mul_cancel, mul_one]
    have hEffect : toEffectiveModularMatrix h = toEffectiveModularMatrix (ModularGroup.T ^ k * (γ * g)) := by
      unfold h
      rw [gamma0_cusp_representative_effective, hu, map_mul, map_zpow, map_mul]
      simp only [Subgroup.coe_mul, Subgroup.coe_zpow, a, u, gamma0ToEffective, effectiveUnitTranslation,
        MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, mul_assoc]
      rfl
    obtain ⟨h₀, h₁⟩ := (gamma0_positive_projective_row_translation h (γ * g) hh hPos).mpr ⟨k, hEffect⟩
    exact ⟨r, Subtype.ext (Prod.ext (h₀.trans hγ₀) (h₁.trans hγ₁))⟩

theorem gamma0_cusp_representative_smul (q : ℕ) (g : SL2Z)
    (r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q) (z : UpperHalfPlane) :
    gamma0CuspRepresentative q g r • z = r.out⁻¹ • (g • z) := by
  have h := congrArg (fun k : effectiveModularGroup => k • z) (gamma0_cusp_representative_effective q g r)
  change gamma0CuspRepresentative q g r • z =
    ((r.out⁻¹ : effectiveGamma0 q) : effectiveModularGroup) • (g • z)
  simpa only [mul_smul, to_effective_modular_matrix_smul] using h

theorem continuous_half_plane_row {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => halfPlanePoint x y hy) := by
  rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
  have he : (fun x => (halfPlanePoint x y hy : ℂ)) = fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [halfPlanePoint, Complex.mul_re, Complex.mul_im]
  change Continuous (fun x => (halfPlanePoint x y hy : ℂ))
  rw [he]
  exact Complex.continuous_ofReal.add continuous_const

theorem gamma0_unit_horocycle_norm_periodization (q : ℕ) (W : UpperHalfPlane → ℂ)
    (hW : ∀ u : unitTranslationSubgroup q, ∀ z : UpperHalfPlane, W (u • z) = W z)
    (z : UpperHalfPlane) :
    (∑' u : unitTranslationSubgroup q, ‖unitHorocycleStrip.indicator W (u • z)‖ₑ) = ‖W z‖ₑ := by
  let e := unitTranslationEquiv q
  calc
    _ = ∑' k : ℤ, ‖unitHorocycleStrip.indicator W (e k • z)‖ₑ :=
      (e.tsum_eq (fun u => ‖unitHorocycleStrip.indicator W (u • z)‖ₑ)).symm
    _ = _ := by
      rw [tsum_eq_single (-⌊z.re⌋)]
      · rw [Set.indicator_of_mem ((unit_translation_equiv_mem_strip q _ z).mpr rfl), hW]
      · intro k hk
        rw [Set.indicator_of_notMem (fun h => hk ((unit_translation_equiv_mem_strip q k z).mp h)), eNorm_zero]

theorem gamma0_horocycle_norm_sum_eq_coset_sum (q : ℕ) (W : UpperHalfPlane → ℂ)
    (hW : ∀ u : unitTranslationSubgroup q, ∀ z : UpperHalfPlane, W (u • z) = W z)
    (z : UpperHalfPlane) :
    (∑' g : effectiveGamma0 q, ‖unitHorocycleStrip.indicator W (g • z)‖ₑ) =
      ∑' r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q, ‖W (r.out⁻¹ • z)‖ₑ := by
  let H := unitTranslationSubgroup q
  let Q := (effectiveGamma0 q) ⧸ H
  let e := leftCosetPeriodizationEquiv H
  let F := unitHorocycleStrip.indicator W
  calc
    _ = ∑' p : Q × H, ‖F (e p • z)‖ₑ := (e.tsum_eq (fun g => ‖F (g • z)‖ₑ)).symm
    _ = ∑' r : Q, ∑' u : H, ‖F (e (r, u) • z)‖ₑ := ENNReal.tsum_prod'
    _ = _ := by
      apply tsum_congr
      intro r
      simp only [e, left_coset_periodization_equiv_apply, mul_smul]
      have h := (Equiv.inv H).tsum_eq (fun u : H => ‖F (u • (r.out⁻¹ • z))‖ₑ)
      refine h.trans ?_
      exact gamma0_unit_horocycle_norm_periodization q W hW (r.out⁻¹ • z)

theorem gamma0_horocycle_unfold_of_finite_coset_norm (q : ℕ) {D : Set UpperHalfPlane}
    (hD : IsFundamentalDomain (effectiveGamma0 q) D volume) {W : UpperHalfPlane → ℂ}
    (hWm : StronglyMeasurable W)
    (hW : ∀ u : unitTranslationSubgroup q, ∀ z : UpperHalfPlane, W (u • z) = W z)
    (hBound : (∫⁻ z in D, ∑' r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q,
      ‖W (r.out⁻¹ • z)‖ₑ) < ∞) :
    IntegrableOn W unitHorocycleStrip ∧
      (∫ z in D, ∑' r : (effectiveGamma0 q) ⧸ unitTranslationSubgroup q, W (r.out⁻¹ • z)) =
        ∫ z in unitHorocycleStrip, W z := by
  let Γ := effectiveGamma0 q
  let F := unitHorocycleStrip.indicator W
  have hStrip : MeasurableSet unitHorocycleStrip := UpperHalfPlane.continuous_re.measurable measurableSet_Ico
  haveI : Countable effectiveModularGroup := to_effective_modular_matrix_surjective.countable
  have hFm : StronglyMeasurable F := hWm.indicator hStrip
  have hTerm (g : Γ) : AEMeasurable (fun z => ‖F (g • z)‖ₑ) (volume.restrict D) :=
    (hFm.comp_measurable (measurable_const_smul g)).measurable.eNorm.aemeasurable
  have hNorm : (∫⁻ z in D, ∑' g : Γ, ‖F (g • z)‖ₑ) < ∞ := by
    have hEq : (∫⁻ z in D, ∑' g : Γ, ‖F (g • z)‖ₑ) =
        ∫⁻ z in D, ∑' r : Γ ⧸ unitTranslationSubgroup q, ‖W (r.out⁻¹ • z)‖ₑ :=
      lintegral_congr (gamma0_horocycle_norm_sum_eq_coset_sum q W hW)
    rwa [hEq]
  have hFin : HasFiniteIntegral F := by
    change (∫⁻ z, ‖F z‖ₑ) < ∞
    rw [hD.lintegral_eq_tsum'' (fun z => ‖F z‖ₑ), ← lintegral_tsum hTerm]
    exact hNorm
  have hInt : IntegrableOn W unitHorocycleStrip :=
    (integrable_indicator_iff hStrip).mp ⟨hFm.aestronglyMeasurable, hFin⟩
  have hAbs : ∀ᵐ z ∂(volume.restrict D), Summable fun g : Γ => F (g • z) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hTerm) hNorm.ne] with z hz
    exact Summable.of_norm (tsum_eNorm_ne_top_iff_summable_norm.mp hz.ne)
  exact ⟨hInt, gamma0_unit_horocycle_unfold q hD W hW hInt hAbs⟩

noncomputable def upperHalfPlaneAt (p : ℝ × ℝ) : UpperHalfPlane :=
  ⟨⟨p.1, if 0 < p.2 then p.2 else 1⟩, by split_ifs <;> positivity⟩

theorem upper_half_plane_at_coordinates (z : UpperHalfPlane) :
    upperHalfPlaneAt (upperHalfPlaneXY z) = z := by
  apply UpperHalfPlane.ext_re_im
  · rfl
  · exact if_pos z.im_pos

theorem upper_half_plane_at_mk (x : ℝ) {y : ℝ} (hy : 0 < y) :
    upperHalfPlaneAt (x, y) = halfPlanePoint x y hy := by
  apply UpperHalfPlane.ext_re_im
  · rfl
  · exact if_pos hy

theorem upper_half_plane_at_measurable : Measurable upperHalfPlaneAt := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  have hPos : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurable_snd (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
  have hY : Measurable (fun p : ℝ × ℝ => if 0 < p.2 then p.2 else 1) :=
    Measurable.ite hPos measurable_snd measurable_const
  exact Complex.measurableEquivRealProd.symm.measurable.comp (measurable_fst.prodMk hY)
end Conjectures.QuadraticPrimes.LpfBaselineMatrices
end SignedDelta
