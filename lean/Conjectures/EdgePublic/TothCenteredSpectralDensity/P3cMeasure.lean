import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1cEigen
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1dEq65
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3aCoupling
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3bKernelLimit
noncomputable section

open MeasureTheory Filter Topology Equiv TothP1 TothP1B TothP1C TothP1D RefreshPath
open scoped Classical BigOperators RealInnerProductSpace

namespace TothP3

/-! ### Section D: Transition measure `κ`, reversibility, stationarity, and self-adjoint `T_K` on `H₀` -/

lemma zero_mem_simplex : (0 : Y) ∈ simplex :=
  ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun s => by simp⟩

lemma compactSpace_simplex : CompactSpace simplex :=
  isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset closed_simplex
      fun _ hx i _ => ⟨hx.2.1 i, unit hx i⟩)

lemma polishSpace_simplex : PolishSpace simplex :=
  closed_simplex.polishSpace

def toSimplex (x : Y) : simplex :=
  if hx : x ∈ simplex then ⟨x, hx⟩ else ⟨0, zero_mem_simplex⟩

lemma toSimplex_val_of_mem {x : Y} (hx : x ∈ simplex) : (toSimplex x).1 = x := by
  unfold toSimplex; rw [dite_eq_left hx]

lemma measurable_toSimplex : Measurable toSimplex := by
  have hval : Measurable (fun x : Y => (toSimplex x).1) := by
    have heq : (fun x : Y => (toSimplex x).1) = fun x => if x ∈ simplex then x else 0 := by
      funext x; unfold toSimplex; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite closed_simplex.measurableSet measurable_id measurable_const
  exact hval.subtype_mk

/-! #### Elementary transition probability measure `κ x` and pair measure `κ_pair x` -/

def stepMeasure (x : Y) (p : ℕ × ℕ) : Measure Y :=
  if p.1 = p.2 then
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t => rank (cut x p.1 (clip t)))
  else
    Measure.dirac (rank (RefreshPath.join x p.1 p.2))

def κ (x : Y) : Measure Y :=
  Measure.sum fun p : ℕ × ℕ => ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p

def κ_pair (x : Y) : Measure (Y × Y) :=
  (κ x).map (fun y => (x, y))

lemma stepMeasure_apply_univ_of_mem {x : Y} (hx : x ∈ simplex) (p : ℕ × ℕ) :
    stepMeasure x p Set.univ = 1 := by
  unfold stepMeasure
  split_ifs with h
  · have hm : Continuous (fun t : ℝ => rank (cut x p.1 (clip t))) := by
      have h1 : Continuous (fun t : ℝ => ((⟨x, hx⟩ : simplex), t)) :=
        continuous_const.prodMk continuous_id
      simpa only [Function.comp_def] using (cut_cont p.1).comp h1
    rw [Measure.map_apply hm.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  · simp

lemma κ_isProbability {x : Y} (hx : State x) : IsProbabilityMeasure (κ x) := by
  refine ⟨?_⟩
  unfold κ
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ p : ℕ × ℕ, (ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p) Set.univ =
      ENNReal.ofReal (x p.1) * ENNReal.ofReal (x p.2) := fun p => by
    rw [smul_apply, smul_eq_mul, stepMeasure_apply_univ_of_mem (state_mem hx) p, mul_one,
      max_eq_right (mul_nonneg (hx.2.1 p.1) (hx.2.1 p.2)), ENNReal.ofReal_mul (hx.2.1 p.1)]
  simp_rw [hterm]
  rw [tsum_prod' (f := fun p : ℕ × ℕ => ENNReal.ofReal (x p.1) * ENNReal.ofReal (x p.2))]
  dsimp only
  rw [tsum_congr fun i => ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hsum : ∑' i : ℕ, ENNReal.ofReal (x i) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hx.2.1 hx.2.2.summable, hx.2.2.tsum_eq, ENNReal.ofReal_one]
  rw [hsum, mul_one]

lemma κ_compl_simplex_eq_zero {x : Y} (hx : State x) : κ x simplexᶜ = 0 := by
  unfold κ
  rw [Measure.sum_apply _ closed_simplex.measurableSet.compl]
  refine tsum_eq_zero_iff.mpr fun p => ?_
  rw [smul_apply, smul_eq_mul]
  suffices h0 : stepMeasure x p simplexᶜ = 0 by rw [h0, mul_zero]
  unfold stepMeasure
  split_ifs with hp
  · have hm : Continuous (fun t : ℝ => rank (cut x p.1 (clip t))) := by
      have h1 : Continuous (fun t : ℝ => ((⟨x, state_mem hx⟩ : simplex), t)) :=
        continuous_const.prodMk continuous_id
      simpa only [Function.comp_def] using (cut_cont p.1).comp h1
    rw [Measure.map_apply hm.measurable closed_simplex.measurableSet.compl]
    have hemp : (fun t => rank (cut x p.1 (clip t))) ⁻¹' simplexᶜ = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact state_mem (rank_state (cut_nn hx.2.1 p.1 (clip_mem t)) (cut_sum hx.2.2 p.1 (clip t)))
    rw [hemp, measure_empty]
  · rw [Measure.dirac_apply' _ closed_simplex.measurableSet.compl]
    have hmem : rank (RefreshPath.join x p.1 p.2) ∈ simplex :=
      state_mem (rank_state (join_nn hx.2.1 p.1 p.2) (join_sum hx.2.2 hp))
    simp [Set.indicator_of_notMem, hmem]

lemma measurable_lintegral_stepMeasure (p : ℕ × ℕ) {F : Y → ENNReal} (hF : Measurable F) :
    Measurable fun x : simplex => ∫⁻ y, F y ∂(stepMeasure x.1 p) := by
  unfold stepMeasure
  split_ifs with hp
  · have hcut_m : Measurable (fun q : simplex × ℝ => rank (cut q.1.1 p.1 (clip q.2))) :=
      (cut_cont p.1).measurable
    have hcomp : Measurable (fun q : simplex × ℝ => F (rank (cut q.1.1 p.1 (clip q.2)))) :=
      hF.comp hcut_m
    have heq : (fun x : simplex => ∫⁻ y, F y ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t => rank (cut x.1 p.1 (clip t))))) =
        fun x : simplex => ∫⁻ t, F (rank (cut x.1 p.1 (clip t))) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      funext x
      have hm : Measurable (fun t : ℝ => rank (cut x.1 p.1 (clip t))) := by
        have h1 : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
        exact ((cut_cont p.1).comp h1).measurable
      exact lintegral_map hF hm
    rw [heq]
    exact hcomp.lintegral_prod_right'
  · have heq : (fun x : simplex => ∫⁻ y, F y ∂(Measure.dirac (rank (RefreshPath.join x.1 p.1 p.2)))) =
        fun x : simplex => F (rank (RefreshPath.join x.1 p.1 p.2)) := by
      funext x; exact lintegral_dirac' _ hF
    rw [heq]
    exact hF.comp (join_cont hp).measurable

lemma measurable_lintegral_κ {F : Y → ENNReal} (hF : Measurable F) :
    Measurable fun x : simplex => ∫⁻ y, F y ∂(κ x.1) := by
  have heq : (fun x : simplex => ∫⁻ y, F y ∂(κ x.1)) =
      fun x : simplex => ∑' p : ℕ × ℕ,
        ENNReal.ofReal (max 0 (x.1 p.1 * x.1 p.2)) * ∫⁻ y, F y ∂(stepMeasure x.1 p) := by
    funext x
    unfold κ
    rw [lintegral_sum_measure]
    refine tsum_congr fun p => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  rw [heq]
  refine Measurable.tsum fun p => ?_
  have hw : Measurable (fun x : simplex => ENNReal.ofReal (max 0 (x.1 p.1 * x.1 p.2))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.max ((coord_cont p.1).measurable.mul (coord_cont p.2).measurable))
  exact hw.mul (measurable_lintegral_stepMeasure p hF)

lemma measurable_lintegral_κ_pair {G : Y × Y → ENNReal} (hG : Measurable G) :
    Measurable fun x : simplex => ∫⁻ z, G z ∂(κ_pair x.1) := by
  have h1 : (fun x : simplex => ∫⁻ z, G z ∂(κ_pair x.1)) =
      fun x : simplex => ∑' p : ℕ × ℕ,
        ENNReal.ofReal (max 0 (x.1 p.1 * x.1 p.2)) *
          ∫⁻ y, G (x.1, y) ∂(stepMeasure x.1 p) := by
    funext x
    unfold κ_pair κ
    have hm : Measurable (fun y : Y => (x.1, y)) := measurable_const.prodMk measurable_id
    rw [lintegral_map hG hm, lintegral_sum_measure]
    refine tsum_congr fun p => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  rw [h1]
  refine Measurable.tsum fun p => ?_
  have hw : Measurable (fun x : simplex => ENNReal.ofReal (max 0 (x.1 p.1 * x.1 p.2))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.max ((coord_cont p.1).measurable.mul (coord_cont p.2).measurable))
  refine hw.mul ?_
  unfold stepMeasure
  split_ifs with hp
  · have hcut_m : Measurable (fun q : simplex × ℝ => (q.1.1, rank (cut q.1.1 p.1 (clip q.2)))) :=
      (continuous_subtype_val.comp continuous_fst).measurable.prodMk (cut_cont p.1).measurable
    have hcomp : Measurable (fun q : simplex × ℝ => G (q.1.1, rank (cut q.1.1 p.1 (clip q.2)))) :=
      hG.comp hcut_m
    have heq : (fun x : simplex => ∫⁻ y, G (x.1, y) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t => rank (cut x.1 p.1 (clip t))))) =
        fun x : simplex => ∫⁻ t, G (x.1, rank (cut x.1 p.1 (clip t))) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      funext x
      have hm : Measurable (fun t : ℝ => rank (cut x.1 p.1 (clip t))) := by
        have h1' : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
        exact ((cut_cont p.1).comp h1').measurable
      exact lintegral_map (hG.comp (measurable_const.prodMk measurable_id)) hm
    rw [heq]
    exact hcomp.lintegral_prod_right'
  · have heq : (fun x : simplex => ∫⁻ y, G (x.1, y) ∂(Measure.dirac (rank (RefreshPath.join x.1 p.1 p.2)))) =
        fun x : simplex => G (x.1, rank (RefreshPath.join x.1 p.1 p.2)) := by
      funext x
      exact lintegral_dirac' _ (hG.comp (measurable_const.prodMk measurable_id))
    rw [heq]
    exact hG.comp (continuous_subtype_val.measurable.prodMk (join_cont hp).measurable)

lemma measurable_κ_pair_apply {E : Set (Y × Y)} (hE : MeasurableSet E) :
    Measurable fun x : Y => κ_pair (toSimplex x).1 E := by
  have heq : (fun x : simplex => κ_pair x.1 E) =
      fun x : simplex => ∫⁻ z, E.indicator 1 z ∂(κ_pair x.1) := by
    funext x; rw [lintegral_indicator_one hE]
  have hm : Measurable (fun x : simplex => κ_pair x.1 E) := by
    rw [heq]; exact measurable_lintegral_κ_pair (measurable_const.indicator hE)
  exact hm.comp measurable_toSimplex

/-- Joint two-step law `μ_joint μ_P` on `Y × Y` with first marginal `μ_P` and transition `κ`. -/
def μ_joint (μ_P : Measure Y) : Measure (Y × Y) :=
  Measure.ofMeasurable
    (fun E _ => ∫⁻ x, κ_pair (toSimplex x).1 E ∂μ_P)
    (by simp)
    (by
      intro f hf hdisj
      have hpoint : ∀ x : Y, κ_pair (toSimplex x).1 (⋃ i, f i) = ∑' i, κ_pair (toSimplex x).1 (f i) :=
        fun x => measure_iUnion hdisj hf
      simp_rw [hpoint]
      exact lintegral_tsum fun i => (measurable_κ_pair_apply (hf i)).aemeasurable)

lemma μ_joint_apply (μ_P : Measure Y) {E : Set (Y × Y)} (hE : MeasurableSet E) :
    μ_joint μ_P E = ∫⁻ x, κ_pair (toSimplex x).1 E ∂μ_P :=
  Measure.ofMeasurable_apply E hE

lemma lintegral_μ_joint {μ_P : Measure Y} (hP_state : ∀ᵐ x ∂μ_P, State x)
    {G : Y × Y → ENNReal} (hG : Measurable G) :
    ∫⁻ z, G z ∂(μ_joint μ_P) = ∫⁻ x, ∫⁻ y, G (x, y) ∂(κ x) ∂μ_P := by
  -- Prove first for simple functions, then pass to limits via `SimpleFunc.eapprox`!
  have hsf : ∀ s : SimpleFunc (Y × Y) ENNReal,
      ∫⁻ z, s z ∂(μ_joint μ_P) = ∫⁻ x, ∫⁻ z, s z ∂(κ_pair (toSimplex x).1) ∂μ_P := by
    intro s
    refine SimpleFunc.induction (motive := fun s =>
      ∫⁻ z, s z ∂(μ_joint μ_P) = ∫⁻ x, ∫⁻ z, s z ∂(κ_pair (toSimplex x).1) ∂μ_P) ?_ ?_ s
    · intro c E hE
      have heq : ∀ z : Y × Y,
          (SimpleFunc.piecewise E hE (SimpleFunc.const (Y × Y) c) (SimpleFunc.const (Y × Y) 0) :
            SimpleFunc (Y × Y) ENNReal) z = E.indicator (fun _ => c) z := fun z => by
        by_cases hz : z ∈ E <;> simp [SimpleFunc.piecewise, hz]
      have hl : ∫⁻ z, (SimpleFunc.piecewise E hE (SimpleFunc.const (Y × Y) c)
          (SimpleFunc.const (Y × Y) 0)) z ∂(μ_joint μ_P) = c * μ_joint μ_P E := by
        rw [lintegral_congr heq, lintegral_indicator_const hE]
      have hr : ∀ x : Y, ∫⁻ z, (SimpleFunc.piecewise E hE (SimpleFunc.const (Y × Y) c)
          (SimpleFunc.const (Y × Y) 0)) z ∂(κ_pair (toSimplex x).1) = c * κ_pair (toSimplex x).1 E :=
        fun x => by rw [lintegral_congr heq, lintegral_indicator_const hE]
      rw [hl, lintegral_congr hr, lintegral_const_mul _ (measurable_κ_pair_apply hE), μ_joint_apply μ_P hE]
    · intro s₁ s₂ _ ih₁ ih₂
      have hadd : ∀ z, (s₁ + s₂ : SimpleFunc (Y × Y) ENNReal) z = s₁ z + s₂ z := fun _ => rfl
      simp_rw [hadd]
      rw [lintegral_add_left s₁.measurable s₂, ih₁, ih₂]
      have hr : ∀ x : Y, ∫⁻ z, s₁ z + s₂ z ∂(κ_pair (toSimplex x).1) =
          (∫⁻ z, s₁ z ∂(κ_pair (toSimplex x).1)) + ∫⁻ z, s₂ z ∂(κ_pair (toSimplex x).1) :=
        fun x => lintegral_add_left s₁.measurable s₂
      simp_rw [hr]
      have hm1 : Measurable (fun x : Y => ∫⁻ z, s₁ z ∂(κ_pair (toSimplex x).1)) :=
        (measurable_lintegral_κ_pair s₁.measurable).comp measurable_toSimplex
      exact (lintegral_add_left hm1 _).symm
  have h1 : ∫⁻ z, G z ∂(μ_joint μ_P) = ∫⁻ x, ∫⁻ z, G z ∂(κ_pair (toSimplex x).1) ∂μ_P := by
    have hsup : ∀ z, G z = ⨆ n, (SimpleFunc.eapprox G n : Y × Y → ENNReal) z :=
      fun z => (SimpleFunc.iSup_eapprox_apply hG z).symm
    have hmono : Monotone (fun n => (SimpleFunc.eapprox G n : Y × Y → ENNReal)) :=
      fun m n hmn z => SimpleFunc.monotone_eapprox G hmn z
    conv_lhs => arg 2; ext z; rw [hsup z]
    rw [lintegral_iSup (fun n => (SimpleFunc.eapprox G n).measurable) hmono]
    simp_rw [hsf]
    have hmono2 : Monotone (fun n (x : Y) => ∫⁻ z, SimpleFunc.eapprox G n z ∂(κ_pair (toSimplex x).1)) :=
      fun m n hmn x => lintegral_mono fun z => SimpleFunc.monotone_eapprox G hmn z
    have hmf : ∀ n, Measurable (fun x : Y => ∫⁻ z, SimpleFunc.eapprox G n z ∂(κ_pair (toSimplex x).1)) :=
      fun n => (measurable_lintegral_κ_pair (SimpleFunc.eapprox G n).measurable).comp measurable_toSimplex
    rw [← lintegral_iSup hmf hmono2]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_iSup (fun n => (SimpleFunc.eapprox G n).measurable) hmono]
    exact lintegral_congr fun z => (hsup z).symm
  rw [h1]
  refine lintegral_congr_ae ?_
  filter_upwards [hP_state] with x hx
  rw [toSimplex_val_of_mem (state_mem hx)]
  unfold κ_pair
  exact lintegral_map hG (measurable_const.prodMk measurable_id)

lemma μ_joint_isProbability {μ_P : Measure Y} [IsProbabilityMeasure μ_P]
    (hP_state : ∀ᵐ x ∂μ_P, State x) : IsProbabilityMeasure (μ_joint μ_P) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_μ_joint hP_state measurable_const]
  have hae : (fun x => ∫⁻ _y, (1 : ENNReal) ∂(κ x)) =ᵐ[μ_P] fun _ => 1 := by
    filter_upwards [hP_state] with x hx
    have := κ_isProbability hx
    simp
  rw [lintegral_congr_ae hae, lintegral_one, measure_univ]

lemma μ_joint_map_fst {μ_P : Measure Y} (hP_state : ∀ᵐ x ∂μ_P, State x) :
    (μ_joint μ_P).map Prod.fst = μ_P := by
  ext A hA
  have hind_m : Measurable (fun z : Y × Y => (Prod.fst ⁻¹' A).indicator (1 : Y × Y → ENNReal) z) :=
    measurable_const.indicator (hA.preimage measurable_fst)
  rw [Measure.map_apply measurable_fst hA, ← lintegral_indicator_one (hA.preimage measurable_fst),
    lintegral_μ_joint hP_state hind_m]
  have hae : (fun x => ∫⁻ y, (Prod.fst ⁻¹' A).indicator (1 : Y × Y → ENNReal) (x, y) ∂(κ x)) =ᵐ[μ_P]
      A.indicator (1 : Y → ENNReal) := by
    filter_upwards [hP_state] with x hx
    have := κ_isProbability hx
    by_cases hxA : x ∈ A
    · have heq : (fun y => (Prod.fst ⁻¹' A).indicator (1 : Y × Y → ENNReal) (x, y)) = fun _ => 1 := by
        funext y; simp [Set.indicator_of_mem, hxA]
      rw [heq, lintegral_one, measure_univ, Set.indicator_of_mem hxA]; rfl
    · have heq : (fun y => (Prod.fst ⁻¹' A).indicator (1 : Y × Y → ENNReal) (x, y)) = fun _ => 0 := by
        funext y; simp [Set.indicator_of_notMem, hxA]
      rw [heq, lintegral_zero, Set.indicator_of_notMem hxA]
  rw [lintegral_congr_ae hae, lintegral_indicator_one hA]

lemma μ_joint_compl_simplex_eq_zero {μ_P : Measure Y} (hP_state : ∀ᵐ x ∂μ_P, State x) :
    μ_joint μ_P (simplex ×ˢ simplex)ᶜ = 0 := by
  have hS_meas : MeasurableSet (simplex ×ˢ simplex) :=
    closed_simplex.measurableSet.prod closed_simplex.measurableSet
  have hind_m : Measurable (fun z : Y × Y => (simplex ×ˢ simplex)ᶜ.indicator (1 : Y × Y → ENNReal) z) :=
    measurable_const.indicator hS_meas.compl
  rw [← lintegral_indicator_one hS_meas.compl, lintegral_μ_joint hP_state hind_m]
  have hae : (fun x => ∫⁻ y, (simplex ×ˢ simplex)ᶜ.indicator (1 : Y × Y → ENNReal) (x, y) ∂(κ x)) =ᵐ[μ_P]
      fun _ => 0 := by
    filter_upwards [hP_state] with x hx
    have heq : (fun y => (simplex ×ˢ simplex)ᶜ.indicator (1 : Y × Y → ENNReal) (x, y)) =
        simplexᶜ.indicator (1 : Y → ENNReal) := by
      funext y
      by_cases hy : y ∈ simplex
      · simp [Set.indicator_of_notMem, state_mem hx, hy]
      · simp [Set.indicator_of_mem, hy]
    rw [heq, lintegral_indicator_one closed_simplex.measurableSet.compl, κ_compl_simplex_eq_zero hx]
  rw [lintegral_congr_ae hae, lintegral_zero]

lemma integral_μ_joint {μ_P : Measure Y} (hP_state : ∀ᵐ x ∂μ_P, State x)
    {G : Y × Y → ℝ} (hGm : Measurable G) (hGint : Integrable G (μ_joint μ_P)) :
    ∫ z, G z ∂(μ_joint μ_P) = ∫ x, (∫ y, G (x, y) ∂(κ x)) ∂μ_P := by
  -- Prove for nonnegative measurable integrable G first, then split G = G⁺ - G⁻
  have hnn : ∀ (F : Y × Y → ℝ), Measurable F → (∀ z, 0 ≤ F z) → Integrable F (μ_joint μ_P) →
      ∫ z, F z ∂(μ_joint μ_P) = ∫ x, (∫ y, F (x, y) ∂(κ x)) ∂μ_P := by
    intro F hFm hF0 hFint
    have hFm_ofR : Measurable (fun z : Y × Y => ENNReal.ofReal (F z)) :=
      ENNReal.measurable_ofReal.comp hFm
    have hlt_tot : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F (x, y)) ∂(κ x) ∂μ_P < ⊤ := by
      rw [← lintegral_μ_joint hP_state hFm_ofR]
      have heq : (fun z => ENNReal.ofReal (F z)) = fun z => ‖F z‖ₑ := by
        funext z; exact (Real.eNorm_eq_ofReal (hF0 z)).symm
      rw [heq]; exact hFint.2
    have hmeas_inner : Measurable (fun x : Y => ∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1)) := by
      have heq : (fun x : simplex => ∫⁻ y, ENNReal.ofReal (F (x.1, y)) ∂(κ x.1)) =
          fun x : simplex => ∫⁻ z, ENNReal.ofReal (F z) ∂(κ_pair x.1) := by
        funext x; unfold κ_pair
        exact (lintegral_map hFm_ofR (measurable_const.prodMk measurable_id)).symm
      have hm : Measurable (fun x : simplex => ∫⁻ y, ENNReal.ofReal (F (x.1, y)) ∂(κ x.1)) := by
        rw [heq]; exact measurable_lintegral_κ_pair hFm_ofR
      exact hm.comp measurable_toSimplex
    have hae_eq : (fun x : Y => ∫⁻ y, ENNReal.ofReal (F (x, y)) ∂(κ x)) =ᵐ[μ_P]
        fun x : Y => ∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1) := by
      filter_upwards [hP_state] with x hx
      rw [toSimplex_val_of_mem (state_mem hx)]
    have hae_lt : ∀ᵐ x ∂μ_P, ∫⁻ y, ENNReal.ofReal (F (x, y)) ∂(κ x) < ⊤ := by
      have h1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1) ∂μ_P < ⊤ := by
        rwa [← lintegral_congr_ae hae_eq]
      filter_upwards [ae_lt_top hmeas_inner h1.ne, hae_eq] with x hx heq
      rwa [heq]
    have hinner_eq : (fun x => ∫ y, F (x, y) ∂(κ x)) =ᵐ[μ_P]
        fun x => (∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1)).toReal := by
      filter_upwards [hae_eq, hae_lt] with x heq _
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hF0 (x, y))
        (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, heq]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable,
      lintegral_μ_joint hP_state hFm_ofR,
      integral_congr_ae hinner_eq, lintegral_congr_ae hae_eq]
    rw [integral_toReal hmeas_inner.aemeasurable]
    filter_upwards [hae_lt, hae_eq] with x hx heq
    rwa [← heq]
  let Gpos : Y × Y → ℝ := fun z => max 0 (G z)
  let Gneg : Y × Y → ℝ := fun z => max 0 (-G z)
  have hGp_m : Measurable Gpos := measurable_const.max hGm
  have hGn_m : Measurable Gneg := measurable_const.max hGm.neg
  have hGp_0 : ∀ z, 0 ≤ Gpos z := fun _ => le_max_left _ _
  have hGn_0 : ∀ z, 0 ≤ Gneg z := fun _ => le_max_left _ _
  have hGp_int : Integrable Gpos (μ_joint μ_P) :=
    hGint.norm.mono' hGp_m.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGp_0 z), Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (le_abs_self _))
  have hGn_int : Integrable Gneg (μ_joint μ_P) :=
    hGint.norm.mono' hGn_m.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGn_0 z), Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (neg_le_abs _))
  have hsplit : ∀ z, G z = Gpos z - Gneg z := fun z => by
    dsimp [Gpos, Gneg]; rcases le_total 0 (G z) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  -- Also prove a.e. integrability of Gpos(x, ·) and Gneg(x, ·) under κ x
  have hae_int : ∀ (F : Y × Y → ℝ), Measurable F → (∀ z, 0 ≤ F z) → Integrable F (μ_joint μ_P) →
      (∀ᵐ x ∂μ_P, Integrable (fun y => F (x, y)) (κ x)) ∧
      Integrable (fun x => ∫ y, F (x, y) ∂(κ x)) μ_P := by
    intro F hFm hF0 hFint
    have hFm_ofR : Measurable (fun z : Y × Y => ENNReal.ofReal (F z)) :=
      ENNReal.measurable_ofReal.comp hFm
    have hlt_tot : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F (x, y)) ∂(κ x) ∂μ_P < ⊤ := by
      rw [← lintegral_μ_joint hP_state hFm_ofR]
      have heq : (fun z => ENNReal.ofReal (F z)) = fun z => ‖F z‖ₑ := by
        funext z; exact (Real.eNorm_eq_ofReal (hF0 z)).symm
      rw [heq]; exact hFint.2
    have hmeas_inner : Measurable (fun x : Y => ∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1)) := by
      have heq : (fun x : simplex => ∫⁻ y, ENNReal.ofReal (F (x.1, y)) ∂(κ x.1)) =
          fun x : simplex => ∫⁻ z, ENNReal.ofReal (F z) ∂(κ_pair x.1) := by
        funext x; unfold κ_pair
        exact (lintegral_map (ENNReal.measurable_ofReal.comp hFm) (measurable_const.prodMk measurable_id)).symm
      have hm : Measurable (fun x : simplex => ∫⁻ y, ENNReal.ofReal (F (x.1, y)) ∂(κ x.1)) := by
        rw [heq]; exact measurable_lintegral_κ_pair (ENNReal.measurable_ofReal.comp hFm)
      exact hm.comp measurable_toSimplex
    have hae_eq : (fun x : Y => ∫⁻ y, ENNReal.ofReal (F (x, y)) ∂(κ x)) =ᵐ[μ_P]
        fun x : Y => ∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1) := by
      filter_upwards [hP_state] with x hx
      rw [toSimplex_val_of_mem (state_mem hx)]
    have h1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1) ∂μ_P < ⊤ := by
      rwa [← lintegral_congr_ae hae_eq]
    have hae_lt : ∀ᵐ x ∂μ_P, ∫⁻ y, ENNReal.ofReal (F (x, y)) ∂(κ x) < ⊤ := by
      filter_upwards [ae_lt_top hmeas_inner h1.ne, hae_eq] with x hx heq; rwa [heq]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_lt] with x hx
      refine ⟨(hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      change ∫⁻ y, ‖F (x, y)‖ₑ ∂(κ x) < ⊤
      have heq : (fun y => ‖F (x, y)‖ₑ) = fun y => ENNReal.ofReal (F (x, y)) := by
        funext y; exact Real.eNorm_eq_ofReal (hF0 (x, y))
      rw [heq]; exact hx
    · have hinner_eq : (fun x => ∫ y, F (x, y) ∂(κ x)) =ᵐ[μ_P]
          fun x => (∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1)).toReal := by
        filter_upwards [hae_eq] with x heq
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hF0 (x, y))
          (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, heq]
      refine Integrable.congr ?_ hinner_eq.symm
      refine ⟨hmeas_inner.ennreal_toReal.aestronglyMeasurable, ?_⟩
      change ∫⁻ x, ‖(∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1)).toReal‖ₑ ∂μ_P < ⊤
      calc ∫⁻ x, ‖(∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1)).toReal‖ₑ ∂μ_P
          ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F ((toSimplex x).1, y)) ∂(κ (toSimplex x).1) ∂μ_P := by
            refine lintegral_mono fun x => ?_
            rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
            exact ENNReal.ofReal_toReal_le
        _ < ⊤ := h1
  have ⟨hGp_ae, hGp_outer⟩ := hae_int Gpos hGp_m hGp_0 hGp_int
  have ⟨hGn_ae, hGn_outer⟩ := hae_int Gneg hGn_m hGn_0 hGn_int
  have hG_eq : G = fun z => Gpos z - Gneg z := funext hsplit
  rw [hG_eq, integral_sub hGp_int hGn_int, hnn Gpos hGp_m hGp_0 hGp_int, hnn Gneg hGn_m hGn_0 hGn_int,
    ← integral_sub hGp_outer hGn_outer]
  refine integral_congr_ae ?_
  filter_upwards [hGp_ae, hGn_ae] with x hpx hnx
  exact (integral_sub hpx hnx).symm

/-- For any measurable `f` that is `κ x`-integrable at a `State x`, `∫ y, f y ∂(κ x) = kernel f x`. -/
lemma integral_κ_eq_kernel {f : Y → ℝ} (hfm : Measurable f) {x : Y} (hx : State x)
    (hint : Integrable f (κ x)) : ∫ y, f y ∂(κ x) = kernel f x := by
  unfold κ at hint ⊢
  rw [integral_sum_measure hint]
  have hterm : ∀ p : ℕ × ℕ,
      ∫ y, f y ∂(ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p) =
        x p.1 * x p.2 * payoff f x p.1 p.2 := by
    intro p
    rw [integral_smul_measure, smul_eq_mul, max_eq_right (mul_nonneg (hx.2.1 p.1) (hx.2.1 p.2)),
      ENNReal.toReal_ofReal (mul_nonneg (hx.2.1 p.1) (hx.2.1 p.2))]
    congr 1
    unfold stepMeasure payoff
    split_ifs with hp
    · have hm : Continuous (fun t : ℝ => rank (cut x p.1 (clip t))) := by
        have h1 : Continuous (fun t : ℝ => ((⟨x, state_mem hx⟩ : simplex), t)) :=
          continuous_const.prodMk continuous_id
        simpa only [Function.comp_def] using (cut_cont p.1).comp h1
      rw [integral_map hm.measurable.aemeasurable hfm.aestronglyMeasurable]
      rw [intervalIntegral.integral_of_le zero_le_one]
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [clip_eq (Set.Ioc_subset_Icc_self ht)]
    · rw [integral_dirac' f _ hfm.stronglyMeasurable]
  simp_rw [hterm]
  -- Summability over ℕ × ℕ follows from HasFiniteIntegral of f under Measure.sum!
  have hsumm : Summable (fun p : ℕ × ℕ => x p.1 * x p.2 * payoff f x p.1 p.2) := by
    have hlt : ∑' p : ℕ × ℕ, ∫⁻ y, ‖f y‖ₑ ∂(ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p) < ⊤ := by
      rw [← lintegral_sum_measure]; exact hint.2
    have hsumm_en : Summable (fun p : ℕ × ℕ =>
        (∫⁻ y, ‖f y‖ₑ ∂(ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p)).toReal) :=
      ENNReal.summable_toReal hlt.ne
    refine Summable.of_norm_bounded hsumm_en fun p => ?_
    rw [← hterm p]
    have hle1 : ‖∫ y, f y ∂(ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p)‖ₑ ≤
        ∫⁻ y, ‖f y‖ₑ ∂(ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p) :=
      eNorm_integral_le_lintegral_eNorm _
    have hfin_p : ∫⁻ y, ‖f y‖ₑ ∂(ENNReal.ofReal (max 0 (x p.1 * x p.2)) • stepMeasure x p) ≠ ⊤ :=
      ne_top_of_le_ne_top hlt.ne (le_tsum (f := fun q : ℕ × ℕ =>
        ∫⁻ y, ‖f y‖ₑ ∂(ENNReal.ofReal (max 0 (x q.1 * x q.2)) • stepMeasure x q)) p)
    have h2 := ENNReal.toReal_mono hfin_p hle1
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h2
  rw [hsumm.tsum_prod]
  rfl

/-! #### Reversibility `(μ_joint μ_P).map Prod.swap = μ_joint μ_P` and stationarity -/

/-! #### Measurability of `State` and reversibility `(μ_joint μ_P).map Prod.swap = μ_joint μ_P` -/

lemma measurableSet_state : MeasurableSet {x : Y | State x} := by
  have heq : {x : Y | State x} =
      simplex ∩ ⋂ k : ℕ, ⋃ N : ℕ, {x : Y | 1 - 1 / ((k : ℝ) + 1) ≤ ∑ i ∈ Finset.range N, x i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨state_mem hx, fun k => ?_⟩
      have hlt : 1 - 1 / ((k : ℝ) + 1) < 1 := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨N, hN⟩ := (hx.2.2.tendsto_sum_nat.eventually (lt_mem_nhds hlt)).exists
      exact ⟨N, hN.le⟩
    · rintro ⟨hx, hnear⟩
      refine ⟨hx.1, hx.2.1, (hasSum_iff_tendsto_nat_of_nonneg hx.2.1 1).mpr ?_⟩
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hnear k
      filter_upwards [eventually_ge_atTop N] with M hM
      have hmono : ∑ i ∈ Finset.range N, x i ≤ ∑ i ∈ Finset.range M, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun i _ _ => hx.2.1 i
      have hle1 : ∑ i ∈ Finset.range M, x i ≤ 1 := hx.2.2 (Finset.range M)
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
  rw [heq]
  refine closed_simplex.measurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => ?_)
  exact (isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)).measurableSet

section Reversibility

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {U P : Θ → Y}

lemma ae_state_map_P (hPm : Measurable P) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    ∀ᵐ x ∂(ν.map P), State x := by
  have h1 := initial_states hu hlaw hp
  rwa [ae_map_iff hPm.aemeasurable measurableSet_state]

lemma integral_mul_kernel_symm_test (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (f g : Y → ℝ) (hf : Test f) (hg : Test g) :
    ∫ x, f x * kernel g x ∂(ν.map P) = ∫ x, g x * kernel f x ∂(ν.map P) := by
  have hP_state : ∀ᵐ θ ∂ν, State (P θ) := initial_states hu hlaw hp
  have hP_state_map : ∀ᵐ x ∂(ν.map P), State x := ae_state_map_P hPm hu hlaw hp
  have h1 := ipPerm_Kperm_iterate_tendsto_pd hUm hu hlaw hp 1 f g hf hg
  have h2 := ipPerm_Kperm_iterate_tendsto_pd hUm hu hlaw hp 1 g f hg hf
  simp only [Function.iterate_one] at h1 h2
  have hseq_eq : (fun n => ipPerm n (f ∘ cycNorm n) (Kperm n (g ∘ cycNorm n))) =
      fun n => ipPerm n (g ∘ cycNorm n) (Kperm n (f ∘ cycNorm n)) := by
    funext n
    exact (Kperm_selfAdjoint n (f ∘ cycNorm n) (g ∘ cycNorm n)).trans (by
      unfold ipPerm; congr 1; refine Finset.sum_congr rfl fun σ _ => mul_comm _ _)
  rw [hseq_eq] at h1
  have heq_ν : ∫ θ, f (P θ) * kernel g (P θ) ∂ν = ∫ θ, g (P θ) * kernel f (P θ) ∂ν :=
    tendsto_nhds_unique h1 h2
  obtain ⟨g', hg', hg'eq⟩ := extend_kernel hg
  obtain ⟨f', hf', hf'eq⟩ := extend_kernel hf
  have hL : ∫ x, f x * kernel g x ∂(ν.map P) = ∫ θ, f (P θ) * kernel g (P θ) ∂ν := by
    calc ∫ x, f x * kernel g x ∂(ν.map P)
        = ∫ x, f x * g' x ∂(ν.map P) :=
          integral_congr_ae (hP_state_map.mono fun x hx => by dsimp only; rw [hg'eq x hx])
      _ = ∫ θ, f (P θ) * g' (P θ) ∂ν :=
          integral_map hPm.aemeasurable (hf.1.mul hg'.1).aestronglyMeasurable
      _ = ∫ θ, f (P θ) * kernel g (P θ) ∂ν :=
          integral_congr_ae (hP_state.mono fun θ hθ => by dsimp only; rw [hg'eq (P θ) hθ])
  have hR : ∫ x, g x * kernel f x ∂(ν.map P) = ∫ θ, g (P θ) * kernel f (P θ) ∂ν := by
    calc ∫ x, g x * kernel f x ∂(ν.map P)
        = ∫ x, g x * f' x ∂(ν.map P) :=
          integral_congr_ae (hP_state_map.mono fun x hx => by dsimp only; rw [hf'eq x hx])
      _ = ∫ θ, g (P θ) * f' (P θ) ∂ν :=
          integral_map hPm.aemeasurable (hg.1.mul hf'.1).aestronglyMeasurable
      _ = ∫ θ, g (P θ) * kernel f (P θ) ∂ν :=
          integral_congr_ae (hP_state.mono fun θ hθ => by dsimp only; rw [hf'eq (P θ) hθ])
  rw [hL, hR, heq_ν]

/-- Full measure-theoretic reversibility of the split-merge transition kernel under `PD(1)`! -/
theorem μ_joint_map_swap_eq (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    (μ_joint (ν.map P)).map Prod.swap = μ_joint (ν.map P) := by
  have mkProb : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      {ρ : Measure α} [IsProbabilityMeasure ρ] {f : α → β},
      Measurable f → IsProbabilityMeasure (ρ.map f) := fun hf =>
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set μ_P : Measure Y := ν.map P
  have : IsProbabilityMeasure μ_P := mkProb hPm
  have hP_state : ∀ᵐ x ∂μ_P, State x := ae_state_map_P hPm hu hlaw hp
  have : IsProbabilityMeasure (μ_joint μ_P) := μ_joint_isProbability hP_state
  have : IsProbabilityMeasure ((μ_joint μ_P).map Prod.swap) := mkProb measurable_swap
  have : CompactSpace simplex := compactSpace_simplex
  have : PolishSpace simplex := polishSpace_simplex
  -- Push both measures onto the compact Polish space `simplex × simplex`
  let πS : Y × Y → simplex × simplex := Prod.map toSimplex toSimplex
  have hπS_m : Measurable πS := measurable_toSimplex.prodMap measurable_toSimplex
  let μ₁ : Measure (simplex × simplex) := (μ_joint μ_P).map πS
  let μ₂ : Measure (simplex × simplex) := ((μ_joint μ_P).map Prod.swap).map πS
  have : IsProbabilityMeasure μ₁ := mkProb hπS_m
  have : IsProbabilityMeasure μ₂ := mkProb hπS_m
  -- Show ∫ h dμ₁ = ∫ h dμ₂ for all product continuous functions h(x, y) = f(x) * g(y)
  have hprod_eq : ∀ f g : C(simplex, ℝ),
      ∫ z, f z.1 * g z.2 ∂μ₁ = ∫ z, f z.1 * g z.2 ∂μ₂ := by
    intro f g
    obtain ⟨fY, hfY⟩ := ContinuousMap.exists_restrict_eq closed_simplex f
    obtain ⟨gY, hgY⟩ := ContinuousMap.exists_restrict_eq closed_simplex g
    -- Bound f and g on compact simplex and clip extensions to [-M, M]
    obtain ⟨x₀, _, hfmax⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, zero_mem_simplex⟩, Set.mem_univ _⟩)
      f.continuous.norm.continuousOn
    obtain ⟨y₀, _, hgmax⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, zero_mem_simplex⟩, Set.mem_univ _⟩)
      g.continuous.norm.continuousOn
    let Mf : ℝ := ‖f x₀‖ + 1
    let Mg : ℝ := ‖g y₀‖ + 1
    have hMf_pos : 0 < Mf := by positivity
    have hMg_pos : 0 < Mg := by positivity
    let fT : Y → ℝ := fun x => max (-1) (min (fY x / Mf) 1)
    let gT : Y → ℝ := fun x => max (-1) (min (gY x / Mg) 1)
    have hfT : Test fT := ⟨continuous_const.max ((fY.continuous.div_const Mf).min continuous_const),
      fun x => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩
    have hgT : Test gT := ⟨continuous_const.max ((gY.continuous.div_const Mg).min continuous_const),
      fun x => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩
    have hfT_eq : ∀ x : simplex, fT x.1 = f x / Mf := fun x => by
      have h1 : fY x.1 = f x := DFunLike.congr_fun hfY x
      have hle : |f x| ≤ Mf := by
        have hmx : ‖f x‖ ≤ ‖f x₀‖ := hfmax (Set.mem_univ x)
        rw [Real.norm_eq_abs] at hmx; linarith
      have habs : |f x / Mf| ≤ 1 := by
        rw [abs_div, abs_of_pos hMf_pos]; exact (div_le_one hMf_pos).mpr hle
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      simp only [fT, h1, min_eq_left hhi, max_eq_right hlo]
    have hgT_eq : ∀ x : simplex, gT x.1 = g x / Mg := fun x => by
      have h1 : gY x.1 = g x := DFunLike.congr_fun hgY x
      have hle : |g x| ≤ Mg := by
        have hmx : ‖g x‖ ≤ ‖g y₀‖ := hgmax (Set.mem_univ x)
        rw [Real.norm_eq_abs] at hmx; linarith
      have habs : |g x / Mg| ≤ 1 := by
        rw [abs_div, abs_of_pos hMg_pos]; exact (div_le_one hMg_pos).mpr hle
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      simp only [gT, h1, min_eq_left hhi, max_eq_right hlo]
    have hint_symm : ∫ z, fT z.1 * gT z.2 ∂(μ_joint μ_P) = ∫ z, gT z.1 * fT z.2 ∂(μ_joint μ_P) := by
      have h1m : Measurable (fun z : Y × Y => fT z.1 * gT z.2) :=
        ((hfT.1.comp continuous_fst).mul (hgT.1.comp continuous_snd)).measurable
      have h2m : Measurable (fun z : Y × Y => gT z.1 * fT z.2) :=
        ((hgT.1.comp continuous_fst).mul (hfT.1.comp continuous_snd)).measurable
      have h1_int : Integrable (fun z : Y × Y => fT z.1 * gT z.2) (μ_joint μ_P) :=
        Integrable.of_bound h1m.aestronglyMeasurable 1
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hfT.2 _)).trans (hgT.2 _))
      have h2_int : Integrable (fun z : Y × Y => gT z.1 * fT z.2) (μ_joint μ_P) :=
        Integrable.of_bound h2m.aestronglyMeasurable 1
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hgT.2 _)).trans (hfT.2 _))
      rw [integral_μ_joint hP_state h1m h1_int, integral_μ_joint hP_state h2m h2_int]
      have hL : ∫ x, (∫ y, fT x * gT y ∂(κ x)) ∂μ_P = ∫ x, fT x * kernel gT x ∂μ_P := by
        refine integral_congr_ae ?_
        filter_upwards [hP_state] with x hx
        have := κ_isProbability hx
        rw [integral_const_mul, integral_κ_eq_kernel hgT.1.measurable hx
          (Integrable.of_bound hgT.1.aestronglyMeasurable 1 (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hgT.2 y))]
      have hR : ∫ x, (∫ y, gT x * fT y ∂(κ x)) ∂μ_P = ∫ x, gT x * kernel fT x ∂μ_P := by
        refine integral_congr_ae ?_
        filter_upwards [hP_state] with x hx
        have := κ_isProbability hx
        rw [integral_const_mul, integral_κ_eq_kernel hfT.1.measurable hx
          (Integrable.of_bound hfT.1.aestronglyMeasurable 1 (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hfT.2 y))]
      rw [hL, hR]
      exact integral_mul_kernel_symm_test hUm hPm hu hlaw hp fT gT hfT hgT
    have hcomp_cont : Continuous (fun z : simplex × simplex => f z.1 * g z.2) :=
      (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
    have hμ_ae : ∀ᵐ z ∂(μ_joint μ_P), z.1 ∈ simplex ∧ z.2 ∈ simplex := by
      have h0 := μ_joint_compl_simplex_eq_zero hP_state
      filter_upwards [compl_mem_ae_iff.mpr h0] with z hz
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod] at hz
      exact hz
    have hL1 : ∫ z, f z.1 * g z.2 ∂μ₁ = (Mf * Mg) * ∫ z, fT z.1 * gT z.2 ∂(μ_joint μ_P) := by
      rw [integral_map hπS_m.aemeasurable hcomp_cont.aestronglyMeasurable, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hμ_ae] with z hz
      dsimp only [πS, Prod.map]
      have hf1 : fT z.1 = f (toSimplex z.1) / Mf := by
        have := hfT_eq (toSimplex z.1); rwa [toSimplex_val_of_mem hz.1] at this
      have hg1 : gT z.2 = g (toSimplex z.2) / Mg := by
        have := hgT_eq (toSimplex z.2); rwa [toSimplex_val_of_mem hz.2] at this
      rw [hf1, hg1]; field_simp [hMf_pos.ne', hMg_pos.ne']
    have hR1 : ∫ z, f z.1 * g z.2 ∂μ₂ = (Mf * Mg) * ∫ z, gT z.1 * fT z.2 ∂(μ_joint μ_P) := by
      have hcomp_πS : AEStronglyMeasurable (fun x : Y × Y => f (πS x).1 * g (πS x).2)
          ((μ_joint μ_P).map Prod.swap) :=
        (hcomp_cont.measurable.comp hπS_m).aestronglyMeasurable
      rw [integral_map hπS_m.aemeasurable hcomp_cont.aestronglyMeasurable,
        integral_map measurable_swap.aemeasurable hcomp_πS,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hμ_ae] with z hz
      dsimp only [πS, Prod.map, Prod.swap]
      have hf1 : fT z.2 = f (toSimplex z.2) / Mf := by
        have := hfT_eq (toSimplex z.2); rwa [toSimplex_val_of_mem hz.2] at this
      have hg1 : gT z.1 = g (toSimplex z.1) / Mg := by
        have := hgT_eq (toSimplex z.1); rwa [toSimplex_val_of_mem hz.1] at this
      rw [hf1, hg1]; field_simp [hMf_pos.ne', hMg_pos.ne']
    rw [hL1, hR1, hint_symm]
  -- Stone-Weierstrass on C(simplex × simplex, ℝ) for subalgebra spanned by f(x) * g(y)
  let S : Set C(simplex × simplex, ℝ) :=
    { h | ∃ f g : C(simplex, ℝ), ∀ z, h z = f z.1 * g z.2 }
  have hS_mul : ∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁ * h₂ ∈ S := by
    rintro _ ⟨f₁, g₁, h1⟩ _ ⟨f₂, g₂, h2⟩
    refine ⟨f₁ * f₂, g₁ * g₂, fun z => ?_⟩
    simp only [ContinuousMap.mul_apply, h1 z, h2 z]; ring
  have hS_one : (1 : C(simplex × simplex, ℝ)) ∈ S :=
    ⟨1, 1, fun z => by simp⟩
  let A : Subalgebra ℝ C(simplex × simplex, ℝ) :=
    { carrier := (Submodule.span ℝ S : Set C(simplex × simplex, ℝ)), add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      one_mem' := Submodule.subset_span hS_one
      mul_mem' := fun {a b} ha hb => by
        refine Submodule.span_induction (p := fun x _ => x * b ∈ Submodule.span ℝ S) ?_ ?_ ?_ ?_ ha
        · intro x hx
          refine Submodule.span_induction (p := fun y _ => x * y ∈ Submodule.span ℝ S) ?_ ?_ ?_ ?_ hb
          · intro y hy; exact Submodule.subset_span (hS_mul x hx y hy)
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro y₁ y₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
          · intro c y _ hy; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro x₁ x₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
        · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
      algebraMap_mem' := fun r => by
        have : algebraMap ℝ C(simplex × simplex, ℝ) r = r • (1 : C(simplex × simplex, ℝ)) := by
          ext z; simp
        rw [this]; exact Submodule.smul_mem _ r (Submodule.subset_span hS_one) }
  have hA_sep : A.SeparatesPoints := by
    intro z₁ z₂ hne
    by_cases h1 : z₁.1 ≠ z₂.1
    · have hval : z₁.1.1 ≠ z₂.1.1 := fun h => h1 (Subtype.ext h)
      obtain ⟨i, hi⟩ : ∃ i : ℕ, z₁.1.1 i ≠ z₂.1.1 i := by
        by_contra hall; push Not at hall; exact hval (funext hall)
      let f : C(simplex, ℝ) := ⟨fun x => x.1 i, coord_cont i⟩
      let h : C(simplex × simplex, ℝ) := ⟨fun z => f z.1 * (1 : C(simplex, ℝ)) z.2,
        (f.continuous.comp continuous_fst).mul continuous_const⟩
      refine ⟨h, ⟨h, Submodule.subset_span ⟨f, 1, fun _ => rfl⟩, rfl⟩, ?_⟩
      simpa [h, f] using hi
    · push Not at h1
      have h2 : z₁.2 ≠ z₂.2 := fun h => hne (Prod.ext h1 h)
      have hval : z₁.2.1 ≠ z₂.2.1 := fun h => h2 (Subtype.ext h)
      obtain ⟨i, hi⟩ : ∃ i : ℕ, z₁.2.1 i ≠ z₂.2.1 i := by
        by_contra hall; push Not at hall; exact hval (funext hall)
      let g : C(simplex, ℝ) := ⟨fun x => x.1 i, coord_cont i⟩
      let h : C(simplex × simplex, ℝ) := ⟨fun z => (1 : C(simplex, ℝ)) z.1 * g z.2,
        continuous_const.mul (g.continuous.comp continuous_snd)⟩
      refine ⟨h, ⟨h, Submodule.subset_span ⟨1, g, fun _ => rfl⟩, rfl⟩, ?_⟩
      simpa [h, g] using hi
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hint_A : ∀ h ∈ A, ∫ z, h z ∂μ₁ = ∫ z, h z ∂μ₂ := by
    intro h hh
    refine Submodule.span_induction (p := fun u _ => ∫ z, u z ∂μ₁ = ∫ z, u z ∂μ₂) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨f, g, hfg⟩
      simp_rw [hfg]; exact hprod_eq f g
    · simp
    · intro u v _ _ hu hv
      have h1u : Integrable u μ₁ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1v : Integrable v μ₁ := v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2u : Integrable u μ₂ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2v : Integrable v μ₂ := v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [ContinuousMap.add_apply]
      rw [integral_add h1u h1v, integral_add h2u h2v, hu, hv]
    · intro c u _ hu
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hu]
  have hint_all : ∀ h : C(simplex × simplex, ℝ), ∫ z, h z ∂μ₁ = ∫ z, h z ∂μ₂ := by
    intro h
    have hmem : h ∈ A.topologicalClosure := by rw [hA_dense]; trivial
    change h ∈ closure (A : Set C(simplex × simplex, ℝ)) at hmem
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨u, huA, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
    have hbound : ∀ (ρ : Measure (simplex × simplex)) [IsProbabilityMeasure ρ],
        |∫ z, h z ∂ρ - ∫ z, u z ∂ρ| ≤ ε / 2 := by
      intro ρ _
      have hh_int : Integrable h ρ := h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hu_int : Integrable u ρ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hh_int hu_int, ← Real.norm_eq_abs]
      calc ‖∫ z, (h z - u z) ∂ρ‖
          ≤ ∫ z, ‖h z - u z‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ _z, (ε / 2) ∂ρ := by
            refine integral_mono (hh_int.sub hu_int).norm (integrable_const _) fun z => ?_
            have hle := ContinuousMap.dist_apply_le_dist z (f := h) (g := u)
            rw [Real.dist_eq] at hle
            exact hle.trans hdist.le
        _ = ε / 2 := by simp
    rw [Real.dist_eq, show (∫ z, h z ∂μ₁) - ∫ z, h z ∂μ₂ =
        ((∫ z, h z ∂μ₁) - ∫ z, u z ∂μ₁) - ((∫ z, h z ∂μ₂) - ∫ z, u z ∂μ₂) by rw [hint_A u huA]; ring]
    exact (abs_sub _ _).trans (by linarith [hbound μ₁, hbound μ₂])
  have hμ12 : μ₁ = μ₂ :=
    Measure.ext_of_integral_eq_on_compactlySupported fun f => hint_all f.toContinuousMap
  -- Push back to Y × Y via Prod.map Subtype.val Subtype.val!
  let ιS : simplex × simplex → Y × Y := Prod.map Subtype.val Subtype.val
  have hιS_m : Measurable ιS := continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable
  have hpush1 : μ₁.map ιS = μ_joint μ_P := by
    dsimp [μ₁]
    rw [Measure.map_map hιS_m hπS_m]
    have hae : ιS ∘ πS =ᵐ[μ_joint μ_P] id := by
      filter_upwards [compl_mem_ae_iff.mpr (μ_joint_compl_simplex_eq_zero hP_state)] with z hz
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod] at hz
      exact Prod.ext (toSimplex_val_of_mem hz.1) (toSimplex_val_of_mem hz.2)
    rw [Measure.map_congr hae, Measure.map_id]
  have hpush2 : μ₂.map ιS = (μ_joint μ_P).map Prod.swap := by
    dsimp [μ₂]
    rw [Measure.map_map hιS_m hπS_m]
    have hae : ιS ∘ πS =ᵐ[(μ_joint μ_P).map Prod.swap] id := by
      have h0 : ((μ_joint μ_P).map Prod.swap) (simplex ×ˢ simplex)ᶜ = 0 := by
        rw [Measure.map_apply measurable_swap (closed_simplex.measurableSet.prod closed_simplex.measurableSet).compl]
        have hpre : Prod.swap ⁻¹' (simplex ×ˢ simplex)ᶜ = (simplex ×ˢ simplex)ᶜ := by
          ext ⟨x, y⟩; simp
        rw [hpre]; exact μ_joint_compl_simplex_eq_zero hP_state
      filter_upwards [compl_mem_ae_iff.mpr h0] with z hz
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod] at hz
      exact Prod.ext (toSimplex_val_of_mem hz.1) (toSimplex_val_of_mem hz.2)
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hpush2, ← hμ12, hpush1]

/-- Stationarity: the second marginal of `μ_joint (ν.map P)` equals `ν.map P`! -/
theorem μ_joint_map_snd_eq (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    (μ_joint (ν.map P)).map Prod.snd = ν.map P := by
  have hrev := μ_joint_map_swap_eq hUm hPm hu hlaw hp
  have hfst := μ_joint_map_fst (ae_state_map_P hPm hu hlaw hp)
  have hcomp : (Prod.snd : Y × Y → Y) = Prod.fst ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_swap, hrev, hfst]

end Reversibility

/-! #### `L²` operator `T_K` and centered restriction `T₀` on `H₀` -/

section Operator

variable {μ_P : Measure Y} [IsProbabilityMeasure μ_P]

omit [IsProbabilityMeasure μ_P] in
/-- Null-set invariance of `RefreshPath.kernel` under stationarity! -/
lemma kernel_congr_ae (hP_state : ∀ᵐ x ∂μ_P, State x)
    (hstat : (μ_joint μ_P).map Prod.snd = μ_P)
    {f g : Y → ℝ} (hfg : f =ᵐ[μ_P] g) :
    kernel f =ᵐ[μ_P] kernel g := by
  obtain ⟨E, hsub, hEm, hE0⟩ := exists_measurable_superset_of_null hfg
  have hnext0 : ∫⁻ x, κ x E ∂μ_P = 0 := by
    have hind_m : Measurable (fun z : Y × Y => (Prod.snd ⁻¹' E).indicator (1 : Y × Y → ENNReal) z) :=
      measurable_const.indicator (hEm.preimage measurable_snd)
    have h1 : μ_P E = ∫⁻ x, ∫⁻ y, E.indicator (1 : Y → ENNReal) y ∂(κ x) ∂μ_P := by
      calc μ_P E
          = ((μ_joint μ_P).map Prod.snd) E := by rw [hstat]
        _ = (μ_joint μ_P) (Prod.snd ⁻¹' E) := Measure.map_apply measurable_snd hEm
        _ = ∫⁻ z, (Prod.snd ⁻¹' E).indicator (1 : Y × Y → ENNReal) z ∂(μ_joint μ_P) :=
            (lintegral_indicator_one (hEm.preimage measurable_snd)).symm
        _ = ∫⁻ x, ∫⁻ y, (Prod.snd ⁻¹' E).indicator (1 : Y × Y → ENNReal) (x, y) ∂(κ x) ∂μ_P :=
            lintegral_μ_joint hP_state hind_m
        _ = ∫⁻ x, ∫⁻ y, E.indicator (1 : Y → ENNReal) y ∂(κ x) ∂μ_P := rfl
    have h2 : ∀ x, ∫⁻ y, E.indicator (1 : Y → ENNReal) y ∂(κ x) = κ x E :=
      fun x => lintegral_indicator_one hEm
    simp_rw [h2] at h1
    rw [← h1, hE0]
  have hκ_meas : Measurable fun x : Y => κ (toSimplex x).1 E := by
    have heq : (fun x : simplex => κ x.1 E) = fun x : simplex => ∫⁻ y, E.indicator 1 y ∂(κ x.1) := by
      funext x; rw [lintegral_indicator_one hEm]
    have hm : Measurable (fun x : simplex => κ x.1 E) := by
      rw [heq]; exact measurable_lintegral_κ (measurable_const.indicator hEm)
    exact hm.comp measurable_toSimplex
  have hae_eq : (fun x : Y => κ x E) =ᵐ[μ_P] fun x : Y => κ (toSimplex x).1 E := by
    filter_upwards [hP_state] with x hx; rw [toSimplex_val_of_mem (state_mem hx)]
  have hae0 : ∀ᵐ x ∂μ_P, κ x E = 0 := by
    have h0' : ∫⁻ x, κ (toSimplex x).1 E ∂μ_P = 0 := by rw [← lintegral_congr_ae hae_eq, hnext0]
    filter_upwards [(lintegral_eq_zero_iff hκ_meas).mp h0', hae_eq] with x hx heq
    exact heq.trans hx
  filter_upwards [hP_state, hae0] with x hx hxE0
  have hterm_eq : ∀ i j : ℕ, x i * x j * payoff f x i j = x i * x j * payoff g x i j := by
    intro i j
    by_cases hxy : x i * x j = 0
    · rw [hxy, zero_mul, zero_mul]
    · have hpos : 0 < x i * x j := lt_of_le_of_ne (mul_nonneg (hx.2.1 i) (hx.2.1 j)) (Ne.symm hxy)
      have hsum0 : ∑' p : ℕ × ℕ, ENNReal.ofReal (max 0 (x p.1 * x p.2)) * stepMeasure x p E = 0 := by
        simpa [κ, Measure.sum_apply _ hEm, smul_apply, smul_eq_mul] using hxE0
      have hp0 := tsum_eq_zero_iff.mp hsum0 (i, j)
      rw [max_eq_right hpos.le, mul_eq_zero] at hp0
      have hstep0 : stepMeasure x (i, j) E = 0 :=
        hp0.resolve_left (ENNReal.ofReal_pos.mpr hpos).ne'
      congr 1
      unfold stepMeasure at hstep0
      unfold payoff
      split_ifs with hij
      · dsimp only at hstep0; rw [ite_eq_left hij] at hstep0
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        have hm : Continuous (fun t : ℝ => rank (cut x i (clip t))) := by
          have h1 : Continuous (fun t : ℝ => ((⟨x, state_mem hx⟩ : simplex), t)) :=
            continuous_const.prodMk continuous_id
          simpa only [Function.comp_def] using (cut_cont i).comp h1
        rw [Measure.map_apply hm.measurable hEm] at hstep0
        have hae_t : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
            f (rank (cut x i t)) = g (rank (cut x i t)) := by
          have hnull_ioc : volume.restrict (Set.Ioc (0 : ℝ) 1) ((fun t => rank (cut x i (clip t))) ⁻¹' E) = 0 := by
            rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hstep0
          filter_upwards [compl_mem_ae_iff.mpr hnull_ioc, ae_restrict_mem measurableSet_Ioc] with t ht htIoc
          have hnotin : rank (cut x i t) ∉ E := by
            rw [← clip_eq (Set.Ioc_subset_Icc_self htIoc)]
            exact ht
          by_contra hne
          exact hnotin (hsub hne)
        exact integral_congr_ae hae_t
      · dsimp only at hstep0; rw [ite_eq_right hij] at hstep0
        rw [Measure.dirac_apply' _ hEm] at hstep0
        have hnotin : rank (RefreshPath.join x i j) ∉ E := by
          intro hmem; simp [Set.indicator_of_mem hmem] at hstep0
        by_contra hne
        exact hnotin (hsub hne)
  unfold kernel
  exact tsum_congr fun i => tsum_congr fun j => hterm_eq i j

private lemma eLpNorm_two_eq {f : Y → ℝ} {μ : Measure Y} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf, eLpNorm'_eq_lintegral_eNorm]
  simp [ENNReal.toReal_ofNat]

/-- For any measurable `f ∈ L²(μ_P)`, `kernel f` is in `L²(μ_P)` with `eLpNorm ≤ eLpNorm f`,
    equals `∫ y, f y ∂(κ x)` a.e., and preserves the mean. -/
lemma kernel_L2_props (hP_state : ∀ᵐ x ∂μ_P, State x)
    (hstat : (μ_joint μ_P).map Prod.snd = μ_P)
    {f : Y → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 μ_P) :
    (∀ᵐ x ∂μ_P, Integrable f (κ x) ∧ kernel f x = ∫ y, f y ∂(κ x)) ∧
    MemLp (kernel f) 2 μ_P ∧
    eLpNorm (kernel f) 2 μ_P ≤ eLpNorm f 2 μ_P ∧
    ∫ x, kernel f x ∂μ_P = ∫ x, f x ∂μ_P := by
  -- Helper: ∫⁻ x, ∫⁻ y, F y ∂(κ x) ∂μ_P = ∫⁻ y, F y ∂μ_P for measurable F : Y → ENNReal
  have hstat_lint : ∀ (F : Y → ENNReal), Measurable F →
      ∫⁻ x, ∫⁻ y, F y ∂(κ x) ∂μ_P = ∫⁻ y, F y ∂μ_P := by
    intro F hFm
    have hFm_snd : Measurable (fun z : Y × Y => F z.2) := hFm.comp measurable_snd
    calc ∫⁻ x, ∫⁻ y, F y ∂(κ x) ∂μ_P
        = ∫⁻ z, F z.2 ∂(μ_joint μ_P) := (lintegral_μ_joint hP_state hFm_snd).symm
      _ = ∫⁻ y, F y ∂((μ_joint μ_P).map Prod.snd) := (lintegral_map hFm measurable_snd).symm
      _ = ∫⁻ y, F y ∂μ_P := by rw [hstat]
  -- Step 1: L² finiteness under κ x for a.e. x
  have hsq_lt : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ x) ∂μ_P < ⊤ := by
    rw [hstat_lint _ (hfm.eNorm.pow_const (2 : ℝ))]
    have h : eLpNorm f 2 μ_P < ⊤ := hf2.eLpNorm_lt_top
    rw [eLpNorm_two_eq hfm.aestronglyMeasurable] at h
    have hpow := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
    exact hpow
  have hL1_lt : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ∂(κ x) ∂μ_P < ⊤ := by
    rw [hstat_lint _ hfm.eNorm]
    exact (hf2.integrable one_le_two).2
  have hae_int2 : ∀ᵐ x ∂μ_P, MemLp f 2 (κ x) ∧ Integrable f (κ x) := by
    have hm2 : Measurable fun x : Y => ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ (toSimplex x).1) :=
      (measurable_lintegral_κ (hfm.eNorm.pow_const (2 : ℝ))).comp measurable_toSimplex
    have hae2_eq : (fun x : Y => ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ x)) =ᵐ[μ_P]
        fun x : Y => ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ (toSimplex x).1) := by
      filter_upwards [hP_state] with x hx; rw [toSimplex_val_of_mem (state_mem hx)]
    have hlt2' : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ (toSimplex x).1) ∂μ_P < ⊤ := by
      rwa [← lintegral_congr_ae hae2_eq]
    filter_upwards [hP_state, ae_lt_top hm2 hlt2'.ne, hae2_eq] with x hx hxlt heq
    have := κ_isProbability hx
    have hmem2 : MemLp f 2 (κ x) := by
      show eLpNorm f 2 (κ x) < ⊤
      rw [eLpNorm_two_eq hfm.aestronglyMeasurable]
      have hfin : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ x) < ⊤ := by rwa [heq]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
    exact ⟨hmem2, hmem2.integrable one_le_two⟩
  have hae_ker : ∀ᵐ x ∂μ_P, Integrable f (κ x) ∧ kernel f x = ∫ y, f y ∂(κ x) := by
    filter_upwards [hP_state, hae_int2] with x hx ⟨_, hint⟩
    exact ⟨hint, (integral_κ_eq_kernel hfm hx hint).symm⟩
  -- Step 2: Explicit measurable representative of `kernel f` via `f⁺ - f⁻`!
  let Kf_meas : Y → ℝ := fun x =>
    (∫⁻ y, ENNReal.ofReal (max 0 (f y)) ∂(κ (toSimplex x).1)).toReal -
    (∫⁻ y, ENNReal.ofReal (max 0 (-f y)) ∂(κ (toSimplex x).1)).toReal
  have hKf_m : Measurable Kf_meas :=
    ((measurable_lintegral_κ (ENNReal.measurable_ofReal.comp (measurable_const.max hfm))).comp
      measurable_toSimplex).ennreal_toReal.sub
    ((measurable_lintegral_κ (ENNReal.measurable_ofReal.comp (measurable_const.max hfm.neg))).comp
      measurable_toSimplex).ennreal_toReal
  have hae_Kf_eq : kernel f =ᵐ[μ_P] Kf_meas := by
    filter_upwards [hP_state, hae_ker] with x hx ⟨hint, hker⟩
    rw [hker]
    dsimp only [Kf_meas]
    rw [toSimplex_val_of_mem (state_mem hx)]
    have hfp_m : Measurable (fun y : Y => max 0 (f y)) := measurable_const.max hfm
    have hfn_m : Measurable (fun y : Y => max 0 (-f y)) := measurable_const.max hfm.neg
    have hfp_int : Integrable (fun y => max 0 (f y)) (κ x) :=
      hint.norm.mono' hfp_m.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
        exact max_le (abs_nonneg _) (le_abs_self _))
    have hfn_int : Integrable (fun y => max 0 (-f y)) (κ x) :=
      hint.norm.mono' hfn_m.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
        exact max_le (abs_nonneg _) (neg_le_abs _))
    have hf_split : f = fun y => max 0 (f y) - max 0 (-f y) := by
      funext y; rcases le_total 0 (f y) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
    conv_lhs => rw [hf_split]
    have hp_eq := integral_eq_lintegral_of_nonneg_ae (μ := κ x) (f := fun y => max 0 (f y))
      (ae_of_all _ fun _ => le_max_left _ _) hfp_m.aestronglyMeasurable
    have hn_eq := integral_eq_lintegral_of_nonneg_ae (μ := κ x) (f := fun y => max 0 (-f y))
      (ae_of_all _ fun _ => le_max_left _ _) hfn_m.aestronglyMeasurable
    rw [integral_sub hfp_int hfn_int, hp_eq, hn_eq]
  -- Step 3: Pointwise Cauchy-Schwarz `(∫ y, f y ∂(κ x))^2 ≤ ∫ y, (f y)^2 ∂(κ x)` for a.e. x!
  have hpoint_cs : ∀ᵐ x ∂μ_P, ‖kernel f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ x) := by
    filter_upwards [hP_state, hae_int2, hae_ker] with x hx ⟨hf2x, hfx⟩ ⟨_, hker⟩
    have := κ_isProbability hx
    set c : ℝ := ∫ y, f y ∂(κ x)
    have hsq_int : Integrable (fun y => (f y) ^ 2) (κ x) := hf2x.integrable_sq
    have hlin_int : Integrable (fun y => (2 * c) * f y) (κ x) := hfx.const_mul (2 * c)
    have hsub_int : Integrable (fun y => (f y) ^ 2 - (2 * c) * f y) (κ x) := hsq_int.sub hlin_int
    have hnonneg : 0 ≤ ∫ y, (f y - c) ^ 2 ∂(κ x) := integral_nonneg fun y => sq_nonneg _
    have hexp : (fun y => (f y - c) ^ 2) = fun y => ((f y) ^ 2 - (2 * c) * f y) + c ^ 2 := by
      funext y; ring
    rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hsq_int hlin_int, integral_const_mul, integral_const] at hnonneg
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
    have hcs_real : c ^ 2 ≤ ∫ y, (f y) ^ 2 ∂(κ x) := by linarith
    have hsq_lint : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ x) = ENNReal.ofReal (∫ y, (f y) ^ 2 ∂(κ x)) := by
      have h1 : (fun y => ‖f y‖ₑ ^ (2 : ℝ)) = fun y => ENNReal.ofReal ((f y) ^ 2) := by
        funext y
        rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast, sq_abs]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun y => sq_nonneg _)]
    rw [hker, hsq_lint, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast, sq_abs]
    exact ENNReal.ofReal_le_ofReal hcs_real
  -- Step 4: Integrate Cauchy-Schwarz to get `eLpNorm (kernel f) 2 μ_P ≤ eLpNorm f 2 μ_P`!
  have hnorm_le : eLpNorm (kernel f) 2 μ_P ≤ eLpNorm f 2 μ_P := by
    rw [eLpNorm_two_eq (hKf_m.aestronglyMeasurable.congr hae_Kf_eq.symm),
        eLpNorm_two_eq hfm.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ x, ‖kernel f x‖ₑ ^ (2 : ℝ) ∂μ_P
        ≤ ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(κ x) ∂μ_P := lintegral_mono_ae hpoint_cs
      _ = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ_P := hstat_lint _ (hfm.eNorm.pow_const (2 : ℝ))
  have hker_memLp : MemLp (kernel f) 2 μ_P := lt_of_le_of_lt hnorm_le hf2.eLpNorm_lt_top
  -- Step 5: Mean preservation `∫ x, kernel f x ∂μ_P = ∫ x, f x ∂μ_P`
  have hmean : ∫ x, kernel f x ∂μ_P = ∫ x, f x ∂μ_P := by
    have hf_int : Integrable f μ_P := hf2.integrable one_le_two
    have hf_int_snd : Integrable f ((μ_joint μ_P).map Prod.snd) := by rwa [hstat]
    have hcomp_int : Integrable (fun z : Y × Y => f z.2) (μ_joint μ_P) :=
      (integrable_map_measure hf_int_snd.aestronglyMeasurable measurable_snd.aemeasurable).mp hf_int_snd
    have h1 : ∫ x, f x ∂μ_P = ∫ z, f z.2 ∂(μ_joint μ_P) := by
      conv_lhs => rw [← hstat]
      exact integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable
    have hfm_snd : Measurable (fun z : Y × Y => f z.2) := hfm.comp measurable_snd
    rw [h1, integral_μ_joint hP_state hfm_snd hcomp_int]
    refine integral_congr_ae ?_
    filter_upwards [hae_ker] with x ⟨_, hker⟩
    exact hker
  exact ⟨hae_ker, hker_memLp, hnorm_le, hmean⟩

/-- Symmetry of `kernel` on all measurable `L²(μ_P)` functions! -/
lemma kernel_symm_L2 (hP_state : ∀ᵐ x ∂μ_P, State x)
    (hrev : (μ_joint μ_P).map Prod.swap = μ_joint μ_P)
    {f g : Y → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp f 2 μ_P) (hg2 : MemLp g 2 μ_P) :
    ∫ x, f x * kernel g x ∂μ_P = ∫ x, kernel f x * g x ∂μ_P := by
  have hstat : (μ_joint μ_P).map Prod.snd = μ_P := by
    have hcomp : (Prod.snd : Y × Y → Y) = Prod.fst ∘ Prod.swap := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_swap, hrev, μ_joint_map_fst hP_state]
  have hfst : (μ_joint μ_P).map Prod.fst = μ_P := μ_joint_map_fst hP_state
  have hfg_m : Measurable (fun z : Y × Y => f z.1 * g z.2) :=
    (hfm.comp measurable_fst).mul (hgm.comp measurable_snd)
  have hgf_m : Measurable (fun z : Y × Y => g z.1 * f z.2) :=
    (hgm.comp measurable_fst).mul (hfm.comp measurable_snd)
  have hfg_int : Integrable (fun z : Y × Y => f z.1 * g z.2) (μ_joint μ_P) := by
    have hf_sq0 : Integrable (fun x => (f x) ^ 2) ((μ_joint μ_P).map Prod.fst) := by
      rw [hfst]; exact hf2.integrable_sq
    have hg_sq0 : Integrable (fun x => (g x) ^ 2) ((μ_joint μ_P).map Prod.snd) := by
      rw [hstat]; exact hg2.integrable_sq
    have hf_sq : Integrable (fun z : Y × Y => (f z.1) ^ 2) (μ_joint μ_P) :=
      (integrable_map_measure hf_sq0.aestronglyMeasurable measurable_fst.aemeasurable).mp hf_sq0
    have hg_sq : Integrable (fun z : Y × Y => (g z.2) ^ 2) (μ_joint μ_P) :=
      (integrable_map_measure hg_sq0.aestronglyMeasurable measurable_snd.aemeasurable).mp hg_sq0
    refine (hf_sq.add hg_sq).mono' hfg_m.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [sq_nonneg (|f z.1| - |g z.2|), sq_abs (f z.1), sq_abs (g z.2)]
  have hgf_int : Integrable (fun z : Y × Y => g z.1 * f z.2) (μ_joint μ_P) := by
    have hfg_swap : Integrable (fun z : Y × Y => f z.1 * g z.2) ((μ_joint μ_P).map Prod.swap) := by
      rwa [hrev]
    have h := (integrable_map_measure hfg_swap.aestronglyMeasurable measurable_swap.aemeasurable).mp hfg_swap
    simpa [Function.comp_def, mul_comm] using h
  have hswap_eq : ∫ z, f z.1 * g z.2 ∂(μ_joint μ_P) = ∫ z, g z.1 * f z.2 ∂(μ_joint μ_P) := by
    have hfg_swap_m : AEStronglyMeasurable (fun z : Y × Y => f z.1 * g z.2) ((μ_joint μ_P).map Prod.swap) :=
      hfg_m.aestronglyMeasurable
    conv_lhs => rw [← hrev]
    rw [integral_map measurable_swap.aemeasurable hfg_swap_m]
    simp [mul_comm]
  have ⟨hgae, _, _, _⟩ := kernel_L2_props hP_state hstat hgm hg2
  have ⟨hfae, _, _, _⟩ := kernel_L2_props hP_state hstat hfm hf2
  rw [integral_μ_joint hP_state hfg_m hfg_int, integral_μ_joint hP_state hgf_m hgf_int] at hswap_eq
  have hL : ∫ x, (∫ y, f x * g y ∂(κ x)) ∂μ_P = ∫ x, f x * kernel g x ∂μ_P := by
    refine integral_congr_ae ?_
    filter_upwards [hgae] with x ⟨_, hker⟩
    rw [integral_const_mul, hker]
  have hR : ∫ x, (∫ y, g x * f y ∂(κ x)) ∂μ_P = ∫ x, kernel f x * g x ∂μ_P := by
    refine integral_congr_ae ?_
    filter_upwards [hfae] with x ⟨_, hker⟩
    rw [integral_const_mul, hker, mul_comm]
  rw [← hL, ← hR, hswap_eq]

/-- Bounded self-adjoint linear contraction `T_K : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P` implementing `kernel`! -/
def build_T_K (hP_state : ∀ᵐ x ∂μ_P, State x)
    (hrev : (μ_joint μ_P).map Prod.swap = μ_joint μ_P) :
    { T : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P //
      (∀ u v : Lp ℝ 2 μ_P, ⟪u, T v⟫ = ⟪T u, v⟫) ∧
      (∀ (f : Y → ℝ), Measurable f → ∀ (hf : MemLp f 2 μ_P),
        (T (hf.toLp f) : Y → ℝ) =ᵐ[μ_P] kernel f) ∧
      (∀ u : Lp ℝ 2 μ_P, ∫ x, (T u : Y → ℝ) x ∂μ_P = ∫ x, (u : Y → ℝ) x ∂μ_P) } := by
  have hstat : (μ_joint μ_P).map Prod.snd = μ_P := by
    have hcomp : (Prod.snd : Y × Y → Y) = Prod.fst ∘ Prod.swap := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_swap, hrev, μ_joint_map_fst hP_state]
  -- Pick a canonical measurable representative for each u : Lp ℝ 2 μ_P
  let rep (u : Lp ℝ 2 μ_P) : Y → ℝ := (Lp.aestronglyMeasurable u).mk (u : Y → ℝ)
  have hrep_m : ∀ u : Lp ℝ 2 μ_P, Measurable (rep u) := fun u =>
    (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hrep_ae : ∀ u : Lp ℝ 2 μ_P, (u : Y → ℝ) =ᵐ[μ_P] rep u := fun u =>
    (Lp.aestronglyMeasurable u).ae_eq_mk
  have hrep_mem : ∀ u : Lp ℝ 2 μ_P, MemLp (rep u) 2 μ_P := fun u =>
    (Lp.memLp u).ae_eq (hrep_ae u)
  let Tfun (u : Lp ℝ 2 μ_P) : Lp ℝ 2 μ_P :=
    (kernel_L2_props hP_state hstat (hrep_m u) (hrep_mem u)).2.1.toLp (kernel (rep u))
  have hTfun_ae : ∀ (u : Lp ℝ 2 μ_P) (f : Y → ℝ), Measurable f → (u : Y → ℝ) =ᵐ[μ_P] f →
      (Tfun u : Y → ℝ) =ᵐ[μ_P] kernel f := fun u _ _ huf =>
    ((kernel_L2_props hP_state hstat (hrep_m u) (hrep_mem u)).2.1.coeFn_toLp).trans
      (kernel_congr_ae hP_state hstat ((hrep_ae u).symm.trans huf))
  have hT_add : ∀ u v : Lp ℝ 2 μ_P, Tfun (u + v) = Tfun u + Tfun v := by
    intro u v
    apply Lp.ext
    have h1 := hTfun_ae (u + v) (fun x => rep u x + rep v x) ((hrep_m u).add (hrep_m v))
      ((Lp.coeFn_add u v).trans ((hrep_ae u).add (hrep_ae v)))
    have h2 := Lp.coeFn_add (Tfun u) (Tfun v)
    have h3 := hTfun_ae u (rep u) (hrep_m u) (hrep_ae u)
    have h4 := hTfun_ae v (rep v) (hrep_m v) (hrep_ae v)
    have ⟨hu_ae, _, _, _⟩ := kernel_L2_props hP_state hstat (hrep_m u) (hrep_mem u)
    have ⟨hv_ae, _, _, _⟩ := kernel_L2_props hP_state hstat (hrep_m v) (hrep_mem v)
    have ⟨huv_ae, _, _, _⟩ := kernel_L2_props hP_state hstat ((hrep_m u).add (hrep_m v))
      ((hrep_mem u).add (hrep_mem v))
    filter_upwards [h1, h2, h3, h4, hu_ae, hv_ae, huv_ae] with x hx1 hx2 hx3 hx4 hxu hxv hxuv
    rw [hx1, hx2, Pi.add_apply, hx3, hx4,
      show kernel (fun y => rep u y + rep v y) x = kernel (rep u + rep v) x from rfl,
      hxuv.2, hxu.2, hxv.2]
    exact integral_add hxu.1 hxv.1
  have hT_smul : ∀ (c : ℝ) (u : Lp ℝ 2 μ_P), Tfun (c • u) = c • Tfun u := by
    intro c u
    apply Lp.ext
    have h1 := hTfun_ae (c • u) (fun x => c * rep u x) (measurable_const.mul (hrep_m u))
      ((Lp.coeFn_smul c u).trans ((hrep_ae u).mono fun x hx => by simp [hx]))
    have h2 := Lp.coeFn_smul c (Tfun u)
    have h3 := hTfun_ae u (rep u) (hrep_m u) (hrep_ae u)
    have ⟨hu_ae, _, _, _⟩ := kernel_L2_props hP_state hstat (hrep_m u) (hrep_mem u)
    have ⟨hcu_ae, _, _, _⟩ := kernel_L2_props hP_state hstat (measurable_const.mul (hrep_m u))
      ((hrep_mem u).const_mul c)
    filter_upwards [h1, h2, h3, hu_ae, hcu_ae] with x hx1 hx2 hx3 hxu hxcu
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3,
      show kernel (fun y => c * rep u y) x = kernel ((fun _ => c) * rep u) x from rfl,
      hxcu.2, hxu.2]
    exact integral_const_mul c _
  let Tlin : Lp ℝ 2 μ_P →ₗ[ℝ] Lp ℝ 2 μ_P :=
    { toFun := Tfun
      map_add' := hT_add
      map_smul' := hT_smul }
  have hT_bd : ∀ u : Lp ℝ 2 μ_P, ‖Tlin u‖ ≤ 1 * ‖u‖ := by
    intro u
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
    calc eLpNorm (Tfun u : Y → ℝ) 2 μ_P
        = eLpNorm (kernel (rep u)) 2 μ_P := eLpNorm_congr_ae (hTfun_ae u (rep u) (hrep_m u) (hrep_ae u))
      _ ≤ eLpNorm (rep u) 2 μ_P := (kernel_L2_props hP_state hstat (hrep_m u) (hrep_mem u)).2.2.1
      _ = eLpNorm (u : Y → ℝ) 2 μ_P := eLpNorm_congr_ae (hrep_ae u).symm
  let T : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P := Tlin.mkContinuous 1 hT_bd
  have hT_eq : ∀ w : Lp ℝ 2 μ_P, T w = Tfun w := fun _ => rfl
  refine ⟨T, ?_, ?_, ?_⟩
  · intro u v
    rw [L2.inner_def, L2.inner_def]
    have hL : ∫ x, inner ℝ (u x) ((T v : Y → ℝ) x) ∂μ_P = ∫ x, rep u x * kernel (rep v) x ∂μ_P := by
      refine integral_congr_ae ?_
      filter_upwards [hrep_ae u, hTfun_ae v (rep v) (hrep_m v) (hrep_ae v)] with x hxu hxv
      rw [hT_eq v]
      simp only [RCLike.inner_apply, conj_trivial, hxu, hxv]; ring
    have hR : ∫ x, inner ℝ ((T u : Y → ℝ) x) (v x) ∂μ_P = ∫ x, kernel (rep u) x * rep v x ∂μ_P := by
      refine integral_congr_ae ?_
      filter_upwards [hTfun_ae u (rep u) (hrep_m u) (hrep_ae u), hrep_ae v] with x hxu hxv
      rw [hT_eq u]
      simp only [RCLike.inner_apply, conj_trivial, hxu, hxv]; ring
    rw [hL, hR]
    exact kernel_symm_L2 hP_state hrev (hrep_m u) (hrep_m v) (hrep_mem u) (hrep_mem v)
  · intro f hfm hf
    exact hTfun_ae (hf.toLp f) f hfm hf.coeFn_toLp
  · intro u
    calc ∫ x, (T u : Y → ℝ) x ∂μ_P
        = ∫ x, kernel (rep u) x ∂μ_P := integral_congr_ae (hTfun_ae u (rep u) (hrep_m u) (hrep_ae u))
      _ = ∫ x, rep u x ∂μ_P := (kernel_L2_props hP_state hstat (hrep_m u) (hrep_mem u)).2.2.2
      _ = ∫ x, (u : Y → ℝ) x ∂μ_P := integral_congr_ae (hrep_ae u).symm

omit [IsProbabilityMeasure μ_P] in
/-- Iterated action `(T ^ n) [f] =ᵐ[μ_P] kernel^[n] f` for ALL measurable `f ∈ L²(μ_P)` and ALL `n : ℕ`! -/
lemma T_K_pow_apply_ae (hP_state : ∀ᵐ x ∂μ_P, State x)
    (hstat : (μ_joint μ_P).map Prod.snd = μ_P)
    (T : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P)
    (hT_ker : ∀ (f : Y → ℝ), Measurable f → ∀ (hf : MemLp f 2 μ_P),
      (T (hf.toLp f) : Y → ℝ) =ᵐ[μ_P] kernel f)
    {f : Y → ℝ} (_hfm : Measurable f) (hf : MemLp f 2 μ_P) (n : ℕ) :
    (((T ^ n) (hf.toLp f) : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P] (kernel^[n] f) := by
  induction n with
  | zero =>
    simpa using hf.coeFn_toLp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    set u : Lp ℝ 2 μ_P := (T ^ n) (hf.toLp f)
    let g : Y → ℝ := (Lp.aestronglyMeasurable u).mk (u : Y → ℝ)
    have hgm : Measurable g := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
    have hgae : (u : Y → ℝ) =ᵐ[μ_P] g := (Lp.aestronglyMeasurable u).ae_eq_mk
    have hg2 : MemLp g 2 μ_P := (Lp.memLp u).ae_eq hgae
    have hu_eq : u = hg2.toLp g := Lp.ext (hgae.trans hg2.coeFn_toLp.symm)
    change (T u : Y → ℝ) =ᵐ[μ_P] kernel (kernel^[n] f)
    rw [hu_eq]
    exact (hT_ker g hgm hg2).trans (kernel_congr_ae hP_state hstat (hgae.symm.trans ih))

/-- Closed Hilbert subspace `H₀` of mean-zero functions in `Lp ℝ 2 μ_P`. -/
def centeredSubspace (μ_P : Measure Y) [IsFiniteMeasure μ_P] : Submodule ℝ (Lp ℝ 2 μ_P) :=
  { carrier := { u | ∫ x, (u : Y → ℝ) x ∂μ_P = 0 }, add_mem' := fun {u v} hu hv => by
      change ∫ x, ((u + v : Lp ℝ 2 μ_P) : Y → ℝ) x ∂μ_P = 0
      have h1 : Integrable (u : Y → ℝ) μ_P := (Lp.memLp u).integrable one_le_two
      have h2 : Integrable (v : Y → ℝ) μ_P := (Lp.memLp v).integrable one_le_two
      rw [integral_congr_ae (Lp.coeFn_add u v)]
      simp only [Pi.add_apply]
      rw [integral_add h1 h2, hu, hv, add_zero]
    zero_mem' := by
      change ∫ x, ((0 : Lp ℝ 2 μ_P) : Y → ℝ) x ∂μ_P = 0
      rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 μ_P)]
      simp only [Pi.zero_apply]
      exact integral_zero Y ℝ
    smul_mem' := fun c {u} hu => by
      change ∫ x, ((c • u : Lp ℝ 2 μ_P) : Y → ℝ) x ∂μ_P = 0
      rw [integral_congr_ae (Lp.coeFn_smul c u)]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, hu, mul_zero] }

/-- Restrict `T_K` to a bounded self-adjoint linear operator `T₀` on `centeredSubspace μ_P`! -/
def restrict_T_K (T : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P)
    (hT_mean : ∀ u : Lp ℝ 2 μ_P, ∫ x, (T u : Y → ℝ) x ∂μ_P = ∫ x, (u : Y → ℝ) x ∂μ_P) :
    centeredSubspace μ_P →L[ℝ] centeredSubspace μ_P :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨T u.1, (hT_mean u.1).trans u.2⟩
      map_add' := fun u v => Subtype.ext (T.map_add u.1 v.1)
      map_smul' := fun c u => Subtype.ext (T.map_smul c u.1) }
    ‖T‖
    (fun u => T.le_opNorm u.1)

lemma restrict_T_K_pow_val (T : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P)
    (hT_mean : ∀ u : Lp ℝ 2 μ_P, ∫ x, (T u : Y → ℝ) x ∂μ_P = ∫ x, (u : Y → ℝ) x ∂μ_P)
    (n : ℕ) (u : centeredSubspace μ_P) :
    ((restrict_T_K T hT_mean ^ n) u).1 = (T ^ n) u.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change T (((restrict_T_K T hT_mean ^ n) u).1) = T ((T ^ n) u.1)
    rw [ih]

lemma restrict_T_K_symm (T : Lp ℝ 2 μ_P →L[ℝ] Lp ℝ 2 μ_P)
    (hT_symm : ∀ u v : Lp ℝ 2 μ_P, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hT_mean : ∀ u : Lp ℝ 2 μ_P, ∫ x, (T u : Y → ℝ) x ∂μ_P = ∫ x, (u : Y → ℝ) x ∂μ_P)
    (u v : centeredSubspace μ_P) :
    ⟪u, restrict_T_K T hT_mean v⟫ = ⟪restrict_T_K T hT_mean u, v⟫ :=
  hT_symm u.1 v.1

end Operator

end TothP3
end

