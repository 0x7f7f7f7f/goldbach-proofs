import Mathlib
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ArithThesis3

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
/-!
# Discriminant covolume and functional equation on the line Re(s) = -1/2

For every number field `K`, we compute the product of local finite-place volumes
`∏ᶠ w, (fin w).dx.real (closedBall 0 1) = (Real.sqrt |discr K|)⁻¹` from Tate's
Poisson summation formula and Mathlib's Minkowski covolume formula.
Combined with self-duality of the archimedean standard Gaussian tests, this gives
the exact norm identity `‖Z (standard) 1 (-1/2 + I*t)‖ = |discr K| * ‖Z (standard) 1 (3/2 - I*t)‖`
and a zero-Stirling bound on `‖g (-1/2 + I*t)‖` for the pole-removed Dedekind zeta function `g`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators ENNReal NNReal FourierTransform Pointwise

namespace G2C1Beal55Split

section Covolume

variable (K : Type) [Field K] [NumberField K]

/-- Helper: scaling every factor in a finite product measure by `c`. -/
lemma measure_pi_const_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun i => c • μ i) = (c ^ Fintype.card ι) • Measure.pi μ := by
  have hsf : ∀ i, SigmaFinite (c • μ i) := fun i =>
    ⟨⟨{ set := spanningSets (μ i)
        set_mem := fun _ => trivial
        finite := fun n => ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top (μ i) n)
        spanning := iUnion_spanningSets (μ i) }⟩⟩
  refine (@Measure.pi_eq _ _ _ _ (fun i => c • μ i) hsf _ fun s hs => ?_)
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-- The real linear equivalence between `ArchPart K` and `NumberField.mixedEmbedding.MixedSpace K`. -/
def archToMixed : ArchPart K ≃ₗ[ℝ]
    ({w : InfinitePlace K // w.IsReal} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℂ) where
  toFun x := (fun w => Place.Infinity.equivReal w.2 (x w.1),
    fun w => Place.Infinity.equivComplex w.2 (x w.1))
  invFun y w :=
    if h : w.IsReal then (Place.Infinity.equivReal h).symm (y.1 ⟨w, h⟩)
    else (Place.Infinity.equivComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
      (y.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩)
  map_add' x y := by
    apply Prod.ext <;> funext w <;> simp [map_add]
  map_smul' r x := by
    apply Prod.ext
    · funext w
      change Place.Infinity.equivReal w.2 (r • x w.1) = r • Place.Infinity.equivReal w.2 (x w.1)
      exact map_smul (Place.Infinity.equivReal w.2).toLinearEquiv r (x w.1)
    · funext w
      change Place.Infinity.equivComplex w.2 (r • x w.1) = r • Place.Infinity.equivComplex w.2 (x w.1)
      exact map_smul (Place.Infinity.equivComplex w.2).toLinearEquiv r (x w.1)
  left_inv x := by
    funext w
    by_cases h : w.IsReal <;> simp [h]
  right_inv y := by
    apply Prod.ext
    · funext w; simp [w.2]
    · funext w
      have hn : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
      simp [hn]

lemma archToMixed_algebraMap (x : K) :
    archToMixed K (algebraMap K (ArchPart K) x) = NumberField.mixedEmbedding K x := by
  apply Prod.ext
  · funext w
    simp [archToMixed, NumberField.mixedEmbedding]
  · funext w
    simp [archToMixed, NumberField.mixedEmbedding]

/-- Product archimedean self-dual measure on `ArchPart K`. -/
def archDx : Measure (ArchPart K) :=
  Measure.pi fun w : InfinitePlace K => (Place.inf w).dx

lemma archToMixed_map_archDx :
    Measure.map (archToMixed K) (archDx K) =
      ((2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K) •
        (volume : Measure (({w : InfinitePlace K // w.IsReal} → ℝ) ×
          ({w : InfinitePlace K // w.IsComplex} → ℂ))) := by
  let eqv : ({w : InfinitePlace K // w.IsReal} ⊕ {w : InfinitePlace K // w.IsComplex}) ≃
      InfinitePlace K :=
    { toFun := fun z => Sum.elim Subtype.val Subtype.val z
      invFun := fun w => if h : w.IsReal then Sum.inl ⟨w, h⟩
        else Sum.inr ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩
      left_inv := fun z => by
        cases z with
        | inl w => simp [w.2]
        | inr w =>
          have hn : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
          simp [hn]
      right_inv := fun w => by by_cases h : w.IsReal <;> simp [h] }
  let c1 := MeasurableEquiv.piCongrLeft (fun w : InfinitePlace K => (Place.inf w).Completion) eqv
  let e1 := MeasurableEquiv.sumPiEquivProdPi (fun z => (Place.inf (eqv z)).Completion)
  let f1 : ArchPart K →
      (∀ w : {w : InfinitePlace K // w.IsReal}, (Place.inf w.1).Completion) ×
      (∀ w : {w : InfinitePlace K // w.IsComplex}, (Place.inf w.1).Completion) :=
    fun x => (fun w => x w.1, fun w => x w.1)
  have hf1 : Measurable f1 :=
    (measurable_pi_iff.mpr fun w => measurable_pi_apply w.1).prodMk
      (measurable_pi_iff.mpr fun w => measurable_pi_apply w.1)
  let μR : Measure (∀ w : {w : InfinitePlace K // w.IsReal}, (Place.inf w.1).Completion) :=
    Measure.pi fun w => (Place.inf w.1).dx
  let μC : Measure (∀ w : {w : InfinitePlace K // w.IsComplex}, (Place.inf w.1).Completion) :=
    Measure.pi fun w => (Place.inf w.1).dx
  have h1 : Measure.map f1 (archDx K) = μR.prod μC := by
    have hmp_c := MeasureTheory.measurePreserving_piCongrLeft
      (fun w : InfinitePlace K => (Place.inf w).dx) eqv
    have hmp_e := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun z => (Place.inf (eqv z)).dx)
    exact (hmp_e.comp hmp_c.symm).map_eq
  let fR : (∀ w : {w : InfinitePlace K // w.IsReal}, (Place.inf w.1).Completion) →
      ({w : InfinitePlace K // w.IsReal} → ℝ) :=
    fun x w => Place.Infinity.equivReal w.2 (x w)
  let fC : (∀ w : {w : InfinitePlace K // w.IsComplex}, (Place.inf w.1).Completion) →
      ({w : InfinitePlace K // w.IsComplex} → ℂ) :=
    fun x w => Place.Infinity.equivComplex w.2 (x w)
  have hfR : Measurable fR := measurable_pi_iff.mpr fun w =>
    (Place.Infinity.isometry_equivReal w.2).continuous.measurable.comp (measurable_pi_apply w)
  have hfC : Measurable fC := measurable_pi_iff.mpr fun w =>
    (Place.Infinity.isometry_equivComplex w.2).continuous.measurable.comp (measurable_pi_apply w)
  have hmapR : Measure.map fR μR = volume := by
    have hmp : MeasurePreserving fR μR (Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} => volume) := by
      refine MeasureTheory.measurePreserving_pi _ _ (fun w => ?_)
      have hdx := Place.dx_real w.2
      rw [hdx]
      have hcsym : Continuous (Place.Infinity.equivReal w.2).symm :=
        (Place.Infinity.equivReal w.2).toLinearEquiv.toContinuousLinearEquiv.symm.continuous
      refine ⟨(Place.Infinity.isometry_equivReal w.2).continuous.measurable, ?_⟩
      rw [Measure.map_map (Place.Infinity.isometry_equivReal w.2).continuous.measurable hcsym.measurable]
      have hid : (⇑(Place.Infinity.equivReal w.2) ∘ ⇑(Place.Infinity.equivReal w.2).symm) = id := by
        funext z; exact (Place.Infinity.equivReal w.2).apply_symm_apply z
      rw [hid, Measure.map_id]
    exact hmp.map_eq
  have hmapC : Measure.map fC μC =
      ((2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K) •
        (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)) := by
    have _ : SigmaFinite ((2 : ℝ≥0∞) • (volume : Measure ℂ)) :=
      ⟨⟨{ set := spanningSets (volume : Measure ℂ)
          set_mem := fun _ => trivial
          finite := fun n => ENNReal.mul_lt_top (by norm_num) (measure_spanningSets_lt_top volume n)
          spanning := iUnion_spanningSets volume }⟩⟩
    have hmp : MeasurePreserving fC μC
        (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} => (2 : ℝ≥0∞) • (volume : Measure ℂ)) := by
      refine MeasureTheory.measurePreserving_pi _ _ (fun w => ?_)
      have hdx := Place.dx_complex w.2
      rw [hdx]
      have hcsym : Continuous (Place.Infinity.equivComplex w.2).symm :=
        (Place.Infinity.equivComplex w.2).toLinearEquiv.toContinuousLinearEquiv.symm.continuous
      refine ⟨(Place.Infinity.isometry_equivComplex w.2).continuous.measurable, ?_⟩
      rw [Measure.map_map (Place.Infinity.isometry_equivComplex w.2).continuous.measurable hcsym.measurable]
      have hid : (⇑(Place.Infinity.equivComplex w.2) ∘ ⇑(Place.Infinity.equivComplex w.2).symm) = id := by
        funext z; exact (Place.Infinity.equivComplex w.2).apply_symm_apply z
      rw [hid, Measure.map_id]
    rw [hmp.map_eq, measure_pi_const_smul _ (2 : ℝ≥0∞) (by norm_num)]
    rfl
  have hcomp : (archToMixed K : ArchPart K → _) = Prod.map fR fC ∘ f1 := by
    funext x
    apply Prod.ext
    · funext w
      rfl
    · funext w
      rfl
  rw [hcomp, ← Measure.map_map (hfR.prodMap hfC) hf1, h1,
    ← Measure.map_prod_map μR μC hfR hfC, hmapR, hmapC, Measure.prod_smul_right,
    Measure.volume_eq_prod]

/-- The fundamental domain of `𝒪 K` inside `ArchPart K` pulled back from `mixedEmbedding`. -/
def archFund : Set (ArchPart K) :=
  (archToMixed K) ⁻¹' (ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K))

lemma archFund_measurable : MeasurableSet (archFund K) := by
  have hc : Continuous (archToMixed K) := LinearMap.continuous_of_finiteDimensional _
  exact (ZSpan.fundamentalDomain_measurableSet _).preimage hc.measurable

lemma archDx_archFund :
    archDx K (archFund K) = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
  have hc : Continuous (archToMixed K) := LinearMap.continuous_of_finiteDimensional _
  have hm := ZSpan.fundamentalDomain_measurableSet (NumberField.mixedEmbedding.latticeBasis K)
  have hmap := archToMixed_map_archDx K
  have hval := congrArg (fun μ => μ (ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K))) hmap
  rw [Measure.map_apply hc.measurable hm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis] at hval
  change archDx K (archFund K) = _ at hval
  rw [hval, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_pow, one_mul, ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
  congr 1
  ext
  simp [Int.norm_eq_abs]

lemma archFund_unique (x : ArchPart K) :
    ∃! a : 𝓞 K, x - algebraMap K (ArchPart K) (a : K) ∈ archFund K := by
  have h1 := ZSpan.exist_unique_vadd_mem_fundamentalDomain
    (NumberField.mixedEmbedding.latticeBasis K) (archToMixed K x)
  obtain ⟨⟨g, hg⟩, hmem, huniq⟩ := h1
  have hrange : (Submodule.span ℤ (Set.range (NumberField.mixedEmbedding.latticeBasis K)) : Set _) =
      Set.range (fun a : 𝓞 K => NumberField.mixedEmbedding K (a : K)) := by
    ext y
    simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨∑ i, c i • (RingOfIntegers.basis K) i, ?_⟩
      simp [map_sum, NumberField.mixedEmbedding.latticeBasis_apply]
    · rintro ⟨a, rfl⟩
      refine ⟨(RingOfIntegers.basis K).repr a, ?_⟩
      have ha := (RingOfIntegers.basis K).sum_repr a
      conv_rhs => rw [← ha]
      simp [map_sum, NumberField.mixedEmbedding.latticeBasis_apply]
  have hmem' : g ∈ Set.range (fun a : 𝓞 K => NumberField.mixedEmbedding K (a : K)) := by
    rw [← hrange]; exact hg
  obtain ⟨a, ha⟩ := hmem'
  dsimp only at ha
  refine ⟨-a, ?_, ?_⟩
  · show archToMixed K (x - algebraMap K (ArchPart K) ((-a : 𝓞 K) : K)) ∈
        ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K)
    have hcoe : ((-a : 𝓞 K) : K) = -(a : K) := by simp
    rw [hcoe, map_neg, map_sub, map_neg, sub_neg_eq_add, add_comm, archToMixed_algebraMap, ha]
    exact hmem
  · intro b hb
    have hb' : archToMixed K (x - algebraMap K (ArchPart K) (b : K)) ∈
        ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K) := hb
    rw [map_sub, archToMixed_algebraMap, sub_eq_neg_add] at hb'
    have hbg : -NumberField.mixedEmbedding K (b : K) ∈
        Submodule.span ℤ (Set.range (NumberField.mixedEmbedding.latticeBasis K)) := by
      have hne : -NumberField.mixedEmbedding K (b : K) =
          NumberField.mixedEmbedding K (((-b : 𝓞 K) : K)) := by simp
      rw [hne]
      exact (Set.ext_iff.mp hrange _).mpr ⟨-b, rfl⟩
    have heq := huniq ⟨-NumberField.mixedEmbedding K (b : K), hbg⟩ hb'
    have heq' : -NumberField.mixedEmbedding K (b : K) = NumberField.mixedEmbedding K (a : K) :=
      (congrArg Subtype.val heq).trans ha.symm
    have hneg : NumberField.mixedEmbedding K (((-b : 𝓞 K) : K)) = NumberField.mixedEmbedding K (a : K) := by
      simpa using heq'
    have hinj : Function.Injective (NumberField.mixedEmbedding K) := by
      have hnt : Nontrivial (({w : InfinitePlace K // w.IsReal} → ℝ) ×
          ({w : InfinitePlace K // w.IsComplex} → ℂ)) := by
        obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
        by_cases hw : w.IsReal
        · refine ⟨(fun _ => 0, fun _ => 0), (fun _ => 1, fun _ => 0), fun h => ?_⟩
          have h0 := congrArg (fun p => p.1 ⟨w, hw⟩) h
          norm_num at h0
        · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
          refine ⟨(fun _ => 0, fun _ => 0), (fun _ => 0, fun _ => 1), fun h => ?_⟩
          have h0 := congrArg (fun p => p.2 ⟨w, hc⟩) h
          norm_num at h0
      exact RingHom.injective (NumberField.mixedEmbedding K)
    have hk : ((-b : 𝓞 K) : K) = (a : K) := hinj hneg
    have hok : -b = a := Subtype.ext hk
    exact neg_eq_iff_eq_neg.mp hok

/-- Explicit fundamental domain of `K` in `Adele K`: `archFund K × ∏_w 𝒪_w`. -/
def adeleFund : Set (Adele K) :=
  {x : Adele K | Adele.archPart x ∈ archFund K ∧ Adele.FinIntegral x}

lemma adeleFund_isAddFundamentalDomain :
    IsAddFundamentalDomain (Adele.principal K) (adeleFund K) (Adele.dx K) := by
  have hm_arch : MeasurableSet {x : Adele K | Adele.archPart x ∈ archFund K} := by
    have hc : Continuous (Adele.archPart (K := K)) :=
      continuous_pi fun w => RestrictedProduct.continuous_eval (Place.inf w)
    exact (archFund_measurable K).preimage hc.measurable
  let S_inf : Finset (Place K) := Finset.univ.image Place.inf
  have hm_fin : MeasurableSet {x : Adele K | Adele.FinIntegral x} := by
    have heq : {x : Adele K | Adele.FinIntegral x} =
        RProd.slice (A := fun v : Place K => (v.subring : Set v.Completion)) S_inf := by
      ext x
      simp only [Set.mem_ofPred_eq, Adele.FinIntegral, RProd.slice, S_inf, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hx v hv
        cases v with
        | inf w => exact (hv ⟨w, rfl⟩).elim
        | fin w => exact (Place.mem_subring_fin w _).mpr (hx w)
      · intro hx w
        exact (Place.mem_subring_fin w _).mp (hx (.fin w) (by rintro ⟨u, hu⟩; cases hu))
    rw [heq]
    exact (Adele.projective K).slice S_inf
  refine IsAddFundamentalDomain.mk' (hm_arch.inter hm_fin).nullMeasurableSet fun x => ?_
  obtain ⟨a, ha⟩ := Adele.exists_finIntegral x
  obtain ⟨b, hb, hbuniq⟩ := archFund_unique K (Adele.archPart (x - algebraMap K (Adele K) a))
  refine ⟨-(Adele.principalEquiv K (a + (b : K))), ?_, ?_⟩
  · change -(algebraMap K (Adele K) (a + (b : K))) + x ∈ adeleFund K
    rw [add_comm, ← sub_eq_add_neg, map_add, ← sub_sub]
    refine ⟨?_, ha.sub (Adele.finIntegral_diag b)⟩
    simpa [map_sub] using hb
  · rintro g hg
    obtain ⟨_, c, rfl⟩ := g
    change algebraMap K (Adele K) c + x ∈ adeleFund K at hg
    have hdiff_fin : Adele.FinIntegral (algebraMap K (Adele K) (c + a)) := by
      have heq : algebraMap K (Adele K) (c + a) =
          (algebraMap K (Adele K) c + x) - (x - algebraMap K (Adele K) a) := by
        rw [map_add]; abel
      rw [heq]
      exact hg.2.sub ha
    have hval : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K (c + a) ≤ 1 := by
      intro v
      rw [← FinPlace.abv_le_one_iff]
      have hv := hdiff_fin v
      change ‖algebraMap K (Place.fin v).Completion (c + a)‖ ≤ 1 at hv
      rwa [Place.norm_algebraMap] at hv
    obtain ⟨d, hd_eq⟩ :=
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (c + a) hval
    have hd : (-d : 𝓞 K) = b := by
      apply hbuniq
      have hcomm (y : K) : Adele.archPart (algebraMap K (Adele K) y) = algebraMap K (ArchPart K) y :=
        Adele.archPart.commutes y
      have hcoe : ((-d : 𝓞 K) : K) = -(c + a) := by
        calc
          ((-d : 𝓞 K) : K) = -((d : 𝓞 K) : K) := by simp
          _ = -(c + a) := by rw [← hd_eq]
      have heq : Adele.archPart (x - algebraMap K (Adele K) a) -
          algebraMap K (ArchPart K) ((-d : 𝓞 K) : K) =
          Adele.archPart (algebraMap K (Adele K) c + x) := by
        rw [hcoe, map_neg, sub_neg_eq_add, map_sub, map_add, map_add, hcomm, hcomm]
        abel
      rw [heq]
      exact hg.1
    have hca : -(c + a) = (b : K) := by
      have h1 := congrArg (fun z : 𝓞 K => (z : K)) hd
      simpa [← hd_eq] using h1
    apply Subtype.ext
    change algebraMap K (Adele K) c = -(algebraMap K (Adele K) (a + (b : K)))
    rw [← map_neg]
    congr 1
    linear_combination -hca

end Covolume

end G2C1Beal55Split
