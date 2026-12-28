import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Deep
open MeasureTheory MeasureTheory.Measure

private theorem compact_unique {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
    (μ ν : Measure H) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    [IsMulLeftInvariant ν] (h : ν Set.univ = 1) : ν = μ := by
  have : IsProbabilityMeasure ν := ⟨h⟩
  have e := isMulInvariant_eq_smul_of_compactSpace ν μ
  have he := congrArg (fun m : Measure H => m Set.univ) e
  simp only [smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at he
  rw [e, ENNReal.coe_eq_one.mp he.symm, one_smul]

private theorem compact_inv {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
    (μ : Measure H) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ.map (fun h => h⁻¹) = μ := by
  have : IsMulRightInvariant μ := by
    constructor
    intro a
    apply compact_unique μ
    rw [map_apply (measurable_mul_const a) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  change μ.inv = μ
  apply compact_unique μ
  rw [Measure.inv_def, map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]

private theorem push_sub {G : Type} [Group G] [MeasurableSpace G] {H K : Subgroup G}
    {μ : Measure H} {ν : Measure K} {f : G → G} {u : H → K}
    (hf : Measurable f) (hu : Measurable u)
    (comm : ∀ x : H, f x = (u x : G)) (he : μ.map u = ν) :
    (μ.map (Subtype.val : H → G)).map f = ν.map (Subtype.val : K → G) := by
  rw [← he, map_map hf measurable_subtype_coe, map_map measurable_subtype_coe hu]
  exact congrArg (fun v : H → G => μ.map v) (funext comm)

private theorem push_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {H K : Subgroup G} [CompactSpace K]
    (μ : Measure H) (ν : Measure K) [IsHaarMeasure μ] [IsHaarMeasure ν]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : G) (h : ∀ g, g ∈ H ↔ a * g * a⁻¹ ∈ K) :
    (μ.map (Subtype.val : H → G)).map (fun g => a*g*a⁻¹) =
      ν.map (Subtype.val : K → G) := by
  let u : H →* K :=
    ((MulAut.conj a).toMonoidHom.comp H.subtype).codRestrict K
      (fun x => (h x).mp x.property)
  have hc : Continuous u := by
    exact (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk
      (fun x : H => (h x).mp x.property)
  have hs : Function.Surjective u := by
    intro y
    have he : a * (a⁻¹ * y.val * a) * a⁻¹ = y.val := by group
    refine ⟨⟨a⁻¹ * y.val * a, (h _).mpr (he.symm ▸ y.property)⟩, Subtype.ext he⟩
  exact push_sub (by fun_prop) hc.measurable (fun _ => rfl)
    (MonoidHom.measurePreserving (μ := μ) (ν := ν) hc hs
      (measure_univ.trans measure_univ.symm)).map_eq

theorem average : ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (N I : Subgroup G) [MulAction N X] (C : Set X) (J : X → Subgroup G),
    (∀ x, IsOpen (J x:Set G) ∧ IsCompact (J x:Set G)) →
      (∀ a : N, ∀ x g, g ∈ J x ↔ a.val*g*a.val⁻¹ ∈ J (a • x)) →
      (∀ a ∈ I, ∀ x ∈ C, ∀ g, g ∈ J x ↔ a*g*a⁻¹ ∈ J x) →
      ∃ avg : X → MeasureTheory.Measure G,
        (∀ x, MeasureTheory.IsProbabilityMeasure (avg x) ∧
          avg x (J x:Set G)ᶜ=0 ∧
          (∀ a ∈ J x, (avg x).map (fun g => a*g)=avg x) ∧
          (avg x).map (fun g => g⁻¹)=avg x) ∧
        (∀ a : N, ∀ x, (avg x).map (fun g => a.val*g*a.val⁻¹)=avg (a • x)) ∧
        ∀ a ∈ I, ∀ x ∈ C, (avg x).map (fun g => a*g*a⁻¹)=avg x := by
  intro G X _ _ _ _ _ _ N I _ C J hJ hN hI
  have hc (x : X) : CompactSpace (J x) := isCompact_iff_compactSpace.mp (hJ x).2
  let K (x : X) : TopologicalSpace.PositiveCompacts (J x) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ (x : X) := haarMeasure (K x)
  have hp (x : X) : IsProbabilityMeasure (μ x) := ⟨haarMeasure_self (K₀ := K x)⟩
  refine ⟨fun x => (μ x).map (Subtype.val : J x → G), ?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
    · rw [map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · rw [map_apply measurable_subtype_coe (hJ x).1.measurableSet.compl]
      have he : (Subtype.val : J x → G) ⁻¹' (J x : Set G)ᶜ = ∅ :=
        Set.eq_empty_of_forall_notMem (fun y h => h y.property)
      rw [he, measure_empty]
    · intro a ha
      exact push_sub (measurable_const_mul a) (measurable_const_mul (⟨a, ha⟩ : J x))
        (fun _ => rfl) (map_mul_left_eq_self (μ x) _)
    · exact push_sub measurable_inv measurable_inv (fun _ => rfl) (compact_inv (μ x))
  · intro a x
    exact push_conj (μ x) (μ (a • x)) a.val (hN a x)
  · intro a ha x hx
    exact push_conj (μ x) (μ x) a (hI a ha x hx)

end Deep
