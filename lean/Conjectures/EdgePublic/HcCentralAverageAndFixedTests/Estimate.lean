import Mathlib

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace Avg

theorem estimate {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : Set E) (w : E → ℝ) (hw : IsLocallyConstant w)
    (I : Type) (probe : I → E → ℂ)
    (h : ∀ i, IsLocallyConstant (probe i) ∧ HasCompactSupport (probe i)) (D : Finset I) :
    ∃ (K : Set E) (B : ℝ), IsCompact K ∧ 0 ≤ B ∧
      (∀ i ∈ D, tsupport (probe i) ⊆ K) ∧
      ∀ (S : Set E), MeasurableSet S →
        (∑ i ∈ D, ‖∫ x, probe i x * U.indicator (fun y =>
          S.indicator (fun _ => (1:ℂ)) y/(w y:ℂ)) x ∂μ‖) ≤ B * (μ (K ∩ S)).toReal := by
  let K := ⋃ i ∈ (D : Set I), tsupport (probe i)
  have hK : IsCompact K :=
    D.finite_toSet.isCompact_biUnion fun i _ => (h i).2
  have hsub (i : I) (hi : i ∈ D) : tsupport (probe i) ⊆ K :=
    Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset hi (Set.Subset.rfl))
  have bdd (i : I) : ∃ C : ℝ, ∀ x ∈ K, ‖probe i x * (w x:ℂ)⁻¹‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      ((h i).1.continuous.mul (hw.comp (fun r : ℝ => (r : ℂ)⁻¹)).continuous).continuousOn
  choose b hb using bdd
  refine ⟨K,∑ i ∈ D, |b i|,hK,Finset.sum_nonneg fun _ _ => abs_nonneg _,hsub,?_⟩
  intro S hS
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  let g := fun x => probe i x * U.indicator (fun y => S.indicator (fun _ => (1:ℂ)) y/(w y:ℂ)) x
  have hzero : ∀ x ∉ K ∩ S, g x = 0 := by
    intro x hx
    by_cases hs : x ∈ S
    · have hn : probe i x = 0 := by
        by_contra hh
        exact hx ⟨hsub i hi (subset_tsupport _ hh), hs⟩
      simp [g,hn]
    · by_cases hu : x ∈ U <;> simp [g,hu,hs]
  have ht : μ (K ∩ S) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK.measure_lt_top
  change ‖∫ x, g x ∂μ‖ ≤ |b i| * (μ (K ∩ S)).toReal
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply norm_setIntegral_le_of_norm_le_const ht
  rintro x ⟨hk,hs⟩
  by_cases hu : x ∈ U
  · simpa [g,hu,hs] using (hb i x hk).trans (le_abs_self (b i))
  · simp [g,hu]

end Avg
