import Mathlib

noncomputable section
open Finset MeasureTheory Set Filter Topology
open scoped Classical
namespace MFreq

variable {M : Type} [TopologicalSpace M]

private theorem finiteImage {Y : Type} {R : M → Y} (hR : IsLocallyConstant R)
    {K : Set M} (hc : IsCompact K) : (R '' K).Finite := by
  have := isCompact_iff_compactSpace.mp hc
  have e : R '' K = Set.range (R ∘ (Subtype.val : K → M)) := by ext; simp
  rw [e]
  exact (hR.comp_continuous continuous_subtype_val).range_finite

theorem finite_eval {R : M → LocallyConstant M ℂ} (hR : IsLocallyConstant R)
    {K : Set M} (hc : IsCompact K) :
    ∃ V : Submodule ℂ (K → ℂ), Module.Finite ℂ V ∧
      ∀ W : LocallyConstant M ℂ →ₗ[ℂ] ℂ, (fun x : K => W (R x.val)) ∈ V := by
  let E := (finiteImage hR hc).toFinset
  let f : LocallyConstant M ℂ → K → ℂ := fun y x => if R x.val = y then 1 else 0
  exact ⟨Submodule.span ℂ (f '' (E : Set _)), Module.Finite.span_of_finite ℂ
      (E.finite_toSet.image f), fun W => by
    have he : (fun x : K => W (R x.val)) = ∑ i ∈ E, W i • f i := by
      funext x
      have hm : R x.val ∈ E := by unfold E; rw [Set.Finite.mem_toFinset]; exact ⟨_, x.property, rfl⟩
      simp [f, hm]
    rw [he]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem f hi))⟩

variable [MeasurableSpace M] [OpensMeasurableSpace M] [T2Space M]

theorem expand (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (R : M → LocallyConstant M ℂ) (hR : IsLocallyConstant R)
    (hcomp : ∀ x, HasCompactSupport (R x : M → ℂ))
    (f : LocallyConstant M ℂ) (hf : HasCompactSupport (f : M → ℂ)) :
    ∃ g : LocallyConstant M ℂ, HasCompactSupport (g : M → ℂ) ∧ ∀ W : LocallyConstant M ℂ →ₗ[ℂ] ℂ,
      W g = ∫ x, f x * W (R x) ∂μ := by
  let E := (finiteImage hR (show IsCompact (tsupport (f : M → ℂ)) from hf)).toFinset
  let F : LocallyConstant M ℂ → M → ℂ := fun i x => if R x = i then f x else 0
  have hF (i) : Integrable (F i) μ := by
    have h : IsLocallyConstant (F i) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hR x,
        (IsLocallyConstant.iff_eventually_eq _).mp f.isLocallyConstant x] with y e a
      change f y = f x at a
      simp only [F,e,a]
    apply h.continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (show IsCompact (tsupport (f : M → ℂ)) from hf)
    intro x hx
    have hz : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [F,hz]
  have hc (s : Finset (LocallyConstant M ℂ)) (hs : s ⊆ E) :
      HasCompactSupport ((∑ i ∈ s, (∫ x, F i x ∂μ) • i : LocallyConstant M ℂ) : M → ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact HasCompactSupport.zero
    | @insert a s ha ih =>
      rw [sum_insert ha, LocallyConstant.coe_add]
      apply HasCompactSupport.add _ (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))
      have hm := hs (mem_insert_self a s)
      unfold E at hm
      rw [Set.Finite.mem_toFinset] at hm
      obtain ⟨x, _, rfl⟩ := hm
      exact HasCompactSupport.smul_left (f := fun _ : M => ∫ y, F (R x) y ∂μ) (hcomp x)
  refine ⟨∑ i ∈ E, (∫ x, F i x ∂μ) • i, hc E (Finset.Subset.refl _), fun W => ?_⟩
  rw [map_sum]
  have e : (fun x => f x * W (R x)) = fun x => ∑ i ∈ E, F i x * W i := by
    funext x
    by_cases h : f x = 0
    · simp [F,h]
    have hm : R x ∈ E := by unfold E; rw [Set.Finite.mem_toFinset]; exact ⟨x, subset_tsupport (f : M → ℂ) h, rfl⟩
    simp [F,ite_mul,hm]
  rw [e, integral_finsetSum E (fun i _ => (hF i).mul_const (W i))]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,integral_mul_const]

end MFreq
