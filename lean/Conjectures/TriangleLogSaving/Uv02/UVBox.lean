import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVCover
import Conjectures.TriangleLogSaving.Uv02.UVFold
import Conjectures.TriangleLogSaving.Uv02.UVMeasure
import Conjectures.TriangleLogSaving.Uv02.UVPoint

open Finset
open ArithmeticFunction Filter Finset
open scoped Topology

noncomputable section
namespace UVBox
open MeasureTheory Filter UVMeasure UVPoint UVCover UVFold
open scoped Topology ENNReal

private theorem positive {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    0 < (M : ℝ) ∧ 0 < Q θ M := by
  unfold Q
  constructor <;> positivity

lemma raw_finite {M Q : ℝ} (hM : 0 < M) (hQ : 0 < Q)
    {B : Set D} (hb : B ∈ boxes) : raw M Q B ≠ ⊤ := by
  obtain ⟨l,u,a,b,c,d,e,f,hl,_,ha,_,_,_,rfl⟩ := hb
  rw [raw_rect hM (S := centers M Q l u a b e f) (fun _ => mem_centers hM hQ hl ha)]
  finiteness

lemma μ_finite {B : Set D} (hb : B ∈ boxes) (θ : ℝ) (M : ℕ) :
    μ M (Q θ M) B ≠ ⊤ := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp [μ, A]
  obtain ⟨hp,hq⟩ := positive hM θ
  rw [μ, smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (raw_finite hp hq hb)

theorem box_limit {θ : ℝ} (ht : 0 < θ) (hu : θ < 1/4)
    {B : Set D} (hb : B ∈ boxes) :
    Tendsto (fun M : ℕ => (μ M (Q θ M)).real B) atTop (𝓝 (volume.real B)) := by
  obtain ⟨l,u,a,b,c,d,e,f,hl,hlu,ha,hab,hcd,hef,rfl⟩ := hb
  have h := (tendsto_centers ht hu hl hlu ha hab hef).mul_const
    ((Real.pi^2 / (12 * Real.sqrt 2)) * (d-c))
  rw [volume_rect hlu hab hcd hef]
  have hπ := Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [show 12 * Real.sqrt 2 / Real.pi^2 * ((u-l)*(b-a)*(f-e)) *
      (Real.pi^2 / (12 * Real.sqrt 2) * (d-c)) =
      (u-l)*((b-a)*((d-c)*(f-e))) by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  obtain ⟨hp,hq⟩ := positive hM θ
  exact (μ_rect hp hq hcd (S := centers M (Q θ M) l u a b e f)
    (fun _ => mem_centers hp hq hl ha)).symm


/-- Folding the observation preimages introduces no multiplicity on a bounded
union for large sample size. Its normalized measure tends to ordinary volume. -/
theorem union_limit {θ : ℝ} (ht : 0 < θ) (hu : θ < 1/4)
    (t : Finset (Set D)) (hts : ∀ s ∈ t, s ∈ boxes) :
    Tendsto (fun M : ℕ => A M (Q θ M) * volume.real (sample M (Q θ M) (⋃ s ∈ t, s)))
      atTop (𝓝 (volume.real (⋃ s ∈ t, s))) ∧
    ∀ᶠ M : ℕ in atTop, volume (sample M (Q θ M) (⋃ s ∈ t, s)) ≠ ⊤ := by
  have hm : MeasurableSet (⋃ s ∈ t, s) :=
    MeasurableSet.biUnion t.countable_toSet fun s hs => measurableSet_box (hts s hs)
  have hc : IsCompact (closure (⋃ s ∈ t, s)) := by
    have hk : IsCompact (⋃ s ∈ t, closure s) :=
      t.isCompact_biUnion fun s hs => isCompact_closure_box (hts s hs)
    refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
    exact Set.iUnion₂_mono fun s _ => subset_closure
  have hp := projection ht hm hc
  constructor
  · have hl := isPiSystem_boxes.tendsto_measureReal_biUnion
      (μ := fun n : ℕ => μ n (Q θ n)) (ν := volume) (l := atTop) hts
      (fun _ hb => measurableSet_box hb) (fun _ hb => box_limit ht hu hb)
      (fun _ hb => volume_box_ne_top hb) (fun _ hb => μ_finite hb θ)
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hp] with M hM hproj
    obtain ⟨hm',hq⟩ := positive hM θ
    rw [μ_real hm' hq, measureReal_def, measureReal_def, hproj]
  · filter_upwards [eventually_gt_atTop 0, hp] with M hM hproj
    obtain ⟨hm',hq⟩ := positive hM θ
    rw [hproj]
    exact (measure_biUnion_lt_top t.finite_toSet
      (fun s hs => lt_top_iff_ne_top.mpr (raw_finite hm' hq (hts s hs)))).ne
end UVBox
end
