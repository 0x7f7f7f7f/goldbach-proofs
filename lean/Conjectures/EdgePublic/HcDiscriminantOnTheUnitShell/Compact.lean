import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace UnitDisc
open Filter Topology

theorem uniform {X Z K : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [NormedField K] (x:X) (s:Set Z) (hs:IsCompact s)
    (f:X → Z → K) (hf:∀ z ∈ s, ContinuousAt (fun p:X × Z => f p.1 p.2) (x,z))
    (ε:ℝ) (he:0<ε) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ s, ‖f y z - f x z‖ < ε := by
  let U := {p:X × Z | ‖f p.1 p.2 - f x p.2‖ < ε}
  have sub : ({x} : Set X) ×ˢ s ⊆ interior U := by
    rintro ⟨y,z⟩ ⟨(rfl : y = x),hz⟩
    apply mem_interior_iff_mem_nhds.mpr
    have pr : ContinuousAt (fun p:X × Z => (y,p.2)) (y,z) := by fun_prop
    have h2 : ContinuousAt (fun p:X × Z => f y p.2) (y,z) :=
      ContinuousAt.comp (x := (y,z)) (f := fun p:X × Z => (y,p.2)) (hf z hz) pr
    exact ((hf z hz).sub h2).norm.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨u,v,hu,_,xu,sv,h⟩ := generalized_tube_lemma isCompact_singleton hs isOpen_interior sub
  filter_upwards [hu.mem_nhds (xu rfl)] with y hy z hz
  exact (interior_subset (h (show (y,z) ∈ u ×ˢ v from ⟨hy,sv hz⟩)) : (y,z) ∈ U)

theorem same {K:Type} [NormedField K] [IsUltrametricDist K] {x y:K}
    (h:‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h' : ‖x + -y‖ < max ‖x‖ ‖-y‖ := by
    rw [norm_neg, ← sub_eq_add_neg]
    exact lt_of_lt_of_le h (le_max_right _ _)
  simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max h'

theorem compact {K Z:Type} [NormedField K] [IsUltrametricDist K] [TopologicalSpace Z]
    (s:Set Z) (hs:IsCompact s) (l:Z → K) (hl:Continuous l)
    (hn:∀ z ∈ s, l z ≠ 0) (g:ℝ → ℝ) :
    let δ := fun z => g ‖l z‖
    (∃ c : ℝ, 0<c ∧ ∀ z ∈ s, c ≤ ‖l z‖) ∧
    (∀ z ∈ s, ∃ V, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V ∩ s, δ w=δ z) ∧
    Set.Finite (δ '' s) ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ s, |δ z| ≤ B) := by
  intro δ
  let U : Z → Set Z := fun z => {w | δ w = δ z}
  have hnU (z) (hz:z ∈ s) : U z ∈ 𝓝 z := by
    filter_upwards [hl.continuousAt (Metric.ball_mem_nhds (l z) (norm_pos_iff.mpr (hn z hz)))] with w hw
    change dist (l w) (l z) < _ at hw
    rw [dist_eq_norm] at hw
    exact congrArg g (same hw)
  obtain ⟨t,_,ht⟩ := hs.elim_nhds_subcover U hnU
  have fin : Set.Finite (δ '' s) := by
    apply (t.finite_toSet.image δ).subset
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hzw⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact ⟨w,hw,(show δ z = δ w from hzw).symm⟩
  refine ⟨?_,?_,fin,?_⟩
  · rcases s.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn h hl.norm.continuousOn
    exact ⟨_,norm_pos_iff.mpr (hn z hz),fun w hw => hmin hw⟩
  · intro z hz
    exact ⟨interior (U z),isOpen_interior,mem_interior_iff_mem_nhds.mpr (hnU z hz),
      fun _ hw => interior_subset hw.1⟩
  · obtain ⟨B,hB⟩ := (fin.image (fun t => |t|)).bddAbove
    exact ⟨max 0 B,le_max_left ..,fun z hz =>
      le_max_of_le_right (hB (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hz)))⟩
end UnitDisc
