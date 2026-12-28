import Mathlib

noncomputable section
open Finset
open scoped Classical
open MeasureTheory
namespace Avg

theorem weight : ∀ (E Z G : Type) [NormedAddCommGroup E] [NormedAddCommGroup Z]
      [ProperSpace E] [ProperSpace Z] [IsUltrametricDist Z] [SecondCountableTopology E] [SecondCountableTopology Z]
      [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [BorelSpace Z]
      [Group G] [DistribMulAction G E] [ContinuousConstSMul G E]
      (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
      (ν : MeasureTheory.Measure Z) [ν.IsAddHaarMeasure]
      (ι : Z →+ E) (U A : Set E) (_s : ℕ → E ≃ₜ E) (_t : ℕ → Z ≃ₜ Z)
      (q : ℝ) (_z _N : ℕ),
    let V := {x : E | ∃ a : Z, x-ι a ∈ U}
    let _test := fun f : E → ℂ => IsLocallyConstant f ∧ HasCompactSupport f
    let w := fun x : E => ∫ a, U.indicator (fun _ => (1:ℝ)) (x-ι a) ∂ν
    1 < q → Continuous ι → IsClopen U → IsClopen A → A ⊆ V →
    (∀ g : G, MeasureTheory.MeasurePreserving (fun x : E => g • x) μ μ ∧
      (∀ a, g • ι a=ι a) ∧ (∀ x, x ∈ U ↔ g • x ∈ U)) →
    (∃ K ⊆ V, IsCompact K ∧ ∀ x ∈ V, ∃ (g : G) (a : Z), g • x+ι a ∈ K) →
    (∀ K : Set E, IsCompact K → ∃ B : Set Z, IsCompact B ∧ IsOpen B ∧
      ∀ x ∈ K, ∀ a, x-ι a ∈ U → a ∈ B) →
    IsLocallyConstant w ∧ (∀ g : G, ∀ x a, w (g • x+ι a)=w x) ∧
    (∃ c C : ℝ, 0<c ∧ ∀ x ∈ V, c ≤ w x ∧ w x ≤ C) := by
  intro E Z G _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ ι U A s t q z N
    V test w _ hi hU _ _ hG hK hB
  let F := fun x : E => (fun a : Z => x - ι a) ⁻¹' U
  have ho (x : E) : IsOpen (F x) := hU.isOpen.preimage (continuous_const.sub hi)
  have hw (x : E) : w x = ν.real (F x) := by
    change (∫ a, U.indicator (fun _ => (1 : ℝ)) (x - ι a) ∂ν) = _
    rw [← integral_indicator_one (μ := ν) (ho x).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : a ∈ F x
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (show x - ι a ∈ U from ha)]
      rfl
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (show x - ι a ∉ U from ha)]
  have hl : IsLocallyConstant w := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    obtain ⟨D, hD, hd⟩ := exists_compact_mem_nhds x
    obtain ⟨B, hb, _, hs⟩ := hB D hD
    let M := (fun p : E × Z => p.1 - ι p.2) ⁻¹' U
    let R := (fun p : E × Z => x - ι p.2) ⁻¹' U
    have hm : IsClopen M := hU.preimage (continuous_fst.sub (hi.comp continuous_snd))
    have hr : IsClopen R := hU.preimage (continuous_const.sub (hi.comp continuous_snd))
    have sub : ({x} : Set E) ×ˢ B ⊆ (M ∩ R) ∪ (Mᶜ ∩ Rᶜ) := by
      rintro ⟨y,a⟩ ⟨hy,_⟩
      change y = x at hy
      subst y
      by_cases h : x - ι a ∈ U
      · exact Or.inl ⟨h,h⟩
      · exact Or.inr ⟨h,h⟩
    obtain ⟨u,v,hu,_,hxu,hbv,ht⟩ := generalized_tube_lemma isCompact_singleton hb
      ((hm.isOpen.inter hr.isOpen).union (hm.isClosed.isOpen_compl.inter hr.isClosed.isOpen_compl)) sub
    filter_upwards [hd, hu.mem_nhds (hxu (Set.mem_singleton x))] with y hyd hy
    rw [hw, hw]
    congr 1
    ext a
    by_cases ha : a ∈ B
    · rcases ht (show (y,a) ∈ u ×ˢ v from ⟨hy,hbv ha⟩) with h | h
      · exact iff_of_true h.1 h.2
      · exact iff_of_false h.1 h.2
    · exact iff_of_false (fun h => ha (hs y hyd a h))
        (fun h => ha (hs x (mem_of_mem_nhds hd) a h))
  have hg (g : G) (x : E) (a : Z) : w (g • x + ι a) = w x := by
    unfold w
    refine Eq.trans ?_ (integral_sub_right_eq_self (μ := ν)
      (fun b => U.indicator (fun _ => (1 : ℝ)) (x - ι b)) a)
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    have he : g • x + ι a - ι b = g • (x - ι (b - a)) := by
      rw [smul_sub, (hG g).2.1, map_sub]
      abel
    rw [he]
    simp only [Set.indicator, ← (hG g).2.2]
  refine ⟨hl,hg,?_⟩
  have pos (x : E) (hx : x ∈ V) : 0 < w x := by
    obtain ⟨B,hb,_,hs⟩ := hB {x} isCompact_singleton
    have hsub : F x ⊆ B := fun a ha => hs x (Set.mem_singleton x) a ha
    rw [hw, measureReal_def]
    exact ENNReal.toReal_pos ((ho x).measure_pos ν hx).ne'
      (lt_of_le_of_lt (measure_mono hsub) hb.measure_lt_top).ne
  obtain ⟨K,hkv,hk,hrep⟩ := hK
  by_cases hne : K.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn hne hl.continuous.continuousOn
    obtain ⟨v,_,hmax⟩ := hk.exists_isMaxOn hne hl.continuous.continuousOn
    refine ⟨w u,w v,pos u (hkv hu),?_⟩
    intro x hx
    obtain ⟨g,a,ha⟩ := hrep x hx
    rw [← hg g x a]
    exact ⟨hmin ha,hmax ha⟩
  · refine ⟨1,1,one_pos,?_⟩
    intro x hx
    obtain ⟨g,a,ha⟩ := hrep x hx
    exact (hne ⟨_,ha⟩).elim

end Avg
