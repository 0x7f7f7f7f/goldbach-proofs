import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVCover
import Conjectures.TriangleLogSaving.Uv02.UVLayer
import Conjectures.TriangleLogSaving.Uv02.UVPoint

namespace UVSqueeze

open UVPoint MeasureTheory Filter
open scoped Topology ENNReal

/-!
For the lower bound a compact buffer lies inside the strict profile.
For the upper bound removing the open negative region from the compact
witness set leaves exactly the part that needs a small outer cover.
-/

private theorem scale_nonneg (θ : ℝ) (M : ℕ) : 0 ≤ A M (Q θ M) := by
  have hQ : 0 ≤ Q θ M := Real.rpow_nonneg (Nat.cast_nonneg M) _
  unfold A
  positivity

private theorem sample_subset {M R : ℝ} {B L : Set D} (h : B ⊆ L) :
    sample M R B ⊆ sample M R L := by
  rintro w ⟨j, hj, hP⟩
  exact ⟨j, hj, h hP⟩

/-- Shrink to strictly positive scores with a compact buffer for the sign test. -/
private theorem inner_boxes {U : Set D} (ho : IsOpen U) (hd : U ⊆ UVLayer.dom)
    (hf : volume U ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) (hu : r < volume.real U) :
    ∃ t : Finset (Set D), (∀ s ∈ t, s ∈ boxes) ∧ r < volume.real (⋃ s ∈ t, s) ∧
      ∃ L : Set D, IsCompact L ∧ (⋃ s ∈ t, s) ⊆ L ∧ L ⊆ U := by
  obtain ⟨K, hKU, hK, hKvol⟩ :=
    ho.exists_lt_isCompact ((ENNReal.ofReal_lt_iff_lt_toReal hr hf).mpr hu)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK ho hKU
  obtain ⟨t, ht, hKt, htL⟩ := UVCover.cover hK (hKU.trans hd)
    (subset_interior_iff_mem_nhdsSet.mp hKL)
  refine ⟨t, ht, ?_, L, hL, htL, hLU⟩
  exact (ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top_of_subset htL
    (hL.measure_ne_top (μ := volume)))).mp
      (hKvol.trans_le (measure_mono (hKt.trans interior_subset)))

/-- Enclose the nonnegative part of K. Outside the interior of the boxes
the score is strictly negative on a compact set. -/
private theorem outer_boxes {a b : ℝ} {k : ℝ × ℝ → ℝ} (hk : Continuous k)
    {K : Set D} (hK : IsCompact K) (hd : K ⊆ UVLayer.dom)
    (hf : volume {p | p ∈ UVLayer.dom ∧ 0 ≤ UVLayer.score a b k p} ≠ ⊤)
    {r : ℝ} (hv : volume.real {p | p ∈ UVLayer.dom ∧ 0 ≤ UVLayer.score a b k p} < r) :
    ∃ t : Finset (Set D), (∀ s ∈ t, s ∈ boxes) ∧ volume.real (⋃ s ∈ t, s) < r ∧
      ∀ p ∈ K \ interior (⋃ s ∈ t, s), UVLayer.score a b k p < 0 := by
  let N := {p | p ∈ UVLayer.dom ∧ UVLayer.score a b k p < 0}
  have hc : IsCompact (K \ N) := hK.diff (UVLayer.isOpen_negative a b hk)
  have hsub : K \ N ⊆ {p | p ∈ UVLayer.dom ∧ 0 ≤ UVLayer.score a b k p} := by
    intro p hp
    exact ⟨hd hp.1, le_of_not_gt fun hn => hp.2 ⟨hd hp.1, hn⟩⟩
  have hsize : volume (K \ N) < ENNReal.ofReal r :=
    (measure_mono hsub).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt hf).mpr hv)
  obtain ⟨W, hKW, hW, hvol⟩ := hc.exists_isOpen_lt_of_lt _ hsize
  obtain ⟨t, ht, hcov, htW⟩ :=
    UVCover.cover hc (fun _ hp => hd hp.1) (hW.mem_nhdsSet.mpr hKW)
  refine ⟨t, ht, ENNReal.toReal_lt_of_lt_ofReal ((measure_mono htW).trans_lt hvol), ?_⟩
  intro p hp
  exact lt_of_not_ge fun hn => hp.2 (hcov ⟨hp.1, fun h => h.2.not_ge hn⟩)

/-- A sampled event point with a witness in K has its witness inside B,
provided the event excludes all witnesses in the compact remainder. -/
private theorem event_bound {M R : ℝ} {E : Set ℝ} {K B : Set D}
    (hK : IsCompact K) (hE : volume E ≠ ⊤) (hB : volume (sample M R B) ≠ ⊤)
    (hdis : Disjoint (sample M R (K \ interior B)) E) :
    volume.real E ≤ volume.real (sample M R B) + volume.real (E \ sample M R K) := by
  have hsub : E ∩ sample M R K ⊆ sample M R B := by
    rintro w ⟨hw, j, hj, hp⟩
    have h : P M R j w ∈ interior B := by
      by_contra hn
      exact Set.disjoint_left.mp hdis ⟨j, hj, hp, hn⟩ hw
    exact ⟨j, hj, interior_subset h⟩
  rw [← measureReal_inter_add_sdiff (measurableSet_sample hK.measurableSet) hE]
  exact add_le_add (measureReal_mono hsub hB) le_rfl

/-- Transfer finite-union convergence to the normalized event using only
compact sign comparisons and a small normalized tail. -/
theorem event_limit {θ a b : ℝ} {k : ℝ × ℝ → ℝ} {E : ℕ → Set ℝ}
    (ha : 0 < a) (hab : a < b) (hk : Continuous k)
    (hn : ∀ y, 0 ≤ k y) (hi : Integrable (fun y => k y ^ 6))
    (hbox : ∀ t : Finset (Set D), (∀ s ∈ t, s ∈ boxes) →
      Tendsto (fun M : ℕ => A M (Q θ M) * volume.real (sample M (Q θ M) (⋃ s ∈ t, s)))
        atTop (𝓝 (volume.real (⋃ s ∈ t, s))) ∧
      ∀ᶠ M : ℕ in atTop, volume (sample M (Q θ M) (⋃ s ∈ t, s)) ≠ ⊤)
    (hpos : ∀ K : Set D, IsCompact K → K ⊆ UVLayer.dom →
      (∀ p ∈ K, 0 < UVLayer.score a b k p) →
      ∀ᶠ M : ℕ in atTop, sample M (Q θ M) K ⊆ E M)
    (hneg : ∀ K : Set D, IsCompact K → K ⊆ UVLayer.dom →
      (∀ p ∈ K, UVLayer.score a b k p < 0) →
      ∀ᶠ M : ℕ in atTop, Disjoint (sample M (Q θ M) K) (E M))
    (hfin : ∀ M, volume (E M) ≠ ⊤)
    (htail : ∀ δ : ℝ, 0 < δ → ∃ K : Set D, IsCompact K ∧ K ⊆ UVLayer.dom ∧
      ∀ᶠ M : ℕ in atTop, A M (Q θ M) * volume.real (E M \ sample M (Q θ M) K) < δ) :
    Tendsto (fun M : ℕ => A M (Q θ M) * volume.real (E M))
      atTop (𝓝 ((b-a) * (∫ y, k y ^ 6) / 3)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    by_cases hr0 : 0 ≤ r
    · obtain ⟨hf, hvol⟩ := UVLayer.strict_volume ha hab hk hn hi
      obtain ⟨t, ht, hrt, L, hL, htL, hLU⟩ := inner_boxes (UVLayer.isOpen_strict a b hk)
        (fun _ hp => hp.1) hf hr0 (hr.trans_eq hvol.symm)
      have hgood := hpos L hL (fun _ hp => (hLU hp).1) (fun _ hp => (hLU hp).2)
      filter_upwards [hgood, (tendsto_order.mp (hbox t ht).1).1 r hrt] with M hg hl
      exact hl.trans_le (mul_le_mul_of_nonneg_left
        (measureReal_mono ((sample_subset htL).trans hg) (hfin M)) (scale_nonneg θ M))
    · exact Eventually.of_forall fun M =>
        (lt_of_not_ge hr0).trans_le (mul_nonneg (scale_nonneg θ M) measureReal_nonneg)
  · intro r hr
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    obtain ⟨K, hK, hd, hsmall⟩ := htail (r-s) (sub_pos.mpr hsr)
    obtain ⟨hf, hvol⟩ := UVLayer.inclusive_volume ha hab hk hn hi
    obtain ⟨t, ht, hts, hneg'⟩ := outer_boxes hk hK hd hf (hvol.trans_lt hs)
    have hbad := hneg _ (hK.diff isOpen_interior) (fun _ hp => hd hp.1) hneg'
    obtain ⟨hlim, hfinite⟩ := hbox t ht
    filter_upwards [hsmall, hbad, hfinite, (tendsto_order.mp hlim).2 s hts]
      with M htailM hdis hfm hlt
    have h := mul_le_mul_of_nonneg_left (event_bound hK (hfin M) hfm hdis) (scale_nonneg θ M)
    rw [mul_add] at h
    exact h.trans_lt ((add_lt_add hlt htailM).trans_eq (by ring))

end UVSqueeze
