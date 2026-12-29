import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVLayer
import Conjectures.TriangleLogSaving.Uv02.UVPoint

namespace UVCover

open UVPoint MeasureTheory
open scoped Topology

/-- A nonempty intersection still has strictly ordered endpoints in every coordinate. -/
theorem isPiSystem_boxes : IsPiSystem boxes := by
  intro B hB C hC hne
  rcases hB with ⟨l, u, a, b, c, d, e, f, hl, _, ha, _, _, _, rfl⟩
  rcases hC with ⟨l', u', a', b', c', d', e', f', _, _, _, _, _, _, rfl⟩
  simp only [rect, Set.prod_inter_prod, Set.Ico_inter_Ico] at hne ⊢
  obtain ⟨p, hp⟩ := hne
  exact ⟨l ⊔ l', u ⊓ u', a ⊔ a', b ⊓ b', c ⊔ c', d ⊓ d', e ⊔ e', f ⊓ f',
    hl.trans_le le_sup_left, hp.1.1.trans_lt hp.1.2,
    ha.trans_le le_sup_left, hp.2.1.1.trans_lt hp.2.1.2,
    hp.2.2.1.1.trans_lt hp.2.2.1.2, hp.2.2.2.1.trans_lt hp.2.2.2.2, rfl⟩

theorem measurableSet_box {B : Set D} (hB : B ∈ boxes) : MeasurableSet B := by
  rcases hB with ⟨l, u, a, b, c, d, e, f, _, _, _, _, _, _, rfl⟩
  exact measurableSet_Ico.prod (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico))

theorem isCompact_closure_box {B : Set D} (hB : B ∈ boxes) : IsCompact (closure B) := by
  rcases hB with ⟨l, u, a, b, c, d, e, f, _, hlu, _, hab, hcd, hef, rfl⟩
  simp only [rect, closure_prod_eq, closure_Ico hlu.ne, closure_Ico hab.ne,
    closure_Ico hcd.ne, closure_Ico hef.ne]
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem closure_box_subset_dom {B : Set D} (hB : B ∈ boxes) : closure B ⊆ UVLayer.dom := by
  rcases hB with ⟨l, u, a, b, c, d, e, f, hl, hlu, ha, hab, _, _, rfl⟩
  simp only [rect, closure_prod_eq, closure_Ico hlu.ne, closure_Ico hab.ne]
  intro p hp
  exact ⟨hl.trans_le hp.1.1, ha.trans_le hp.2.1.1⟩

theorem volume_box_ne_top {B : Set D} (hB : B ∈ boxes) : volume B ≠ ⊤ :=
  ne_of_lt ((measure_mono (subset_closure : B ⊆ closure B)).trans_lt
    (isCompact_closure_box hB).measure_lt_top)

private theorem ico_nhds {x : ℝ} {s : Set ℝ} (h : s ∈ 𝓝 x) :
    ∃ l u : ℝ, l < x ∧ x < u ∧ Set.Ico l u ⊆ s := by
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨l, hal, hlx⟩ := exists_between ha
  exact ⟨l, b, hlx, hb, (Set.Ico_subset_Ioo hal le_rfl).trans hsub⟩

/-- The two positive axes can be restricted before choosing the half-open intervals. -/
private theorem box_nhds {p : D} (hp : p ∈ UVLayer.dom) {W : Set D} (hW : W ∈ 𝓝 p) :
    ∃ B ∈ boxes, B ∈ 𝓝 p ∧ B ⊆ W := by
  rcases p with ⟨t, z, x, h⟩
  obtain ⟨T, hT, V, hV, hTV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨Z, hZ, U, hU, hZU⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨X, hX, H, hH, hXH⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨l, u, hlt, htu, hT'⟩ := ico_nhds (Filter.inter_mem hT (Ioi_mem_nhds hp.1))
  obtain ⟨a, b, haz, hzb, hZ'⟩ := ico_nhds (Filter.inter_mem hZ (Ioi_mem_nhds hp.2))
  obtain ⟨c, d, hcx, hxd, hX'⟩ := ico_nhds hX
  obtain ⟨e, f, heh, hhf, hH'⟩ := ico_nhds hH
  have hl : 0 < l := (hT' (show l ∈ Set.Ico l u from ⟨le_rfl, hlt.trans htu⟩)).2
  have ha : 0 < a := (hZ' (show a ∈ Set.Ico a b from ⟨le_rfl, haz.trans hzb⟩)).2
  refine ⟨rect l u a b c d e f,
    ⟨l, u, a, b, c, d, e, f, hl, hlt.trans htu, ha, haz.trans hzb, hcx.trans hxd,
      heh.trans hhf, rfl⟩, ?_, ?_⟩
  · exact prod_mem_nhds (Ico_mem_nhds hlt htu) (prod_mem_nhds (Ico_mem_nhds haz hzb)
      (prod_mem_nhds (Ico_mem_nhds hcx hxd) (Ico_mem_nhds heh hhf)))
  · intro q hq
    exact hTV ⟨(hT' hq.1).1, hZU ⟨(hZ' hq.2.1).1, hXH ⟨hX' hq.2.2.1, hH' hq.2.2.2⟩⟩⟩

/-- Select finitely many boxes whose union is itself a neighborhood of the compact set. -/
theorem cover {K W : Set D} (hK : IsCompact K) (hD : K ⊆ UVLayer.dom) (hW : W ∈ 𝓝ˢ K) :
    ∃ t : Finset (Set D), (∀ s ∈ t, s ∈ boxes) ∧
      K ⊆ interior (⋃ s ∈ t, s) ∧ (⋃ s ∈ t, s) ⊆ W := by
  classical
  have hp : ∀ p ∈ K, ∃ B ∈ boxes, B ∈ 𝓝 p ∧ B ⊆ W :=
    fun p h => box_nhds (hD h) (mem_nhdsSet_iff_forall.mp hW p h)
  choose B hB hn hs using hp
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover_nhdsSet' B hn
  let g : K → Set D := fun p => B p.1 p.2
  have hu : (⋃ s ∈ t.image g, s) = (⋃ p ∈ t, B p.1 p.2) :=
    Finset.set_biUnion_finset_image (f := g) (g := id)
  refine ⟨t.image g, ?_, ?_, ?_⟩
  · intro s hs'
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs'
    exact hB p.1 p.2
  · rw [hu]
    exact subset_interior_iff_mem_nhdsSet.mpr ht
  · rw [hu]
    exact Set.iUnion₂_subset fun p _ => hs p.1 p.2

end UVCover
