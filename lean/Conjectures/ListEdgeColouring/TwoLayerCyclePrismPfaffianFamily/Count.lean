import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]
/- Counting the parameters in Sebastian Sonntag's prism construction,
   with the two-layer conventions of dts0 and the crossing bridge of chan1h. -/

private def gaps (σ : Perm p) (t : ZMod p) : Finset (ZMod p) :=
  univ \ univ.image fun i => diff σ i + t

private theorem mem_gaps {σ : Perm p} {t y : ZMod p} :
    y ∈ gaps σ t ↔ ∀ i, diff σ i + t ≠ y := by
  simp [gaps]

private theorem gaps_card {σ : Perm p} (h : Function.Injective (diff σ)) (t : ZMod p) :
    (gaps σ t).card = 2 := by
  have hi : Function.Injective (fun i => diff σ i + t) :=
    fun _ _ e => h (add_right_cancel e)
  rw [gaps, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hi,
    card_univ, card_univ, ZMod.card, Fintype.card_fin]
  have hp := (Fact.out : p.Prime).two_le
  omega

theorem fit_range {σ : Perm p} {t d : ZMod p} (h : Fit σ t d) :
    ∀ f : ZMod p, f ≠ 0 → f ≠ d → ∃ i, diff σ i + t = f := by
  have he : ({d, 0} : Finset (ZMod p)) = gaps σ t := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_gaps.mpr fun i => (h.2.2 i).2)
        (singleton_subset_iff.mpr (mem_gaps.mpr fun i => (h.2.2 i).1))
    · rw [gaps_card h.2.1, card_pair h.1]
  intro f hf hd
  by_contra! hx
  have hm : f ∈ gaps σ t := mem_gaps.mpr hx
  rw [← he, mem_insert, mem_singleton] at hm
  exact hm.elim hd hf

private theorem shift_gap {σ : Perm p} {t : ZMod p} :
    -t ∈ gaps σ 0 ↔ 0 ∈ gaps σ t := by
  simp only [mem_gaps, add_zero, ne_eq, add_eq_zero_iff_eq_neg]

-- For each missing residue x, the shift -x leaves zero and one other gap.
private theorem fill_other {σ : Perm p} (hi : Function.Injective (diff σ))
    {x : ZMod p} (hx : x ∈ gaps σ 0) : ∃ d, Fit σ (-x) d := by
  have hz : 0 ∈ gaps σ (-x) := shift_gap.mp (by simpa using hx)
  have hcard : ((gaps σ (-x)).erase 0).card = 1 := by
    rw [card_erase_of_mem hz, gaps_card hi]
  obtain ⟨d, hd⟩ := card_eq_one.mp hcard
  have hm := mem_erase.mp (show d ∈ (gaps σ (-x)).erase 0 from hd.symm ▸ mem_singleton_self d)
  exact ⟨d, hm.1, hi, fun i => ⟨mem_gaps.mp hz i, mem_gaps.mp hm.2 i⟩⟩

theorem count (σ : Perm p) :
    ((univ : Finset (ZMod p × ZMod p)).filter (fun z => Fit σ z.1 z.2)).card =
      if Function.Injective (diff σ) then 2 else 0 := by
  by_cases hi : Function.Injective (diff σ)
  · rw [ite_eq_left hi, ← gaps_card hi 0]
    refine card_bij (fun z _ => -z.1) ?_ ?_ ?_
    · intro z hz
      exact shift_gap.mpr (mem_gaps.mpr fun i => ((mem_filter.mp hz).2.2.2 i).1)
    · rintro ⟨t,d⟩ ha ⟨u,e⟩ hb he
      have h : Fit σ t d := (mem_filter.mp ha).2
      have h' : Fit σ u e := (mem_filter.mp hb).2
      have htu : t = u := neg_injective he
      subst u
      by_cases hde : d = e
      · rw [hde]
      obtain ⟨i, hdi⟩ := fit_range h' d h.1 hde
      exact ((h.2.2 i).2 hdi).elim
    · intro x hx
      obtain ⟨d, hd⟩ := fill_other hi hx
      exact ⟨(-x, d), mem_filter.mpr ⟨mem_univ _, hd⟩, neg_neg x⟩
  · rw [ite_eq_right hi, card_eq_zero, filter_eq_empty_iff]
    exact fun _ _ hz => hi hz.2.1

end Prism
