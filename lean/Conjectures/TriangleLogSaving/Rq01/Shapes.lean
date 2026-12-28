import Conjectures.TriangleLogSaving.Rq01.Base

/- The certified row table and packed weight computation are from
   congge114's Rq09. We use consecutive pairs of rows for the stars. -/
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace Mend

set_option maxRecDepth 8192 in
private theorem sizes :
    zeros.card = 48 ∧ first.card = 32 ∧ last.card = 16 ∧ first ⊆ zeros ∧ last ⊆ D := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem zero_flip (s : Bool) :
    ∀ x ∈ D, RQ.flip s x = 0 ↔ RGTwo.code x = 0 := by
  cases s <;> decide +kernel

private def leaf (i : ℕ) := (RQ.quick i).getD 1 0
private def center (i : ℕ) := (RQ.quick i).getD 0 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem centers :
    ∀ x ∈ zeros \ first, ∃ i ∈ RQ.E, row i = {x, leaf i} ∧
      i + 1 ∈ RQ.E ∧ row (i + 1) = {x, leaf (i + 1)} ∧
      leaf i ∈ first ∧ leaf (i + 1) ∈ first ∧ leaf i ≠ leaf (i + 1) := by
  rw [RQ.full, RQ.edge_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem leaves :
    ∀ x ∈ last, x ≠ 114 ∧ RGTwo.code x = RGTwo.code 114 ∧
      ∃ i ∈ RQ.E, row i = {x, center i} ∧ center i ∈ D ∧
        x ≠ center i ∧ RGTwo.code (center i) = RGTwo.code x := by
  rw [RQ.full, RQ.edge_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem isolated_ten :
    ∀ y ∈ D, RGTwo.code y = RGTwo.code 10 → 10 ≠ y → ¬edgeCost 10 y := by
  simp only [edgeCost, RQ.weight_eq, RQ.tag_eq]
  decide +kernel

private theorem transfer_regular {σ : ℕ → ℕ} {s : Bool} (hp : D.image σ = D) (ht : tones σ s)
    (he : ∀ i ∈ RQ.E, ∀ u v : ℕ, row i = {u,v} → u ≠ v → edgeCost (σ u) (σ v)) :
    regular (zeros \ first.image σ) := by
  obtain ⟨hz, hf, _, hsub, _⟩ := sizes
  have hfD : first ⊆ D := hsub.trans (filter_subset _ _)
  have hmap : first.image σ ⊆ zeros := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨RQ.moved hp (hfD hx), ?_⟩
    rw [ht x (hfD hx)]
    exact (zero_flip s x (hfD hx)).mpr (mem_filter.mp (hsub hx)).2
  have hleaf (j : ℕ) (hj : j ∈ first) : σ j ∈ zeros \ (zeros \ first.image σ) := by
    have hm := mem_image_of_mem σ hj
    exact mem_sdiff.mpr ⟨hmap hm, fun h => (mem_sdiff.mp h).2 hm⟩
  refine ⟨sdiff_subset, ?_, ?_⟩
  · have hcard := card_image_of_injOn ((RQ.perm_inj hp).mono (coe_subset.mpr hfD))
    rw [card_sdiff_of_subset hmap, hz, hcard, hf]
  intro y hy
  obtain ⟨hyz, hyn⟩ := mem_sdiff.mp hy
  have him : y ∈ D.image σ := by
    rw [hp]
    exact (mem_filter.mp hyz).1
  obtain ⟨x, hx, rfl⟩ := mem_image.mp him
  have hxz : x ∈ zeros := by
    refine mem_filter.mpr ⟨hx, (zero_flip s x hx).mp ?_⟩
    rw [← ht x hx]
    exact (mem_filter.mp hyz).2
  have hxn : x ∉ first := fun h => hyn (mem_image_of_mem σ h)
  obtain ⟨i, hi, hrow, hi', hrow', hj, hk, hne⟩ := centers x (mem_sdiff.mpr ⟨hxz, hxn⟩)
  refine ⟨_, hleaf _ hj, _, hleaf _ hk, ?_, he i hi _ _ hrow ?_, he _ hi' _ _ hrow' ?_⟩
  · exact fun e => hne (RQ.perm_inj hp (hfD hj) (hfD hk) e)
  · exact fun e => hxn (e.symm ▸ hj)
  · exact fun e => hxn (e.symm ▸ hk)

theorem stars {σ : ℕ → ℕ} {s : Bool} (hp : D.image σ = D) (ht : tones σ s)
    (he : ∀ i ∈ RQ.E, ∀ u v : ℕ, row i = {u,v} → u ≠ v → edgeCost (σ u) (σ v)) :
    regular (zeros \ first.image σ) ∧ fills (σ 114) (last.image σ) := by
  have h114 : 114 ∈ D := by decide +kernel
  obtain ⟨_, _, hl, _, hsub⟩ := sizes
  refine ⟨transfer_regular hp ht he, RQ.moved hp h114, ?_, ?_, ?_⟩
  · rw [ht 114 h114]
    unfold special
    cases s <;> decide +kernel
  · rw [card_image_of_injOn ((RQ.perm_inj hp).mono (coe_subset.mpr hsub)), hl]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hne, hcol, i, hi, hr, hc, hxc, hco⟩ := leaves x hx
  have hd := hsub hx
  refine ⟨RQ.moved hp hd, ?_, fun e => hne (RQ.perm_inj hp hd h114 e), ?_⟩
  · rw [ht x hd, ht 114 h114]
    simp only [RQ.flip, hcol]
  intro e
  have hm : RGTwo.code (σ (center i)) = RGTwo.code (σ x) := by
    rw [ht _ hc, ht _ hd]
    simp only [RQ.flip, hco]
  have hn : σ x ≠ σ (center i) := fun h => hxc (RQ.perm_inj hp hd hc h)
  have hcost := he i hi _ _ hr hxc
  rw [e] at hm hn hcost
  exact isolated_ten _ (RQ.moved hp hc) hm hn hcost

end Mend
