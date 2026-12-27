import Conjectures.TriangleLogSaving.Zc02.Defs

/- Adapted from allezgavin's earlier ZC01 work (Codex, GPT-6.3 Astra). -/

open Finset
open scoped Classical
namespace ZDensityWindow

private theorem series {ι : Type} (s : Finset ι) (d : ι → ℝ) (b : ℝ)
    (hb : 1 ≤ b) (hd : ∀ i ∈ s, b ≤ d i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |d i - d j|) :
    ∑ i ∈ s, (1:ℝ) / (d i)^2 ≤ 2/b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨i, hi, hlo⟩ := Finset.exists_min_image s d he
      have h1 : 1 ≤ d i := hb.trans (hd i hi)
      have hpos : 0 < d i := by linarith
      have hn : ∀ j ∈ s.erase i, d i + 1 ≤ d j := by
        intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        have h := hs j mem i hi ne
        rw [abs_of_nonneg (sub_nonneg.mpr (hlo j mem))] at h
        linarith
      have hr := ih (s.erase i) (erase_ssubset hi) (d i+1) (by linarith) hn
        (fun j hj k hk => hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
      rw [← add_sum_erase _ _ hi]
      refine (add_le_add_right hr _).trans (le_trans ?_ (div_le_div_of_nonneg_left
        (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 < b) (hd i hi)))
      field_simp
      linarith
    · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
      exact div_nonneg (by norm_num) (by linarith)

theorem farPack (E : Finset ℝ) (h : sep E) (z : E) :
    ∑ y ∈ ((Finset.univ : Finset ↥E).erase z), (1 : ℝ) / |(y : ℝ) - (z : ℝ)| ^ 2 ≤ 50 := by
  let S := Finset.univ.erase z
  have gap (i j : ↥E) (hne : i ≠ j) : 1 ≤ |(i:ℝ) - (j:ℝ)| :=
    h i i.property j j.property (fun e => hne (Subtype.ext e))
  let p (i : ↥E) := (z:ℝ) ≤ (i:ℝ)
  let d (i : ↥E) := |(i:ℝ) - (z:ℝ)|
  have hd (i : ↥E) (hi : i ∈ S) : 1 ≤ d i := gap i z (mem_erase.mp hi).1
  have hh (i : ↥E) (hi : p i) : d i = (i:ℝ) - z := abs_of_nonneg (sub_nonneg.mpr hi)
  have hl (i : ↥E) (hi : ¬p i) : d i = (z:ℝ) - i := by
    rw [show d i = |(i:ℝ) - z| from rfl,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hi))]
  have ha := series (S.filter p) d 1 le_rfl (fun i hi => hd i (mem_filter.mp hi).1)
    (by
      intro i hi j hj ij
      rw [hh i (mem_filter.mp hi).2, hh j (mem_filter.mp hj).2, sub_sub_sub_cancel_right]
      exact gap i j ij)
  have hb := series (S.filter (fun i => ¬p i)) d 1 le_rfl (fun i hi => hd i (mem_filter.mp hi).1)
    (by
      intro i hi j hj ij
      rw [hl i (mem_filter.mp hi).2, hl j (mem_filter.mp hj).2, sub_sub_sub_cancel_left]
      exact gap j i (Ne.symm ij))
  have hc := add_le_add ha hb
  rw [Finset.sum_filter_add_sum_filter_not] at hc
  exact hc.trans (by norm_num)
end ZDensityWindow
