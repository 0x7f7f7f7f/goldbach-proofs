import Mathlib
import Conjectures.SampleCompression.LowVariationWeakVotes.GMGridRank

namespace GV.Grid

open Finset

/-- Activating a nearby representative incurs at most one eighth of
additional error. The representative already has error at most one eighth
for every positively weighted set of anchors. -/
theorem low_real {P : Type} [LinearOrder P] (S : Finset P) (L : Finset P → P → ℝ) (M : ℕ)
    (hl : ∀ U ⊆ S, ∀ x ∈ U, L U x ≤ 1/8)
    (h : ∀ U ⊆ S, ∃ r : P → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ M) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → r i + |L U i - L U j| ≤ r j)
    (brouwer : ∀ (I : Type) [Fintype I] (F : (I → ℝ) → I → ℝ),
      Continuous F → (∀ a i, F a i ∈ Set.Icc (0:ℝ) 1) → ∃ a, F a = a) :
    ∃ K ⊆ S, K.card ≤ 2 * (8 * (2*M+1) + 1) ∧ ∃ w : Finset P → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
      ∀ p ∈ S, (∑ U ∈ K.powerset, w U * L U p) ≤ 1/4 := by
  classical
  obtain ⟨w, hc, hn, htot, hw⟩ := weights S
  obtain ⟨t, ht, hinj, hlo, hhi, hgap⟩ := rank_coordinates_real S L M h w hc hn htot
  obtain ⟨G, hG, hbox, hcard, hrep⟩ := activation (2*M+1) t ht hinj hlo hhi
  obtain ⟨a, ha⟩ := brouwer ↥S G hG hbox
  let K := (univ.filter fun i : ↥S => 0 < a i).image Subtype.val
  have hKS : K ⊆ S := image_subset_iff.mpr (fun i _ => i.property)
  have hK : K.card ≤ 2 * (8 * (2*M+1) + 1) := by
    have hc' := hcard a
    rw [ha] at hc'
    exact card_image_le.trans hc'
  have hzero : ∀ U ∈ S.powerset, U ∉ K.powerset → w a U = 0 := by
    intro U hU hout
    by_contra hne
    have hp : 0 < w a U := lt_of_le_of_ne (hn a U) (Ne.symm hne)
    apply hout
    apply mem_powerset.mpr
    intro x hx
    let i : ↥S := ⟨x, mem_powerset.mp hU hx⟩
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (hw a U hU hp i).1 hx⟩, rfl⟩
  refine ⟨K, hKS, hK, w a, fun U _ => hn a U, ?_, ?_⟩
  · exact (sum_subset (powerset_mono.mpr hKS) hzero).trans (htot a)
  · intro p hp
    let i : ↥S := ⟨p, hp⟩
    obtain ⟨j, hj, hdist⟩ := hrep a i
    rw [ha] at hj
    have heq : (∑ U ∈ K.powerset, w a U * L U p) =
        ∑ U ∈ S.powerset, w a U * L U p := by
      apply sum_subset (powerset_mono.mpr hKS)
      intro U hU hout
      simp [hzero U hU hout]
    rw [heq]
    have hsum : 2 * (∑ U ∈ S.powerset, w a U * L U p) ≤
        (∑ U ∈ S.powerset, w a U * (2 * |L U i.val - L U j.val|)) +
        (∑ U ∈ S.powerset, w a U) * (1/4) := by
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      apply sum_le_sum
      intro U hU
      rcases (hn a U).eq_or_lt with hz | hu
      · simp [← hz]
      · have hj' := hl U (mem_powerset.mp hU) j.val ((hw a U hU hu j).2 hj)
        rw [mul_left_comm, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ hu.le
        change 2 * L U i.val ≤ _
        linarith only [hj', le_abs_self (L U i.val - L U j.val)]
    rw [htot a] at hsum
    linarith only [hsum, le_trans (hgap a i j) hdist]

end GV.Grid
