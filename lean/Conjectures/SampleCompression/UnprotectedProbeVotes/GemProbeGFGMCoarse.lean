import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMCoarseExtend
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMCoarseFine

namespace GV.Grid

open Finset

/-- It suffices to bound separated changes between selected points and
points whose error exceeds three sixteenths. An extension to the whole
order can be arbitrary on the intervening gaps, subject to the rank bound. -/
theorem probe_coarse {P : Type} [LinearOrder P] (S : Finset P) (L : Finset P → P → ℝ) (n : ℕ)
    (hl : ∀ U ⊆ S, U.card ≤ 256*(n+1) → ∀ p ∈ U, L U p ≤ 1/8)
    (hle : ∀ U ⊆ S, U.card ≤ 256*(n+1) → ∀ p ∈ S, L U p ≤ 1)
    (h : ∀ U ⊆ S, U.card ≤ 256*(n+1) →
      ¬ GV.Pairs.Many (U ∪ S.filter (fun p => 3/16 < L U p)) (fun p => decide (p ∈ U)) n) :
    ∃ K ⊆ S, K.card ≤ 256*(n+1) ∧ ∃ w : Finset P → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
      ∀ p ∈ S, (∑ U ∈ K.powerset, w U * L U p) ≤ 1/4 := by
  classical
  have aux (U : Finset P) (hU : U ⊆ S) :
      ∃ d : P → Bool, (∀ p ∈ U, d p = true) ∧
        (U.card ≤ 256*(n+1) → ∀ p ∈ S, d p = true → L U p ≤ 3/16) ∧
        ∃ r : P → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ ((2*n : ℕ) : ℝ)) ∧
          ∀ i ∈ S, ∀ j ∈ S, i < j → r i + (if d i = d j then 0 else 1) ≤ r j := by
    by_cases hc : U.card ≤ 256*(n+1)
    · obtain ⟨d,hd,r,hb,hr⟩ := probe_extend_rank (h U hU hc)
      refine ⟨d, ?_, ?_, r, fun i _ => hb i, fun i _ j _ => hr i j⟩
      · intro p hp
        rw [hd p (mem_union_left _ hp)]
        exact decide_eq_true hp
      · intro _ p hp hd'
        by_contra! hbad
        rw [hd p (mem_union_right _ (mem_filter.mpr ⟨hp,hbad⟩))] at hd'
        have he := hl U hU hc p (of_decide_eq_true hd')
        linarith only [hbad, he]
    · refine ⟨fun _ => true, fun _ _ => rfl, fun hsmall => (hc hsmall).elim,
        fun _ => 0, ?_, ?_⟩ <;> simp
  choose! d hd hg hr using aux
  obtain ⟨K,hK,hm,w,hw,ht,hgood⟩ := probe_low_sixteenth S d (2*n) hd hr
  have hc : K.card ≤ 256*(n+1) := by omega
  refine ⟨K,hK,hc,w,hw,ht,?_⟩
  intro p hp
  have hb : (∑ U ∈ K.powerset, w U * L U p) +
      (∑ U ∈ K.powerset, if d U p = true then w U else 0) ≤
      (∑ U ∈ K.powerset, w U) * (1 + 3/16) := by
    rw [← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro U hU
    have hUS := (mem_powerset.mp hU).trans hK
    have hcard := (card_le_card (mem_powerset.mp hU)).trans hc
    by_cases hdp : d U p = true
    · rw [ite_eq_left hdp]
      have hh := mul_le_mul_of_nonneg_left (hg U hUS hcard p hp hdp) (hw U hU)
      linarith only [hh]
    · rw [ite_eq_right hdp, add_zero]
      exact mul_le_mul_of_nonneg_left ((hle U hUS hcard p hp).trans (by norm_num)) (hw U hU)
  rw [ht] at hb
  linarith only [hb, hgood p hp]

end GV.Grid
