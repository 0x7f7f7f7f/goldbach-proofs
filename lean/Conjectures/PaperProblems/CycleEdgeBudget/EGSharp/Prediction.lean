import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Budget
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Exposure
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Tails

namespace CyclePartitionProof

/-!
# Concentration for one fixed predicted cut

The test is required only when both observed sides exceed a threshold.
A sufficiently small original side is controlled by its sampled count.
Otherwise the two-exposure estimate controls the sampled edge count.
-/

open Finset SimpleGraph Real
open PrefixSelection.Routing.Growth

namespace EGSharp
open Law

noncomputable section

variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p H : ℝ}

def minor (S U : Finset V) :=
  min ((U ∩ S).card : ℝ) (((missing U) ∩ S).card : ℝ)

def passes (G : SimpleGraph V) [DecidableRel G.Adj] (p H a : ℝ) (U S : Finset V) : Prop :=
  (S.card : ℝ) ≤ 33/32*p*size V → a < minor S U →
    13/20 * (p*H) * minor S U ≤ flow G (U ∩ S) (missing U ∩ S)

variable (d : Law T) (c : T) (hp : d.wt c = p)
    (h : Budget (size V) p H) {a : ℝ} (ha : 0 ≤ a)

include hp h ha in
private theorem side (U : Finset V) :
    d.prob (fun f => max a (8/7*p*min (U.card : ℝ) ((missing U).card : ℝ))
        < minor (bucket c f) U) ≤ Real.exp (-(H*a/(384*size V))) := by
  let M := min (U.card : ℝ) ((missing U).card : ℝ)
  let b := max a (8/7*p*M)
  have pick : ∃ X : Finset V, (X.card : ℝ) = M ∧
      ∀ S, minor S U ≤ ((X ∩ S).card : ℝ) := by
    rcases le_total (U.card : ℝ) ((missing U).card : ℝ) with h|h
    · exact ⟨U,(min_eq_left h).symm,fun _ => min_le_left _ _⟩
    · exact ⟨missing U,(min_eq_right h).symm,fun _ => min_le_right _ _⟩
  obtain ⟨X,hx,hm⟩ := pick
  have ub : 8/7*p*M ≤ b := le_max_right _ _
  have ab : a ≤ b := le_max_left _ _
  have mean : d.wt c*X.card ≤ 7/8*b := by rw [hp,hx]; linarith
  have eb : H*a/(384*size V) ≤ a/384 := by
    rw [div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 384) h.rpos)]
    linarith only [mul_le_mul_of_nonneg_right h.bounded ha]
  exact d.high c X (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) mean (b := b)
    (by linarith only [ab,ha,eb]) _ (fun f hf => hf.le.trans (hm _))

include hp h ha in
theorem fixed_cut (E : Expands G H) (U : Finset V) :
    d.prob (fun f => ¬ passes G p H a U (bucket c f)) ≤
      3*Real.exp (-(H*a/(384*size V))) := by
  let Y := missing U
  let r := size V
  let b := H*a/(384*r)
  let M := min (U.card : ℝ) (Y.card : ℝ)
  let A (f : V → T) := max a (8/7*p*M) < minor (bucket c f) U
  let bad (f : V → T) := ¬ passes G p H a U (bucket c f)
  have ub : d.prob A ≤ Real.exp (-b) := side d c hp h ha U
  by_cases small : 8/7*p*M ≤ a
  · apply le_trans _ (show Real.exp (-b) ≤ 3*Real.exp (-b) by linarith [Real.exp_pos (-b)])
    refine le_trans (d.mono ?_) ub
    intro f hf
    unfold A
    rw [max_eq_left small]
    exact lt_of_not_ge fun hn => hf fun _ hlt => (not_lt_of_ge hn hlt).elim
  let C := 33/32*p*r
  let B (f : V → T) := ((bucket c f).card : ℝ) ≤ C ∧
      flow G (U ∩ bucket c f) (Y ∩ bucket c f) < (7/8)^2*p^2*flow G U Y
  have hm : H*M ≤ flow G U Y := by rw [flow_comm]; exact E U
  have pos : 0 < p := h.pos
  have hH : 0 < H := h.height
  have hr : 0 < r := h.rpos
  have pflow : 7/8*H*a ≤ p*flow G U Y := by
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge small) hH.le,
      mul_le_mul_of_nonneg_left hm pos.le]
  have h₁ : 256*r*b ≤ p*flow G U Y := by
    apply le_trans _ pflow
    unfold b
    field_simp
    linarith [mul_nonneg ha hH.le]
  have h₂ : 256*C*b ≤ 7/8*p^2*flow G U Y := by
    apply le_trans _ (show 7/8*p*(7/8*H*a) ≤ _ by
      linarith only [mul_le_mul_of_nonneg_left pflow pos.le])
    unfold b C
    field_simp
    linarith [mul_nonneg ha hH.le]
  have hd : Disjoint U Y := by
    exact Finset.disjoint_left.mpr fun _ hu hy => (mem_sdiff.mp hy).2 hu
  have bound : d.prob B ≤ 2*Real.exp (-b) :=
    expose_cut G d c hp U Y hd hr (by unfold C; positivity)
      (Nat.cast_le.mpr (card_le_univ _)) pos.le h₁ h₂
  have cover (f) (hf : bad f) : A f ∨ B f := by
    by_cases fail : A f
    · exact Or.inl fail
    right
    unfold bad passes at hf
    push Not at hf
    obtain ⟨hs,_,low⟩ := hf
    have upper : minor (bucket c f) U ≤ 8/7*p*M := by
      unfold A at fail
      rw [max_eq_right (le_of_not_ge small)] at fail
      exact le_of_not_gt fail
    refine ⟨hs,low.trans_le ?_⟩
    have hpos := mul_nonneg (mul_nonneg pos.le hH.le)
      (show 0 ≤ minor (bucket c f) U by unfold minor; positivity)
    linarith only [mul_le_mul_of_nonneg_left upper (mul_nonneg pos.le hH.le),
      mul_le_mul_of_nonneg_left hm (sq_nonneg p),hpos]
  apply (d.mono cover).trans
  apply (d.union A B).trans
  apply (add_le_add ub bound).trans
  change Real.exp (-b) + 2*Real.exp (-b) ≤ 3*Real.exp (-b)
  linarith

end
end EGSharp

end CyclePartitionProof
