import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Budget
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Tails
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Incidence

namespace CyclePartitionProof

/-!
# Predicting a sparse cut from a short list of vertices

Sample the smaller side at the landmark density. A vertex whose count
is far enough from the prediction threshold is classified correctly.
The argument applies to an arbitrary input set, independently of the
sampling used later in the graph construction.
-/

open Finset SimpleGraph Real
open PrefixSelection.Routing.Growth

namespace EGSharp
open Law

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p H : ℝ}

def predicted (p H : ℝ) (L : Finset V) : Finset V :=
  univ.filter fun v => 31/64 * rate (size V) p H * p * (G.degree v : ℝ) < hit G L v

def Classifies (p : ℝ) (X U : Finset V) : Prop :=
  ∀ v, (34/64*p*(G.degree v : ℝ) ≤ hit G X v → v ∈ U) ∧
    (hit G X v ≤ 28/64*p*(G.degree v : ℝ) → v ∉ U)

variable {G} (h : Budget (size V) p H) (deg : ∀ v, H ≤ (G.degree v : ℝ))

include h deg in
theorem landmark (X : Finset V) (hx : 27/32*p*H ≤ X.card) :
    ∃ L : Finset V, (L.card : ℝ) ≤ 2*rate (size V) p H*X.card ∧
      Classifies G p X (predicted G p H L) := by
  let r := size V
  let l := rate r p H
  let d := coin l h.positive.le h.at_most_one
  let A (f : V → Bool) := X ∩ bucket true f
  let U (f) := predicted G p H (A f)
  let a := Real.log (2*r)
  let bad (v : V) (f : V → Bool) :=
    34/64*p*(G.degree v : ℝ) ≤ hit G X v ∧ v ∉ U f
  let wrong (v : V) (f : V → Bool) :=
    hit G X v ≤ 28/64*p*(G.degree v : ℝ) ∧ v ∈ U f
  let large (f : V → Bool) := 2*l*(X.card : ℝ) < (A f).card
  have q : l*p*H = 3072*a := h.quota_at_rate
  have lp : 0 < l := h.positive
  have ap : 1 ≤ a := h.large_log
  have qb (v) : 3072*a ≤ l*p*(G.degree v : ℝ) :=
    q.symm.le.trans (mul_le_mul_of_nonneg_left (deg v) (mul_pos lp h.pos).le)
  have eq (v) (f) :
      (((G.neighborFinset v ∩ X) ∩ bucket true f).card : ℝ) = hit G (A f) v := by
    rw [inter_assoc]
    rfl
  have wt : d.wt true = l := rfl
  have hb (v) : d.prob (bad v) ≤ Real.exp (-3*a) := by
    let t : ℝ := -1/24
    apply (d.count_deviation true (G.neighborFinset v ∩ X) (t := t) (by norm_num [t])
      (bad v) (B := (t+t^2)*l*hit G X v + 3*a) ?_).trans
    · rw [wt]
      change Real.exp ((t+t^2)*l*hit G X v - _) ≤ _
      exact le_of_eq (congrArg Real.exp (by ring))
    · intro f hf
      obtain ⟨hv,hm⟩ := hf
      have hi : hit G (A f) v ≤ 31/64*l*p*(G.degree v : ℝ) :=
        le_of_not_gt fun e => hm (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [eq]
      unfold t
      linarith only [ap,qb v,hi,mul_le_mul_of_nonneg_left hv lp.le]
  have hw (v) : d.prob (wrong v) ≤ Real.exp (-3*a) := by
    let t : ℝ := 1/24
    apply (d.count_deviation true (G.neighborFinset v ∩ X) (t := t) (by norm_num [t])
      (wrong v) (B := (t+t^2)*l*hit G X v + 3*a) ?_).trans
    · rw [wt]
      change Real.exp ((t+t^2)*l*hit G X v - _) ≤ _
      exact le_of_eq (congrArg Real.exp (by ring))
    · intro f hf
      obtain ⟨hv,hm⟩ := hf
      have hi : 31/64*l*p*(G.degree v : ℝ) < hit G (A f) v := (mem_filter.mp hm).2
      rw [eq]
      unfold t
      linarith only [ap,qb v,hi,mul_le_mul_of_nonneg_left hv lp.le]
  have hc : d.prob large ≤ Real.exp (-3*a) := by
    refine d.high true X (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show d.wt true * X.card ≤ l * X.card by rw [wt]) (b := 2*l*X.card) ?_
      large (fun _ h => h.le)
    linarith only [mul_le_mul_of_nonneg_left hx lp.le,ap,q]
  let someError (f) := ∃ v, bad v f ∨ wrong v f
  have all : d.prob someError ≤ r * (2*Real.exp (-3*a)) := by
    refine le_trans (d.many (fun v f => bad v f ∨ wrong v f)) ?_
    have each (v) : d.prob (fun f => bad v f ∨ wrong v f) ≤ 2*Real.exp (-3*a) := by
      rw [two_mul]
      exact (d.union (bad v) (wrong v)).trans (add_le_add (hb v) (hw v))
    apply (sum_le_sum (s := univ) (fun v _ => each v)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_rfl
  have good : d.prob (fun f => large f ∨ someError f) < 1 := by
    refine lt_of_le_of_lt ((d.union large someError).trans (add_le_add hc all)) ?_
    have hsmall : (2*r+1)*Real.exp (-3*a) < 1 := h.landmarks
    linarith only [hsmall]
  obtain ⟨f,hf⟩ := d.avoid good
  refine ⟨A f,le_of_not_gt (fun u => hf (Or.inl u)),?_⟩
  intro v
  constructor
  · intro hv
    by_contra hm
    exact hf (Or.inr ⟨v,Or.inl ⟨hv,hm⟩⟩)
  · exact fun hv hm => hf (Or.inr ⟨v,Or.inr ⟨hv,hm⟩⟩)

end
end EGSharp

end CyclePartitionProof
