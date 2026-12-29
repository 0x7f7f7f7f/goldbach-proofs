import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Landmark
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Prediction

namespace CyclePartitionProof

/-!
# Paying for all sparse cut predictions

The cutoff for a list of k landmarks forces a risk smaller by a factor
of (2r)^k. Summing over all subsets costs less than the reserved factor
of 2r, by expanding a finite product.
-/

open Finset SimpleGraph Real
open PrefixSelection.Routing.Growth

namespace EGSharp
open Law

noncomputable section

variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p H : ℝ}

def limit (r p H k : ℝ) := max (p*H/2) (k/(3*rate r p H))

def Tested (G : SimpleGraph V) [DecidableRel G.Adj] (p H : ℝ) (S : Finset V) : Prop :=
  ∀ L : Finset V, passes G p H (limit (size V) p H L.card) (predicted G p H L) S

variable (h : Budget (size V) p H)

include h in
private theorem census :
    (∑ L : Finset V, Real.exp (-(((L.card : ℝ)+5)*Real.log (2*size V)))) ≤
      risk (size V) := by
  let r := size V
  let l := Real.log (2*r)
  let a := Real.exp (-l)
  have hr : 0 < r := h.rpos
  have eq (L : Finset V) :
      Real.exp (-(((L.card : ℝ)+5)*l)) = a^L.card * Real.exp (-5*l) := by
    rw [show -(((L.card : ℝ)+5)*l) = (L.card : ℝ)*(-l)+ -5*l by ring,
      Real.exp_add,Real.exp_nat_mul]
  have total : (∑ L : Finset V, a^L.card) = (a+1)^Fintype.card V := by
    simpa using (Fintype.prod_add (fun _ : V => a) (fun _ => (1:ℝ))).symm
  have hpow : (a+1)^Fintype.card V ≤ Real.exp (1/2) := by
    have exp : (Real.exp a)^Fintype.card V = Real.exp (1/2) := by
      rw [← Real.exp_nat_mul]
      change Real.exp (r*Real.exp (-Real.log (2*r))) = _
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      congr 1
      field_simp
    rw [← exp]
    exact pow_le_pow_left₀ (by unfold a; positivity) (Real.add_one_le_exp a) _
  change (∑ L : Finset V, Real.exp (-(((L.card : ℝ)+5)*l))) ≤ Real.exp (-4*l)
  simp_rw [eq]
  rw [← sum_mul,total]
  apply (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have hl : 1 ≤ l := h.large_log
  linarith

variable (d : Law T) (c : T)

include h in
theorem all_cuts (hp : d.wt c = p) (E : Expands G H) :
    d.prob (fun f => ¬ Tested G p H (bucket c f)) ≤ 3*risk (size V) := by
  let r := size V
  let A (L : Finset V) (f : V → T) :=
    ¬ passes G p H (limit r p H L.card) (predicted G p H L) (bucket c f)
  have each (L : Finset V) :
      d.prob (A L) ≤ 3*Real.exp (-(((L.card : ℝ)+5)*Real.log (2*r))) := by
    let a := limit r p H L.card
    have ha : p*H/2 ≤ a := le_max_left _ _
    have hp0 := mul_pos h.pos h.height
    have hk : (L.card : ℝ) ≤ 3*rate r p H*a := by
      rw [mul_comm _ a]
      exact (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3) h.positive)).mp
        (le_max_right _ _)
    apply (fixed_cut d c hp h (show 0 ≤ a by linarith) E (predicted G p H L)).trans
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (h.cheap _ _ ha hk))) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (census h) (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  refine le_trans ?_ ((d.many A).trans (sum_le_sum fun L _ => each L))
  exact d.mono fun _ h => not_forall.mp h

end
end EGSharp

end CyclePartitionProof
