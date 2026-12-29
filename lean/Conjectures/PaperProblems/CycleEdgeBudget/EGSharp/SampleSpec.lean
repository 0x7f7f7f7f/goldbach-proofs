import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Routing

namespace CyclePartitionProof

/-!
# Expansion and local degree conditions on a sample

The set is kept on the original vertex type so routing requests may
start or end outside the sample.
-/

open Finset SimpleGraph
open PrefixSelection.Routing.Growth

namespace EGSharp

variable {V : Type*} [Fintype V] [DecidableEq V]

def ExpandsOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (q : ℝ) : Prop :=
  ∀ X : Finset V, X ⊆ S → q * min (X.card : ℝ) ((S \ X).card : ℝ) ≤
    ∑ v ∈ S \ X, ((G.neighborFinset v ∩ X).card : ℝ)

structure Sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (p H : ℝ) (S : Finset V) : Prop where
  small : (S.card : ℝ) ≤ 33/32*p*size V
  lower : ∀ v, 31/32*p*(G.degree v : ℝ) ≤ ((G.neighborFinset v ∩ S).card : ℝ)
  upper : ∀ v, ((G.neighborFinset v ∩ S).card : ℝ) ≤ 33/32*p*(G.degree v : ℝ)
  expand : ExpandsOn G S (p*H/8)

end EGSharp

end CyclePartitionProof
