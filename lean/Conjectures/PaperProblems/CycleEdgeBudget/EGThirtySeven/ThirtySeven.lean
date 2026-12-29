import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Assembly
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Sampling

namespace CyclePartitionProof

/-!
# A partition into at most thirty-seven parts per vertex

The parts are simple cycles and singleton edges. No connectivity or
parity hypothesis is imposed. The declaration below uses only the
finite graph, walk, list and finite set interfaces.

## Mathematical sources

The selected layer, the separation into scales, the use of reservoirs for
joining path ends, and the lifting of cycles in a quotient follow the
strategy of OpenAI, A linear cycle-and-edge decomposition of every graph
(September 2026). We use an explicit seven-level delay, a weighted stopping
inequality, sampled cuts and a minimum-image quotient to obtain the stated
numerical bound.

The long-cycle estimate is due to Erdős and Gallai (1959). The rotation
argument follows D. R. Woodall, Sufficient conditions for circuits in graphs
(1972), as presented in Gunderson, Theorem 2.7.1. The path partition is
the form of Lovász's result in Bucić and Montgomery, arXiv:2211.07689,
Corollary 22. The routing argument builds on the increasing sets of Conlon,
Fox and Sudakov, arXiv:1310.0632, Lemma 3.2.

The graph arguments are proved in this collection of modules using
Mathlib. This formalization was developed with OpenAI Codex.
-/

namespace EGThirtySeven

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem choose_samples : EGScale.SamplingRule.{u} := by
  intro W _ _ G _ H p h hn hh hp hs room
  exact EGSharp.samples h hn hh hp hs room

/-- The cycle and edge budget in partition form. -/
theorem thirty_seven (G : SimpleGraph V) : EGReview.Parts G (37 * Fintype.card V) :=
  partition_of_samples choose_samples G

/-- Every edge belongs to exactly one part and each part is either a
singleton edge or the edge set of a simple cycle. -/
theorem cycle_partition (G : SimpleGraph V) :
    ∃ L : List (Finset (Sym2 V)), L.length ≤ 37 * Fintype.card V ∧
      L.Pairwise Disjoint ∧ (∀ e, e ∈ G.edgeSet ↔ ∃ S ∈ L, e ∈ S) ∧
      ∀ S ∈ L, S.card = 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ S = p.edges.toFinset :=
  thirty_seven G

end EGThirtySeven

end CyclePartitionProof
