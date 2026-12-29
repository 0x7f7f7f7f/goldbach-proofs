import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.ThirtySeven

/-!
# An explicit budget for partitioning a graph into cycles and edges

The qualitative decomposition and the strategy of lifting through a quotient
come from OpenAI, A linear cycle-and-edge decomposition of every graph,
September 2026. This proof establishes the uniform coefficient 37.
See the final helper for the sources of the graph lemmas and the new estimates.
-/

theorem Conjectures.PaperProblems.CycleEdgeBudget :
  (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ L : List (Finset (Sym2 V)), L.length ≤ 37 * Fintype.card V ∧
      L.Pairwise Disjoint ∧ (∀ e, e ∈ G.edgeSet ↔ ∃ S ∈ L, e ∈ S) ∧
      ∀ S ∈ L, S.card = 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ S = p.edges.toFinset) := by
  intro V _ _ G
  exact CyclePartitionProof.EGThirtySeven.cycle_partition G
