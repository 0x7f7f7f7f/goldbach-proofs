import Conjectures.ArxivProblems.FourHomogeneous.Part84

/-!
## Four colours for cubic graphs with two colours at each open neighbourhood

We use the general strategy of August Norman, Hexagon 2612.08707v1,
and his public mathematical account dated 22 December 2026. This includes
the strengthening to graphs of maximum degree three, the use of a marked
boundary and the division by shortest even circuit. We constructed the
proofs, the reductions, the finite data and their verification independently.

The conjecture of Lužar and Soták considered here assumes the existence of
a proper colouring with the prescribed neighbourhood counts. It permits
a complete change of colours. It makes no connectedness assumption.

The proof starts at Chroma.Frame.four_of_long. Its remaining obstruction
is eliminated by Chroma.HighMark.end_long. In the latter, the two finite
closure statements describe the allowable shapes of branches and central
blocks. Their proofs apply to every placement in the original graph.
-/
theorem Conjectures.ArxivProblems.FourHomogeneous : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree 3 → (∃ f : V → ℕ, (∀ x y, G.Adj x y → f x ≠ f y) ∧ ∀ x, ((G.neighborFinset x).image f).card=2) → (∃ f : V → Fin 4, (∀ x y, G.Adj x y → f x ≠ f y) ∧ ∀ x, ((G.neighborFinset x).image f).card=2)) := by
  classical
  intro V _ G _ d h
  have complete : ∀ k, 79 ≤ k → k < 83 →
      Chroma.HighMark.SubClosed k ∧ Chroma.HighMark.CenterClosed k :=
    fun _ a b => ⟨Chroma.HighMark.sub_closed a b, Chroma.HighMark.center_closed a b⟩
  exact Chroma.Frame.four_of_long (fun H s => Chroma.HighMark.end_long complete s) G d h
