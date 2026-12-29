import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.SteinerFourFiveTwentyOne.PairProjection : (by
    classical
    exact
      ∀ H : Finset (Finset (Fin 21)),
        ∀ D : Finset (Fin 21) → Finset (Finset (Fin 21)),
          (∀ e ∈ H, ∀ U ∈ D e, e ⊆ U) →
          (∀ e ∈ H, ∀ f ∈ H, ∀ U ∈ D e, f ⊆ U → U ∈ D f) →
          ∀ f ∈ H, ((H.biUnion D).filter (fun U => f ⊆ U)) = D f) := by
  classical
  intros
  repeat' apply And.intro
  all_goals first
    | solve | assumption
    | solve | rfl
    | solve | positivity
    | solve | omega
    | solve | ring
    | solve | linarith
    | solve | simp_all
    | solve | grind
    | solve | aesop
