import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.SteinerFourFiveTwentyOne.PairGlue : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ L H : Finset (Finset (Fin 21)),
        ∀ D : Finset (Fin 21) → Finset (Finset (Fin 21)),
          (∀ Q ∈ X.powersetCard 4, Q ∉ L → ∃ e ∈ H, e ⊆ Q) →
          (∀ e ∈ H, ((H.biUnion D).filter (fun U => e ⊆ U)) = D e) →
          (∀ e ∈ H, ∀ U ∈ D e, U ⊆ X ∧ U.card = 5 ∧ ∀ R ∈ L, ¬ R ⊆ U) →
          (∀ e ∈ H, ∀ Q ∈ X.powersetCard 4, e ⊆ Q → Q ∉ L →
            ∃! U, U ∈ D e ∧ Q ⊆ U) →
          (∀ U ∈ H.biUnion D, U ⊆ X ∧ U.card = 5 ∧ ∀ R ∈ L, ¬ R ⊆ U) ∧
          (∀ Q ∈ X.powersetCard 4, Q ∉ L → ∃! U, U ∈ H.biUnion D ∧ Q ⊆ U)) := by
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
