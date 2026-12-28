import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrdClose
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitAssemblyCount
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesFinal
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkLabels
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkKlBudget
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkPayoff

theorem Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount : (by
  classical
  exact
    let bad := fun m : ℕ => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q
    ∃ T : ℕ, ∀ X ≥ T,
      let A := (Finset.Ico X (2*X)).filter (fun m => Even m ∧ bad m ∧ bad (m+2))
      A.card ^ 9 ≤ X) := by
  obtain ⟨K, hK, hT⟩ := Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
  have geometry := AdjacentPair.Long.geometric_of_saving AdjacentPair.Projective.Stage.saving
  have translation := AdjacentPair.Long.translation_of_geometric geometry
  exact AdjacentPair.Walk.transfer
    (AdjacentPair.Ord.ordinary_of_twist hK hT translation AdjacentPair.Shares.witness)
