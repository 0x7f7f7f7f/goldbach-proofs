import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanRadius : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b d u : ℝ) (q r : E), u = a ^ 2 * (d + 17) + 13 * b ^ 2 * d → dist q r = u → u - 13 * b ^ 2 * d = a ^ 2 * (d + 17) ∧ u = d * (a ^ 2 + 13 * b ^ 2) + 17 * a ^ 2 ∧ p.d q r = a ^ 2 * (d + 17) + 13 * b ^ 2 * d)) := by
  intro E _ _ p hp
  intro a b d u q r hu hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]; ring
  · rw [hu]; ring
  · rw [hp q r, hd, hu]
