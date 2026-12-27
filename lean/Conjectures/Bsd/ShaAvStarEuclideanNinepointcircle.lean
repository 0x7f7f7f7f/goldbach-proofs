import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanNinepointcircle : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t u : ℝ) (q r : E), u = (21 * R + 13 * t) ^ 2 → dist q r = u → u - 441 * R ^ 2 = 546 * R * t + 169 * t ^ 2 ∧ u = 441 * R ^ 2 + 13 * t * (42 * R + 13 * t) ∧ p.d q r = (21 * R + 13 * t) ^ 2)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
