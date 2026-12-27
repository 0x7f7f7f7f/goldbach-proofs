import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanIncirclepoint : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b u : ℝ) (q r : E), u = (19 * a - 12 * b) ^ 2 + 33 * b ^ 2 → dist q r = u → u - 33 * b ^ 2 = (19 * a - 12 * b) ^ 2 ∧ u = 361 * a ^ 2 - 456 * a * b + 177 * b ^ 2 ∧ p.d q r = (19 * a - 12 * b) ^ 2 + 33 * b ^ 2)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
