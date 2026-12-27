import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanAcute : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c u : ℝ) (q r : E), u = 19 * a * b + 23 * b * c + 29 * c * a → dist q r = u → u - 19 * a * b = 23 * b * c + 29 * c * a ∧ u - 29 * c * a = 19 * a * b + 23 * b * c ∧ p.d q r = 19 * a * b + 23 * b * c + 29 * c * a)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
