import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanEulerlinepoint : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c u : ℝ) (q r : E), u = 73 * a ^ 2 + 79 * b ^ 2 + 83 * c ^ 2 → dist q r = u → u - 83 * c ^ 2 = 73 * a ^ 2 + 79 * b ^ 2 ∧ u - 73 * a ^ 2 = 79 * b ^ 2 + 83 * c ^ 2 ∧ p.d q r = 73 * a ^ 2 + 79 * b ^ 2 + 83 * c ^ 2)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
