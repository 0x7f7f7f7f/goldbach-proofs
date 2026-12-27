import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanExcirclepoint : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a b c u : ℝ) (q r : E), u = s * (s - 19 * a) + 17 * b ^ 2 + 13 * c ^ 2 → dist q r = u → u - 13 * c ^ 2 = s * (s - 19 * a) + 17 * b ^ 2 ∧ u = s ^ 2 - 19 * s * a + 17 * b ^ 2 + 13 * c ^ 2 ∧ p.d q r = s * (s - 19 * a) + 17 * b ^ 2 + 13 * c ^ 2)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
