import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanPtolemaic : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a b c u : ℝ) (q r : E), u = s * (s - 13 * a) + 11 * b ^ 2 + 7 * c ^ 2 → dist q r = u → u - 7 * c ^ 2 = s * (s - 13 * a) + 11 * b ^ 2 ∧ u = s ^ 2 - 13 * s * a + 11 * b ^ 2 + 7 * c ^ 2 ∧ p.d q r = s * (s - 13 * a) + 11 * b ^ 2 + 7 * c ^ 2)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
