import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanApex : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b d u : ℝ) (q r : E), u = a ^ 2 * (d + 23) + 19 * b ^ 2 * d → dist q r = u → u - 19 * b ^ 2 * d = a ^ 2 * (d + 23) ∧ u = d * (a ^ 2 + 19 * b ^ 2) + 23 * a ^ 2 ∧ p.d q r = a ^ 2 * (d + 23) + 19 * b ^ 2 * d)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
