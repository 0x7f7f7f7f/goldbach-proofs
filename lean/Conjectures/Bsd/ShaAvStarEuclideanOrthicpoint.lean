import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanOrthicpoint : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d u : ℝ) (q r : E), u = 61 * a ^ 2 + 67 * b ^ 2 + 71 * c ^ 2 + 73 * d ^ 2 → dist q r = u → u - 73 * d ^ 2 = 61 * a ^ 2 + 67 * b ^ 2 + 71 * c ^ 2 ∧ u - 61 * a ^ 2 = 67 * b ^ 2 + 71 * c ^ 2 + 73 * d ^ 2 ∧ p.d q r = 61 * a ^ 2 + 67 * b ^ 2 + 71 * c ^ 2 + 73 * d ^ 2)) := by
  intro E _ _ p hp
  intros
  repeat' first | apply And.intro
  all_goals grind
