import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanTangentline : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a b u : ℝ) (q r : E), u = s * (s - 27 * a) + 41 * b ^ 2 → dist q r = u → u - 41 * b ^ 2 = s * (s - 27 * a) ∧ u = s ^ 2 - 27 * s * a + 41 * b ^ 2 ∧ p.d q r = s * (s - 27 * a) + 41 * b ^ 2)) := by
  intro E _ _ p hp
  intros
  rw [hp]
  subst_vars
  repeat' constructor
  all_goals first | linarith | ring
