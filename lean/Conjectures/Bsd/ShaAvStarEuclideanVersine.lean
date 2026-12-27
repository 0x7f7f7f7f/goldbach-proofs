import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanVersine : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b u : ℝ) (q r : E), u = (14 * a + 9 * b) ^ 2 → dist q r = u → u - 196 * a ^ 2 = 252 * a * b + 81 * b ^ 2 ∧ u = 196 * a ^ 2 + 9 * b * (28 * a + 9 * b) ∧ p.d q r = (14 * a + 9 * b) ^ 2)) := by
  intro E _ _ p hp a b u q r hu hdist
  have hpd : p.d q r = dist q r := hp q r
  subst u
  refine ⟨by ring, by ring, ?_⟩
  rw [hpd, hdist]
