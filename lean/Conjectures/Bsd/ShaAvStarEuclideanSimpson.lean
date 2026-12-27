import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanSimpson : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t u : ℝ) (q r : E), u = (7 * R - 5 * t) * (4 * R + 9 * t) → dist q r = u → u - 28 * R ^ 2 = 43 * R * t - 45 * t ^ 2 ∧ u + 45 * t ^ 2 = 28 * R ^ 2 + 43 * R * t ∧ p.d q r = (7 * R - 5 * t) * (4 * R + 9 * t))) := by
  intro E _ _ p hp R t u q r hu hdist
  have hpd : p.d q r = dist q r := hp q r
  subst u
  refine ⟨by ring, by ring, ?_⟩
  rw [hpd, hdist]
