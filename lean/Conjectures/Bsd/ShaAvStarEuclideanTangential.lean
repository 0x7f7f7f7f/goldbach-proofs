import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanTangential : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a b u : ℝ) (q r : E), u = s * (s - 23 * a) + 37 * b ^ 2 → dist q r = u → u - 37 * b ^ 2 = s * (s - 23 * a) ∧ u = s ^ 2 - 23 * s * a + 37 * b ^ 2 ∧ p.d q r = s * (s - 23 * a) + 37 * b ^ 2)) := by
  intro E _ _ p hp s a b u q r hu hdist
  have hpd : p.d q r = dist q r := hp q r
  subst u
  refine ⟨by ring, by ring, ?_⟩
  rw [hpd, hdist]
