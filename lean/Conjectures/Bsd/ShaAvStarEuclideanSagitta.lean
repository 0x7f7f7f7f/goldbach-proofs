import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanSagitta : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a b c u : ℝ) (q r : E), u = s * (s - 11 * a) + 7 * b ^ 2 + 5 * c ^ 2 → dist q r = u → u - 5 * c ^ 2 = s * (s - 11 * a) + 7 * b ^ 2 ∧ u = s ^ 2 - 11 * s * a + 7 * b ^ 2 + 5 * c ^ 2 ∧ p.d q r = s * (s - 11 * a) + 7 * b ^ 2 + 5 * c ^ 2)) := by
  intro E _ _ p hp
  intro s a b c u q r hu hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]; ring
  · rw [hu]; ring
  · rw [hp q r, hd, hu]
