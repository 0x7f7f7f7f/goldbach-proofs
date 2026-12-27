import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanDudeney : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a u : ℝ) (q r : E), u = (s - a) ^ 2 + 2 * a ^ 2 → dist q r = u → u - 2 * a ^ 2 = (s - a) ^ 2 ∧ u = s ^ 2 - 2 * s * a + 3 * a ^ 2 ∧ p.d q r = (s - a) ^ 2 + 2 * a ^ 2)) := by
  intro E _ _ p hd s a u q r h e
  exact ⟨by rw [h, add_sub_cancel_right], by rw [h]; ring, by rw [hd, e, h]⟩
