import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanMackay : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t s u : ℝ) (q r : E), u = R ^ 2 + 6 * t ^ 2 - 4 * s * t → dist q r = u → u - R ^ 2 = 6 * t ^ 2 - 4 * s * t ∧ u + 4 * s * t = R ^ 2 + 6 * t ^ 2 ∧ p.d q r = R ^ 2 + 6 * t ^ 2 - 4 * s * t)) := by
  intros
  repeat' apply And.intro <;> (intros; simp_all <;> first | ring1 | linarith | nlinarith | grind | (field_simp <;> ring1))
