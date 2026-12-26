import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanLhuilier : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a u : ℝ) (q r : E), u = s * (s - a) → dist q r = u → u = s ^ 2 - s * a ∧ u + s * a = s ^ 2 ∧ p.d q r = s * (s - a))) := by
  intro E _ _ p hd
  intros
  simp_all
  repeat' apply And.intro <;> first | ring | linarith | (subst_vars; ring) | nlinarith | (field_simp; ring)
