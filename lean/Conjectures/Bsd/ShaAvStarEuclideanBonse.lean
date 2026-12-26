import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanBonse : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b u : ℝ) (q r : E), a + b ≠ 0 → u = a * b / (a + b) → dist q r = u → u * (a + b) = a * b ∧ (a + b) * u - a * b = 0 ∧ p.d q r = a * b / (a + b))) := by
  intro E _ _ p hd a b u q r hn hu hr
  have h : u * (a+b) = a*b := by rw [hu, div_mul_cancel₀ _ hn]
  exact ⟨h, by rw [mul_comm (a+b), h, sub_self], (hd q r).trans (hr.trans hu)⟩
