import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanChord : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c u : ℝ) (q r : E), u = 17 * a * b + 19 * b * c + 23 * c * a → dist q r = u → u - 17 * a * b = 19 * b * c + 23 * c * a ∧ u - 23 * c * a = 17 * a * b + 19 * b * c ∧ p.d q r = 17 * a * b + 19 * b * c + 23 * c * a)) := by
  intro E _ _ p hd
  simp only [hd]
  intros
  subst_vars
  repeat' apply And.intro
  all_goals first
    | assumption
    | rfl
    | (solve | ring)
    | linarith
    | (solve | congr 1; linarith)
    | (solve | field_simp; linarith)
    | (solve | apply (div_eq_iff (by positivity : Real.sqrt 3 ≠ 0)).2; rw [← sq, Real.sq_sqrt (by norm_num)])
    | (solve | ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring)
    | nlinarith
