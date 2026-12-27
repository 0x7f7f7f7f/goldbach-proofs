import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanPerpendicular : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a b c u : ℝ) (q r : E), u = s * (s - 15 * a) + 13 * b ^ 2 + 9 * c ^ 2 → dist q r = u → u - 9 * c ^ 2 = s * (s - 15 * a) + 13 * b ^ 2 ∧ u = s ^ 2 - 15 * s * a + 13 * b ^ 2 + 9 * c ^ 2 ∧ p.d q r = s * (s - 15 * a) + 13 * b ^ 2 + 9 * c ^ 2) := by
  intro E _ _ p hd s a b c u q r hu hdist
  refine ⟨by rw [hu]; ring, by rw [hu]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
