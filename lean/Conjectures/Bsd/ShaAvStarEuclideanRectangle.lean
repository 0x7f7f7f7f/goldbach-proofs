import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanRectangle : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t s u : ℝ) (q r : E), u = 23 * R ^ 2 + 43 * t ^ 2 - 31 * s * t → dist q r = u → u - 23 * R ^ 2 = 43 * t ^ 2 - 31 * s * t ∧ u + 31 * s * t = 23 * R ^ 2 + 43 * t ^ 2 ∧ p.d q r = 23 * R ^ 2 + 43 * t ^ 2 - 31 * s * t) := by
  intro E _ _ p hd R t s u q r hu hdist
  refine ⟨by rw [hu]; ring, by rw [hu]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
