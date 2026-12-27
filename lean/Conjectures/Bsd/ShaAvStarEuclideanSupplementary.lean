import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanSupplementary : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t u : ℝ) (q r : E), u = (12 * R - 9 * t) * (9 * R + 14 * t) → dist q r = u → u - 108 * R ^ 2 = 87 * R * t - 126 * t ^ 2 ∧ u + 126 * t ^ 2 = 108 * R ^ 2 + 87 * R * t ∧ p.d q r = (12 * R - 9 * t) * (9 * R + 14 * t)) := by
  intro E _ _ p hd R t u q r hu hdist
  refine ⟨by rw [hu]; ring, by rw [hu]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
