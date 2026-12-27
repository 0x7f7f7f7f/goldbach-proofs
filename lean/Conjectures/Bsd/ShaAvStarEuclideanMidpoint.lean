import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanMidpoint : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b u : ℝ) (q r : E), u = (16 * a - 9 * b) ^ 2 + 23 * b ^ 2 → dist q r = u → u - 23 * b ^ 2 = (16 * a - 9 * b) ^ 2 ∧ u = 256 * a ^ 2 - 288 * a * b + 104 * b ^ 2 ∧ p.d q r = (16 * a - 9 * b) ^ 2 + 23 * b ^ 2) := by
  intro E _ _ p hd a b u q r hu hdist
  refine ⟨by rw [hu]; ring, by rw [hu]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
