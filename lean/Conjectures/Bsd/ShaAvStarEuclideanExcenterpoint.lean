import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanExcenterpoint : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d u : ℝ) (q r : E), u = 41 * a ^ 2 + 47 * b ^ 2 + 53 * c ^ 2 + 59 * d ^ 2 → dist q r = u → u - 59 * d ^ 2 = 41 * a ^ 2 + 47 * b ^ 2 + 53 * c ^ 2 ∧ u - 41 * a ^ 2 = 47 * b ^ 2 + 53 * c ^ 2 + 59 * d ^ 2 ∧ p.d q r = 41 * a ^ 2 + 47 * b ^ 2 + 53 * c ^ 2 + 59 * d ^ 2) := by
  intro E _ _ p hd a b c d u q r hu hdist
  refine ⟨by rw [hu]; ring, by rw [hu]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
