import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanHeronian : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d u : ℝ) (q r : E), u = 21 * a ^ 2 + 25 * b ^ 2 + 33 * c ^ 2 + 35 * d ^ 2 → dist q r = u → u - 35 * d ^ 2 = 21 * a ^ 2 + 25 * b ^ 2 + 33 * c ^ 2 ∧ u - 21 * a ^ 2 = 25 * b ^ 2 + 33 * c ^ 2 + 35 * d ^ 2 ∧ p.d q r = 21 * a ^ 2 + 25 * b ^ 2 + 33 * c ^ 2 + 35 * d ^ 2) := by
  intro E _ _ p hd a b c d u q r hu hdist
  refine ⟨by rw [hu]; ring, by rw [hu]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
