import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Minor
import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Two


noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

/- Sebastian Sonntag, PROOF_OMEGA. Each difference assignment
   admits exactly two completions when injective. -/
theorem count (ho : Odd p) (b : ℕ) (hb : 1 ≤ b) (hlt : b < p) :
    ∃ e : ℂ, e ≠ 0 ∧ (b = 1 → e = 1) ∧ (b = p-1 → e = -1) ∧
    phi (atom (0 : ZMod p)) (atom (b : ZMod p)) = 2 * e * (lifts p (cod b) : ℂ) := by
  obtain ⟨e,he,h₁,h₂,h⟩ := minor ho b hb hlt
  refine ⟨e,he,h₁,h₂,?_⟩
  unfold phi lifts
  simp_rw [h]
  rw [sum_comm, Int.cast_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  let f : Fin (p-2) → ZMod p := fun i => cod b (τ i) - dom i
  rw [← sum_filter, sum_const, nsmul_eq_mul, two ho f]
  by_cases hi : Function.Injective f
  · rw [ite_eq_left hi, ite_eq_left hi]
    push_cast
    ring
  · rw [ite_eq_right hi, ite_eq_right hi]
    simp
