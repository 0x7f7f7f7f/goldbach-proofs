import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Diag
import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Slice


noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

/- The two-column Fourier reduction of Sebastian Sonntag can be inverted
   after averaging over a translation of just the first column. -/
private lemma relation (ho : Odd p) (t : ZMod p) :
    phi (wave (-t)) (wave t) = (p : ℂ) * phi (atom 0) (wave t) := by
  rw [left_sum]
  have h (x : ZMod p) : wave (-t) x * phi (atom x) (wave t) = phi (atom 0) (wave t) := by
    rw [move ho, ← mul_assoc]
    simp [wave, ← AddChar.map_add_eq_mul]
  simp_rw [h]
  simp [ZMod.card]

private lemma amps (ho : Odd p)
    (bare : ∀ a b : ZMod p → ℂ, (mat a b 0).det = a 0 * b 1 - a 1 * b 0)
    (t : ZMod p) :
    (p : ℂ) * phi (atom 0) (wave t) = amp p * (wave t 1 - wave t (-1)) := by
  rw [← relation ho]
  by_cases h : t = 0
  · subst t
    rw [neg_zero]
    have he : phi (wave (0 : ZMod p)) (wave 0) = 0 := by
      apply sum_eq_zero
      intro σ _
      apply Matrix.det_zero_of_column_eq zero_ne_one
      intro i
      simp [mat]
    simp [he, wave]
  rw [diag ho t h, bare]
  simp [wave]

theorem recover (ho : Odd p)
    (bare : ∀ a b : ZMod p → ℂ, (mat a b 0).det = a 0 * b 1 - a 1 * b 0)
    (x : ZMod p) : (p : ℂ) * phi (atom 0) (atom x) =
      amp p * ((if x = 1 then 1 else 0) - (if x = -1 then 1 else 0)) := by
  let f : ZMod p → ℂ := fun x => (p : ℂ) * phi (atom 0) (atom x)
  let g : ZMod p → ℂ := fun x => amp p * (atom 1 x - atom (-1) x)
  suffices f = g from congrFun this x
  apply ZMod.dft.injective
  funext t
  have f1 : ZMod.dft f t = (p : ℂ) * phi (atom 0) (wave (-t)) := by
    rw [ZMod.dft_apply, right_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [f, smul_eq_mul, wave, neg_mul, mul_comm t j]
    ring
  rw [f1, amps ho bare, ZMod.dft_apply]
  simp [g, wave, atom, mul_sub, mul_ite, sum_sub_distrib]
  ring
