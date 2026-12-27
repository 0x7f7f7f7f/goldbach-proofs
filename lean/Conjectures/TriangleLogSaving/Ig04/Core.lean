import Mathlib
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Tent

noncomputable section
namespace Ig04Core

def β : ℝ := 1/2 + 1/(2 * 10^22)

def normT : ℝ := (Real.exp (-β/4) - 1)^2 / (β^2 * Quarter.normal)

lemma beta_gt : 1 / 2 < β := by norm_num [β]
lemma beta_lt : β < 2 / 3 := by norm_num [β]
lemma beta_pos : 0 < β := by linarith [beta_gt]

lemma normT_pos : 0 < normT := by
  have h : 0 < β := beta_pos
  have he : Real.exp (-β/4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he.ne)) (mul_pos (sq_pos_of_pos h) Quarter.normal_pos)

def scaled (T : ℝ) := Real.exp (β*T) / normT
@[simp] lemma scaled_pos (T : ℝ) : 0 < scaled T := div_pos (Real.exp_pos _) normT_pos

def seedM (T : ℝ) (s : ℂ) : ℂ :=
  (scaled T : ℂ) * Complex.exp (-s*T) * Quarter.W (-s)

open scoped ComplexConjugate

structure Spectrum (T a c : ℝ) (z : ℂ) : Prop where
  hs : 1 / 2 < z.re
  hs' : z.re ≤ 2 / 3
  ht : 0 < z.im
  ht' : z.im ≤ 1 / 4
  hc : 1 / 2 < c
  ha : z.re < a
  hg : c + a < 2 * z.re
  hβ : β < a
  small : ‖seedM T (a : ℂ)‖ < 1
  pair : ∀ s : ℂ, c ≤ s.re → (1 + seedM T s = 0 ↔ s = z ∨ s = conj z)
  simple : ∀ s : ℂ, c ≤ s.re → 1 + seedM T s = 0 → deriv (seedM T) s ≠ 0

end Ig04Core
