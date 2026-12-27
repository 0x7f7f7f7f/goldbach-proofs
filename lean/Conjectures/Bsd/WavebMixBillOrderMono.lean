import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBillOrderMono :
    (∀ (d e f : Conjectures.Bsd.MegaC14C15.Bill), d ≤ d ∧ (d ≤ e → e ≤ f → d ≤ f) ∧ (d ≤ e → d + f ≤ e + f) ∧ (d ≤ e → f + d ≤ f + e) ∧ (d ≤ e → -e ≤ -d) ∧ (∀ t : ℝ, 0 ≤ t → d ≤ e → t • d ≤ t • e)) := by
  intro d e f
  refine ⟨fun {q} u => le_rfl,
    fun h1 h2 {q} u => le_trans (h1 u) (h2 u),
    fun h {q} u => by
      show d u + f u ≤ e u + f u
      have hu := h u
      linarith,
    fun h {q} u => by
      show f u + d u ≤ f u + e u
      have hu := h u
      linarith,
    fun h {q} u => by
      show -(e u) ≤ -(d u)
      have hu := h u
      linarith,
    fun t ht h {q} u => by
      show t • d u ≤ t • e u
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h u) ht⟩
