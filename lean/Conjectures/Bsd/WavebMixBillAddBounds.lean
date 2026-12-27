import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBillAddBounds :
    (∀ (d e : Conjectures.Bsd.MegaC14C15.Bill), (0 ≤ e → d ≤ d + e) ∧ (0 ≤ d → e ≤ d + e) ∧ (d ≤ e → d - e ≤ 0) ∧ (d ≤ e → 0 ≤ e - d)) := by
  intro d e
  refine ⟨fun h {q} u => by
      show d u ≤ d u + e u
      have hu : (0 : ℝ) ≤ e u := h u
      linarith,
    fun h {q} u => by
      show e u ≤ d u + e u
      have hu : (0 : ℝ) ≤ d u := h u
      linarith,
    fun h {q} u => by
      show d u - e u ≤ (0 : ℝ)
      have hu := h u
      linarith,
    fun h {q} u => by
      show (0 : ℝ) ≤ e u - d u
      have hu := h u
      linarith⟩
