import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBillLatticeBounds :
    (∀ (d e : Conjectures.Bsd.MegaC14C15.Bill), d ⊓ e ≤ d ∧ d ⊓ e ≤ e ∧ d ≤ d ⊔ e ∧ e ≤ d ⊔ e ∧ d ⊓ d = d ∧ d ⊔ d = d ∧ d ⊓ e = e ⊓ d ∧ d ⊔ e = e ⊔ d) := by
  intro d e
  refine ⟨fun {q} u => inf_le_left, fun {q} u => inf_le_right,
    fun {q} u => le_sup_left, fun {q} u => le_sup_right,
    le_antisymm (fun {q} u => inf_le_left)
      (fun {q} u => le_inf le_rfl le_rfl),
    le_antisymm (fun {q} u => sup_le le_rfl le_rfl)
      (fun {q} u => le_sup_left),
    le_antisymm (fun {q} u => by
        show d u ⊓ e u ≤ e u ⊓ d u
        rw [inf_comm])
      (fun {q} u => by
        show e u ⊓ d u ≤ d u ⊓ e u
        rw [inf_comm]),
    le_antisymm (fun {q} u => by
        show d u ⊔ e u ≤ e u ⊔ d u
        rw [sup_comm])
      (fun {q} u => by
        show e u ⊔ d u ≤ d u ⊔ e u
        rw [sup_comm])⟩
