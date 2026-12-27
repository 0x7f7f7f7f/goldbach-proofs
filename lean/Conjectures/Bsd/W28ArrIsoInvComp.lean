import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine

import Conjectures.Bsd.ClosureC04RTheory.Compat
open Conjectures.Bsd.SeedC03.Sheet

theorem Conjectures.Bsd.W28ArrIsoInvComp : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f : C.Arr}, f.Iso → f.inv.comp f = f.src.id ∧ f.comp f.inv = f.tgt.id ∧ f.inv.Epi) := by
  intro C f hf
  have h : Arr.comp f f.inv = f.tgt.id :=
    Conjectures.Bsd.C04RTheoryCompat.comp_into hf.1 rfl (by rw [Ob.im_id, hf.2])
  have k : Arr.comp f.inv f = f.src.id :=
    hf.1.cancel (by rw [Arr.tgt_comp, Arr.tgt_inv]) (Ob.tgt_id _)
      (by rw [← Arr.comp_assoc, h, Arr.id_comp rfl, Arr.comp_id rfl])
  exact ⟨k, h, Arr.epi_of_right_inv (g := f) (by rw [k, Arr.tgt_inv])⟩
