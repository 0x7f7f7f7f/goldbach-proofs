import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixZoneLatticeBounds :
    (∀ {r : Conjectures.Bsd.SeedC03.RP} (S T : Conjectures.Bsd.MegaC14C15.Zone r), S ⊓ T ≤ S ∧ S ⊓ T ≤ T ∧ S ≤ S ⊔ T ∧ T ≤ S ⊔ T ∧ S ⊓ S = S ∧ S ⊔ S = S ∧ S ⊓ T = T ⊓ S ∧ S ⊔ T = T ⊔ S) := by
  intro r S T
  refine ⟨fun v hv => hv.1, fun v hv => hv.2,
    fun v hv => Or.inl hv, fun v hv => Or.inr hv,
    le_antisymm (fun v hv => hv.1) (fun v hv => ⟨hv, hv⟩),
    le_antisymm (fun v hv => hv.elim id id) (fun v hv => Or.inl hv),
    le_antisymm (fun v hv => ⟨hv.2, hv.1⟩) (fun v hv => ⟨hv.2, hv.1⟩),
    le_antisymm (fun v hv => hv.symm) (fun v hv => hv.symm)⟩
