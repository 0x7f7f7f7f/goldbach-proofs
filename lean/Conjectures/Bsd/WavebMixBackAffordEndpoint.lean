import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBackAffordEndpoint :
    ((∀ [Conjectures.Bsd.LowerWaveBV1.C14BackGenericTheory] (C : Conjectures.Bsd.SeedC03.Sheet), (Conjectures.Bsd.MegaC14C15.Sheet.backKit C).Laws) ∧ (∀ [Conjectures.Bsd.LowerWaveBV1.C14BackGenericTheory] (W : Conjectures.Bsd.SeedC03.Coh) {A : W.C.Ob} {X : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut}, Conjectures.Bsd.MegaC14C15.Coh.BHost W A X → X ≤ (Conjectures.Bsd.MegaC14C15.Coh.H W A).full) ∧ (∀ [Conjectures.Bsd.LowerWaveBV1.C14BackGenericTheory] (W : Conjectures.Bsd.SeedC03.Coh) [W.Metric] {A : W.C.Ob} {X : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut}, Conjectures.Bsd.MegaC14C15.Coh.Regular W A X → Conjectures.Bsd.MegaC14C15.Coh.cost W A X = W.d A - W.deg A (Conjectures.Bsd.MegaC14C15.Sheet.obOrth (W.η.ob A) X)) ∧ (∀ [Conjectures.Bsd.LowerWaveBV1.C14BackGenericTheory] (W : Conjectures.Bsd.SeedC03.Coh) [W.Metric] {A : W.C.Ob} {X : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut}, Conjectures.Bsd.MegaC14C15.Coh.Free W A X → Conjectures.Bsd.MegaC14C15.Coh.cost W A X = 0) ∧ (∀ [Conjectures.Bsd.LowerWaveBV1.AffordableTransferBundle], Conjectures.Bsd.MegaC14C15.Coh.Affordable.API ∧ Conjectures.Bsd.MegaC14C15.Mix.EnergyService ∧ Conjectures.Bsd.MegaC14C15.Mix.TransferAPI) ∧ (∀ [Conjectures.Bsd.LowerWaveBV1.EndpointSplitDescentBundle], Conjectures.Bsd.MegaC14C15.Endpoint.Rectangle ∧ Conjectures.Bsd.MegaC14C15.Endpoint.AxisPatch ∧ Conjectures.Bsd.MegaC14C15.Endpoint.Splitting ∧ Conjectures.Bsd.MegaC14C15.Endpoint.Descent) ∧ (∀ (W : Conjectures.Bsd.SeedC03.Coh) {A : W.C.Ob} {X : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut}, Conjectures.Bsd.MegaC14C15.Coh.BHost W A X → W.Bundle A ∧ X ≤ (Conjectures.Bsd.MegaC14C15.Coh.H W A).full) ∧ ∀ (W : Conjectures.Bsd.SeedC03.Coh) {A : W.C.Ob} {X : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut}, Conjectures.Bsd.MegaC14C15.Coh.Free W A X → W.Neutral A ∧ Conjectures.Bsd.MegaC14C15.Coh.cost W A X = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ C
    exact LowerWaveBV1.C14BackGenericTheory.mirror_laws C
  · intro _ W A X h
    exact LowerWaveBV1.C14BackGenericTheory.bhost_le_full W h
  · intro _ W _ A X h
    exact LowerWaveBV1.C14BackGenericTheory.regular_bpre_cost W h
  · intro _ W _ A X h
    exact LowerWaveBV1.C14BackGenericTheory.free_zero_cost W h
  · intro _
    have h : LowerWaveBV1.AffordableTransferBundle := inferInstance
    exact ⟨h.affordable, h.energy, h.transfer⟩
  · intro _
    have h : LowerWaveBV1.EndpointSplitDescentBundle := inferInstance
    exact ⟨h.rectangle, h.axisPatch, h.splitting, h.descent⟩
  · intro W A X h
    exact ⟨h.bundle, h.le⟩
  · intro W A X h
    exact ⟨h.neutral, h.zero_cost⟩
