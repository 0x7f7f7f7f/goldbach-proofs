import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347UpconstMapIsoComp :
    (∀ {ι : Type} [Small.{1} ι] [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (U : Ultrafilter ι) (C : Conjectures.Bsd.SeedC03.Sheet) [C.Length] (f g : C.Arr), (Conjectures.Bsd.SeedC03.Sheet.Arr.Iso f → (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).Dom f.tgt) ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.Par f g → (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr (f + g) = (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr f + (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr g) ∧ (f.tgt = g.src → (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr g) ((Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr f))) := by
  intro ι _ _ U C _ f g
  exact ⟨fun hf => (upConstMap U C).dom_iso hf trivial,
    fun hp => (upConstMap U C).arr_add' f g hp trivial trivial,
    fun he => (upConstMap U C).arr_comp' g f he trivial trivial trivial⟩
