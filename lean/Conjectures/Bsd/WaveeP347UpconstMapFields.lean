import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347UpconstMapFields :
    (∀ {ι : Type} [Small.{1} ι] [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (U : Ultrafilter ι) (C : Conjectures.Bsd.SeedC03.Sheet) [C.Length] (X Y : C.Ob) (f : C.Arr), (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).Dom X ∧ (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).Dom 0 ∧ (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).Dom (Conjectures.Bsd.SeedC03.Sheet.Ob.plus X Y) ∧ (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).ob X = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.ob (fun _ => X) ∧ (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr f = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.arr (fun _ => f) ∧ ((Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr f).src = (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).ob f.src ∧ ((Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr f).tgt = (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).ob f.tgt ∧ (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr X.id = ((Conjectures.Bsd.LowerWaveEV1.upConstMap U C).ob X).id) := by
  intro ι _ _ U C _ X Y f
  exact ⟨trivial, (upConstMap U C).dom_zero,
    (upConstMap U C).dom_plus trivial trivial, rfl, rfl,
    (upConstMap U C).src_arr f, (upConstMap U C).tgt_arr f,
    (upConstMap U C).arr_id' X trivial⟩
