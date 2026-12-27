import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixReadingFields :
    (∀ (W : Conjectures.Bsd.SeedC03.Coh) (ob : Conjectures.Bsd.MegaC14C15.Mold → Prop) (adm : {X Y : Conjectures.Bsd.MegaC14C15.Mold} → Conjectures.Bsd.MegaC14C15.Mold.Mat X Y → Prop) (R : Conjectures.Bsd.MegaC14C15.Coh.Reading W ob adm) (X Y : Conjectures.Bsd.MegaC14C15.Mold), R.obj 1 = 1 ∧ R.obj (X + Y) = Conjectures.Bsd.SeedC03.Sheet.Ob.plus (R.obj X) (R.obj Y) ∧ R.obj (X * Y) = R.obj X * R.obj Y ∧ (ob X → W.Neutral (R.obj X)) ∧ (ob X → R.map (Conjectures.Bsd.MegaC14C15.Mold.id X) = (W.η.ob (R.obj X)).id) ∧ (R.ultra : Filter ℕ) ≤ Conjectures.Bsd.SeedEcTower.divFilter) := by
  intro W ob adm R X Y
  exact ⟨R.obj_one, R.obj_add X Y, R.obj_mul X Y, R.neutral, R.map_id, R.ultra_le⟩
