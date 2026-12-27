import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixReadingMapFields :
    (∀ (W : Conjectures.Bsd.SeedC03.Coh) (ob : Conjectures.Bsd.MegaC14C15.Mold → Prop) (adm : {X Y : Conjectures.Bsd.MegaC14C15.Mold} → Conjectures.Bsd.MegaC14C15.Mold.Mat X Y → Prop) (R : Conjectures.Bsd.MegaC14C15.Coh.Reading W ob adm) (X Y Z T : Conjectures.Bsd.MegaC14C15.Mold) (A A2 : Conjectures.Bsd.MegaC14C15.Mold.Mat X Y) (Bm : Conjectures.Bsd.MegaC14C15.Mold.Mat Y Z) (C : Conjectures.Bsd.MegaC14C15.Mold.Mat Z T), Conjectures.Bsd.SeedC03.Sheet.Arr.On (R.map A) (W.η.ob (R.obj X)) (W.η.ob (R.obj Y)) ∧ (adm A → adm A2 → R.map (A + A2) = R.map A + R.map A2) ∧ (adm Bm → adm A → R.map (Conjectures.Bsd.MegaC14C15.Mold.Mat.comp Bm A) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (R.map Bm) (R.map A)) ∧ (adm A → adm C → R.map (Conjectures.Bsd.MegaC14C15.Mold.Mat.ten A C) = R.map A * R.map C) ∧ (ob X → ob Y → Conjectures.Bsd.MegaC14C15.Mold.grade X = Conjectures.Bsd.MegaC14C15.Mold.grade Y → R.map (Conjectures.Bsd.MegaC14C15.Mold.fst X Y) = Conjectures.Bsd.SeedC03.Sheet.Ob.fst (W.η.ob (R.obj X)) (W.η.ob (R.obj Y))) ∧ (ob X → ob Y → Conjectures.Bsd.MegaC14C15.Mold.grade X = Conjectures.Bsd.MegaC14C15.Mold.grade Y → R.map (Conjectures.Bsd.MegaC14C15.Mold.snd X Y) = Conjectures.Bsd.SeedC03.Sheet.Ob.snd (W.η.ob (R.obj X)) (W.η.ob (R.obj Y))) ∧ (ob X → ob Y → R.map (Conjectures.Bsd.MegaC14C15.Mold.swap X Y) = Conjectures.Bsd.SeedC03.Sheet.Ob.swap (W.η.ob (R.obj X)) (W.η.ob (R.obj Y))) ∧ (ob X → R.map (Conjectures.Bsd.MegaC14C15.Mold.lunit X) = (W.η.ob (R.obj X)).id) ∧ (ob X → R.map (Conjectures.Bsd.MegaC14C15.Mold.runit X) = (W.η.ob (R.obj X)).id) ∧ (ob X → ob Y → ob Z → R.map (Conjectures.Bsd.MegaC14C15.Mold.assoc X Y Z) = (W.η.ob (R.obj X) * W.η.ob (R.obj Y) * W.η.ob (R.obj Z)).id)) := by
  intro W ob adm R X Y Z T A A2 Bm C
  exact ⟨R.map_on A, R.map_add, R.map_comp, R.map_ten, R.map_fst,
    R.map_snd, R.map_swap, R.map_lunit, R.map_runit, R.map_assoc⟩
