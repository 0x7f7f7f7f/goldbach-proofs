import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixMapzonalFields :
    ((∀ (W V : Conjectures.Bsd.SeedC03.Coh) [Conjectures.Bsd.MegaC14C15.Coh.Zonal W] [Conjectures.Bsd.MegaC14C15.Coh.Zonal V] (F : W.Map V) [Conjectures.Bsd.MegaC14C15.Coh.MapZonal F], Conjectures.Bsd.SeedC03.Coh.Map.Here F ∧ (∀ r : Conjectures.Bsd.SeedC03.RP, F.SpecPlaces (W.place r) (V.place r)) ∧ (∀ {r : Conjectures.Bsd.SeedC03.RP} (S : Conjectures.Bsd.MegaC14C15.Zone r) {A : W.C.Ob}, (W.place r).Local A → F.c.arr (Conjectures.Bsd.MegaC14C15.Coh.project W S A) = Conjectures.Bsd.MegaC14C15.Coh.project V S (F.c.ob A))) ∧ (∀ (W V : Conjectures.Bsd.SeedC03.Coh) [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [Conjectures.Bsd.MegaC14C15.Coh.Coords V] (F : W.Map V) [Conjectures.Bsd.MegaC14C15.Coh.MapCoords F], Conjectures.Bsd.MegaC14C15.Coh.MapZonal F ∧ Conjectures.Bsd.SeedC03.Coh.Map.Here F)) := by
  refine ⟨fun W V _ _ F _ => ⟨inferInstance,
    fun r => (inferInstance : Conjectures.Bsd.SeedC03.Coh.Map.Here F).places r,
    fun {r} S {A} hA => Conjectures.Bsd.MegaC14C15.Coh.MapZonal.pr S hA⟩,
    fun W V _ _ F _ => ⟨inferInstance, inferInstance⟩⟩
