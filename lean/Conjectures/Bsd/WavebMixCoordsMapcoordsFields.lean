import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixCoordsMapcoordsFields :
    ((∀ (W : Conjectures.Bsd.SeedC03.Coh) [Conjectures.Bsd.MegaC14C15.Coh.Coords W], ∃ L : Conjectures.Bsd.MegaC14C15.Coh.Lit W ⊤, L = Conjectures.Bsd.MegaC14C15.Coh.Coords.coords ∧ Conjectures.Bsd.MegaC14C15.Coh.LitAgrees L) ∧ (∀ (W V : Conjectures.Bsd.SeedC03.Coh) [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [Conjectures.Bsd.MegaC14C15.Coh.Coords V] (F : W.Map V) [Conjectures.Bsd.MegaC14C15.Coh.MapCoords F], Conjectures.Bsd.MegaC14C15.Coh.PreservesLit F Conjectures.Bsd.MegaC14C15.Coh.Coords.coords Conjectures.Bsd.MegaC14C15.Coh.Coords.coords ∧ ∀ {r : Conjectures.Bsd.SeedC03.RP} (S : Conjectures.Bsd.MegaC14C15.Zone r) {A : W.C.Ob}, (W.place r).Local A → F.c.arr (Conjectures.Bsd.MegaC14C15.Coh.project W S A) = Conjectures.Bsd.MegaC14C15.Coh.project V S (F.c.ob A))) := by
  refine ⟨fun W _ => ⟨_, rfl, Conjectures.Bsd.MegaC14C15.Coh.Coords.agrees⟩, ?_⟩
  intro W V _ _ F _
  refine ⟨Conjectures.Bsd.MegaC14C15.Coh.MapCoords.lit, ?_⟩
  intro r S A hA
  exact Conjectures.Bsd.MegaC14C15.Coh.MapZonal.pr S hA
