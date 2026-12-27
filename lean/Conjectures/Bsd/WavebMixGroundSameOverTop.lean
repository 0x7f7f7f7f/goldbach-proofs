import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixGroundSameOverTop :
    (∀ {r : Conjectures.Bsd.SeedC03.RP} (v w : Conjectures.Bsd.SeedC03.Abs r), (Conjectures.Bsd.MegaC14C15.Ground.Same ⊤ v w ↔ v = w) ∧ (∀ Fn : Conjectures.Bsd.SeedC03.NF, Conjectures.Bsd.MegaC14C15.Ground.Same (Fn : Conjectures.Bsd.SeedC03.Ground) v w ↔ v.restr Fn = w.restr Fn) ∧ (∀ d : Conjectures.Bsd.MegaC14C15.Bill, d.Over ⊤) ∧ (∀ S : Conjectures.Bsd.MegaC14C15.Zone r, S.Over ⊤)) := by
  intro r v w
  refine ⟨Iff.rfl, fun Fn => Iff.rfl, fun d {q} u u' h => ?_,
    fun S u u' h => ?_⟩
  · rw [h]
  · rw [h]
