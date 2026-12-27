import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixZoneOverClosure :
    (∀ {r : Conjectures.Bsd.SeedC03.RP} (g : Conjectures.Bsd.SeedC03.Ground) (S T : Conjectures.Bsd.MegaC14C15.Zone r), S.Over g → T.Over g → (S ⊔ T).Over g ∧ (S ⊓ T).Over g ∧ Sᶜ.Over g ∧ (S \ T).Over g ∧ (⊤ : Conjectures.Bsd.MegaC14C15.Zone r).Over g ∧ (⊥ : Conjectures.Bsd.MegaC14C15.Zone r).Over g) := by
  intro r g S T hS hT
  refine ⟨fun u u' h => ?_, fun u u' h => ?_,
    fun u u' h => ?_, fun u u' h => ?_,
    fun u u' h => Iff.rfl, fun u u' h => Iff.rfl⟩
  · show (u ∈ S ∨ u ∈ T) ↔ (u' ∈ S ∨ u' ∈ T)
    rw [hS h, hT h]
  · show (u ∈ S ∧ u ∈ T) ↔ (u' ∈ S ∧ u' ∈ T)
    rw [hS h, hT h]
  · show (¬ u ∈ S) ↔ (¬ u' ∈ S)
    rw [hS h]
  · show (u ∈ S ∧ ¬ u ∈ T) ↔ (u' ∈ S ∧ ¬ u' ∈ T)
    rw [hS h, hT h]
