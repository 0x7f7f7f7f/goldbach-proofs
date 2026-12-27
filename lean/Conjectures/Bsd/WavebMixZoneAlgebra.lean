import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixZoneAlgebra :
    ((∀ {r : Conjectures.Bsd.SeedC03.RP} (S T : Conjectures.Bsd.MegaC14C15.Zone r) (v : Conjectures.Bsd.SeedC03.Abs r) (f : Prop → Prop → Prop) (g : Conjectures.Bsd.SeedC03.Ground), (v ∈ Conjectures.Bsd.MegaC14C15.Zone.zip f S T ↔ f (v ∈ S) (v ∈ T)) ∧ (v ∈ (⊤ : Conjectures.Bsd.MegaC14C15.Zone r) ↔ True) ∧ (v ∈ (⊥ : Conjectures.Bsd.MegaC14C15.Zone r) ↔ False) ∧ (v ∈ S ⊔ T ↔ v ∈ S ∨ v ∈ T) ∧ (v ∈ S ⊓ T ↔ v ∈ S ∧ v ∈ T) ∧ (v ∈ Sᶜ ↔ ¬ v ∈ S) ∧ (v ∈ S \ T ↔ v ∈ S ∧ ¬ v ∈ T) ∧ (v ∈ S ⇨ T ↔ (v ∈ S → v ∈ T)) ∧ (Conjectures.Bsd.MegaC14C15.Zone.Over S g ↔ ∀ ⦃w w' : Conjectures.Bsd.SeedC03.Abs r⦄, Conjectures.Bsd.MegaC14C15.Ground.Same g w w' → (w ∈ S ↔ w' ∈ S)) ∧ (∀ {q : Conjectures.Bsd.SeedC03.RP} (u : Conjectures.Bsd.SeedC03.Abs q), Conjectures.Bsd.MegaC14C15.Zone.Has S u ↔ ∃ e : q = r, (e ▸ u : Conjectures.Bsd.SeedC03.Abs r) ∈ S) ∧ S.bill v = @ite ℝ (Conjectures.Bsd.MegaC14C15.Zone.Has S v) (Classical.propDecidable _) 1 0 ∧ Conjectures.Bsd.MegaC14C15.Zone.weight S = S.bill.deg)) := by
  intro r S T v f g
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl,
    Iff.rfl, Iff.rfl, fun {q} u => Iff.rfl, rfl, rfl⟩
