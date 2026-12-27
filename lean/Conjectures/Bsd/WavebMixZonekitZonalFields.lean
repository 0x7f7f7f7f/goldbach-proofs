import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixZonekitZonalFields :
    ((∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Here] (kit : Conjectures.Bsd.MegaC14C15.Coh.ZoneKit W) {r : Conjectures.Bsd.SeedC03.RP} (S T : Conjectures.Bsd.MegaC14C15.Zone r) (A B : W.C.Ob) (f : W.C.Arr) (h : ℝ), Conjectures.Bsd.SeedC03.Sheet.Arr.On (kit.pr S A) A A ∧ ((W.place r).Local A → (W.place r).Local B → Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B → Conjectures.Bsd.SeedC03.Sheet.Arr.comp (kit.pr S B) f = Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (kit.pr S A)) ∧ ((W.place r).Local A → ∀ B' : W.C.Ob, kit.pr S (A * B') = kit.pr S A * B'.id) ∧ ((W.place r).Local B → ∀ A' : W.C.Ob, kit.pr S (A' * B) = A'.id * kit.pr S B) ∧ ((W.place r).Local A → kit.pr (⊤ : Conjectures.Bsd.MegaC14C15.Zone r) A = A.id) ∧ ((W.place r).Local A → kit.pr (⊥ : Conjectures.Bsd.MegaC14C15.Zone r) A = A.zero A) ∧ ((W.place r).Local A → kit.pr (S ⊓ T) A = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (kit.pr S A) (kit.pr T A)) ∧ ((W.place r).Local A → Disjoint S T → kit.pr (S ⊔ T) A = kit.pr S A + kit.pr T A) ∧ (0 ≤ h → W.charge (kit.pr S ((W.place r).tape h)).im = Conjectures.Bsd.MegaC14C15.Zone.weight S * h)) ∧ (∀ (W : Conjectures.Bsd.SeedC03.Coh) [Conjectures.Bsd.MegaC14C15.Coh.Zonal W] {r : Conjectures.Bsd.SeedC03.RP} (S : Conjectures.Bsd.MegaC14C15.Zone r) (A : W.C.Ob) (U : W.C.Cut), Conjectures.Bsd.MegaC14C15.Coh.project W S A = Conjectures.Bsd.MegaC14C15.Coh.Zonal.kit.pr S A ∧ Conjectures.Bsd.MegaC14C15.Coh.part W S A U = (Conjectures.Bsd.MegaC14C15.Coh.project W S A).map U)) := by
  refine ⟨fun W _ kit r S T A B f h => ⟨kit.on S A, kit.natural S,
    kit.left S, kit.right S, kit.top, kit.bot, kit.inf S T, kit.sup,
    kit.charge_tape S⟩, ?_⟩
  intro W _ r S A U
  exact ⟨rfl, rfl⟩
