import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.WavebMixZoneBillOver : (∀ {r : Conjectures.Bsd.SeedC03.RP} (S : Conjectures.Bsd.MegaC14C15.Zone r) (g : Conjectures.Bsd.SeedC03.Ground), S.Over g → S.bill.Over g ∧ (∀ T : Conjectures.Bsd.MegaC14C15.Zone r, T.Over g → (S ⊔ T).bill.Over g) ∧ (⊤ : Conjectures.Bsd.MegaC14C15.Zone r).bill.Over g ∧ (⊥ : Conjectures.Bsd.MegaC14C15.Zone r).bill.Over g) := by
  classical
  intro r S g hs
  have lift (U : Zone r) (hu : U.Over g) : U.bill.Over g := by
    intro q v w h
    apply if_congr _ rfl rfl
    by_cases e : q = r
    · subst q
      exact ⟨fun ⟨_, hv⟩ => ⟨rfl, (hu h).mp hv⟩, fun ⟨_, hw⟩ => ⟨rfl, (hu h).mpr hw⟩⟩
    · exact ⟨fun p => (e p.choose).elim, fun p => (e p.choose).elim⟩
  exact ⟨lift S hs, fun T ht => lift _ (fun _ _ h => or_congr (hs h) (ht h)),
    lift _ (fun _ _ _ => Iff.rfl), lift _ (fun _ _ _ => Iff.rfl)⟩
