import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixLitAgreesFields :
    (∀ (W : Conjectures.Bsd.SeedC03.Coh) [Conjectures.Bsd.MegaC14C15.Coh.Zonal W] [W.Linear Conjectures.Bsd.SeedC03.KB] (L : Conjectures.Bsd.MegaC14C15.Coh.Lit W ⊤) (r : Conjectures.Bsd.SeedC03.RP) (t : ℝ) (S : Conjectures.Bsd.MegaC14C15.Zone r) (h : ℝ) (x : Conjectures.Bsd.SeedC03.KB), Conjectures.Bsd.MegaC14C15.Coh.LitAgrees L → (L.line (t • Conjectures.Bsd.MegaC14C15.Bill.atRP r) = (W.place r).line t ∧ (0 ≤ h → (Conjectures.Bsd.MegaC14C15.Coh.project W S ((W.place r).tape h)).im = W.bandCut ((W.place r).line (-h)) 1 (L.line ((-h) • Sᶜ.bill))) ∧ L.map (Conjectures.Bsd.MegaC14C15.Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x)) := by
  intro W _ _ L r t S h x hL
  exact ⟨hL.line r t, hL.project S, hL.scalar x⟩
