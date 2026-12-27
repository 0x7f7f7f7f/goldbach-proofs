import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixTwistFields :
    (∀ (W : Conjectures.Bsd.SeedC03.Coh) (g : Conjectures.Bsd.SeedC03.Ground) (T : Conjectures.Bsd.MegaC14C15.Coh.Twist W g) (d e : Conjectures.Bsd.MegaC14C15.Bill), (d.Over g → W.Line (T.line d)) ∧ T.line 0 = 1 ∧ (d.Over g → e.Over g → T.line (d + e) = T.line d * T.line e) ∧ (d.Over g → e.Over g → d ≤ e → W.Below (T.line d) (T.line e)) ∧ (d.Over g → W.d (T.line d) = d.deg) ∧ (d.Over g → e.Over g → d ⊔ e = 0 → (W.incl (T.line d) 1).im ⊔ (W.incl (T.line e) 1).im = (1 : W.C.Ob).full)) := by
  intro W g T d e
  exact ⟨T.isLine, T.line_zero, T.line_add, T.monotone, T.d_line, T.cover⟩
