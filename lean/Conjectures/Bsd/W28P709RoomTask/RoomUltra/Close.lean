import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Exists

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

namespace Conjectures.Bsd.RadcomC09C10

theorem Ultra.over_uncond [UPTheory] (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [Monster W]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Complete] [G.ProductLength] [G.FreeShape]
    (g : (UPBundle.source U W.G).D.Map G) [g.Total] [g.PP] [g.Sym] [g.IsEquiv]
    [g.LengthPreserving] :
    ∃ (O : Coh.Over G) (_ : O.coh.Core), ∃ Q,
      PassLaw U (fun _ => W) O.coh (UPBundle.source U W.G) g Q :=
  Ultra.over_of_realize_onto Envelope.realize_onto U W g

end Conjectures.Bsd.RadcomC09C10

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

theorem roomTask_uncond : SpineP677.RoomTask := by
  apply roomTask_of_realization
  intro _ U _ W _ _ G _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _
  exact Ultra.over_uncond U W g

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

end
