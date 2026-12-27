import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Monoidal

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Filter Topology
open scoped Classical


open Conjectures.Bsd.SeedC10C13b
namespace Conjectures.Bsd.RadcomC09C10.Ultra
open Raw

/-- All chart obligations used by the onto realization theorem, for the actual
    generic power. No chart service or limit service is an input. -/
theorem kit {ι : Type} [UPTheory] (U : Ultrafilter ι) [FreeUl U] (W : Coh) [W.Core]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Complete] [G.ProductLength] [G.FreeShape]
    (g : (UPBundle.source U W.G).D.Map G) [g.Total] [g.PP] [g.Sym] [g.IsEquiv]
    [g.LengthPreserving] :
    (c g).Law ∧ (c g).Monoidal (P g) Frame.one ∧ (∃ q, (c g).Full q) ∧ (c g).Closed :=
  ⟨Frame.law,Frame.monoidal (fun h k => UPBundle.source_swap_all h k),Frame.full,Frame.closed⟩

theorem over_of_realize_onto
    (realize_onto : ∀ {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.StrictZero] [G.Tag] [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes},
      c.Law → c.Monoidal P I → c.Full q →
      ∃ (O : Coh.Over G) (_ : O.coh.Strict),
        (G.Complete → c.Closed → O.coh.Metric) ∧
        ∃ r : Envelope.Realization O.coh c P I, r.Onto)
    {ι : Type} [UPTheory] (U : Ultrafilter ι) [FreeUl U] (W : Coh) [W.Core]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Complete] [G.ProductLength] [G.FreeShape]
    (g : (UPBundle.source U W.G).D.Map G) [g.Total] [g.PP] [g.Sym] [g.IsEquiv]
    [g.LengthPreserving] :
    ∃ (O : Coh.Over G) (_ : O.coh.Core), ∃ Q,
      PassLaw U (fun _ => W) O.coh (UPBundle.source U W.G) g Q := by
  obtain ⟨law,mon,⟨q,full⟩,_⟩ := kit U W g
  obtain ⟨O,s,_,r,h⟩ := realize_onto law mon full
  exact over_of_onto g ⟨O,s,r,h⟩

end Conjectures.Bsd.RadcomC09C10.Ultra

namespace Conjectures.Bsd.RadcomC09C10

theorem Ultra.over [Envelope.Available] {ι : Type} [UPTheory] (U : Ultrafilter ι) [FreeUl U] (W : Coh) [W.Core]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Complete] [G.ProductLength] [G.FreeShape]
    (g : (UPBundle.source U W.G).D.Map G) [g.Total] [g.PP] [g.Sym] [g.IsEquiv]
    [g.LengthPreserving] :
    ∃ (O : Coh.Over G) (_ : O.coh.Core), ∃ Q,
      PassLaw U (fun _ => W) O.coh (UPBundle.source U W.G) g Q :=
  Ultra.over_of_realize_onto Envelope.Available.realize_onto U W g

end Conjectures.Bsd.RadcomC09C10

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

theorem roomTask_of_realize_onto
    (realize_onto : ∀ {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
      [G.StrictZero] [G.Tag] [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes},
      c.Law → c.Monoidal P I → c.Full q →
      ∃ (O : Coh.Over G) (_ : O.coh.Strict),
        (G.Complete → c.Closed → O.coh.Metric) ∧
        ∃ r : Envelope.Realization O.coh c P I, r.Onto) :
    SpineP677.RoomTask := by
  apply roomTask_of_realization
  intro _ U _ W _ _ G _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _
  exact Ultra.over_of_realize_onto realize_onto U W g

theorem roomTask_of_envelope [Envelope.Available] : SpineP677.RoomTask :=
  roomTask_of_realize_onto Envelope.Available.realize_onto

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
end