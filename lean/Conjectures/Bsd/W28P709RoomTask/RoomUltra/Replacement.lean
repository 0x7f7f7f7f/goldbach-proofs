import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Over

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
namespace Conjectures.Bsd.SeedC03.Coh
structure Replacement (W : Coh) where
  o : Over W.G
  [strict : o.coh.Strict]
  c : W.C.Map o.coh.C
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  [ce : c.IsEquiv]
  eta_ob (A) : o.coh.η.ob (c.ob A) = W.η.ob A
  eta_arr (f) : o.coh.η.arr (c.arr f) = W.η.arr f
  eta_unit : o.coh.η.arr c.unit = W.η.unit
  eta_split (A B) : o.coh.η.arr (c.split A B) = W.η.split A B
  bundle (A) : o.coh.Bundle (c.ob A) ↔ W.Bundle A
  d (A) : o.coh.d (c.ob A) = W.d A


namespace Replacement

variable {W : Coh} (r : Replacement W)

instance : r.o.coh.Strict := r.strict
instance : r.c.Total := r.ct
instance : r.c.PP := r.cp
instance : r.c.Sym := r.cs
instance : r.c.IsEquiv := r.ce

theorem shadow (X : W.C.Ob) : r.o.coh.r (r.c.ob X) = W.r X := by
  unfold Coh.r
  rw [r.eta_ob]

end Replacement
end Conjectures.Bsd.SeedC03.Coh
end
