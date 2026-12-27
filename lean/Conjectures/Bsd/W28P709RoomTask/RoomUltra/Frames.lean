import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Tilt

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

namespace Conjectures.Bsd.SeedC10C13b
variable {G : Sheet}

namespace Shell

structure Shapes (S : Shell G) where
  sub : S.F → G.Cut → S.F
  quot : S.F → G.Cut → S.F
  move : S.F → G.Arr → S.F

structure Box [G.Tensor] (S T R : Shell G) where
  box : S.F → T.F → R.F
  ok {A B} : S.Ok A → T.Ok B → R.Ok (box A B)
  eta_box (A B) : R.η (box A B) = S.η A * T.η B


end Shell

namespace Chart
variable {G : Sheet} {S T R : Shell G}

variable (c : Chart S ℝ)

structure Corr (c' : Chart T ℝ) (A : S.F) (B : T.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : T.Ok B
  on : Arr.On f (S.η A) (T.η B)
  iso : f.Iso
  iff {X} : X ≤ (S.η A).full → (c.Reg A X ↔ c'.Reg B (f.map X))
  eq {X} : c.Reg A X → c'.deg B (f.map X) = c.deg A X

/-- Carrier isomorphism matching regular cuts and their degrees.
Need not have regular graph. -/
abbrev Match (A B : S.F) (f : G.Arr) := c.Corr c A B f

structure Rational (A B : S.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : S.Ok B
  on : Arr.On f (S.η A) (S.η B)
  reg : c.Reg (S.plus A B) f.graph

def pole (A B : S.F) (f : G.Arr) : ℝ :=
  c.d A - c.deg (S.plus A B) f.graph

structure Integral (A B : S.F) (f : G.Arr) : Prop extends c.Rational A B f where
  pole_eq : c.pole A B f = 0

/-- Integral with degree-additivity across kernel and image. -/
structure Tight (A B : S.F) (f : G.Arr) : Prop extends c.Integral A B f where
  deg_ker_im : c.deg A f.ker + c.deg B f.im = c.d A

/-- Isometry: equivalently iso integral with integral inverse. -/
structure Isom (A B : S.F) (f : G.Arr) : Prop extends c.Tight A B f where
  iso : f.Iso

/-- Basic axioms on direct sums, supermodularity and identities. -/
structure Law : Prop where
  ok {A X} : c.Reg A X → S.Ok A
  le {A X} : c.Reg A X → X ≤ (S.η A).full
  full {A} : S.Ok A → c.Reg A (S.η A).full
  law {A} : S.Ok A → (c.D A).Law
  reg_box_iff {A B X Y} : S.Ok A → S.Ok B → X ≤ (S.η A).full → Y ≤ (S.η B).full →
    (c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) ↔ c.Reg A X ∧ c.Reg B Y)
  deg_box {A B X Y} : c.Reg A X → c.Reg B Y →
    c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) = c.deg A X + c.deg B Y
  match_swap {A B} : S.Ok A → S.Ok B →
    c.Match (S.plus A B) (S.plus B A) ((S.η A).plusSwap (S.η B))
  match_assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus (S.plus A B) C) (S.plus A (S.plus B C))
      ((S.η A).plusAssoc (S.η B) (S.η C))
  match_swap23 {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus A (S.plus B C)) (S.plus A (S.plus C B))
      (HasPlus.plus (S.η A).id ((S.η B).plusSwap (S.η C)))
  integral_id {A} : S.Ok A → c.Integral A A (S.η A).id

/-- Support for regular intervals and arbitrary carrier-isomorphic
reframing. Separate from (and used in conjunction with) `Law`.
All typings and validity of frames are part of the arrow properties. -/
structure Full [G.Ab] (q : S.Shapes) : Prop where
  incl {A X} : c.Reg A X → c.Tight (q.sub A X) A ((S.η A).incl X)
  proj {A X} : c.Reg A X → c.Tight A (q.quot A X) ((S.η A).proj X)
  move {A} {f : G.Arr} : S.Ok A → f.src = S.η A → f.Iso → c.Isom A (q.move A f) f

/-- Closedness for a lawful chart. -/
def Closed [G.Length] : Prop :=
  ∀ ⦃A⦄, S.Ok A → (c.D A).Good

def slope [G.Length] (A : S.F) : SLaw := (c.D A).slope

section Tensor

variable [G.Length] [G.Tensor] [G.Rectangle]

/-- Compatibility with a product. We call `X * Y` a
rectangle, and two rectangles of the form `X * Y'`, `X' * Y` strips within
it. (By contrast `Ob.box` on cuts denotes *direct sum*.) -/
structure Boxed (c' : Chart T ℝ) (e : Chart R ℝ) (P : S.Box T R) : Prop where
  reg_mul {A B X Y} : c.Reg A X → c'.Reg B Y → e.Reg (P.box A B) (X * Y)
  deg_mul {A B X Y} : c.Reg A X → c'.Reg B Y →
    e.deg (P.box A B) (X * Y) = c.deg A X * len Y + len X * c'.deg B Y
  strips {A B X X' Y Y'} : c.Reg A X' → c.Reg A X → X' ≤ X →
    c'.Reg B Y' → c'.Reg B Y → Y' ≤ Y →
    e.deg (P.box A B) (X' * Y') + e.deg (P.box A B) (X' * Y ⊔ X * Y') =
      e.deg (P.box A B) (X' * Y) + e.deg (P.box A B) (X * Y')
  plusMul {A B C} : S.Ok A → S.Ok B → T.Ok C →
    e.Match (P.box (S.plus A B) C) (R.plus (P.box A C) (P.box B C))
      ((S.η A).plusMul (S.η B) (T.η C))
  mulPlus {A B C} : S.Ok A → T.Ok B → T.Ok C →
    e.Match (P.box A (T.plus B C)) (R.plus (P.box A B) (P.box A C))
      ((S.η A).mulPlus (T.η B) (T.η C))

/-- Chart with coherent unit, symmetry, associativity. -/
structure Monoidal (P : S.Box S S) (I : S.F) : Prop extends c.Boxed c c P where
  ok : S.Ok I
  eta : S.η I = 1
  left {A} : S.Ok A → c.Isom (P.box I A) A (S.η A).id
  right {A} : S.Ok A → c.Isom (P.box A I) A (S.η A).id
  swap {A B} : S.Ok A → S.Ok B →
    c.Isom (P.box A B) (P.box B A) ((S.η A).swap (S.η B))
  assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Isom (P.box (P.box A B) C) (P.box A (P.box B C)) (S.η A * S.η B * S.η C).id

end Tensor
end Chart

end Conjectures.Bsd.SeedC10C13b

namespace Conjectures.Bsd.SeedC03.Envelope
/-- Realization of a chart in a coherent category over the given generic.

Structural preservation on valid frames is literal due to chosen
strictness of the coherent category.

In particular integral arrows of the chart give actual bundle arrows
and tight monos correspond to saturated monos. -/
structure Realization (W : Coh) {S : Shell W.G} (c : Chart S ℝ)
    (P : S.Box S S) (I : S.F) where
  send : S.F → W.C.Ob
  bundle {A} : S.Ok A → W.Bundle (send A)
  eta {A} : S.Ok A → W.η.ob (send A) = S.η A
  plus {A B} : S.Ok A → S.Ok B → send (S.plus A B) = Ob.plus (send A) (send B)
  box {A B} : S.Ok A → S.Ok B → send (P.box A B) = send A * send B
  unit : send I = 1
  reg {A X} : S.Ok A → (W.Reg (send A) X ↔ c.Reg A X)
  deg {A X} : c.Reg A X → W.deg (send A) X = c.deg A X

namespace Realization

variable {W : Coh} {S : Shell W.G} {c : Chart S ℝ}
  {P : S.Box S S} {I : S.F} (r : Realization W c P I)

/-- Every bundle is the realization of a valid frame. -/
def Onto : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, S.Ok A ∧ r.send A = B

/-- Every bundle is an interval of some realized frame. -/
def Spans : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, S.Ok A ∧ ∃ (K : W.C.Ob) (i p : W.C.Arr),
    W.Bundle K ∧
    Arr.On i K (r.send A) ∧ i.Mono ∧ W.Saturated (r.send A) i.im ∧
    Arr.On p K B ∧ p.Epi

end Realization

class Available : Prop where
  /-- When the chart already has all interval and relabel operations,
  exact realization onto bundles. -/
  realize_onto {G : Sheet}
      [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
      [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes} :
    c.Law → c.Monoidal P I → c.Full q →
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Onto
  /-- General case (via free interval completion on charts). -/
  realize {G : Sheet}
      [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
      [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} :
    c.Law → c.Monoidal P I →
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Spans


end Conjectures.Bsd.SeedC03.Envelope

namespace Conjectures.Bsd.RadcomC09C10.UPLink

variable {ι : Type} {U : Ultrafilter ι} {C : ι → Sheet}
  [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).Length] [∀ i, (C i).Complete] [∀ i, (C i).ProductLength]
  {u : UPBundle U C} {G : Sheet} {g : u.D.Map G} [g.PP]

variable [g.Total]

theorem eq_from_fields {l m : UPLink u g} (hs : l.src = m.src)
    (ht : l.tgt = m.tgt) (hi : l.iso = m.iso) : l = m := by
  cases l
  cases m
  cases hs
  cases ht
  cases hi
  rfl

def sumLink (l m : UPLink u g) : UPLink u g where
  src i := Ob.plus (l.src i) (m.src i)
  tgt := Ob.plus l.tgt m.tgt
  fits := u.fits_plus l.fits m.fits
  dom := g.dom_all _
  iso := (HasPlus.plus l.toLink m.toLink).iso
  iso_on := by
    erw [u.ob_plus l.fits m.fits]
    exact (HasPlus.plus l.toLink m.toLink).iso_on
  isIso := (HasPlus.plus l.toLink m.toLink).isIso

theorem sumLink_spec (l m : UPLink u g) : l.IsPlus m (l.sumLink m) := by
  refine ⟨rfl,rfl,?_⟩
  rw [u.data.arr_fst l.fits m.fits, u.data.arr_snd l.fits m.fits]
  rfl

theorem IsPlus.eq {l m n : UPLink u g} (h : l.IsPlus m n) : l.sumLink m = n :=
  eq_from_fields h.1.symm h.2.1.symm ((l.sumLink_spec m).2.2.trans h.2.2.symm)

variable [G.Tensor] [g.Sym]

def unitLink (u : UPBundle U C) (g : u.D.Map G) [g.Total] [g.Sym] : UPLink u g where
  src _ := 1
  tgt := 1
  fits := u.fits_one
  dom := g.dom_all _
  iso := g.unit
  iso_on := by rw [u.ob_one]; exact g.unit_on
  isIso := g.iso_unit

theorem IsOne.eq {l : UPLink u g} (h : l.IsOne) : unitLink u g = l :=
  eq_from_fields h.1.symm h.2.1.symm h.2.2.symm

theorem IsMul.eq {l m n : UPLink u g} (h : l.IsMul m n) : l.tensorLink m = n :=
  eq_from_fields h.1.symm h.2.1.symm h.2.2.symm

end Conjectures.Bsd.RadcomC09C10.UPLink

namespace Conjectures.Bsd.RadcomC09C10.Ultra.Raw

variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet} [G.Tensor]
    (g : u.D.Map G) [g.Total] [g.PP] [g.Sym]

/-- An admissible family with its specified comparison on generic objects. -/
structure Frame where
  a : ι → W.C.Ob
  l : UPLink u g
  adm : Adm U (fun _ => W) a
  eta : ∀ᶠ i in U, W.η.ob (a i) = l.src i

variable {g}

def Frame.one : Frame g :=
  ⟨fun _ => 1, UPLink.unitLink u g, Adm.const U W.bundle_one,
    .of_forall fun _ => W.η.ob_one⟩

def Frame.plus (x y : Frame g) : Frame g :=
  ⟨_, x.l.sumLink y.l, x.adm.plus y.adm, by
    filter_upwards [x.eta, y.eta] with i xi yi
    change W.η.ob (HasPlus.plus (x.a i) (y.a i)) = HasPlus.plus (x.l.src i) (y.l.src i)
    rw [W.η.ob_plusT, xi, yi]⟩

def Frame.mul (x y : Frame g) : Frame g :=
  ⟨_, x.l.tensorLink y.l, x.adm.mul y.adm, by
    filter_upwards [x.eta, y.eta] with i xi yi
    change W.η.ob (x.a i * y.a i) = x.l.src i * y.l.src i
    rw [W.η.ob_mulT, xi, yi]⟩

variable (g)

/-- The index set already lives in the universe of shell frames. -/
def S : Shell G where
  F := Frame g
  Ok _ := True
  η x := x.l.tgt
  plus x y := x.plus y
  ok_plus _ _ := trivial
  eta_plus _ _ := rfl

def P : (S g).Box (S g) (S g) where
  box x y := Frame.mul x y
  ok _ _ := trivial
  eta_box _ _ := rfl

def c : Chart (S g) ℝ where
  D x := Deg.relax U (Frame.l x).Cut (fun i => W.D (Frame.a x i))

variable [G.Length] [G.Ranked] [FreeUl U] [g.LengthPreserving]

theorem relax (x : Frame g) :
    DegRelax U x.l.Cut (fun i => W.D (x.a i)) ((c g).D x) :=
  x.l.degree_relax _ x.adm.degree_upper

theorem closed_hypograph (x : Frame g) :
    IsClosed {p : G.Cut × ℝ | (c g).Reg x p.1 ∧ p.2 ≤ (c g).deg x p.1} :=
  (relax g x).closed_of_graph (x.l.closed_graph _)

theorem host (x : Frame g) {Y : G.Cut} (h : (c g).Reg x Y) : Y ≤ x.l.tgt.full := by
  obtain ⟨_,r⟩ := (relax g x).upper h
  exact r.rep.le_full

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw
end
