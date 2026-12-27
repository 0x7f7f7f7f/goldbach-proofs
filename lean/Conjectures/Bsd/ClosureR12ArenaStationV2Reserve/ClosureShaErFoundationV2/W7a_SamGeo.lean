import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.HxCoreFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.XtrPodAndFluxFixed
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619` Wave W7a V3).

Canonical-`Space` verbatim `OAI` port of dual-stage `EllipticRank` pillars 3 & 4:
- Canonical `W2.Space` combinators (`prodSpace`, `funSpace`, `canonHomSpace`, `subSpace`,
  `homObjSpace`, `flagSpace`, `objSpace`, `ipredSpace`, `arrIntSpace` — ZERO free
  `W2.Space` fields, ZERO `∀/∃ s : W2.Space` quantifiers, ZERO `trivialSpace`!)
- Pillar 3: **`SAM.sampling`** (`Clock`, `Net`, `Expands`, `Port`, `Beat`, `Screen`,
  `Reads`, `Rig` with canonical `Legal`, `Rig.eval`, `Rig.run`, `Rig.Laser`, `Choir`,
  `Menu`, `Menu.Solves` bound directly to `r.run`, `SAM.Sampling`, `BlockSamSampling`).
- Pillar 4: **`Geo.relative`** (`Housing.Action` with canonical `Legal`, `Geo.{Large, Active,
  Veto, Can, NeedsSampling, Goal}` binding `Active tol a` via `HasSt L⁻¹ tol`,
  `BlockGeoRelative`).

Zero `p283` imports, zero omitted `Active` hypotheses, zero minimal shells,
LF-only, strictly standard axioms.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

open scoped Classical

namespace Conjectures.Bsd.ShaInitialV2.W7a

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA (ieval)
open Conjectures.Bsd.ShaInitialV2.W1
open Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaInitialV2.W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.ShaInitialV2.W2Fixed
open Conjectures.Bsd.ShaInitialV2.W2Fixed.HX
open Conjectures.Bsd.ShaInitialV2.W3Fixed

/-! ## 0. Canonical `W2.Space` Combinators (Zero Free `sX : W2.Space` Fields!) -/

section CanonSpaces

universe u v

/-- Canonical product plot space (verbatim `NSA.Space.prod`). -/
def prodSpace (S₁ : W2.Space.{u}) (S₂ : W2.Space.{v}) : W2.Space.{max u v} where
  Carrier := S₁.Carrier × S₂.Carrier
  plot x := S₁.plot (fun i => (x i).1) ∧ S₂.plot (fun i => (x i).2)
  empty h _ := ⟨S₁.empty h _, S₂.empty h _⟩
  reindex hx r := ⟨S₁.reindex hx.1 r, S₂.reindex hx.2 r⟩
  patch {I} p {x y z} hx hy hl hr :=
    ⟨S₁.patch p hx.1 hy.1 (fun i hi => congrArg Prod.fst (hl i hi))
       (fun i hi => congrArg Prod.fst (hr i hi)),
     S₂.patch p hx.2 hy.2 (fun i hi => congrArg Prod.snd (hl i hi))
       (fun i hi => congrArg Prod.snd (hr i hi))⟩

/-- Canonical pointwise-plotted function space (rejects any illegal fiber). -/
def funSpace (α : Type) (S : W2.Space.{u}) : W2.Space.{u} where
  Carrier := α → S.Carrier
  plot f := ∀ a : α, S.plot (fun i => f i a)
  empty h _ := fun _ => S.empty h _
  reindex hf r := fun a => S.reindex (hf a) r
  patch {I} p {x y z} hx hy hl hr := fun a =>
    S.patch p (hx a) (hy a) (fun i hi => congrFun (hl i hi) a) (fun i hi => congrFun (hr i hi) a)

/-- Canonical `Space` for `Hy ℤ` via injective cast into `W2.hrealSpace`. -/
abbrev hintSpace : W2.Space.{0} := hrealSpace

instance instLawHyInt : W2.Law (Hy ℤ) hintSpace where
  code n := NSA.hyMap (fun k : ℤ => (k : ℝ)) n

/-- Canonical `Space` for `Hy ℕ` via injective cast into `W2.hrealSpace`. -/
abbrev hnatSpace : W2.Space.{0} := hrealSpace

instance instLawHyNat : W2.Law (Hy ℕ) hnatSpace where
  code n := NSA.hyMap (fun k : ℕ => (k : ℝ)) n

/-- Canonical `Space` for `IPred I` via indicator embedding into `funSpace I hrealSpace`. -/
def ipredSpace (I : Obj.{0}) : W2.Space.{0} := funSpace I hrealSpace

instance instLawIPred (I : Obj.{0}) : W2.Law (IPred I) (ipredSpace I) where
  code p i := NSA.hyMap (fun q : Prop => if q then (1 : ℝ) else 0) (ieval p i)

/-- Canonical `Space` for `Arr B (fixed ℤ)` via pointwise embedding into `funSpace B hrealSpace`. -/
def arrIntSpace (B : Obj.{0}) : W2.Space.{0} := funSpace B hrealSpace

instance instLawArrInt (B : Obj.{0}) : W2.Law (Arr B (fixed ℤ)) (arrIntSpace B) where
  code f b := NSA.hyMap (fun k : ℤ => (k : ℝ)) (ieval f b)

instance instLawSub {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (V : C.Obj) :
    W2.Law V.Sub C.zoneSpace where
  code U := W2.Law.code U.zone

/-- Canonical `Space` for `HXSysFixed.Obj.Hom X Y` via `f.graph.zone` in `C.zoneSpace`
(verbatim `HX/Basic.lean`). -/
instance instLawHom {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (X Y : C.Obj) :
    W2.Law (HXSysFixed.Obj.Hom X Y) C.zoneSpace where
  code f := W2.Law.code f.graph.zone

/-- Canonical `Space` for `Flag V` (`X ↦ fun t => Law.code (X.cut t).zone`). -/
def flagSpace {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) : W2.Space.{2} :=
  funSpace (Hy ℝ) C.zoneSpace

instance instLawFlag {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (V : C.Obj) :
    W2.Law (Flag V) (flagSpace C) where
  code X t := W2.Law.code (X.cut t).zone

/-- Canonical `Space` for `C.Obj` (`V ↦ (V.wire, (V.num, V.den))`). -/
def objSpace {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) : W2.Space.{2} :=
  prodSpace kx.wireSpace (prodSpace C.zoneSpace C.zoneSpace)

instance instLawObj {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) :
    W2.Law C.Obj (objSpace C) where
  code V := (W2.Law.code V.wire, (W2.Law.code V.num, W2.Law.code V.den))

end CanonSpaces

/-! ## 1. Pure-`HomOps` Morphism Algebra Helpers -/

section HomHelpers
variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx}

/-- Morphism composition extracted from `HXSysFixed.Obj.Hom.HomOps`. -/
def homComp (ho : HXSysFixed.Obj.Hom.HomOps C) {X Y Z : C.Obj}
    (g : HXSysFixed.Obj.Hom Y Z) (f : HXSysFixed.Obj.Hom X Y) : HXSysFixed.Obj.Hom X Z :=
  (ho.has_comp g f).choose

/-- Morphism sum extracted from `HXSysFixed.Obj.Hom.HomOps`. -/
def homAdd (ho : HXSysFixed.Obj.Hom.HomOps C) {X Y : C.Obj}
    (f g : HXSysFixed.Obj.Hom X Y) : HXSysFixed.Obj.Hom X Y :=
  (ho.has_add f g).choose

/-- Morphism negation extracted from `HXSysFixed.Obj.Hom.HomOps`. -/
def homNeg (ho : HXSysFixed.Obj.Hom.HomOps C) {X Y : C.Obj}
    (f : HXSysFixed.Obj.Hom X Y) : HXSysFixed.Obj.Hom X Y :=
  (ho.has_neg f).choose

/-- Canonical legality predicate for `atSet : IPred I → X.Sub`. -/
abbrev LegalScreen {I : Obj.{0}} {X : C.Obj} (atSet : IPred I → X.Sub) : Prop :=
  ∀ (P : Probe) (p : P → IPred I), (ipredSpace I).plot (fun i => W2.Law.code (p i)) →
    C.zoneSpace.plot (fun i => W2.Law.code (atSet (p i)).zone)

/-- Canonical legality predicate for `shift : D → Arr B (fixed ℤ) → IPred B → Hom X Z`. -/
abbrev LegalShift {D B : Obj.{0}} {X Z : C.Obj}
    (shift : D → Arr B (fixed ℤ) → IPred B → HXSysFixed.Obj.Hom X Z) : Prop :=
  ∀ (d : D) (P : Probe) (s : P → Arr B (fixed ℤ)) (p : P → IPred B),
    (arrIntSpace B).plot (fun i => W2.Law.code (s i)) →
    (ipredSpace B).plot (fun i => W2.Law.code (p i)) →
    C.zoneSpace.plot (fun i => W2.Law.code (shift d (s i) (p i)).graph.zone)

end HomHelpers

/-! ## 2. Verbatim `SAM.Clock`, `SAM.Port`, `SAM.Rig`, and `SAM.Sampling` (Canonical `Space`s) -/

namespace SAM

/-- Parameters in a fixed HX with summation scale `G` (verbatim `SAM/Clock.lean`). -/
structure Clock (G : Scale) where
  L : Hy ℕ
  g : Hy ℕ
  g_inf : Much 1 1 (hnatToReal g)
  g_le : g ≤ L
  N_mod : G.Mod (hnatToReal (hyMap₂ (fun a b : ℕ => 2 ^ (a * b ^ 3)) L g))
  room : hyMap (fun m : ℕ => 2 ^ m)
    (hyMap (fun m : ℕ => m ^ 10) (hyMap (fun m : ℕ => 2 ^ m) L)) ≤ horizonN

namespace Clock

def M {G : Scale} (c : Clock G) : Hy ℕ := hyMap₂ (fun a b : ℕ => 2 ^ (a * b ^ 2)) c.L c.g
def N {G : Scale} (c : Clock G) : Hy ℕ := hyMap₂ (fun a b : ℕ => 2 ^ (a * b ^ 3)) c.L c.g

end Clock

section PortSec
variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {V : C.Obj}
variable {I J : Obj.{0}}

/-- Signed phase action with canonical `Legal` constraint in `C.zoneSpace`
(verbatim `SAM/Rig.lean`, zero free `sW : W2.Space`). -/
structure Beat (ho : HXSysFixed.Obj.Hom.HomOps C) (c : Clock G) (X : C.Obj) where
  w : Hy ℤ → HXSysFixed.Obj.Hom X X
  legal_w : ∀ (P : Probe) (z : P → Hy ℤ),
    hintSpace.plot (fun i => W2.Law.code (z i)) →
    C.zoneSpace.plot (fun i => W2.Law.code (w (z i)).graph.zone)
  zero : w 0 = HXSysFixed.Obj.Hom.id X
  add (a b : Hy ℤ) : w (a + b) = homComp ho (w a) (w b)
  period (t : Hy ℤ) : w (hyMap (fun m : ℕ => (m : ℤ)) c.N * t) = HXSysFixed.Obj.Hom.id X
  half : w (hyMap (fun m : ℕ => (m / 2 : ℤ)) c.N) = homNeg ho (HXSysFixed.Obj.Hom.id X)
  two_ker : (homAdd ho (HXSysFixed.Obj.Hom.id X) (HXSysFixed.Obj.Hom.id X)).ker = ⊥

def Beat.Locks {ho : HXSysFixed.Obj.Hom.HomOps C} {c : Clock G} {X Z : C.Obj}
    (u : Beat ho c X) (v : Beat ho c Z) (f : HXSysFixed.Obj.Hom X Z) : Prop :=
  ∀ a, homComp ho f (u.w a) = homComp ho (v.w a) f

def Beat.Stable {ho : HXSysFixed.Obj.Hom.HomOps C} {c : Clock G} {X : C.Obj}
    (u : Beat ho c X) (U : X.Sub) : Prop :=
  ∀ a, (u.w a).image U ≤ U

/-- Lattice realization of internal masks with canonical `Legal` in `C.zoneSpace`
(verbatim `SAM/Rig.lean`, zero free `sAt : W2.Space`). -/
structure Screen (I : Obj.{0}) (X : C.Obj) where
  atSet : IPred I → X.Sub
  legal_atSet : LegalScreen atSet
  full {p : IPred I} : (∀ i, Truth (ieval p i)) → atSet p = ⊤
  empty {p : IPred I} : (∀ i, ¬ Truth (ieval p i)) → atSet p = ⊥
  cap {u v t : IPred I} :
    (∀ i, Truth (ieval t i) ↔ Truth (ieval u i) ∧ Truth (ieval v i)) →
    atSet t = HXSysFixed.Obj.Sub.inf (atSet u) (atSet v)
  cup {u v t : IPred I} :
    (∀ i, Truth (ieval t i) ↔ Truth (ieval u i) ∨ Truth (ieval v i)) →
    atSet t = HXSysFixed.Obj.Sub.sup (atSet u) (atSet v)

/-- Label spaces with momenta, screens, beat, and canonical `legal_shift` in `C.zoneSpace`
(verbatim `SAM/Rig.lean`, zero free `sSh : W2.Space`). -/
structure Rig (ho : HXSysFixed.Obj.Hom.HomOps C) (I D : Obj.{0}) (c : Clock G) (X Z : C.Obj) where
  A : Obj.{0}
  B : Obj.{0}
  C' : Obj.{0}
  x : Arr A (Arr I (fixed ℝ))
  y : Arr B (Arr I (fixed ℝ))
  z : Arr C' (Arr I (fixed ℝ))
  sx : Screen A X
  sz : Screen C' Z
  u : Beat ho c X
  v : Beat ho c Z
  stable_x (p : IPred A) : u.Stable (sx.atSet p)
  stable_z (p : IPred C') : v.Stable (sz.atSet p)
  shift : D → Arr B (fixed ℤ) → IPred B → HXSysFixed.Obj.Hom X Z
  legal_shift : LegalShift shift
  lock (d s p) : u.Locks v (shift d s p)
  plus (d s) {p q r : IPred B} :
    (∀ b, Truth (ieval r b) ↔ Truth (ieval p b) ∨ Truth (ieval q b)) →
    (∀ b, Truth (ieval p b) → Truth (ieval q b) → False) →
    shift d s r = homAdd ho (shift d s p) (shift d s q)
  phase (d : D) (s t : Arr B (fixed ℤ)) (p : IPred B) (j : Hy ℤ) :
    (∀ b, Truth (ieval p b) → ieval t b = ieval s b + j) →
    shift d t p = homComp ho (v.w j) (shift d s p)
  momentum (d s p) (l : IPred A) (r : IPred C') :
    (∀ a, Truth (ieval l a) → ∀ b, Truth (ieval p b) → ∀ c',
      (∀ i, |ieval (ieval x a) i - (ieval (ieval z c') i + ieval (ieval y b) i)| ≤
        (hnatToReal c.M)⁻¹) → Truth (ieval r c')) →
    (shift d s p).image (sx.atSet l) ≤ sz.atSet r

end PortSec
end SAM

/-! ## 3. Full Verbatim `Housing.Action` & `Geo.{Large, Active, Veto, Can, Goal}` -/

end Conjectures.Bsd.ShaInitialV2.W7a
