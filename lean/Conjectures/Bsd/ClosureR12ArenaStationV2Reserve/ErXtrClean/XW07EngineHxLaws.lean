import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X04Focus
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupAndSpool
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
namespace Conjectures.Bsd.ErXtrClean.XTR
open HXSysFixed.Obj ScaleExt Player
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {P : Recipient E} {I J K : Obj.{0}}

namespace EnginePlot

/-- A single stage and a single table for the whole family. -/
def Data {P : Probe} {T : Type 1} (x : P → GermKit.G T) : Prop :=
  ∃ (s : Stage) (α : Sample → Type) (f : ∀ i, α i → T),
    P.obj.token = g s α ∧ ∀ p : P, ∃ (r : Reidx s) (a : ∀ i, α (r i)),
      payload p = pay r.stage a ∧ x p = g r.stage (fun i => f (r i) (a i))

def IndexPlot {P : Probe} (I : P → Obj.{0}) : Prop :=
  Data (P := P) (fun p => (I p).token)

/-- Uniform payload representation, with its restriction to a single fibre. -/
def BoxedU {P : Probe} {I : P → Obj.{0}} (x : ∀ p, I p) : Prop :=
  Data (P := P) (fun p => payload (x p)) ∧
    ∀ p : P, (∀ q, I q = I p) → ∃ a : Arr P.obj (I p),
      ∀ q, payload (x q) = payload (ieval a q)

def Row {P : Probe} {I : P → Obj.{0}} {α : ∀ p, I p → Type*} {S : Space}
    [∀ p j, Law (α p j) S] (x : ∀ p j, α p j) : Prop :=
  ∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
    BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
    S.plot (I := Q) (fun q => Law.code (x (ieval u q) (k q)))

/-- Expansion of the signature legality laws in the plot language. -/
class Coherent (L : Knobs) : Prop where
  legal_zero {P : Probe} {A B : P → L.Wire} :
    Plot A → Plot B → Plot (I := P) (fun p => (0 : L.Arr (A p) (B p)))
  legal_hadd {P : Probe} {A B : P → L.Wire} {f g : ∀ p, L.Arr (A p) (B p)} :
    Plot A → Plot B → Plot f → Plot g → Plot (I := P) (fun p => f p + g p)
  legal_neg {P : Probe} {A B : P → L.Wire} {f : ∀ p, L.Arr (A p) (B p)} :
    Plot A → Plot B → Plot f → Plot (I := P) (fun p => -f p)
  legal_hsub {P : Probe} {A B : P → L.Wire} {f g : ∀ p, L.Arr (A p) (B p)} :
    Plot A → Plot B → Plot f → Plot g → Plot (I := P) (fun p => f p - g p)
  legal_prod {P : Probe} {A B : P → L.Wire} :
    Plot A → Plot B → Plot (I := P) (fun p => Knobs.prod (A p) (B p))
  legal_id {P : Probe} {A : P → L.Wire} :
    Plot A → Plot (I := P) (fun p => Knobs.id (A p))
  legal_comp {P : Probe} {A B D : P → L.Wire} {g : ∀ p, L.Arr (B p) (D p)}
      {f : ∀ p, L.Arr (A p) (B p)} :
    Plot A → Plot B → Plot D → Plot g → Plot f →
    Plot (I := P) (fun p => Knobs.Arr.comp (g p) (f p))
  legal_pair {P : Probe} {A B D : P → L.Wire} {f : ∀ p, L.Arr (D p) (A p)}
      {g : ∀ p, L.Arr (D p) (B p)} :
    Plot A → Plot B → Plot D → Plot f → Plot g →
    Plot (I := P) (fun p => Knobs.Arr.pair (f p) (g p))
  legal_fst {P : Probe} {A B : P → L.Wire} :
    Plot A → Plot B → Plot (I := P) (fun p => Knobs.fst (A p) (B p))
  legal_snd {P : Probe} {A B : P → L.Wire} :
    Plot A → Plot B → Plot (I := P) (fun p => Knobs.snd (A p) (B p))
  legal_inl {P : Probe} {A B : P → L.Wire} :
    Plot A → Plot B → Plot (I := P) (fun p => Knobs.inl (A p) (B p))
  legal_inr {P : Probe} {A B : P → L.Wire} :
    Plot A → Plot B → Plot (I := P) (fun p => Knobs.inr (A p) (B p))
  legal_pi {P : Probe} {I : P → Obj.{0}} {A : ∀ p, I p → L.Wire} :
    IndexPlot I → (∀ p, L.Ar (I p)) → Row A → Plot (I := P) (fun p => Knobs.pi (A p))
  legal_tuple {P : Probe} {B : P → L.Wire} {I : P → Obj.{0}} {A : ∀ p, I p → L.Wire}
      {f : ∀ p i, L.Arr (B p) (A p i)} :
    Plot B → IndexPlot I → (∀ p, L.Ar (I p)) → Row A → Row f →
    Plot (I := P) (fun p => Knobs.tuple (f p))
  legal_eval {P : Probe} {I : P → Obj.{0}} {A : ∀ p, I p → L.Wire} {k : ∀ p, I p} :
    IndexPlot I → (∀ p, L.Ar (I p)) → Row A → BoxedU k →
    Plot (I := P) (fun p => Knobs.eval (A p) (k p))
  legal_diag {P : Probe} {I : P → Obj.{0}} {A : P → L.Wire} :
    IndexPlot I → (∀ p, L.Ar (I p)) → Plot A →
    Plot (I := P) (fun p => Knobs.diag (I p) (A p))
  legal_single {P : Probe} {I : P → Obj.{0}} {A : ∀ p, I p → L.Wire} {k : ∀ p, I p} :
    IndexPlot I → (∀ p, L.Ar (I p)) → Row A → BoxedU k →
    Plot (I := P) (fun p => Knobs.single (A p) (k p))
  legal_subtotal {P : Probe} {I : P → Obj.{0}} {A : P → L.Wire} {b : ∀ p, IPred (I p)} :
    IndexPlot I → (∀ p, L.Ar (I p)) → Plot A →
    BoxedU (P := P) (I := fun p => IPred (I p)) b →
    Plot (I := P) (fun p => Knobs.subtotal (A p) (b p))

end EnginePlot

end Conjectures.Bsd.ErXtrClean.XTR
