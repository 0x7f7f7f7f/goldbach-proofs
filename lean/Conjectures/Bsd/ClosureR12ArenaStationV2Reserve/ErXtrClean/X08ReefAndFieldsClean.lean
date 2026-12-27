import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01XtrDepsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Flags
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Line
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ClosureShaInitialV2.W3_W1Leaves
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
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)

namespace Conjectures.Bsd.ErXtrClean

open HXSysFixed.Obj
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {V O : C.Obj} {I U R : Obj.{0}}

namespace Flag

def quadGap (X Y Z W : Flag V) :=
  X.d Y^2 + Y.d Z^2 + Z.d W^2 + W.d X^2 - X.d Z^2 - Y.d W^2

def excess (X Y : Flag V) (r : G.R) := X.tail Y (-r)^2 + Y.tail X (-r)^2

end Flag

namespace XTR

def emptySet (U : Obj.{0}) : HFinset U := by
  let a := obj_single_tok U
  exact pack (finsetTok a.choose_spec.choose_spec) (fun _ => ∅)

def oneSet (i : U) : HFinset U := by
  let a := obj_single_tok U
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload i).trans h)
  exact pack (finsetTok (atStage h t.choose)) (fun k => {t.choose_spec.choose k})

def Rect (a b c d : HFinset U) : Prop :=
  ∀ i : U,
    ((HFinset.mem i a ↔ HFinset.mem i b) ∧ (HFinset.mem i c ↔ HFinset.mem i d)) ∨
    ((HFinset.mem i a ↔ HFinset.mem i d) ∧ (HFinset.mem i c ↔ HFinset.mem i b))

def Flat (T : Scale) (m : G.R) (X : HFinset U → I → Flag V) : Prop :=
  ∀ ⦃a b c d⦄, Rect a b c d →
    T.Tiny (ravg (fun i => (X a i).quadGap (X b i) (X c i) (X d i)) / m).val

/-- The zero reference for all three estimates is the empty packet field,
    whose cuts are fixed by the zero condition. -/
structure Located [HFinite U] [HFinite R] (D L T : Scale) (steps : Scale → Hy ℝ → Prop)
    (W : C.Obj) (menu : Menu U) (X : HFinset U → Tape U R → Flag W) : Prop where
  mass : D.Mod W.dim.val
  large : ¬ D.Tiny W.dim.val
  legal_X : Flag.LegalField (I := HFinset U) (J := Tape U R) X
  reads (S : HFinset U) (x y : Tape U R)
      (h : ∀ (r : R) (i : U), HFinset.mem i S →
        ieval (ieval x r) i = ieval (ieval y r) i) : X S x = X S y
  zero (x : Tape U R) : (X (emptySet U) x).IsZero
  gate (S : HFinset U) (g : HPerm (Packet U)) (hg : HFinset.mem g menu) (ok : Pure g S) :
    T.Tiny (ravg (fun x => (X S x).d (X S (hpermApply (align g) x)) ^ 2) / W.dim).val
  perm (S : HFinset U) (p : HPerm U) :
    T.Tiny (ravg (fun x => (X S x).d
      (X (himage p S) (hpermApply (align (sew p)) x)) ^ 2) / W.dim).val
  flat : Flat (U := U) (I := Tape U R) T W.dim X
  signal (i : U) : ¬ L.Tiny (ravg (fun x =>
    (X (oneSet i) x).d (X (emptySet U) x) ^ 2) / W.dim).val
  growth (S : HFinset U) : W1.Grow L.v
    ((ravg (fun x => (X S x).d (X (emptySet U) x) ^ 2) / W.dim).val ^ 2)
    ((hnatToReal (HFinset.card S) + 1)^3)
  tails (S : HFinset U) {A : Scale} {b : Hy ℝ} (step : steps A b)
      (small : A.Mod (hnatToReal (HFinset.card S))) :
    A.Tiny (ravg (fun x =>
      (X S x).excess (X (emptySet U) x) (ScaleExt.res G b)) / W.dim).val

abbrev locPrice := W3.XTR.qScale 100
abbrev locTier := W3.XTR.qScale 509999900
abbrev rowCap := W3.ScaleSeq.Slack 695000000

inductive LocStep : Scale → Hy ℝ → Prop
  | two (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 509999900) :
    LocStep (W3.XTR.qScale i (hi.trans (by decide))) (W1.ScaleSeq.Q (i+2))

end XTR
end Conjectures.Bsd.ErXtrClean
end
