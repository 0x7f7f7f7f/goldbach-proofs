import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02DagAndEmpiricalClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X04Focus
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X05Stack
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupAndSpool
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Fixed-carrier constructions for XTR/DAG and Transport. -/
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

namespace Scan

variable {n : Hy ℕ}

variable (v : Vertical ledgerD V W)

theorem binaryInternal {A B D : Type} (f : A → B → D)
    {x : I → fixed A} {y : I → fixed B} (a : IsInternal x) (b : IsInternal y) :
    IsInternal (A := I) (B := fixed D) (fun i => hyMap₂ f (x i) (y i)) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  obtain ⟨j,Z,h⟩ := obj_single_tok I
  obtain ⟨r,xs,hx⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok A j)))
  obtain ⟨s,ys,hy⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage h r) (fixedTok B r.stage)))
  have ht := atStage (atStage h r) s
  let w := pack (arrTok ht (fixedTok D s.stage)) (fun k i => f (xs (s k) i) (ys k i))
  have hw : payload w = pay s.stage (fun k i => f (xs (s k) i) (ys k i)) := payPack _ _
  refine ⟨w,funext fun i => ?_⟩
  obtain ⟨q,z,hz⟩ := exists_pay ((tok_payload i).trans ht)
  rw [fixedPay (evalPay (fixedTok A q.stage) (payAt (payAt (x := u) hx.symm s) q) hz.symm),
    fixedPay (evalPay (fixedTok B q.stage) (payAt (x := v) hy.symm q) hz.symm),
    fixedPay (evalPay (fixedTok D q.stage) (payAt hw q) hz.symm),hyMap₂_germ]

end Scan

end Conjectures.Bsd.ErXtrClean.XTR
end
