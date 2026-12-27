import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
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
variable {A B : Obj.{0}}

theorem const_eval (b : B) (x : A) : ieval (iconst A b) x = b := by
  let sa := obj_single_tok A
  let sb := obj_single_tok B
  let u := Reidx.grow (Stage.le_joint_left sa.choose sb.choose)
  let v := Reidx.grow (Stage.le_joint_right sa.choose sb.choose)
  have ha := atStage sa.choose_spec.choose_spec u
  have hb := atStage sb.choose_spec.choose_spec v
  let pb := exists_pay ((tok_payload b).trans hb)
  let r := pb.choose
  let bs := pb.choose_spec.choose
  have he : payload (iconst A b) =
      pay r.stage (fun k (_ : sa.choose_spec.choose (u (r k))) => bs k) := by
    unfold iconst
    exact payFrom _ _
  obtain ⟨s,z,hz⟩ := exists_pay ((tok_payload x).trans (atStage ha r))
  apply payload_inj
  exact (evalPay (atStage (atStage hb r) s) (payAt he s) hz.symm).trans
    ((pay_reidx s bs).trans pb.choose_spec.choose_spec)

theorem internalConst (A : Obj.{0}) (b : B) :
    IsInternal (A := A) (B := B) (fun _ => b) :=
  ⟨iconst A b,funext fun x => (const_eval b x).symm⟩

namespace XTR

variable {I : Obj.{0}} {n : Hy ℕ}

def firstLane (I : Obj.{0}) (n : Hy ℕ) : Lane I n := by
  let a := obj_single_tok I
  have hi := a.choose_spec.choose_spec
  have hb := fixedTok Bool a.choose
  exact iconst (HFin n) (pack (prodTok (arrTok hi hb) hb) (fun _ => (fun _ => false,false)))

end XTR
end Conjectures.Bsd.ErXtrClean
end
