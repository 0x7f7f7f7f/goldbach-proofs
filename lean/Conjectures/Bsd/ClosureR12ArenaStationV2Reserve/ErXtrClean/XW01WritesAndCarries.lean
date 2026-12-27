import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02DagAndEmpiricalClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X04Focus
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X05Stack
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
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

namespace Codec

theorem testProd (a : Testable I) (b : Testable J) : Testable (ProdObj I J) := by
  obtain ⟨s,A,B,ha,hb⟩ := obj_pair_tok I J
  obtain ⟨m,hm⟩ := a.card
  obtain ⟨n,hn⟩ := b.card
  refine ⟨(finiteAt (prodTok ha hb)).mpr ?_,m+n,?_⟩
  · filter_upwards [(finiteAt ha).mp a.finite,(finiteAt hb).mp b.finite] with k hk hl
    infer_instance
  · unfold underN at *
    rw [card_prod,pow_add,← real_le_iff,real_mul_nat,real_mul_nat]
    exact mul_le_mul (real_le_iff.mpr hm) (real_le_iff.mpr hn) (real_nat_nn _) (real_nat_nn _)

structure PairingData (I J : Obj.{0}) where
  left : Arr (ProdObj I J) I
  right : Arr (ProdObj I J) J
  pair : I → J → ProdObj I J
  fst (i j) : ieval left (pair i j) = i
  snd (i j) : ieval right (pair i j) = j
  joint {A : Obj.{0}} (x : Arr A I) (y : Arr A J) :
    IsInternal (fun a : A => pair (ieval x a) (ieval y a))

theorem pairing (I J : Obj.{0}) : Nonempty (PairingData I J) := by
  obtain ⟨s,A,B,ha,hb⟩ := obj_pair_tok I J
  have hp := prodTok ha hb
  let l := pack (arrTok hp ha) (fun _ => Prod.fst)
  let r := pack (arrTok hp hb) (fun _ => Prod.snd)
  have hl : payload l = pay s (fun k => @Prod.fst (A k) (B k)) := payPack _ _
  have hr : payload r = pay s (fun k => @Prod.snd (A k) (B k)) := payPack _ _
  have make (i : I) (j : J) : ∃ p : ProdObj I J, ieval l p = i ∧ ieval r p = j := by
    obtain ⟨u,x,hx⟩ := exists_pay ((tok_payload i).trans ha)
    obtain ⟨v,y,hy⟩ := exists_pay ((tok_payload j).trans (atStage hb u))
    let p := pack (atStage (atStage hp u) v) (fun k => (x (v k),y k))
    have h : payload p = pay v.stage (fun k => (x (v k),y k)) := payPack _ _
    exact ⟨p,payload_inj ((evalPay (atStage (atStage ha u) v)
      (payAt (payAt hl u) v) h).trans (payAt (x := i) hx.symm v).symm),
      payload_inj ((evalPay (atStage (atStage hb u) v) (payAt (payAt hr u) v) h).trans hy)⟩
  choose pair he using make
  have unique (p q : ProdObj I J) (h : ieval l p = ieval l q)
      (e : ieval r p = ieval r q) : p = q := by
    obtain ⟨u,x,hx⟩ := exists_pay ((tok_payload p).trans hp)
    obtain ⟨v,y,hy⟩ := exists_pay ((tok_payload q).trans (atStage hp u))
    have tx := payAt (x := p) hx.symm v
    have tl := payAt (payAt hl u) v
    have tr := payAt (payAt hr u) v
    have ta := atStage (atStage ha u) v
    have tb := atStage (atStage hb u) v
    have el := pay_eq.mp ((evalPay ta tl tx).symm.trans
      ((congrArg payload h).trans (evalPay ta tl hy.symm)))
    have er := pay_eq.mp ((evalPay tb tr tx).symm.trans
      ((congrArg payload e).trans (evalPay tb tr hy.symm)))
    exact payload_inj (tx.trans ((pay_eq.mpr
      ((el.and er).mono fun k hk => Prod.ext hk.1 hk.2)).trans hy))
  refine ⟨⟨l,r,pair,fun i j => (he i j).1,fun i j => (he i j).2,?_⟩⟩
  intro D f g
  obtain ⟨t,Z,ht⟩ := obj_single_tok D
  let u := Reidx.grow (Stage.le_joint_left s t)
  let v := Reidx.grow (Stage.le_joint_right s t)
  have hd := atStage ht v
  obtain ⟨q,x,hx⟩ := exists_pay ((tok_payload f).trans (arrTok hd (atStage ha u)))
  obtain ⟨w,y,hy⟩ := exists_pay ((tok_payload g).trans
    (atStage (arrTok hd (atStage hb u)) q))
  have td := atStage (atStage hd q) w
  have tp := atStage (atStage (atStage hp u) q) w
  let z := pack (arrTok td tp) (fun k i => (x (w k) i,y k i))
  have hz : payload z = pay w.stage (fun k i => (x (w k) i,y k i)) := payPack _ _
  refine ⟨z,funext fun a => unique _ _ ?_ ?_⟩
  · rw [(he _ _).1]
    obtain ⟨b,as,ea⟩ := exists_pay ((tok_payload a).trans td)
    have ta := atStage (atStage (atStage (atStage ha u) q) w) b
    exact payload_inj ((evalPay ta (payAt (payAt (x := f) hx.symm w) b) ea.symm).trans
      (evalPay ta (payAt (payAt (payAt (payAt hl u) q) w) b)
        (evalPay (atStage tp b) (payAt hz b) ea.symm)).symm)
  · rw [(he _ _).2]
    obtain ⟨b,as,ea⟩ := exists_pay ((tok_payload a).trans td)
    have tb := atStage (atStage (atStage (atStage hb u) q) w) b
    exact payload_inj ((evalPay tb (payAt (x := g) hy.symm b) ea.symm).trans
      (evalPay tb (payAt (payAt (payAt (payAt hr u) q) w) b)
        (evalPay (atStage tp b) (payAt hz b) ea.symm)).symm)

end Codec

end Conjectures.Bsd.ErXtrClean.XTR
end
