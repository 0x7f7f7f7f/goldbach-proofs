import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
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

namespace Conjectures.Bsd.ErXtrClean.XTR
open Equiv

variable {A I : Obj.{0}} {j : Stage} {α β : Sample → Type} {n : Hy ℕ}

private def permAt (p x : D.{0}) : D.{0} := by
  classical
  exact if h : p.type = Perm x.type then ⟨_,(cast h p.val) x.val⟩ else x

private theorem permAt_mk {B : Type} (p : Perm B) (x : B) :
    permAt ⟨_,p⟩ ⟨_,x⟩ = ⟨_,p x⟩ := by
  simp [permAt]

private theorem permMap (p : HPerm A) (x : A) :
    payload (hpermApply p x) = G.map₂ permAt (payload p) (payload x) := by
  let a := obj_single_tok A
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h))
  let r := t.choose
  let ps := t.choose_spec.choose
  let u := exists_pay ((tok_payload x).trans (atStage h r))
  let s := u.choose
  let xs := u.choose_spec.choose
  have hp : payload p = pay s.stage (fun k => ps (s k)) :=
    payAt (x := p) t.choose_spec.choose_spec.symm s
  have hx : payload x = pay s.stage xs := u.choose_spec.choose_spec.symm
  have e : payload (hpermApply p x) = pay s.stage (fun k => ps (s k) (xs k)) := by
    unfold hpermApply
    exact payFrom _ _
  exact e.trans ((congrArg₂ (G.map₂ permAt) hp hx).trans
    (congrArg (g s.stage) (funext fun k => permAt_mk (ps (s k)) (xs k)))).symm

theorem permPay {p : HPerm A} {x : A} {ps : ∀ k, Perm (α k)} {xs : ∀ k, α k}
    (hp : payload p = pay j ps) (hx : payload x = pay j xs) :
    payload (hpermApply p x) = pay j (fun k => ps k (xs k)) :=
  (permMap p x).trans ((congrArg₂ (G.map₂ permAt) hp hx).trans
    (congrArg (g j) (funext fun k => permAt_mk (ps k) (xs k))))

def relayAt {P : Type} (B : Type) (p : Perm P) : Perm (B → P × Bool) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr p (Equiv.refl _))

private def relayDyn (t : Type × Type) (p : D.{0}) : D.{0} := by
  classical
  exact if h : p.type = Perm t.1 then ⟨_,relayAt t.2 (cast h p.val)⟩ else p

private theorem relayDyn_mk {P : Type} (B : Type) (p : Perm P) :
    relayDyn (P,B) ⟨_,p⟩ = ⟨_,relayAt B p⟩ := by
  simp [relayDyn]

private theorem relayMap (p : HPerm (Packet I)) :
    payload (relay (n := n) p) = G.map₂ relayDyn
      (G.map₂ Prod.mk (Packet I).token (HFin n).token) (payload p) := by
  let a := obj_pair_tok (Packet I) (HFin n)
  have h := a.choose_spec.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h.1))
  let r := t.choose
  let ps := t.choose_spec.choose
  let B := a.choose_spec.choose_spec.choose
  have hp : payload p = pay r.stage ps := t.choose_spec.choose_spec.symm
  have e : payload (relay (n := n) p) = pay r.stage (fun k => relayAt (B (r k)) (ps k)) := by
    unfold relay
    exact payPack _ _
  exact e.trans ((congrArg₂ (G.map₂ relayDyn)
    (congrArg₂ (G.map₂ Prod.mk) (atStage h.1 r) (atStage h.2 r)) hp).trans
    (congrArg (g r.stage) (funext fun k => relayDyn_mk (B (r k)) (ps k)))).symm

theorem relayPay (h : (Packet I).token = g j α) (l : (HFin n).token = g j β)
    {p : HPerm (Packet I)} {ps : ∀ k, Perm (α k)} (hp : payload p = pay j ps) :
    payload (relay (n := n) p) = pay j (fun k => relayAt (β k) (ps k)) :=
  (relayMap p).trans ((congrArg₂ (G.map₂ relayDyn)
    (congrArg₂ (G.map₂ Prod.mk) h l) hp).trans
    (congrArg (g j) (funext fun k => relayDyn_mk (β k) (ps k))))

end Conjectures.Bsd.ErXtrClean.XTR
end
