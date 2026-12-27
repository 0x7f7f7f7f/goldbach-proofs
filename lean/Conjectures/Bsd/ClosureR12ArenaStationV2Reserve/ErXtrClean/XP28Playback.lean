import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08MenuCost
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X10Grain
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X14AfterLocationPlayback
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP26TransferLadder
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XW07EngineHxLaws
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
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
namespace Conjectures.Bsd.ErXtrClean.XTR.Player
open HXSysFixed.Obj ScaleExt
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {I J A : Obj.{0}} {r : Hy ℤ}

open W3.XTR (Bit)
open Lab
open scoped Classical
variable {Ω R : Obj.{0}}

/- Play/Field. The final line reads a signed token at positive gain. -/
theorem scaled_points (s : W3.Grain H) {c : Hy ℝ} (p : 0 < c) (m : H.Mod c) :
    ∃ d : W3.Grain H, ∀ x : Hy ℝ, HFinset.mem x s.points → HFinset.mem (x*c) d.points := by
  obtain ⟨j,cs,hc⟩ := hy_single_germ c
  obtain ⟨r,ss,hs⟩ := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ j)))
  have e : c = germ r.stage (fun i => cs (r i)) :=
    hc.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx r cs).symm)
  let ds := fun i => (ss i).image (fun x => x * cs (r i))
  let d := pack (finsetTok (fixedTok ℝ r.stage)) ds
  have hd : payload d = pay r.stage ds := payPack _ _
  have eq (x : Hy ℝ) : HFinset.mem (x*c) d ↔ HFinset.mem x s.points := by
    obtain ⟨q,xs,hx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ r.stage))
    have ec : c = germ q.stage (fun i => cs (r (q i))) :=
      e.trans (congrArg (germEquiv ℝ).symm (g_reidx q _).symm)
    have ep := p
    rw [ec,show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm] at ep
    have ex : x*c = germ q.stage (fun i => xs i * cs (r (q i))) := by
      rw [fixedPay (x := (show fixed ℝ from x)) hx.symm,ec]
      exact hyMap₂_germ (· * ·) _ _ _
    rw [memPay (payFixed (show fixed ℝ from x*c) ex) (payAt hd q),
      memPay (x := (show fixed ℝ from x)) hx.symm (payAt (x := s.points) hs.symm q)]
    constructor
    · intro h
      filter_upwards [h,(hyPred₂_iff (· < ·)).mp ep] with i hi pi
      obtain ⟨a,u,v⟩ := Finset.mem_image.mp hi
      exact (mul_right_cancel₀ pi.ne' v : a = xs i) ▸ u
    · intro h
      exact h.mono fun _ hi => Finset.mem_image_of_mem _ hi
  have l : Light H d := by
    apply Light.mk
    apply nat_moderate _ s.light.bound
    rw [cardPay (fixedTok ℝ r.stage) hd,cardPay (fixedTok ℝ r.stage) hs.symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Finset.card_image_le)
  obtain ⟨x,hx⟩ := s.nonempty
  have md : ∀ {y : Hy ℝ}, HFinset.mem y d → H.Mod y := by
    intro y hy
    have h := (eq (y/c)).mp (by rw [div_mul_cancel₀ _ p.ne']; exact hy)
    simpa only [div_mul_cancel₀ _ p.ne'] using mod_mul (s.mod h) m
  exact ⟨⟨d,l,⟨x*c,(eq x).mpr hx⟩,md⟩,fun y => (eq y).mpr⟩

theorem internal_equal {Q : Probe} {u : Q → A} (hu : IsInternal (A := Q.obj) u) (a : A) :
    ∃ f : IPred Q.obj, ∀ i, Truth (ieval f i) ↔ u i = a := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨j,X,Y,hx,hy⟩ := obj_pair_tok Q.obj A
  obtain ⟨r,vs,hv⟩ := exists_pay ((tok_payload v).trans (arrTok hx hy))
  obtain ⟨s,ys,ha⟩ := exists_pay ((tok_payload a).trans (atStage hy r))
  have h := atStage (atStage hx r) s
  let f := fun k x => vs (s k) x = ys k
  let w := pack (arrTok h (fixedTok Prop s.stage)) f
  have hw : payload w = pay s.stage f := payPack _ _
  refine ⟨w,fun i => ?_⟩
  obtain ⟨q,t,ht⟩ := exists_pay ((tok_payload i).trans h)
  have p := fixedPay (evalPay (fixedTok Prop q.stage) (payAt hw q) ht.symm)
  have e := evalPay (atStage (atStage (atStage hy r) s) q)
    (payAt (payAt (x := v) hv.symm s) q) ht.symm
  have l := payAt (x := a) ha.symm q
  rw [p,truth_at]
  exact ⟨fun u => payload_inj (e.trans ((pay_eq.mpr u).trans l.symm)),
    fun u => pay_eq.mp (e.symm.trans ((congrArg payload u).trans l))⟩

namespace Screen
variable {X Y : C.Obj}

/- The projection of a total relation with a single-valued output modulo
    the denominator is a quotient of its source image. -/

open EnginePlot Codec

end Screen

open Codec

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
