import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02Empirical
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X04Focus
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Relay
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP01Extraction
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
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
namespace Conjectures.Bsd.ErXtrClean.XTR
open HXSysFixed.Obj
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {P : Recipient E}

namespace Reef

open ScaleExt
variable {A I U R : Obj.{0}}

/-- Pull back the real half-line through an arbitrary internal probe. -/
theorem low_test (u : Arr A (fixed ℝ)) :
    ∃ p : IPred A, ∀ i, Truth (ieval p i) ↔ (ieval u i : Hy ℝ) ≤ 0 := by
  obtain ⟨j,α,h⟩ := obj_single_tok A
  obtain ⟨r,f,hf⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  have ha := atStage h r
  let g := fun k (x : α (r k)) => f k x ≤ 0
  let p := pack (arrTok ha (fixedTok Prop r.stage)) g
  have e : payload p = pay r.stage g := payPack _ _
  refine ⟨p,fun i => ?_⟩
  obtain ⟨q,z,hz⟩ := exists_pay ((tok_payload i).trans ha)
  have ep := fixedPay (evalPay (fixedTok Prop q.stage) (payAt e q) hz.symm)
  have eu := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (x := u) hf.symm q) hz.symm)
  rw [ep,eu,show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
  change Truth _ ↔ Truth (hyMap₂ (· ≤ ·) _ _)
  rw [hyMap₂_germ]

theorem tape_finite (U R : Obj.{0}) [hu : HFinite U] [hr : HFinite R] :
    HFinite (Tape U R) := by
  obtain ⟨j,α,β,a,b⟩ := obj_pair_tok U R
  refine ⟨(finiteAt (arrTok b (arrTok a (fixedTok Bool j)))).mpr ?_⟩
  filter_upwards [(finiteAt a).mp hu.out,(finiteAt b).mp hr.out] with k h k'
  infer_instance

theorem tape_inhabited (U R : Obj.{0}) : Nonempty (Tape U R) :=
  ⟨iconst R (iconst U (B := fixed Bool) (std false))⟩

theorem tiny_zero (S : Scale) : S.Tiny 0 :=
  tiny_iff.mpr fun n => by rw [abs_zero]; exact inv_pos.mpr (pow_pos (v_pos S) n)

theorem vanishing [HFinite I] [Nonempty I] (S : Scale) (m : G.R)
    {f : I → G.R} (h : ∀ i, f i = 0) : S.Tiny (ravg f / m).val := by
  rw [show f = fun _ => 0 from funext h,ravg_const,zero_div]
  exact tiny_zero S

theorem res_nonneg {x : Hy ℝ} (nn : 0 ≤ x) : 0 ≤ res G x := by
  by_cases m : G.Mod x
  · have t := res_mono (mod_zero G) m nn
    rwa [show res G 0 = 0 from res_val 0] at t
  · have h : res G x = 0 := by unfold res; exact dite_eq_right m
    rw [h]

theorem locStep_pos {S : Scale} {b : Hy ℝ} (s : LocStep S b) : 0 ≤ b := by
  cases s with
  | two i lo hi => exact le_trans (by norm_num) (Player.q_ge_two _)

theorem one_row : hnatToReal (hcard (HFin 1)) ≤ rowCap := by
  rw [Player.card_fin]
  apply Player.real_le_iff.mpr
  let x := W3.ScaleSeq.Slackbits 695000000
  change 1 ≤ hyMap₂ (fun a b : ℕ => a ^ b) (std 2) x
  obtain ⟨j,f,e⟩ := hy_single_germ x
  rw [← e,← germ_const j 2,hyMap₂_germ]
  change std 1 ≤ _
  rw [← germ_const j 1]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.one_le_two_pow)

theorem fin_finite (a : Hy ℕ) : HFinite (HFin a) := by
  obtain ⟨j,f,h⟩ := hy_single_germ a
  exact ⟨(finiteAt (Player.fin_token h.symm)).mpr (Eventually.of_forall fun _ => inferInstance)⟩

/-- The internal action of an aligned permutation acts on each row. -/
theorem align_row (p : HPerm (Packet U)) (x : Tape U R) (i : R) :
    ieval (hpermApply (align p) x) i = hpermApply p (ieval x i) := by
  let a := obj_pair_tok (Packet U) R
  have h := a.choose_spec.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h.1))
  let r := t.choose
  let q := t.choose_spec.choose
  have hp : payload p = pay r.stage q := t.choose_spec.choose_spec.symm
  have ha := atStage h.1 r
  have hb := atStage h.2 r
  have he : payload (align (R := R) p) = pay r.stage
      (fun k => Equiv.arrowCongr (Equiv.refl (a.choose_spec.choose_spec.choose (r k))) (q k)) :=
    payPack (permTok (arrTok hb ha)) _
  obtain ⟨v,F,hf⟩ := exists_pay ((tok_payload x).trans (arrTok hb ha))
  obtain ⟨w,z,hz⟩ := exists_pay ((tok_payload i).trans (atStage hb v))
  have b := atStage (atStage ha v) w
  have ix := payAt (x := x) hf.symm w
  apply payload_inj
  exact (evalPay b (permPay (payAt (payAt he v) w) ix) hz.symm).trans
    (permPay (payAt (payAt hp v) w) (evalPay b ix hz.symm)).symm

def Focus (p : HPerm (Packet U)) (s : HFinset U) : Prop :=
  Preserves p s ∧ ∀ x : Packet U, ∀ i : U, ¬ HFinset.mem i s →
    ieval (hpermApply p x) i = ieval x i

end Reef
end Conjectures.Bsd.ErXtrClean.XTR
end
