import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08MenuCost
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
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
open W1.ScaleSeq (Q QN)
open ScaleExt

private def valDyn (n : ℕ) (s : D.{0}) : ℕ := by
  classical
  exact if h : s.type = Fin n then (cast h s.val).val else 0

private theorem valDyn_mk {n : ℕ} (x : Fin n) : valDyn n ⟨Fin n,x⟩ = x.val := by
  simp [valDyn]

private theorem valMap {n : Hy ℕ} (x : HFin n) :
    hval x = (germEquiv ℕ).symm (G.map₂ valDyn (germEquiv ℕ n) (payload x)) := by
  let s := g_surj ℕ (germEquiv ℕ n)
  let ns := s.choose_spec.choose
  have ht : (HFin n).token = g s.choose (fun i => Fin (ns i)) := by
    rw [HFin,Obj.token_ofToken]
    exact congrArg (G.map Fin) s.choose_spec.choose_spec.symm
  let t := exists_pay ((tok_payload x).trans ht)
  let r := t.choose
  let xs := t.choose_spec.choose
  have e : payload x = pay r.stage xs := t.choose_spec.choose_spec.symm
  have h : germEquiv ℕ n = g r.stage (fun k => ns (r k)) :=
    s.choose_spec.choose_spec.symm.trans (g_reidx r ns).symm
  exact congrArg (germEquiv ℕ).symm ((congrArg₂ (G.map₂ valDyn) h e).trans
    (congrArg (g r.stage) (funext fun k => valDyn_mk (xs k)))).symm

theorem valPay {n : Hy ℕ} {j : Stage} {ns : Sample → ℕ} (h : n = germ j ns)
    {x : HFin n} {xs : ∀ k, Fin (ns k)} (e : payload x = pay j xs) :
    hval x = germ j (fun k => (xs k).val) := by
  have hn : germEquiv ℕ n = g j ns := (congrArg (germEquiv ℕ) h).trans
    ((germEquiv ℕ).apply_symm_apply _)
  exact (valMap x).trans (congrArg (germEquiv ℕ).symm
    ((congrArg₂ (G.map₂ valDyn) hn e).trans (congrArg (g j) (funext fun k => valDyn_mk (xs k)))))

theorem reindexNat {n : Hy ℕ} {j : Stage} {ns : Sample → ℕ} (h : n = germ j ns)
    (r : Reidx j) : n = germ r.stage (fun k => ns (r k)) :=
  h.trans (congrArg (germEquiv ℕ).symm (g_reidx r ns).symm)

/-- Internal injection into the first hcard A slots. The image bound is
    uniform over all subsequent reindexings. -/
theorem prefix_embedding (A : Obj.{0}) [f : HFinite A] {n : Hy ℕ} (room : hcard A ≤ n) :
    ∃ e : Arr A (HFin n), Function.Injective (ieval e) ∧
      ∀ a, hval (ieval e a) < hcard A := by
  classical
  obtain ⟨j,α,ha⟩ := obj_single_tok A
  obtain ⟨r,ns,hs⟩ := exists_pay ((tok_payload (I := fixed ℕ) n).trans (fixedTok ℕ j))
  have hn := fixedPay (x := (show fixed ℕ from n)) hs.symm
  have hb := atStage ha r
  rw [cardAt hb,hn] at room
  obtain ⟨q,_,ok⟩ := reindex_of_eventually
    (((finiteAt hb).mp f.out).and ((hyPred₂_iff (· ≤ ·)).mp room))
  let B := fun k => α (r (q k))
  let m := fun k => ns (q k)
  have step (k : Sample) : ∃ e : B k ↪ Fin (m k), ∀ a, (e a).val < Nat.card (B k) := by
    let : Finite (B k) := (ok k).1
    let := Fintype.ofFinite (B k)
    let t : B k ≃ Fin (Nat.card (B k)) :=
      Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])
    exact ⟨t.toEmbedding.trans (Fin.castLEEmb (ok k).2),fun a => (t a).isLt⟩
  choose e he using step
  have ht := atStage hb q
  have hm := reindexNat hn q
  have hu := fin_token hm
  let z := pack (arrTok ht hu) (fun k a => e k a)
  have hz : payload z = pay q.stage (fun k a => e k a) := payPack _ _
  refine ⟨z,?_,?_⟩
  · intro a b eq
    obtain ⟨s,x,hx⟩ := exists_pay ((tok_payload a).trans ht)
    obtain ⟨t,y,hy⟩ := exists_pay ((tok_payload b).trans (atStage ht s))
    have h1 := evalPay (atStage (atStage hu s) t) (payAt (payAt hz s) t) (payAt (x := a) hx.symm t)
    have h2 := evalPay (atStage (atStage hu s) t) (payAt (payAt hz s) t) hy.symm
    have d := pay_eq.mp (h1.symm.trans ((congrArg payload eq).trans h2))
    apply payload_inj
    exact (payAt (x := a) hx.symm t).trans ((pay_eq.mpr
      (d.mono fun k hk => (e (s (t k))).injective hk)).trans hy)
  · intro a
    obtain ⟨s,x,hx⟩ := exists_pay ((tok_payload a).trans ht)
    have b := evalPay (atStage hu s) (payAt hz s) hx.symm
    rw [valPay (reindexNat hm s) b,cardAt (atStage ht s)]
    exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => he (s k) (x k))

abbrev Tags (I : Obj.{0}) := ProdObj (HFin copies) I

structure Seating (I : Obj.{0}) where
  size : accuracy.Mod (hnatToReal (hcard I))
  map : Arr (Tags I) Bank
  injective : Function.Injective (ieval map)
  early : ∀ t, hval (ieval map t) < copies * hcard I

theorem seat {I : Obj.{0}} [f : HFinite I] (small : accuracy.Mod (hnatToReal (hcard I))) :
    Nonempty (Seating I) := by
  have ht : HFinite (Tags I) := by
    obtain ⟨j,α,hi⟩ := obj_single_tok I
    obtain ⟨r,ns,e⟩ := exists_pay ((tok_payload (I := fixed ℕ) copies).trans (fixedTok ℕ j))
    have hn := fixedPay (x := (show fixed ℕ from copies)) e.symm
    have h := atStage hi r
    refine ⟨(finiteAt (prodTok (fin_token hn) h)).mpr ?_⟩
    filter_upwards [(finiteAt h).mp f.out] with k hk
    infer_instance
  have c : hcard (Tags I) = copies * hcard I := by rw [Tags,card_prod,card_fin]
  obtain ⟨z,h,l⟩ := prefix_embedding (Tags I) (c.le.trans (bank_room small))
  exact ⟨⟨small,z,h,fun t => (l t).trans_eq c⟩⟩

theorem compile {I : Obj.{0}} [HFinite I] (small : accuracy.Mod (hnatToReal (hcard I)))
    (m : Menu I) (fee : accuracy.Mod (hlog (hnatToReal (HFinset.card m) + 1))) :
    ∃ l : Menu Dot, RepresentativeScripts m l tracks ∧
      locTier.Mod (hnatToReal (HFinset.card l)) := by
  let := dot_finite
  exact compile_menu m tracks (address small fee) (dot_room small)
    (q_mod (i := 504000000) (by decide)) (promote (by decide) small)

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
