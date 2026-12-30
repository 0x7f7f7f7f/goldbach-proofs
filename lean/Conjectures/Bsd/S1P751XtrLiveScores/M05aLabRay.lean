import Conjectures.Bsd.S1P751XtrLiveScores.M05a1LabRay

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Ensemble Ray approximation and CAT(0) metric over Lab (part 2). -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open W3.XTR (hpermApply)
open scoped Classical

namespace LabCore
namespace Lab
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] (E : Lab C)

private theorem zseg_tick_internal (N : Hy ℤ) :
    IsInternal (A := ZSeg (-N) N) (B := fixed ℝ) (fun i => Mesh.tick (ZSeg.val i)) := by
  obtain ⟨j, ns, es, hN, he⟩ := hy_pair_germ N Mesh.mesh
  have hlen : zsegLen (-N) N = germ j (fun k => (ns k - (-ns k) + 1).toNat) := by
    rw [← hN, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun a : ℤ => -a) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
  let u : Arr (ZSeg (-N) N) (fixed ℝ) := pack (arrTok (fin_token hlen) (fixedTok ℝ j))
    (fun k (f : Fin ((ns k - (-ns k) + 1).toNat)) => ((-ns k + (f.val : ℤ)) : ℝ) * es k)
  have hu_pay : payload u = pay j (fun k (f : Fin ((ns k - (-ns k) + 1).toNat)) => ((-ns k + (f.val : ℤ)) : ℝ) * es k) := payPack _ _
  refine ⟨u, funext fun i => ?_⟩
  obtain ⟨q, fs, hfs⟩ := exists_pay ((tok_payload i).trans (fin_token hlen))
  have hv := valPay (reindexNat hlen q) hfs.symm
  have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu_pay q) hfs.symm)
  rw [hev]
  unfold Mesh.tick ZSeg.val
  rw [hv, hnatToInt, hyMap_germ, reindexGerm_M05a hN.symm q, reindexGerm_M05a he.symm q]
  have hneg : -(germ q.stage (fun k => ns (q k))) = germ q.stage (fun k => -ns (q k)) :=
    hyMap_germ (fun z : ℤ => -z) _ _
  have hadd : germ q.stage (fun k => -ns (q k)) + germ q.stage (fun k => ((fs k).val : ℤ)) =
      germ q.stage (fun k => -ns (q k) + ((fs k).val : ℤ)) :=
    hyMap₂_germ (· + ·) _ _ _
  rw [hneg, hadd, hyMap_germ]
  have hmul : (germ q.stage (fun i => ((-ns (q i) + ((fs i).val : ℤ) : ℤ) : ℝ))) * (germ q.stage (fun k => es (q k))) =
      germ q.stage (fun i => ((-ns (q i) + ((fs i).val : ℤ) : ℤ) : ℝ) * es (q i)) :=
    hyMap₂_germ (fun x y : ℝ => x * y) _ _ _
  rw [hmul]
  exact germ_eq.mpr (Eventually.of_forall fun i => by push_cast; rfl)

theorem ray_tr_approx (X : E.Ray) : ∃ u, Approx (fun w => flagTr (X w)) u := by
  obtain ⟨s, _, B, _, _, mB, Bnn, _, hs_gr, _, _, hB⟩ := E.ray_uniform_grain X
  let N : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) (B * W1.horizonH) + 1
  let T : Obj.{0} := ZSeg (-N) N
  have hT : Testable T := testable_zseg_ticks_M05a mB Bnn
  let P : Probe := ⟨ProdObj E.Ω T, prod_testable_M05a E.test hT⟩
  have htickP : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => Mesh.tick (ZSeg.val (right p))) :=
    internalComp (B := T) (zseg_tick_internal N) (in_right (I := E.Ω) (J := T))
  have hX : C.zoneSpace.plot (I := P) (fun p => Law.code ((X (left p)).cut (Mesh.tick (ZSeg.val (right p)))).zone) := by
    have h1 : C.zoneSpace.plot (I := P) (fun p => Law.code ((X (ieval (iid E.Ω) (ieval in_left.choose p))).cut
        (Mesh.tick (ZSeg.val (right p)))).zone) :=
      (X.legal ⟨E.Ω, E.test⟩ (iid E.Ω)).1 P in_left.choose _ htickP
    exact cut_plot_congr_M05a E (fun p => by rw [idEval E.Ω, ← congrFun in_left.choose_spec p]) X h1
  have h0 : C.zoneSpace.plot (I := P) (fun p => Law.code (R12EngineLift.Flag.zeroCut (E.V (left p)) (Mesh.tick (ZSeg.val (right p)))).zone) := by
    have h1 : C.zoneSpace.plot (I := P) (fun p => Law.code (((Ray.const E 0 (mod_zero G)) (ieval (iid E.Ω) (ieval in_left.choose p))).cut
        (Mesh.tick (ZSeg.val (right p)))).zone) :=
      ((Ray.const E 0 (mod_zero G)).legal ⟨E.Ω, E.test⟩ (iid E.Ω)).1 P in_left.choose _ htickP
    exact cut_plot_congr_M05a E (fun p => by rw [idEval E.Ω, ← congrFun in_left.choose_spec p]) (Ray.const E 0 (mod_zero G)) h1
  have hwireP : Plot (I := P) (fun p => (E.V (left p)).wire) := by
    have h1 := E.legal_wire P in_left.choose
    convert h1 using 1; funext p; rw [← congrFun in_left.choose_spec p]
  obtain ⟨u1, hu1⟩ := C.legal_length (P := P) _ _ hwireP hX
  obtain ⟨u2, hu2⟩ := C.legal_length (P := P) _ _ hwireP h0
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨u1, rfl⟩ ⟨u2, rfl⟩
  obtain ⟨j0, α, hΩ⟩ := obj_single_tok E.Ω
  obtain ⟨j1, bs0, hs0, hbs0, hhs0⟩ := hy_pair_germ B W1.horizonH
  let j := j0.joint j1
  let qa := Reidx.grow (Stage.le_joint_left j0 j1)
  let qb := Reidx.grow (Stage.le_joint_right j0 j1)
  let bs := fun k => bs0 (qb k)
  let hs := fun k => hs0 (qb k)
  let es := fun k => (hs k)⁻¹
  let ns := fun k => ⌈bs k * hs k⌉ + 1
  have hbs : B = germ j bs := reindexGerm_M05a hbs0.symm qb
  have hhs : W1.horizonH = germ j hs := reindexGerm_M05a hhs0.symm qb
  have hes : Mesh.mesh = germ j es := by
    unfold Mesh.mesh; rw [hhs]; exact hyMap_germ Inv.inv _ _
  have hN_eq : N = germ j ns := by
    show hyMap (fun r : ℝ => ⌈r⌉) (B * W1.horizonH) + 1 = _
    rw [hbs, hhs, show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hyMap₂ (· + ·) (hyMap (fun r : ℝ => ⌈r⌉) (hyMap₂ (· * ·) _ _)) _ = _
    rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
  have hlen : zsegLen (-N) N = germ j (fun k => (ns k - (-ns k) + 1).toNat) := by
    rw [hN_eq, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun a : ℤ => -a) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
  have hΩ0 := atStage hΩ qa
  obtain ⟨r1, ws, hws⟩ := prod_eval_repr_M05a hΩ0 (fin_token hlen) w
  let hΩ' := atStage hΩ0 r1
  have hlen' := reindexNat hlen r1
  have hes' := reindexGerm_M05a hes r1
  have hbs' := reindexGerm_M05a hbs r1
  have hhs' := reindexGerm_M05a hhs r1
  have hN' := reindexGerm_M05a hN_eq r1
  let evalAt (k : Sample) (a : α (qa (r1 k))) (t : ℝ) : ℝ :=
    let idx : ℤ := ⌊t / es (r1 k)⌋
    if hc : -ns (r1 k) ≤ idx ∧ idx ≤ ns (r1 k) then
      have hlt : (idx + ns (r1 k)).toNat < (ns (r1 k) - (-ns (r1 k)) + 1).toNat :=
        Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
      ws k (a, ⟨(idx + ns (r1 k)).toNat, hlt⟩)
    else 0
  let outArr : Arr E.Ω (fixed ℝ) := pack (arrTok hΩ' (fixedTok ℝ r1.stage))
    (fun k a => Mesh.integralAt (es (r1 k)) (bs (r1 k)) (evalAt k a))
  have hout_pay : payload outArr = pay r1.stage
    (fun k a => Mesh.integralAt (es (r1 k)) (bs (r1 k)) (evalAt k a)) := payPack _ _
  refine ⟨outArr, fun a => ?_⟩
  obtain ⟨q, as, has⟩ := exists_pay ((tok_payload a).trans hΩ')
  have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hout_pay q) has.symm)
  let fib : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ q.stage) (fixedTok ℝ q.stage))
    (fun k t => evalAt (q k) (as k) t)
  have hfib_pay : payload fib = pay q.stage (fun k t => evalAt (q k) (as k) t) := payPack _ _
  have hsupp : Mesh.Supported (fun t => ((X a).cut t).dim - (R12EngineLift.Flag.zeroCut (E.V a) t).dim) B := by
    refine ⟨mB, fun t ht => ?_⟩
    dsimp only
    by_cases h1 : t ≤ -B
    · rw [(hs_gr a).full (fun x hx => h1.trans (by linarith [(abs_le.mp (hB a x hx)).1])),
        R12EngineLift.Flag.zeroCut, ite_eq_left (h1.trans (neg_nonpos.mpr Bnn)), sub_self]
    · have h2 : B < t := by by_contra hle; exact ht ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
      rw [(hs_gr a).empty (fun x hx => (abs_le.mp (hB a x hx)).2.trans_lt h2),
        R12EngineLift.Flag.zeroCut, ite_eq_right (not_le.mpr (Bnn.trans_lt h2)), sub_self]
  have hrepr : Mesh.Represents B (fun t => ((X a).cut t).dim - (R12EngineLift.Flag.zeroCut (E.V a) t).dim) fib := by
    intro idx hlo hhi
    let t := Mesh.tick idx
    obtain ⟨q', is, his⟩ := exists_pay ((tok_payload (I := fixed ℤ) idx).trans (fixedTok ℤ q.stage))
    have hidx_eq : idx = germ q'.stage is := fixedPay (x := (idx : fixed ℤ)) his.symm
    have ht_eq : t = germ q'.stage (fun k => (is k : ℝ) * es (r1 (q (q' k)))) := by
      unfold t Mesh.tick; rw [hidx_eq, reindexGerm_M05a hes' (q.comp q')]
      change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (germ q'.stage (fun k => es (r1 (q (q' k))))) = _
      rw [hyMap_germ, hyMap₂_germ]
    have hpos_ev : ∀ᶠ k in base q'.stage, 0 < hs (r1 (q (q' k))) := by
      have hp : (0 : Hy ℝ) < W1.horizonH :=
        (by norm_num : (0 : Hy ℝ) < |(1 : Hy ℝ)|).trans (ErXtrClean.XTR.Lab.mod_horizon (mod_one ledgerD))
      rw [reindexGerm_M05a hhs' (q.comp q'), show (0 : Hy ℝ) = germ q'.stage (fun _ => 0) from (germ_const _ _).symm] at hp
      exact (hyPred₂_iff (· < ·)).mp hp
    have hlo_ev : ∀ᶠ k in base q'.stage, -bs (r1 (q (q' k))) < (is k : ℝ) * es (r1 (q (q' k))) := by
      rw [show Mesh.tick idx = t from rfl, ht_eq, reindexGerm_M05a hbs' (q.comp q')] at hlo
      change hyMap Neg.neg (germ q'.stage (fun k => bs (r1 (q (q' k))))) < _ at hlo; rw [hyMap_germ] at hlo
      exact (hyPred₂_iff (· < ·)).mp hlo
    have hhi_ev : ∀ᶠ k in base q'.stage, (is k : ℝ) * es (r1 (q (q' k))) ≤ bs (r1 (q (q' k))) := by
      rw [show Mesh.tick idx = t from rfl, ht_eq, reindexGerm_M05a hbs' (q.comp q')] at hhi
      exact (hyPred₂_iff (· ≤ ·)).mp hhi
    have hbd_ev : ∀ᶠ k in base q'.stage, -ns (r1 (q (q' k))) ≤ is k ∧ is k ≤ ns (r1 (q (q' k))) := by
      filter_upwards [hpos_ev, hlo_ev, hhi_ev] with k hp hl hh
      dsimp only [es, ns] at hl hh ⊢
      have h1 : -bs (r1 (q (q' k))) * hs (r1 (q (q' k))) < (is k : ℝ) := by
        have := mul_lt_mul_of_pos_right hl hp; rwa [inv_mul_cancel_right₀ (ne_of_gt hp)] at this
      have h2 : (is k : ℝ) ≤ bs (r1 (q (q' k))) * hs (r1 (q (q' k))) := by
        have := mul_le_mul_of_nonneg_right hh hp.le; rwa [inv_mul_cancel_right₀ (ne_of_gt hp)] at this
      have hc : bs (r1 (q (q' k))) * hs (r1 (q (q' k))) ≤ (⌈bs (r1 (q (q' k))) * hs (r1 (q (q' k)))⌉ : ℝ) :=
        Int.le_ceil _
      have hle_r : (is k : ℝ) ≤ ((⌈bs (r1 (q (q' k))) * hs (r1 (q (q' k)))⌉ + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have hge_r : ((-(⌈bs (r1 (q (q' k))) * hs (r1 (q (q' k)))⌉ + 1) : ℤ) : ℝ) ≤ (is k : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast hge_r, by exact_mod_cast hle_r⟩
    obtain ⟨q'', _, hq''⟩ := reindex_of_eventually (hbd_ev.and hpos_ev)
    let fidx : ∀ k, Fin ((ns (r1 (q (q' (q'' k)))) - (-ns (r1 (q (q' (q'' k))))) + 1).toNat) := fun k =>
      ⟨(is (q'' k) + ns (r1 (q (q' (q'' k))))).toNat,
        Int.ofNat_lt.mp (by
          have := (hq'' k).1
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩
    let tidx : T := pack (atStage (fin_token hlen') ((q.comp q').comp q'')) fidx
    have htidx_pay : payload tidx = pay q''.stage fidx := payPack _ _
    have htidx_val : ZSeg.val tidx = idx := by
      have hv := valPay (reindexNat hlen' ((q.comp q').comp q'')) htidx_pay
      unfold ZSeg.val
      rw [hv, hnatToInt, hyMap_germ, reindexGerm_M05a hN' ((q.comp q').comp q''), reindexGerm_M05a hidx_eq q'']
      change (-germ q''.stage (fun k => ns (r1 (q (q' (q'' k)))))) +
          germ q''.stage (fun k => ((fidx k).val : ℤ)) = _
      have hneg : -(germ q''.stage (fun k => ns (r1 (q (q' (q'' k)))))) =
          germ q''.stage (fun k => -ns (r1 (q (q' (q'' k))))) := hyMap_germ (fun z : ℤ => -z) _ _
      rw [hneg]
      have hadd : germ q''.stage (fun k => -ns (r1 (q (q' (q'' k))))) +
          germ q''.stage (fun k => ((fidx k).val : ℤ)) =
          germ q''.stage (fun k => -ns (r1 (q (q' (q'' k)))) + ((fidx k).val : ℤ)) :=
        hyMap₂_germ (· + ·) _ _ _
      rw [hadd]
      exact germ_eq.mpr (Eventually.of_forall fun k => by
        dsimp only [fidx]; have := (hq'' k).1
        rw [Int.toNat_of_nonneg (by omega)]; omega)
    have he1 := fixedPay (evalPay (fixedTok ℝ q''.stage) (payAt hfib_pay (q'.comp q''))
      (payFixed t (reindexGerm_M05a ht_eq q'')))
    have he2 : (ieval w (zip a tidx) : Hy ℝ) =
        germ q''.stage (fun k => ws (q (q' (q'' k))) (as (q' (q'' k)), fidx k)) :=
      hws (q := (q.comp q').comp q'') (payAt has.symm (q'.comp q'')) htidx_pay
    have he12 : (ieval fib t : Hy ℝ) = ieval w (zip a tidx) := by
      rw [he1, he2]
      refine germ_eq.mpr (Eventually.of_forall fun k => ?_)
      have hevalAt : ∀ (z : ℤ) (hc : -ns (r1 (q (q' (q'' k)))) ≤ z ∧ z ≤ ns (r1 (q (q' (q'' k))))) (x : ℝ),
          ⌊x / es (r1 (q (q' (q'' k))))⌋ = z →
          evalAt (q (q' (q'' k))) (as (q' (q'' k))) x =
            ws (q (q' (q'' k))) (as (q' (q'' k)), ⟨(z + ns (r1 (q (q' (q'' k))))).toNat,
              Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩) := by
        intro z hc x hx
        dsimp only [evalAt]; rw [dif_pos (by rwa [hx])]; congr 2; exact Fin.ext (by simp [hx])
      have hp := (hq'' k).2
      have hfl : ⌊((is (q'' k) : ℝ) * es (r1 (q (q' (q'' k))))) / es (r1 (q (q' (q'' k))))⌋ = is (q'' k) := by
        rw [mul_div_cancel_right₀ _ (inv_ne_zero (ne_of_gt hp)), Int.floor_intCast]
      dsimp only [fidx, Reidx.comp]
      exact hevalAt (is (q'' k)) (hq'' k).1 _ hfl
    rw [he12, ← congrFun hw (zip a tidx)]
    have hdiff1 : G.Tiny (ieval u1 (zip a tidx) - (C.length ((X a).cut t).zone).val) := by
      have hgen : ∀ (p : P) (hl : left p = a) (hr : ZSeg.val (right p) = idx),
          G.Tiny (ieval u1 p - (C.length ((X a).cut t).zone).val) := fun p hl hr => by
        subst hl
        have ht' : Mesh.tick (ZSeg.val (right p)) = t := by rw [hr]
        have h1 := hu1 p; dsimp only at h1; rwa [ht'] at h1
      exact hgen (zip a tidx) (left_zip a tidx) (by rw [right_zip, htidx_val])
    have hdiff2 : G.Tiny (ieval u2 (zip a tidx) - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t).zone).val) := by
      have hgen : ∀ (p : P) (hl : left p = a) (hr : ZSeg.val (right p) = idx),
          G.Tiny (ieval u2 p - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t).zone).val) := fun p hl hr => by
        subst hl
        have ht' : Mesh.tick (ZSeg.val (right p)) = t := by rw [hr]
        have h1 := hu2 p; dsimp only at h1; rwa [ht'] at h1
      exact hgen (zip a tidx) (left_zip a tidx) (by rw [right_zip, htidx_val])
    change G.Tiny ((ieval u1 (zip a tidx) - ieval u2 (zip a tidx)) - (((X a).cut t).dim.val - (R12EngineLift.Flag.zeroCut (E.V a) t).dim.val))
    have hdim_sub : ((X a).cut t).dim.val - (R12EngineLift.Flag.zeroCut (E.V a) t).dim.val =
        (C.length ((X a).cut t).zone).val - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t).zone).val := by
      change ((C.length ((X a).cut t).zone).val - (C.length (E.V a).den).val) -
        ((C.length (R12EngineLift.Flag.zeroCut (E.V a) t).zone).val - (C.length (E.V a).den).val) = _; ring
    rw [hdim_sub, show (ieval u1 (zip a tidx) : Hy ℝ) - ieval u2 (zip a tidx) - _ =
      (ieval u1 (zip a tidx) - (C.length ((X a).cut t).zone).val) +
      -(ieval u2 (zip a tidx) - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t).zone).val) by ring]
    exact tiny_add hdiff1 (tiny_neg hdiff2)
  have hls : Mesh.lineSum B fib = ieval outArr a := by
    rw [lineSum_at (reindexGerm_M05a hes' q) (reindexGerm_M05a hbs' q) hfib_pay, hev]
  dsimp only
  unfold flagTr R12EngineLift.Flag.liftCuts
  rw [mesh_integral_eq hsupp hrepr, hls]
  exact res_approx (by rw [← hls]; exact lineSum_mod hsupp hrepr)

theorem ray_pair_approx (X Y : E.Ray) :
    ∃ u, Approx (fun w => Flag.pairCuts (X w).cut (Y w).cut) u := by
  obtain ⟨sX, _, BX, _, _, mBX, BXnn, _, hsX_gr, _, _, hBX⟩ := E.ray_uniform_grain X
  obtain ⟨sY, _, BY, _, _, mBY, BYnn, _, hsY_gr, _, _, hBY⟩ := E.ray_uniform_grain Y
  let B : Hy ℝ := max BX BY
  have mB : G.Mod B := mod_max_M05a mBX mBY
  have Bnn : 0 ≤ B := BXnn.trans (le_max_left _ _)
  let N : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) (B * W1.horizonH) + 1
  let T : Obj.{0} := ZSeg (-N) N
  have hT : Testable T := testable_zseg_ticks_M05a mB Bnn
  let P2 : Obj.{0} := ProdObj E.Ω T
  let P3 : Probe := ⟨ProdObj P2 T, prod_testable_M05a (prod_testable_M05a E.test hT) hT⟩
  have hwP3 : Plot (I := P3) (fun p => (E.V (left (left p))).wire) := by
    obtain ⟨v, hv⟩ := internalComp (in_left (I := E.Ω) (J := T)) (in_left (I := P2) (J := T))
    have h1 := E.legal_wire P3 v; convert h1 using 1; funext p; rw [← congrFun hv p]
  have hmk3 {f : ∀ p : P3, (E.V (left (left p))).Sub}
      (hf : C.zoneSpace.plot (I := P3) (fun p => Law.code (f p).zone))
      {g : ∀ p : P3, (E.V (left (left p))).Sub}
      (hg : C.zoneSpace.plot (I := P3) (fun p => Law.code (g p).zone)) :
      C.zoneSpace.plot (I := P3) (fun p => Law.code (f p ⊓ g p).zone) := by
    have hprod3 := EnginePlot.Coherent.legal_prod hwP3 hwP3
    have hfst3 := EnginePlot.Coherent.legal_fst hwP3 hwP3
    have hsnd3 := EnginePlot.Coherent.legal_snd hwP3 hwP3
    have hsub3 : Plot (I := P3) (fun p => Knobs.sub (E.V (left (left p))).wire) :=
      EnginePlot.Coherent.legal_hsub hprod3 hwP3 hfst3 hsnd3
    have hp := C.legal_prodZone _ _ _ _ hwP3 hwP3 hf hg
    have hc := C.legal_cutZone _ _ _ _ hprod3 hwP3 hp hsub3
    exact C.legal_imageZone _ _ _ _ hprod3 hwP3 hc hfst3
  have htick1 : IsInternal (A := P3.obj) (B := fixed ℝ) (fun p => Mesh.tick (ZSeg.val (right (left p)))) :=
    internalComp (B := T) (zseg_tick_internal N) (internalComp (in_right (I := E.Ω) (J := T)) (in_left (I := P2) (J := T)))
  have htick2 : IsInternal (A := P3.obj) (B := fixed ℝ) (fun p => Mesh.tick (ZSeg.val (right p))) :=
    internalComp (B := T) (zseg_tick_internal N) (in_right (I := P2) (J := T))
  have hX3 : C.zoneSpace.plot (I := P3) (fun p => Law.code ((X (left (left p))).cut (Mesh.tick (ZSeg.val (right (left p))))).zone) := by
    obtain ⟨v, hv⟩ := internalComp (in_left (I := E.Ω) (J := T)) (in_left (I := P2) (J := T))
    have h1 : C.zoneSpace.plot (I := P3) (fun p => Law.code ((X (ieval (iid E.Ω) (ieval v p))).cut
        (Mesh.tick (ZSeg.val (right (left p))))).zone) :=
      (X.legal ⟨E.Ω, E.test⟩ (iid E.Ω)).1 P3 v _ htick1
    exact cut_plot_congr_M05a E (fun p => by rw [idEval E.Ω, ← congrFun hv p]) X h1
  have h0t3 : C.zoneSpace.plot (I := P3) (fun p => Law.code (R12EngineLift.Flag.zeroCut (E.V (left (left p))) (Mesh.tick (ZSeg.val (right (left p))))).zone) := by
    obtain ⟨v, hv⟩ := internalComp (in_left (I := E.Ω) (J := T)) (in_left (I := P2) (J := T))
    have h1 : C.zoneSpace.plot (I := P3) (fun p => Law.code (((Ray.const E 0 (mod_zero G)) (ieval (iid E.Ω) (ieval v p))).cut
        (Mesh.tick (ZSeg.val (right (left p))))).zone) :=
      ((Ray.const E 0 (mod_zero G)).legal ⟨E.Ω, E.test⟩ (iid E.Ω)).1 P3 v _ htick1
    exact cut_plot_congr_M05a E (fun p => by rw [idEval E.Ω, ← congrFun hv p]) (Ray.const E 0 (mod_zero G)) h1
  have hY3 : C.zoneSpace.plot (I := P3) (fun p => Law.code ((Y (left (left p))).cut (Mesh.tick (ZSeg.val (right p)))).zone) := by
    obtain ⟨v, hv⟩ := internalComp (in_left (I := E.Ω) (J := T)) (in_left (I := P2) (J := T))
    have h1 : C.zoneSpace.plot (I := P3) (fun p => Law.code ((Y (ieval (iid E.Ω) (ieval v p))).cut
        (Mesh.tick (ZSeg.val (right p)))).zone) :=
      (Y.legal ⟨E.Ω, E.test⟩ (iid E.Ω)).1 P3 v _ htick2
    exact cut_plot_congr_M05a E (fun p => by rw [idEval E.Ω, ← congrFun hv p]) Y h1
  have h0s3 : C.zoneSpace.plot (I := P3) (fun p => Law.code (R12EngineLift.Flag.zeroCut (E.V (left (left p))) (Mesh.tick (ZSeg.val (right p)))).zone) := by
    obtain ⟨v, hv⟩ := internalComp (in_left (I := E.Ω) (J := T)) (in_left (I := P2) (J := T))
    have h1 : C.zoneSpace.plot (I := P3) (fun p => Law.code (((Ray.const E 0 (mod_zero G)) (ieval (iid E.Ω) (ieval v p))).cut
        (Mesh.tick (ZSeg.val (right p)))).zone) :=
      ((Ray.const E 0 (mod_zero G)).legal ⟨E.Ω, E.test⟩ (iid E.Ω)).1 P3 v _ htick2
    exact cut_plot_congr_M05a E (fun p => by rw [idEval E.Ω, ← congrFun hv p]) (Ray.const E 0 (mod_zero G)) h1
  obtain ⟨u1, hu1⟩ := C.legal_length (P := P3) _ _ hwP3 (hmk3 hX3 hY3)
  obtain ⟨u2, hu2⟩ := C.legal_length (P := P3) _ _ hwP3 (hmk3 hX3 h0s3)
  obtain ⟨u3, hu3⟩ := C.legal_length (P := P3) _ _ hwP3 (hmk3 h0t3 hY3)
  obtain ⟨u4, hu4⟩ := C.legal_length (P := P3) _ _ hwP3 (hmk3 h0t3 h0s3)
  obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨u1, rfl⟩ ⟨u2, rfl⟩
  obtain ⟨w2, hw2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨u3, rfl⟩ ⟨u4, rfl⟩
  obtain ⟨j0, α, hΩ⟩ := obj_single_tok E.Ω
  obtain ⟨j1, bs0, hs0, hbs0, hhs0⟩ := hy_pair_germ B W1.horizonH
  let j := j0.joint j1
  let qa := Reidx.grow (Stage.le_joint_left j0 j1)
  let qb := Reidx.grow (Stage.le_joint_right j0 j1)
  let bs := fun k => bs0 (qb k)
  let hs := fun k => hs0 (qb k)
  let es := fun k => (hs k)⁻¹
  let ns := fun k => ⌈bs k * hs k⌉ + 1
  have hbs : B = germ j bs := reindexGerm_M05a hbs0.symm qb
  have hhs : W1.horizonH = germ j hs := reindexGerm_M05a hhs0.symm qb
  have hes : Mesh.mesh = germ j es := by
    unfold Mesh.mesh; rw [hhs]; exact hyMap_germ Inv.inv _ _
  have hN_eq : N = germ j ns := by
    show hyMap (fun r : ℝ => ⌈r⌉) (B * W1.horizonH) + 1 = _
    rw [hbs, hhs, show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hyMap₂ (· + ·) (hyMap (fun r : ℝ => ⌈r⌉) (hyMap₂ (· * ·) _ _)) _ = _
    rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
  have hlen : zsegLen (-N) N = germ j (fun k => (ns k - (-ns k) + 1).toNat) := by
    rw [hN_eq, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun a : ℤ => -a) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
  let hΩ0 := atStage hΩ qa
  obtain ⟨r1, ws1, hws1⟩ := prod3_eval_repr_M05a hΩ0 (fin_token hlen) (fin_token hlen) w1
  obtain ⟨r2, ws2, hws2⟩ := prod3_eval_repr_M05a (atStage hΩ0 r1) (atStage (fin_token hlen) r1) (atStage (fin_token hlen) r1) w2
  let hΩ' := atStage (atStage hΩ0 r1) r2
  have hlen' := reindexNat (reindexNat hlen r1) r2
  have hes' := reindexGerm_M05a (reindexGerm_M05a hes r1) r2
  have hbs' := reindexGerm_M05a (reindexGerm_M05a hbs r1) r2
  have hhs' := reindexGerm_M05a (reindexGerm_M05a hhs r1) r2
  have hN' := reindexGerm_M05a (reindexGerm_M05a hN_eq r1) r2
  let eval1 (k : Sample) (a : α (qa (r1 (r2 k)))) (t s : ℝ) : ℝ :=
    let i1 : ℤ := ⌊t / es (r1 (r2 k))⌋
    let i2 : ℤ := ⌊s / es (r1 (r2 k))⌋
    if hc1 : -ns (r1 (r2 k)) ≤ i1 ∧ i1 ≤ ns (r1 (r2 k)) then
      if hc2 : -ns (r1 (r2 k)) ≤ i2 ∧ i2 ≤ ns (r1 (r2 k)) then
        have hlt1 : (i1 + ns (r1 (r2 k))).toNat < (ns (r1 (r2 k)) - (-ns (r1 (r2 k))) + 1).toNat :=
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
        have hlt2 : (i2 + ns (r1 (r2 k))).toNat < (ns (r1 (r2 k)) - (-ns (r1 (r2 k))) + 1).toNat :=
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
        ws1 (r2 k) ((a, ⟨(i1 + ns (r1 (r2 k))).toNat, hlt1⟩), ⟨(i2 + ns (r1 (r2 k))).toNat, hlt2⟩)
      else 0
    else 0
  let eval2 (k : Sample) (a : α (qa (r1 (r2 k)))) (t s : ℝ) : ℝ :=
    let i1 : ℤ := ⌊t / es (r1 (r2 k))⌋
    let i2 : ℤ := ⌊s / es (r1 (r2 k))⌋
    if hc1 : -ns (r1 (r2 k)) ≤ i1 ∧ i1 ≤ ns (r1 (r2 k)) then
      if hc2 : -ns (r1 (r2 k)) ≤ i2 ∧ i2 ≤ ns (r1 (r2 k)) then
        have hlt1 : (i1 + ns (r1 (r2 k))).toNat < (ns (r1 (r2 k)) - (-ns (r1 (r2 k))) + 1).toNat :=
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
        have hlt2 : (i2 + ns (r1 (r2 k))).toNat < (ns (r1 (r2 k)) - (-ns (r1 (r2 k))) + 1).toNat :=
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
        ws2 k ((a, ⟨(i1 + ns (r1 (r2 k))).toNat, hlt1⟩), ⟨(i2 + ns (r1 (r2 k))).toNat, hlt2⟩)
      else 0
    else 0
  let outArr : Arr E.Ω (fixed ℝ) := pack (arrTok hΩ' (fixedTok ℝ r2.stage))
    (fun k a => Mesh.integralAt (es (r1 (r2 k))) (bs (r1 (r2 k))) (fun t =>
      Mesh.integralAt (es (r1 (r2 k))) (bs (r1 (r2 k))) (fun s => eval1 k a t s) -
      Mesh.integralAt (es (r1 (r2 k))) (bs (r1 (r2 k))) (fun s => eval2 k a t s)))
  have hout_pay : payload outArr = pay r2.stage
    (fun k a => Mesh.integralAt (es (r1 (r2 k))) (bs (r1 (r2 k))) (fun t =>
      Mesh.integralAt (es (r1 (r2 k))) (bs (r1 (r2 k))) (fun s => eval1 k a t s) -
      Mesh.integralAt (es (r1 (r2 k))) (bs (r1 (r2 k))) (fun s => eval2 k a t s))) := payPack _ _
  refine ⟨outArr, fun a => ?_⟩
  obtain ⟨q, as, has⟩ := exists_pay ((tok_payload a).trans hΩ')
  have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hout_pay q) has.symm)
  let fibOuter : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ q.stage) (fixedTok ℝ q.stage))
    (fun k t => Mesh.integralAt (es (r1 (r2 (q k)))) (bs (r1 (r2 (q k)))) (fun s => eval1 (q k) (as k) t s) -
                Mesh.integralAt (es (r1 (r2 (q k)))) (bs (r1 (r2 (q k)))) (fun s => eval2 (q k) (as k) t s))
  have hfibO_pay : payload fibOuter = pay q.stage
    (fun k t => Mesh.integralAt (es (r1 (r2 (q k)))) (bs (r1 (r2 (q k)))) (fun s => eval1 (q k) (as k) t s) -
                Mesh.integralAt (es (r1 (r2 (q k)))) (bs (r1 (r2 (q k)))) (fun s => eval2 (q k) (as k) t s)) := payPack _ _
  have hsupp_in (U : (E.V a).Sub) : Mesh.Supported (fun s => (U ⊓ (Y a).cut s).dim - (U ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).dim) B := by
    refine ⟨mB, fun s hs => ?_⟩
    dsimp only
    by_cases h1 : s ≤ -B
    · rw [(hsY_gr a).full (fun y hy => h1.trans (by linarith [(abs_le.mp (hBY a y hy)).1, le_max_right BX BY])),
        R12EngineLift.Flag.zeroCut, ite_eq_left (h1.trans (neg_nonpos.mpr Bnn)), sub_self]
    · have h2 : B < s := by by_contra hle; exact hs ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
      rw [(hsY_gr a).empty (fun y hy => (abs_le.mp (hBY a y hy)).2.trans_lt (lt_of_le_of_lt (le_max_right BX BY) h2)),
        R12EngineLift.Flag.zeroCut, ite_eq_right (not_le.mpr (Bnn.trans_lt h2)), sub_self]
  have hsupp_out : Mesh.Supported (fun t =>
      R12EngineLift.Flag.liftCuts (Y a).cut (fun s => ((X a).cut t ⊓ s).dim) -
      R12EngineLift.Flag.liftCuts (Y a).cut (fun s => (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ s).dim)) B := by
    refine ⟨mB, fun t ht => ?_⟩
    dsimp only
    by_cases h1 : t ≤ -B
    · rw [(hsX_gr a).full (fun x hx => h1.trans (by linarith [(abs_le.mp (hBX a x hx)).1, le_max_left BX BY])),
        R12EngineLift.Flag.zeroCut, ite_eq_left (h1.trans (neg_nonpos.mpr Bnn)), sub_self]
    · have h2 : B < t := by by_contra hle; exact ht ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
      rw [(hsX_gr a).empty (fun x hx => (abs_le.mp (hBX a x hx)).2.trans_lt (lt_of_le_of_lt (le_max_left BX BY) h2)),
        R12EngineLift.Flag.zeroCut, ite_eq_right (not_le.mpr (Bnn.trans_lt h2)), sub_self]
  have hrepr_out : Mesh.Represents B (fun t =>
      Flag.liftCuts (Y a).cut (fun s => ((X a).cut t ⊓ s).dim) -
      Flag.liftCuts (Y a).cut (fun s => (Flag.zeroCut (E.V a) t ⊓ s).dim)) fibOuter := by
    intro idx1 hlo1 hhi1
    let t := Mesh.tick idx1
    obtain ⟨q', is1, his1⟩ := exists_pay ((tok_payload (I := fixed ℤ) idx1).trans (fixedTok ℤ q.stage))
    have hidx1_eq : idx1 = germ q'.stage is1 := fixedPay (x := (idx1 : fixed ℤ)) his1.symm
    have ht_eq : t = germ q'.stage (fun k => (is1 k : ℝ) * es (r1 (r2 (q (q' k))))) := by
      unfold t Mesh.tick; rw [hidx1_eq, reindexGerm_M05a hes' (q.comp q')]
      change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (germ q'.stage (fun k => es (r1 (r2 (q (q' k)))))) = _
      rw [hyMap_germ, hyMap₂_germ]
    have hpos_ev1 : ∀ᶠ k in base q'.stage, 0 < hs (r1 (r2 (q (q' k)))) := by
      have hp : (0 : Hy ℝ) < W1.horizonH :=
        (by norm_num : (0 : Hy ℝ) < |(1 : Hy ℝ)|).trans (ErXtrClean.XTR.Lab.mod_horizon (mod_one ledgerD))
      rw [reindexGerm_M05a hhs' (q.comp q'), show (0 : Hy ℝ) = germ q'.stage (fun _ => 0) from (germ_const _ _).symm] at hp
      exact (hyPred₂_iff (· < ·)).mp hp
    have hbd1 : ∀ᶠ k in base q'.stage, -ns (r1 (r2 (q (q' k)))) ≤ is1 k ∧ is1 k ≤ ns (r1 (r2 (q (q' k)))) := by
      have hlo_ev : ∀ᶠ k in base q'.stage, -bs (r1 (r2 (q (q' k)))) < (is1 k : ℝ) * es (r1 (r2 (q (q' k)))) := by
        rw [show Mesh.tick idx1 = t from rfl, ht_eq, reindexGerm_M05a hbs' (q.comp q')] at hlo1
        change hyMap Neg.neg (germ q'.stage (fun k => bs (r1 (r2 (q (q' k)))))) < _ at hlo1; rw [hyMap_germ] at hlo1
        exact (hyPred₂_iff (· < ·)).mp hlo1
      have hhi_ev : ∀ᶠ k in base q'.stage, (is1 k : ℝ) * es (r1 (r2 (q (q' k)))) ≤ bs (r1 (r2 (q (q' k)))) := by
        rw [show Mesh.tick idx1 = t from rfl, ht_eq, reindexGerm_M05a hbs' (q.comp q')] at hhi1
        exact (hyPred₂_iff (· ≤ ·)).mp hhi1
      filter_upwards [hpos_ev1, hlo_ev, hhi_ev] with k hp hl hh
      dsimp only [es, ns] at hl hh ⊢
      have h1 : -bs (r1 (r2 (q (q' k)))) * hs (r1 (r2 (q (q' k)))) < (is1 k : ℝ) := by
        have := mul_lt_mul_of_pos_right hl hp; rwa [inv_mul_cancel_right₀ (ne_of_gt hp)] at this
      have h2 : (is1 k : ℝ) ≤ bs (r1 (r2 (q (q' k)))) * hs (r1 (r2 (q (q' k)))) := by
        have := mul_le_mul_of_nonneg_right hh hp.le; rwa [inv_mul_cancel_right₀ (ne_of_gt hp)] at this
      have hc : bs (r1 (r2 (q (q' k)))) * hs (r1 (r2 (q (q' k)))) ≤ (⌈bs (r1 (r2 (q (q' k)))) * hs (r1 (r2 (q (q' k))))⌉ : ℝ) :=
        Int.le_ceil _
      have hle_r : (is1 k : ℝ) ≤ ((⌈bs (r1 (r2 (q (q' k)))) * hs (r1 (r2 (q (q' k))))⌉ + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have hge_r : ((-(⌈bs (r1 (r2 (q (q' k)))) * hs (r1 (r2 (q (q' k))))⌉ + 1) : ℤ) : ℝ) ≤ (is1 k : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast hge_r, by exact_mod_cast hle_r⟩
    have he1 := fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt hfibO_pay q') (payFixed t ht_eq))
    let fib1 : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ q'.stage) (fixedTok ℝ q'.stage))
      (fun k s => eval1 (q (q' k)) (as (q' k)) ((is1 k : ℝ) * es (r1 (r2 (q (q' k))))) s)
    let fib2 : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ q'.stage) (fixedTok ℝ q'.stage))
      (fun k s => eval2 (q (q' k)) (as (q' k)) ((is1 k : ℝ) * es (r1 (r2 (q (q' k))))) s)
    have hfib1_pay : payload fib1 = pay q'.stage (fun k s => eval1 (q (q' k)) (as (q' k)) ((is1 k : ℝ) * es (r1 (r2 (q (q' k))))) s) := payPack _ _
    have hfib2_pay : payload fib2 = pay q'.stage (fun k s => eval2 (q (q' k)) (as (q' k)) ((is1 k : ℝ) * es (r1 (r2 (q (q' k))))) s) := payPack _ _
    have mk_pair_idx (idx2 : Hy ℤ) (hlo2 : -B < Mesh.tick idx2) (hhi2 : Mesh.tick idx2 ≤ B) :
        ∃ (tidx1 tidx2 : T), ZSeg.val tidx1 = idx1 ∧ ZSeg.val tidx2 = idx2 ∧
          (ieval fib1 (Mesh.tick idx2) : Hy ℝ) = ieval w1 (zip (zip a tidx1) tidx2) ∧
          (ieval fib2 (Mesh.tick idx2) : Hy ℝ) = ieval w2 (zip (zip a tidx1) tidx2) := by
      let s := Mesh.tick idx2
      obtain ⟨q'', is2, his2⟩ := exists_pay ((tok_payload (I := fixed ℤ) idx2).trans (fixedTok ℤ q'.stage))
      have hidx2_eq : idx2 = germ q''.stage is2 := fixedPay (x := (idx2 : fixed ℤ)) his2.symm
      have hs_eq : s = germ q''.stage (fun k => (is2 k : ℝ) * es (r1 (r2 (q (q' (q'' k)))))) := by
        unfold s Mesh.tick; rw [hidx2_eq, reindexGerm_M05a hes' ((q.comp q').comp q'')]
        change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (germ q''.stage (fun k => es (r1 (r2 (q (q' (q'' k))))))) = _
        rw [hyMap_germ, hyMap₂_germ]
      have hbd2 : ∀ᶠ k in base q''.stage, -ns (r1 (r2 (q (q' (q'' k))))) ≤ is2 k ∧ is2 k ≤ ns (r1 (r2 (q (q' (q'' k))))) := by
        have hlo_ev : ∀ᶠ k in base q''.stage, -bs (r1 (r2 (q (q' (q'' k))))) < (is2 k : ℝ) * es (r1 (r2 (q (q' (q'' k))))) := by
          rw [show Mesh.tick idx2 = s from rfl, hs_eq, reindexGerm_M05a hbs' ((q.comp q').comp q'')] at hlo2
          change hyMap Neg.neg (germ q''.stage (fun k => bs (r1 (r2 (q (q' (q'' k))))))) < _ at hlo2; rw [hyMap_germ] at hlo2
          exact (hyPred₂_iff (· < ·)).mp hlo2
        have hhi_ev : ∀ᶠ k in base q''.stage, (is2 k : ℝ) * es (r1 (r2 (q (q' (q'' k))))) ≤ bs (r1 (r2 (q (q' (q'' k))))) := by
          rw [show Mesh.tick idx2 = s from rfl, hs_eq, reindexGerm_M05a hbs' ((q.comp q').comp q'')] at hhi2
          exact (hyPred₂_iff (· ≤ ·)).mp hhi2
        filter_upwards [reidx_mono_M05a q'' hpos_ev1, hlo_ev, hhi_ev] with k hp hl hh
        dsimp only [es, ns] at hl hh ⊢
        have h1 : -bs (r1 (r2 (q (q' (q'' k))))) * hs (r1 (r2 (q (q' (q'' k))))) < (is2 k : ℝ) := by
          have := mul_lt_mul_of_pos_right hl hp; rwa [inv_mul_cancel_right₀ (ne_of_gt hp)] at this
        have h2 : (is2 k : ℝ) ≤ bs (r1 (r2 (q (q' (q'' k))))) * hs (r1 (r2 (q (q' (q'' k))))) := by
          have := mul_le_mul_of_nonneg_right hh hp.le; rwa [inv_mul_cancel_right₀ (ne_of_gt hp)] at this
        have hc : bs (r1 (r2 (q (q' (q'' k))))) * hs (r1 (r2 (q (q' (q'' k))))) ≤
            (⌈bs (r1 (r2 (q (q' (q'' k))))) * hs (r1 (r2 (q (q' (q'' k)))))⌉ : ℝ) := Int.le_ceil _
        have hle_r : (is2 k : ℝ) ≤ ((⌈bs (r1 (r2 (q (q' (q'' k))))) * hs (r1 (r2 (q (q' (q'' k)))))⌉ + 1 : ℤ) : ℝ) := by
          push_cast; linarith
        have hge_r : ((-(⌈bs (r1 (r2 (q (q' (q'' k))))) * hs (r1 (r2 (q (q' (q'' k)))))⌉ + 1) : ℤ) : ℝ) ≤ (is2 k : ℝ) := by
          push_cast; linarith
        exact ⟨by exact_mod_cast hge_r, by exact_mod_cast hle_r⟩
      obtain ⟨q3, _, hq3⟩ := reindex_of_eventually ((reidx_mono_M05a q'' hbd1).and (hbd2.and (reidx_mono_M05a q'' hpos_ev1)))
      let rr := ((q.comp q').comp q'').comp q3
      let f1 : ∀ k, Fin ((ns (r1 (r2 (rr k))) - (-ns (r1 (r2 (rr k)))) + 1).toNat) := fun k =>
        ⟨(is1 (q'' (q3 k)) + ns (r1 (r2 (rr k)))).toNat,
          Int.ofNat_lt.mp (by have h := (hq3 k).1; dsimp only [rr, Reidx.comp] at *; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩
      let f2 : ∀ k, Fin ((ns (r1 (r2 (rr k))) - (-ns (r1 (r2 (rr k)))) + 1).toNat) := fun k =>
        ⟨(is2 (q3 k) + ns (r1 (r2 (rr k)))).toNat,
          Int.ofNat_lt.mp (by have h := (hq3 k).2.1; dsimp only [rr, Reidx.comp] at *; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩
      let tidx1 : T := pack (atStage (fin_token hlen') rr) f1
      let tidx2 : T := pack (atStage (fin_token hlen') rr) f2
      have ht1_pay : payload tidx1 = pay q3.stage f1 := payPack _ _
      have ht2_pay : payload tidx2 = pay q3.stage f2 := payPack _ _
      refine ⟨tidx1, tidx2, ?_, ?_, ?_, ?_⟩
      · have hv := valPay (reindexNat hlen' rr) ht1_pay
        unfold ZSeg.val; rw [hv, hnatToInt, hyMap_germ, reindexGerm_M05a hN' rr, reindexGerm_M05a hidx1_eq (q''.comp q3)]
        change (-germ q3.stage (fun k => ns (r1 (r2 (rr k))))) + germ q3.stage (fun k => ((f1 k).val : ℤ)) = _
        have hneg : -(germ q3.stage (fun k => ns (r1 (r2 (rr k))))) =
            germ q3.stage (fun k => -ns (r1 (r2 (rr k)))) := hyMap_germ (fun z : ℤ => -z) _ _
        rw [hneg]
        have hadd : germ q3.stage (fun k => -ns (r1 (r2 (rr k)))) + germ q3.stage (fun k => ((f1 k).val : ℤ)) =
            germ q3.stage (fun k => -ns (r1 (r2 (rr k))) + ((f1 k).val : ℤ)) :=
          hyMap₂_germ (· + ·) _ _ _
        rw [hadd]
        exact germ_eq.mpr (Eventually.of_forall fun k => by
          dsimp only [f1, rr, Reidx.comp]; have h := (hq3 k).1
          rw [Int.toNat_of_nonneg (by omega)]; omega)
      · have hv := valPay (reindexNat hlen' rr) ht2_pay
        unfold ZSeg.val; rw [hv, hnatToInt, hyMap_germ, reindexGerm_M05a hN' rr, reindexGerm_M05a hidx2_eq q3]
        change (-germ q3.stage (fun k => ns (r1 (r2 (rr k))))) + germ q3.stage (fun k => ((f2 k).val : ℤ)) = _
        have hneg : -(germ q3.stage (fun k => ns (r1 (r2 (rr k))))) =
            germ q3.stage (fun k => -ns (r1 (r2 (rr k)))) := hyMap_germ (fun z : ℤ => -z) _ _
        rw [hneg]
        have hadd : germ q3.stage (fun k => -ns (r1 (r2 (rr k)))) + germ q3.stage (fun k => ((f2 k).val : ℤ)) =
            germ q3.stage (fun k => -ns (r1 (r2 (rr k))) + ((f2 k).val : ℤ)) :=
          hyMap₂_germ (· + ·) _ _ _
        rw [hadd]
        exact germ_eq.mpr (Eventually.of_forall fun k => by
          dsimp only [f2, rr, Reidx.comp]; have h := (hq3 k).2.1
          rw [Int.toNat_of_nonneg (by omega)]; omega)
      · have hev1 := fixedPay (evalPay (fixedTok ℝ q3.stage) (payAt hfib1_pay (q''.comp q3)) (payFixed s (reindexGerm_M05a hs_eq q3)))
        have hev2 : (ieval w1 (zip (zip a tidx1) tidx2) : Hy ℝ) =
            germ q3.stage (fun k => ws1 (r2 (rr k)) ((as (q' (q'' (q3 k))), f1 k), f2 k)) :=
          hws1 (q := r2.comp rr) (payAt has.symm ((q'.comp q'').comp q3)) ht1_pay ht2_pay
        rw [hev1, hev2]
        refine germ_eq.mpr (Eventually.of_forall fun k => ?_)
        have hev1At : ∀ (z1 z2 : ℤ) (hc1 : -ns (r1 (r2 (rr k))) ≤ z1 ∧ z1 ≤ ns (r1 (r2 (rr k))))
            (hc2 : -ns (r1 (r2 (rr k))) ≤ z2 ∧ z2 ≤ ns (r1 (r2 (rr k)))) (x1 x2 : ℝ),
            ⌊x1 / es (r1 (r2 (rr k)))⌋ = z1 → ⌊x2 / es (r1 (r2 (rr k)))⌋ = z2 →
            eval1 (rr k) (as (q' (q'' (q3 k)))) x1 x2 =
              ws1 (r2 (rr k)) ((as (q' (q'' (q3 k))),
                ⟨(z1 + ns (r1 (r2 (rr k)))).toNat,
                  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩),
                ⟨(z2 + ns (r1 (r2 (rr k)))).toNat,
                  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩) := by
          intro z1 z2 hc1 hc2 x1 x2 hx1 hx2
          dsimp only [eval1]; rw [dite_eq_left (by rwa [hx1]), dite_eq_left (by rwa [hx2])]
          congr 2; · congr 1; exact Fin.ext (by simp [hx1])
          · exact Fin.ext (by simp [hx2])
        have hp := (hq3 k).2.2
        have hfl1 : ⌊((is1 (q'' (q3 k)) : ℝ) * es (r1 (r2 (rr k)))) / es (r1 (r2 (rr k)))⌋ = is1 (q'' (q3 k)) := by
          dsimp only [rr, Reidx.comp]
          rw [mul_div_cancel_right₀ _ (inv_ne_zero (ne_of_gt hp)), Int.floor_intCast]
        have hfl2 : ⌊((is2 (q3 k) : ℝ) * es (r1 (r2 (rr k)))) / es (r1 (r2 (rr k)))⌋ = is2 (q3 k) := by
          dsimp only [rr, Reidx.comp]
          rw [mul_div_cancel_right₀ _ (inv_ne_zero (ne_of_gt hp)), Int.floor_intCast]
        exact hev1At (is1 (q'' (q3 k))) (is2 (q3 k)) (hq3 k).1 (hq3 k).2.1 _ _ hfl1 hfl2
      · have hev1 := fixedPay (evalPay (fixedTok ℝ q3.stage) (payAt hfib2_pay (q''.comp q3)) (payFixed s (reindexGerm_M05a hs_eq q3)))
        have hev2 : (ieval w2 (zip (zip a tidx1) tidx2) : Hy ℝ) =
            germ q3.stage (fun k => ws2 (rr k) ((as (q' (q'' (q3 k))), f1 k), f2 k)) :=
          hws2 (q := rr) (payAt has.symm ((q'.comp q'').comp q3)) ht1_pay ht2_pay
        rw [hev1, hev2]
        refine germ_eq.mpr (Eventually.of_forall fun k => ?_)
        have hev2At : ∀ (z1 z2 : ℤ) (hc1 : -ns (r1 (r2 (rr k))) ≤ z1 ∧ z1 ≤ ns (r1 (r2 (rr k))))
            (hc2 : -ns (r1 (r2 (rr k))) ≤ z2 ∧ z2 ≤ ns (r1 (r2 (rr k)))) (x1 x2 : ℝ),
            ⌊x1 / es (r1 (r2 (rr k)))⌋ = z1 → ⌊x2 / es (r1 (r2 (rr k)))⌋ = z2 →
            eval2 (rr k) (as (q' (q'' (q3 k)))) x1 x2 =
              ws2 (rr k) ((as (q' (q'' (q3 k))),
                ⟨(z1 + ns (r1 (r2 (rr k)))).toNat,
                  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩),
                ⟨(z2 + ns (r1 (r2 (rr k)))).toNat,
                  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)⟩) := by
          intro z1 z2 hc1 hc2 x1 x2 hx1 hx2
          dsimp only [eval2]; rw [dite_eq_left (by rwa [hx1]), dite_eq_left (by rwa [hx2])]
          congr 2; · congr 1; exact Fin.ext (by simp [hx1])
          · exact Fin.ext (by simp [hx2])
        have hp := (hq3 k).2.2
        have hfl1 : ⌊((is1 (q'' (q3 k)) : ℝ) * es (r1 (r2 (rr k)))) / es (r1 (r2 (rr k)))⌋ = is1 (q'' (q3 k)) := by
          dsimp only [rr, Reidx.comp]
          rw [mul_div_cancel_right₀ _ (inv_ne_zero (ne_of_gt hp)), Int.floor_intCast]
        have hfl2 : ⌊((is2 (q3 k) : ℝ) * es (r1 (r2 (rr k)))) / es (r1 (r2 (rr k)))⌋ = is2 (q3 k) := by
          dsimp only [rr, Reidx.comp]
          rw [mul_div_cancel_right₀ _ (inv_ne_zero (ne_of_gt hp)), Int.floor_intCast]
        exact hev2At (is1 (q'' (q3 k))) (is2 (q3 k)) (hq3 k).1 (hq3 k).2.1 _ _ hfl1 hfl2
    have hr1 : Mesh.Represents B (fun s => ((X a).cut t ⊓ (Y a).cut s).dim - ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).dim) fib1 := by
      intro idx2 hlo2 hhi2
      let s := Mesh.tick idx2
      obtain ⟨tidx1, tidx2, ht1, ht2, hev1, _⟩ := mk_pair_idx idx2 hlo2 hhi2
      rw [hev1, ← congrFun hw1 (zip (zip a tidx1) tidx2)]
      have hd1 : G.Tiny (ieval u1 (zip (zip a tidx1) tidx2) - (C.length ((X a).cut t ⊓ (Y a).cut s).zone).val) := by
        have hgen : ∀ (p : P3) (hl : left (left p) = a) (h1 : ZSeg.val (right (left p)) = idx1) (h2 : ZSeg.val (right p) = idx2),
            G.Tiny (ieval u1 p - (C.length ((X a).cut t ⊓ (Y a).cut s).zone).val) := fun p hl h1 h2 => by
          subst hl
          have ht' : Mesh.tick (ZSeg.val (right (left p))) = t := by rw [h1]
          have hs' : Mesh.tick (ZSeg.val (right p)) = s := by rw [h2]
          have h := hu1 p; dsimp only at h; rwa [ht', hs'] at h
        exact hgen _ (by rw [left_zip, left_zip]) (by rw [left_zip, right_zip, ht1]) (by rw [right_zip, ht2])
      have hd2 : G.Tiny (ieval u2 (zip (zip a tidx1) tidx2) - (C.length ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) := by
        have hgen : ∀ (p : P3) (hl : left (left p) = a) (h1 : ZSeg.val (right (left p)) = idx1) (h2 : ZSeg.val (right p) = idx2),
            G.Tiny (ieval u2 p - (C.length ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) := fun p hl h1 h2 => by
          subst hl
          have ht' : Mesh.tick (ZSeg.val (right (left p))) = t := by rw [h1]
          have hs' : Mesh.tick (ZSeg.val (right p)) = s := by rw [h2]
          have h := hu2 p; dsimp only at h; rwa [ht', hs'] at h
        exact hgen _ (by rw [left_zip, left_zip]) (by rw [left_zip, right_zip, ht1]) (by rw [right_zip, ht2])
      have hdim : ((X a).cut t ⊓ (Y a).cut s).dim.val - ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).dim.val =
          (C.length ((X a).cut t ⊓ (Y a).cut s).zone).val - (C.length ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val := by
        change ((C.length _).val - (C.length (E.V a).den).val) - ((C.length _).val - (C.length (E.V a).den).val) = _; ring
      change G.Tiny ((ieval u1 (zip (zip a tidx1) tidx2) - ieval u2 (zip (zip a tidx1) tidx2)) -
        (((X a).cut t ⊓ (Y a).cut s).dim.val - ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).dim.val))
      rw [hdim]
      have hre : (ieval u1 (zip (zip a tidx1) tidx2) : Hy ℝ) - ieval u2 (zip (zip a tidx1) tidx2) -
          ((C.length ((X a).cut t ⊓ (Y a).cut s).zone).val - (C.length ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) =
          (ieval u1 (zip (zip a tidx1) tidx2) - (C.length ((X a).cut t ⊓ (Y a).cut s).zone).val) +
          -(ieval u2 (zip (zip a tidx1) tidx2) - (C.length ((X a).cut t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) := by ring
      rw [hre]; exact tiny_add hd1 (tiny_neg hd2)
    have hr2 : Mesh.Represents B (fun s => (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).dim - (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).dim) fib2 := by
      intro idx2 hlo2 hhi2
      let s := Mesh.tick idx2
      obtain ⟨tidx1, tidx2, ht1, ht2, _, hev2⟩ := mk_pair_idx idx2 hlo2 hhi2
      rw [hev2, ← congrFun hw2 (zip (zip a tidx1) tidx2)]
      have hd3 : G.Tiny (ieval u3 (zip (zip a tidx1) tidx2) - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).zone).val) := by
        have hgen : ∀ (p : P3) (hl : left (left p) = a) (h1 : ZSeg.val (right (left p)) = idx1) (h2 : ZSeg.val (right p) = idx2),
            G.Tiny (ieval u3 p - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).zone).val) := fun p hl h1 h2 => by
          subst hl
          have ht' : Mesh.tick (ZSeg.val (right (left p))) = t := by rw [h1]
          have hs' : Mesh.tick (ZSeg.val (right p)) = s := by rw [h2]
          have h := hu3 p; dsimp only at h; rwa [ht', hs'] at h
        exact hgen _ (by rw [left_zip, left_zip]) (by rw [left_zip, right_zip, ht1]) (by rw [right_zip, ht2])
      have hd4 : G.Tiny (ieval u4 (zip (zip a tidx1) tidx2) - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) := by
        have hgen : ∀ (p : P3) (hl : left (left p) = a) (h1 : ZSeg.val (right (left p)) = idx1) (h2 : ZSeg.val (right p) = idx2),
            G.Tiny (ieval u4 p - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) := fun p hl h1 h2 => by
          subst hl
          have ht' : Mesh.tick (ZSeg.val (right (left p))) = t := by rw [h1]
          have hs' : Mesh.tick (ZSeg.val (right p)) = s := by rw [h2]
          have h := hu4 p; dsimp only at h; rwa [ht', hs'] at h
        exact hgen _ (by rw [left_zip, left_zip]) (by rw [left_zip, right_zip, ht1]) (by rw [right_zip, ht2])
      have hdim : (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).dim.val - (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).dim.val =
          (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).zone).val - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val := by
        change ((C.length _).val - (C.length (E.V a).den).val) - ((C.length _).val - (C.length (E.V a).den).val) = _; ring
      change G.Tiny ((ieval u3 (zip (zip a tidx1) tidx2) - ieval u4 (zip (zip a tidx1) tidx2)) -
        ((R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).dim.val -
         (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).dim.val))
      rw [hdim]
      have hre : (ieval u3 (zip (zip a tidx1) tidx2) : Hy ℝ) - ieval u4 (zip (zip a tidx1) tidx2) -
          ((C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).zone).val -
           (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) =
          (ieval u3 (zip (zip a tidx1) tidx2) - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ (Y a).cut s).zone).val) +
          -(ieval u4 (zip (zip a tidx1) tidx2) - (C.length (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ R12EngineLift.Flag.zeroCut (E.V a) s).zone).val) := by ring
      rw [hre]; exact tiny_add hd3 (tiny_neg hd4)
    have hls1 := lineSum_at (reindexGerm_M05a hes' (q.comp q')) (reindexGerm_M05a hbs' (q.comp q')) hfib1_pay
    have hls2 := lineSum_at (reindexGerm_M05a hes' (q.comp q')) (reindexGerm_M05a hbs' (q.comp q')) hfib2_pay
    have hdiff_eq : (ieval fibOuter t : Hy ℝ) = Mesh.lineSum B fib1 - Mesh.lineSum B fib2 := by
      rw [he1, hls1, hls2]; exact (hyMap₂_germ (fun x y : ℝ => x - y) _ _ _).symm
    change G.Tiny (ieval fibOuter t - ((R12EngineLift.Flag.liftCuts (Y a).cut (fun s => ((X a).cut t ⊓ s).dim)).val -
      (R12EngineLift.Flag.liftCuts (Y a).cut (fun s => (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ s).dim)).val))
    rw [hdiff_eq]
    unfold R12EngineLift.Flag.liftCuts
    rw [mesh_integral_eq (hsupp_in ((X a).cut t)) hr1, mesh_integral_eq (hsupp_in (R12EngineLift.Flag.zeroCut (E.V a) t)) hr2]
    rw [show Mesh.lineSum B fib1 - Mesh.lineSum B fib2 - ((res G (Mesh.lineSum B fib1)).val - (res G (Mesh.lineSum B fib2)).val) =
      (Mesh.lineSum B fib1 - (res G (Mesh.lineSum B fib1)).val) + -(Mesh.lineSum B fib2 - (res G (Mesh.lineSum B fib2)).val) by ring]
    exact tiny_add (res_approx (lineSum_mod (hsupp_in ((X a).cut t)) hr1))
      (tiny_neg (res_approx (lineSum_mod (hsupp_in (R12EngineLift.Flag.zeroCut (E.V a) t)) hr2)))
  have hls : Mesh.lineSum B fibOuter = ieval outArr a := by
    rw [lineSum_at (reindexGerm_M05a hes' q) (reindexGerm_M05a hbs' q) hfibO_pay, hev]
  change G.EqMod (ieval outArr a)
    (Mesh.integral (fun t =>
      R12EngineLift.Flag.liftCuts (Y a).cut (fun s => ((X a).cut t ⊓ s).dim) -
      R12EngineLift.Flag.liftCuts (Y a).cut (fun s => (R12EngineLift.Flag.zeroCut (E.V a) t ⊓ s).dim))).val
  rw [mesh_integral_eq hsupp_out hrepr_out, hls]
  exact res_approx (by rw [← hls]; exact lineSum_mod hsupp_out hrepr_out)

theorem ray_d2_approx (X Y : E.Ray) : ∃ u, Approx (fun w => (X w).d (Y w) ^ 2) u := by
  have heq : (fun w => (X w).d (Y w) ^ 2) = fun w =>
      Flag.pairCuts (X w).cut (X w).cut + Flag.pairCuts (Y w).cut (Y w).cut -
      2 * Flag.pairCuts (X w).cut (Y w).cut := funext fun w => flag_d_sq_pair (X w) (Y w)
  rw [heq]
  exact approx_sub (approx_add (E.ray_pair_approx X X) (E.ray_pair_approx Y Y))
    (approx_mul 2 (E.ray_pair_approx X Y))

theorem ray_tail2_approx (X Y : E.Ray) (a : G.R) :
    ∃ u, Approx (fun w => (X w).tail (Y w) a ^ 2) u := by
  let S : E.Ray := ⟨fun w => flagSup (flagShift (X w) a.val (mod_mem a.property)) (Y w),
    E.legal_ray_sup ⟨fun w => flagShift (X w) a.val (mod_mem a.property), E.legal_ray_shift X a.val (mod_mem a.property)⟩ Y⟩
  exact E.ray_d2_approx S Y

namespace Ray
variable {E}

instance : Zero E.Ray := ⟨const E 0 (mod_zero G)⟩

instance : Add E.Ray := ⟨fun X Y => ⟨fun w => flagAdd (X w) (Y w), E.legal_ray_add X Y⟩⟩

def cut (X : E.Ray) (t : Hy ℝ) : E.Cut :=
  ⟨fun w => (X w).cut t, E.legal_ray_cut X t⟩

def bend (X : E.Ray) (f : Curve G) : E.Ray :=
  ⟨fun w => flagRescore (X w) f.run f.mono (fun hx => f.mod hx) f.internal, E.legal_ray_bend X f⟩

def scale (X : E.Ray) (a : Hy ℝ) (ma : G.Mod a) : E.Ray :=
  ⟨fun w => flagScale (X w) a ma, E.legal_ray_scale X a ma⟩

def shift (X : E.Ray) (a : Hy ℝ) (ma : G.Mod a) : E.Ray :=
  ⟨fun w => flagShift (X w) a ma, E.legal_ray_shift X a ma⟩

def d2 (X Y : E.Ray) : G.R := E.mean (fun w => (X w).d (Y w) ^ 2)

def pair (X Y : E.Ray) : G.R := E.mean (fun w => Flag.pairCuts (X w).cut (Y w).cut)

def rayOver (X Y : E.Ray) : G.R := E.mean (fun w => flagOver (X w) (Y w))

def tr (X : E.Ray) : G.R := E.mean (fun w => flagTr (X w))

def tail2 (X Y : E.Ray) (a : G.R) : G.R := E.mean (fun w => (X w).tail (Y w) a ^ 2)

def energy (X : E.Ray) : G.R := X.pair X

theorem cs_of_quad {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c : K} (h : ∀ t, 2 * t * a ≤ (t * t) * b + c) : a ^ 2 ≤ b * c := by
  have q : discrim b (-(2 * a)) c ≤ 0 := discrim_le_zero (fun t => by linarith only [h t])
  unfold discrim at q; linarith

theorem pair_comm (X Y : E.Ray) : X.pair Y = Y.pair X := by
  unfold pair; congr 1; funext w; exact flag_pair_comm (X w) (Y w)

@[simp] theorem pair_zero (X : E.Ray) : X.pair 0 = 0 := by
  unfold pair
  have h : (fun w => Flag.pairCuts (X w).cut ((0 : E.Ray) w).cut) = fun _ => 0 :=
    funext fun w => flag_pair_zero (X w)
  rw [h]; exact E.mean_zero

@[simp] theorem zero_pair (X : E.Ray) : (0 : E.Ray).pair X = 0 := by
  rw [pair_comm, pair_zero]

theorem pair_super (X Y Z : E.Ray) : X.pair Z + Y.pair Z ≤ (X + Y).pair Z := by
  unfold pair
  rw [← E.mean_add (E.ray_pair_approx X Z) (E.ray_pair_approx Y Z)]
  exact E.mean_mono (approx_add (E.ray_pair_approx X Z) (E.ray_pair_approx Y Z))
    (E.ray_pair_approx (X + Y) Z) (fun w => flag_pair_superadd (X w) (Y w) (Z w))

theorem sum_pair (X Y : E.Ray) : (X + Y).pair Y = X.pair Y + Y.energy := by
  unfold pair energy pair
  rw [← E.mean_add (E.ray_pair_approx X Y) (E.ray_pair_approx Y Y)]
  congr 1; funext w
  change R12EngineLift.Flag.pairCuts (flagAdd (X w) (Y w)).cut (Y w).cut = _
  obtain ⟨F, a, b, _⟩ := flagFrame (X w) (Y w)
  rw [(a.add b).pair b, a.pair b, b.pair b, ← hsum_add F.small (frame_code_pair_approx a b) (frame_code_pair_approx b b)]
  congr 1; funext i; rw [show (a.add b).res i = a.res i + b.res i from res_add_of_mod (a.mod i) (b.mod i)]; ring

theorem d2_formula (X Y : E.Ray) : X.d2 Y = X.energy + Y.energy - 2 * X.pair Y := by
  unfold d2 energy pair
  rw [← E.mean_add (E.ray_pair_approx X X) (E.ray_pair_approx Y Y),
    ← E.mean_mul 2 (E.ray_pair_approx X Y),
    ← E.mean_sub (approx_add (E.ray_pair_approx X X) (E.ray_pair_approx Y Y))
      (approx_mul 2 (E.ray_pair_approx X Y))]
  congr 1; funext w; exact flag_d_sq_pair (X w) (Y w)

theorem energy_add (X Y : E.Ray) : (X + Y).energy = X.energy + Y.energy + 2 * X.pair Y := by
  unfold energy pair
  rw [← E.mean_add (E.ray_pair_approx X X) (E.ray_pair_approx Y Y),
    ← E.mean_mul 2 (E.ray_pair_approx X Y),
    ← E.mean_add (approx_add (E.ray_pair_approx X X) (E.ray_pair_approx Y Y))
      (approx_mul 2 (E.ray_pair_approx X Y))]
  congr 1; funext w; exact flag_norm_add_sq (X w) (Y w)

theorem d2_comm (X Y : E.Ray) : X.d2 Y = Y.d2 X := by
  rw [d2_formula, d2_formula, pair_comm]; ring

@[simp] theorem energy_zero : (0 : E.Ray).energy = 0 := pair_zero 0
@[simp] theorem d2_zero (X : E.Ray) : X.d2 0 = X.energy := by simp [d2_formula]
@[simp] theorem zero_d2 (X : E.Ray) : (0 : E.Ray).d2 X = X.energy := by rw [d2_comm, d2_zero]
@[simp] theorem d2_self (X : E.Ray) : X.d2 X = 0 := by rw [d2_formula, energy]; ring

theorem d2_nonneg (X Y : E.Ray) : 0 ≤ X.d2 Y := by
  unfold d2; rw [← E.mean_zero]
  exact E.mean_mono (approx_const E.Ω 0) (E.ray_d2_approx X Y) (fun w => sq_nonneg _)

theorem energy_nonneg (X : E.Ray) : 0 ≤ X.energy := X.d2_zero ▸ X.d2_nonneg 0

theorem quad_cs (X Y Z W : E.Ray) :
    (X.pair Z + Y.pair W - X.pair W - Y.pair Z) ^ 2 ≤ X.d2 Y * Z.d2 W := by
  apply cs_of_quad; intro t
  have hxz := E.ray_pair_approx X Z
  have hyw := E.ray_pair_approx Y W
  have hxw := E.ray_pair_approx X W
  have hyz := E.ray_pair_approx Y Z
  have hxy := E.ray_d2_approx X Y
  have hzw := E.ray_d2_approx Z W
  have hl1 := approx_add hxz hyw
  have hl2 := approx_sub hl1 hxw
  have hl3 := approx_sub hl2 hyz
  have hr1 := approx_mul (t * t) hxy
  have hle : E.mean (fun w => 2 * t * (Flag.pairCuts (X w).cut (Z w).cut + Flag.pairCuts (Y w).cut (W w).cut -
      Flag.pairCuts (X w).cut (W w).cut - Flag.pairCuts (Y w).cut (Z w).cut)) ≤
      E.mean (fun w => (t * t) * (X w).d (Y w) ^ 2 + (Z w).d (W w) ^ 2) := by
    apply E.mean_mono (approx_mul (2 * t) hl3) (approx_add hr1 hzw)
    intro w
    have h1 := flag_pair_diff_cs (X w) (Y w) (Z w) (W w)
    have h2 := flag_pair_diff_cs (Y w) (X w) (Z w) (W w)
    rw [flag_d_comm (Y w)] at h2
    rcases le_total 0 t with hp | hp
    · nlinarith only [mul_le_mul_of_nonneg_left h1 hp, sq_nonneg (t * (X w).d (Y w) - (Z w).d (W w))]
    · nlinarith only [mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr hp), sq_nonneg (t * (X w).d (Y w) + (Z w).d (W w))]
  rw [E.mean_mul (2 * t) hl3, E.mean_sub hl2 hyz, E.mean_sub hl1 hxw, E.mean_add hxz hyw,
    E.mean_add hr1 hzw, E.mean_mul (t * t) hxy] at hle
  exact hle

theorem pair_diff (X Y Z : E.Ray) : (X.pair Z - Y.pair Z) ^ 2 ≤ X.d2 Y * Z.energy := by
  simpa using X.quad_cs Y Z 0

theorem pair_diff' (X Y Z : E.Ray) : (X.pair Y - X.pair Z) ^ 2 ≤ X.energy * Y.d2 Z := by
  rw [X.pair_comm, X.pair_comm, mul_comm]; exact Y.pair_diff Z X

theorem cs (X Y : E.Ray) : X.pair Y ^ 2 ≤ X.energy * Y.energy := by
  simpa using X.pair_diff 0 Y

theorem plus_comm (X Y : E.Ray) : X + Y = Y + X :=
  Ray.ext E (fun w => flagAdd_comm (X w) (Y w))

@[simp] theorem plus_zero (X : E.Ray) : X + 0 = X :=
  Ray.ext E (fun w => flagAdd_zero_right (X w))

@[simp] theorem zero_plus (X : E.Ray) : 0 + X = X := by rw [plus_comm, plus_zero]

theorem triangle (X Y Z : E.Ray) : X.d2 Z ≤ 2 * (X.d2 Y + Y.d2 Z) := by
  unfold d2
  rw [← E.mean_add (E.ray_d2_approx X Y) (E.ray_d2_approx Y Z),
    ← E.mean_mul 2 (approx_add (E.ray_d2_approx X Y) (E.ray_d2_approx Y Z))]
  refine E.mean_mono (E.ray_d2_approx X Z) (approx_mul 2 (approx_add (E.ray_d2_approx X Y) (E.ray_d2_approx Y Z))) fun w => ?_
  have h1 := pow_le_pow_left₀ (flag_d_nonneg (X w) (Z w)) (flag_d_triangle (X w) (Y w) (Z w)) 2
  linarith only [h1, sq_nonneg ((X w).d (Y w) - (Y w).d (Z w))]

theorem add_d2 (X Y Z W : E.Ray) : (X + Z).d2 (Y + W) ≤ 2 * (X.d2 Y + Z.d2 W) := by
  unfold d2
  rw [← E.mean_add (E.ray_d2_approx X Y) (E.ray_d2_approx Z W),
    ← E.mean_mul 2 (approx_add (E.ray_d2_approx X Y) (E.ray_d2_approx Z W))]
  refine E.mean_mono (E.ray_d2_approx (X + Z) (Y + W))
    (approx_mul 2 (approx_add (E.ray_d2_approx X Y) (E.ray_d2_approx Z W))) fun w => ?_
  change (flagAdd (X w) (Z w)).d (flagAdd (Y w) (W w)) ^ 2 ≤ _
  have h1 := pow_le_pow_left₀ (flag_d_nonneg _ _) (flag_d_add (X w) (Y w) (Z w) (W w)) 2
  linarith only [h1, sq_nonneg ((X w).d (Y w) - (Z w).d (W w))]

theorem ep_add (X Y : E.Ray) : (X + Y).energy ≤ 2 * (X.energy + Y.energy) := by
  simpa using X.add_d2 0 Y 0

@[simp] theorem tr_add (X Y : E.Ray) : (X + Y).tr = X.tr + Y.tr := by
  unfold tr; rw [← E.mean_add (E.ray_tr_approx X) (E.ray_tr_approx Y)]
  congr 1; funext w; exact flagTr_add (X w) (Y w)

@[simp] theorem tr_zero : (0 : E.Ray).tr = 0 := by
  have h : (0 : E.Ray).tr + 0 = (0 : E.Ray).tr + (0 : E.Ray).tr := by
    rw [add_zero]; simpa only [plus_zero] using tr_add (0 : E.Ray) 0
  exact (add_left_cancel h).symm

theorem tr_diff (X Y : E.Ray) : (X.tr - Y.tr) ^ 2 ≤ X.d2 Y := by
  rw [← mul_one (X.d2 Y)]; apply cs_of_quad; intro t
  have htrX := E.ray_tr_approx X
  have htrY := E.ray_tr_approx Y
  have hdXY := E.ray_d2_approx X Y
  have hsub := approx_sub htrX htrY
  have hmul := approx_mul (t * t) hdXY
  have hle : E.mean (fun w => 2 * t * (flagTr (X w) - flagTr (Y w))) ≤
      E.mean (fun w => (t * t) * (X w).d (Y w) ^ 2 + (E.V w).dim) := by
    refine E.mean_mono (approx_mul (2 * t) hsub) (approx_add hmul E.dim_approx) fun w => ?_
    obtain ⟨F, a, b, _⟩ := flagFrame (X w) (Y w)
    have hfa : ∃ u, Approx (fun i => a.res i * F.mass i) u := frame_res_mul_mass_approx F a.val a.internal a.mod
    have hfb : ∃ u, Approx (fun i => b.res i * F.mass i) u := frame_res_mul_mass_approx F b.val b.internal b.mod
    have hfd : ∃ u, Approx (fun i => (a.res i - b.res i) ^ 2 * F.mass i) u := by
      have h1 := frame_code_pair_approx a a
      have h2 := frame_code_pair_approx b b
      have h3 := frame_code_pair_approx a b
      obtain ⟨u, hu⟩ := approx_sub (approx_add h1 h2) (approx_mul 2 h3)
      refine ⟨u, fun i => ?_⟩
      have heq : (a.res i - b.res i) ^ 2 * F.mass i =
          a.res i * a.res i * F.mass i + b.res i * b.res i * F.mass i -
          2 * (a.res i * b.res i * F.mass i) := by ring
      dsimp only
      rw [heq]; exact hu i
    rw [flagTr_code a, flagTr_code b, flag_d_sq_pair, flag_d_sq_code a b, ← F.sum_mass,
      ← hsum_sub F.small hfa hfb,
      ← hsum_mul_left F.small (2 * t) (approx_sub hfa hfb),
      ← hsum_mul_left F.small (t * t) hfd,
      ← hsum_add F.small (approx_mul (t * t) hfd) (frame_mass_approx F)]
    exact hsum_le F.small (approx_mul (2 * t) (approx_sub hfa hfb))
      (approx_add (approx_mul (t * t) hfd) (frame_mass_approx F)) fun i => by
        have hsq := sq_nonneg (t * (a.res i - b.res i) - 1)
        have hm := F.mass_nonneg i
        nlinarith
  rw [E.mean_mul (2 * t) hsub, E.mean_sub htrX htrY, E.mean_add hmul E.dim_approx,
    E.mean_mul (t * t) hdXY, E.mean_dim] at hle
  exact hle

theorem sharp (X Y Z : E.Ray) :
    (X + Y).d2 Z ≤ X.energy + Y.energy + Z.energy + 2 * X.pair Y - 2 * X.pair Z - 2 * Y.pair Z := by
  rw [d2_formula, energy_add]; linarith [X.pair_super Y Z]

theorem sharp_self (X Y Z : E.Ray) :
    (X + Y).d2 Z ≤ Z.d2 X + Y.energy + 2 * (X.pair Y - Z.pair Y) := by
  rw [Z.d2_formula, Z.pair_comm X, Z.pair_comm Y]; linarith only [X.sharp Y Z]

theorem tail2_nonneg (X Y : E.Ray) (a : G.R) : 0 ≤ X.tail2 Y a := by
  unfold tail2; rw [← E.mean_zero]
  exact E.mean_mono (approx_const E.Ω 0) (E.ray_tail2_approx X Y a) (fun _ => sq_nonneg _)

theorem tail_diff (X Y Z W : E.Ray) (a : G.R) :
    (X.tail2 Y a - Z.tail2 W a) ^ 2 ≤ (2 * (X.tail2 Y a + Z.tail2 W a)) * (2 * (X.d2 Z + Y.d2 W)) := by
  apply cs_of_quad; intro t
  have ht1 := E.ray_tail2_approx X Y a
  have ht2 := E.ray_tail2_approx Z W a
  have hd1 := E.ray_d2_approx X Z
  have hd2 := E.ray_d2_approx Y W
  have hts := approx_sub ht1 ht2
  have hta := approx_add ht1 ht2
  have hta2 := approx_mul 2 hta
  have hta2t := approx_mul (t * t) hta2
  have hda := approx_add hd1 hd2
  have hda2 := approx_mul 2 hda
  have hle : E.mean (fun w => 2 * t * ((X w).tail (Y w) a ^ 2 - (Z w).tail (W w) a ^ 2)) ≤
      E.mean (fun w => (t * t) * (2 * ((X w).tail (Y w) a ^ 2 + (Z w).tail (W w) a ^ 2)) +
        2 * ((X w).d (Z w) ^ 2 + (Y w).d (W w) ^ 2)) := by
    refine E.mean_mono (approx_mul (2 * t) hts) (approx_add hta2t hda2) fun w => ?_
    have h := flag_abs_tail_sub (X w) (Y w) (Z w) (W w) a
    generalize (X w).tail (Y w) a = x at *
    generalize (Z w).tail (W w) a = y at *
    generalize (X w).d (Z w) = z at *
    generalize (Y w).d (W w) = u at *
    have k : (x - y) ^ 2 ≤ (z + u) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith only [k, sq_nonneg (z - u), sq_nonneg (t * (x + y) - (x - y)), sq_nonneg (t * (x - y))]
  rw [E.mean_mul (2 * t) hts, E.mean_sub ht1 ht2, E.mean_add hta2t hda2,
    E.mean_mul (t * t) hta2, E.mean_mul 2 hta, E.mean_add ht1 ht2,
    E.mean_mul 2 hda, E.mean_add hd1 hd2] at hle
  exact hle

/-- Coarse equivalence `Near p X Y` (`X.d2 Y ≺ₐ[p] 1`) and `Mild p X` (`X.energy ≼ₐ[p] 1`). -/
def Near (p : G.R) (X Y : E.Ray) : Prop := W1.Much p.val (X.d2 Y).val 1
def Mild (p : G.R) (X : E.Ray) : Prop := W1.Grow p.val X.energy.val 1

theorem Near.refl {p : G.R} (X : E.Ray) : Near p X X := by
  unfold Near; rw [X.d2_self]; exact much_zero p.val

theorem Near.symm {p : G.R} {X Y : E.Ray} (h : Near p X Y) : Near p Y X := by
  unfold Near at *; rwa [Y.d2_comm X]

theorem Near.trans {p : G.R} {X Y Z : E.Ray} (h : Near p X Y) (k : Near p Y Z) : Near p X Z :=
  much_of_le (X.d2_nonneg Z) (X.triangle Y Z) (much_mul_nat 2 (much_add h k))

theorem Near.mono {p q : G.R} {X Y : E.Ray} (h : Near p X Y) (g : W1.Grow p.val q.val 1) :
    Near q X Y := much_of_grow g h

theorem Near.add {p : G.R} {X Y Z W : E.Ray} (h : Near p X Y) (k : Near p Z W) :
    Near p (X + Z) (Y + W) :=
  much_of_le ((X + Z).d2_nonneg (Y + W)) (X.add_d2 Y Z W) (much_mul_nat 2 (much_add h k))

theorem near_zero {p : G.R} {X : E.Ray} : Near p X 0 ↔ W1.Much p.val X.energy.val 1 := by
  unfold Near; rw [X.d2_zero]

theorem Mild.zero {p : G.R} : Mild p (0 : E.Ray) := by
  unfold Mild; rw [energy_zero]; exact grow_zero p.val

theorem Mild.add {p : G.R} {X Y : E.Ray} (h : Mild p X) (k : Mild p Y) : Mild p (X + Y) :=
  grow_of_le (energy_nonneg _) (X.ep_add Y) (grow_mul_nat 2 (grow_add h k))

theorem Mild.pair {p : G.R} {X Y : E.Ray} (h : Mild p X) (k : Mild p Y) :
    W1.Grow p.val (X.pair Y).val 1 :=
  grow_of_sq_le (X.cs Y) (grow_mul h k)

theorem Mild.near {p : G.R} {X Y : E.Ray} (h : Mild p X) (k : Near p X Y) : Mild p Y := by
  have htr : Y.energy ≤ 2 * (Y.d2 X + X.energy) := by
    simpa only [X.d2_zero, Y.d2_zero] using Y.triangle X 0
  exact grow_of_le (energy_nonneg Y) htr (grow_mul_nat 2 (grow_add (grow_of_much k.symm) h))

theorem Near.pair_l {p : G.R} {X Y Z : E.Ray} (h : Near p X Y) (k : Mild p Z) :
    W1.AlmostEq p.val (X.pair Z).val (Y.pair Z).val := by
  have hsub : (X.pair Z - Y.pair Z).val = (X.pair Z).val - (Y.pair Z).val := rfl
  have hm : W1.Much p.val (X.d2 Y * Z.energy).val 1 := by
    have hmul : (X.d2 Y * Z.energy).val = (X.d2 Y).val * Z.energy.val := rfl
    rw [hmul]; exact much_mul_grow h k
  have hr := much_of_sq_le (X.pair_diff Y Z) hm
  rw [hsub] at hr
  exact hr

theorem Near.pair_r {p : G.R} {X Y Z : E.Ray} (h : Near p X Y) (k : Mild p Z) :
    W1.AlmostEq p.val (Z.pair X).val (Z.pair Y).val := by
  rw [Z.pair_comm X, Z.pair_comm Y]; exact h.pair_l k

theorem Near.pair {p : G.R} {X Y Z W : E.Ray} (h : Near p X Y) (k : Near p Z W)
    (a : Mild p X) (b : Mild p Z) : W1.AlmostEq p.val (X.pair Z).val (Y.pair W).val := by
  have h1 : W1.Much p.val ((X.pair Z).val - (Y.pair Z).val) 1 := h.pair_l b
  have h2 : W1.Much p.val ((Y.pair Z).val - (Y.pair W).val) 1 := k.pair_r (a.near h)
  change W1.Much p.val ((X.pair Z).val - (Y.pair W).val) 1
  rw [show (X.pair Z).val - (Y.pair W).val = ((X.pair Z).val - (Y.pair Z).val) + ((Y.pair Z).val - (Y.pair W).val) by ring]
  exact much_add h1 h2

theorem Near.energy {p : G.R} {X Y : E.Ray} (h : Near p X Y) (a : Mild p X) :
    W1.AlmostEq p.val X.energy.val Y.energy.val := h.pair h a a

theorem Near.tr {p : G.R} {X Y : E.Ray} (h : Near p X Y) :
    W1.AlmostEq p.val X.tr.val Y.tr.val := by
  have hsub : (X.tr - Y.tr).val = X.tr.val - Y.tr.val := rfl
  have hr := much_of_sq_le (X.tr_diff Y) h
  rw [hsub] at hr
  exact hr

theorem Near.tail {p : G.R} {X Y Z W : E.Ray} {a : G.R} (x : Near p X Z) (y : Near p Y W)
    (m : W1.Grow p.val (Z.tail2 W a).val 1) :
    W1.AlmostEq p.val (X.tail2 Y a).val (Z.tail2 W a).val := by
  have h1 := tail_diff X Y Z W a
  have h2 : W1.Much p.val (2 * (X.d2 Z + Y.d2 W)).val 1 := much_mul_nat 2 (much_add x y)
  exact much_of_tail_diff (X.tail2_nonneg Y a) (Z.tail2_nonneg W a)
    (mul_nonneg (by norm_num) (add_nonneg (X.d2_nonneg Z) (Y.d2_nonneg W))) h1 m h2

/-- Pullback of cuts and rays along `g : HPerm Ω` on `room Ω pos`. -/
def pull {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    (X : (room Ω pos).Ray) (g : HPerm Ω) : (room Ω pos).Ray where
  val w := X (hpermApply g w)
  legal Q u := by
    obtain ⟨v, hv⟩ := internalComp (hpermArr_internal g) ⟨u, rfl⟩
    have hv' : ∀ q : Q, hpermApply g (ieval u q) = ieval v q := fun q => congrFun hv q
    obtain ⟨hplot, s, hs_int, hs_gr⟩ := X.legal Q v
    refine ⟨fun P w t ht => ?_, s, hs_int, fun q => ?_⟩
    · have h1 : C.zoneSpace.plot (I := P) (fun p => Law.code ((X (ieval v (ieval w p))).cut (t p)).zone) :=
        hplot P w t ht
      exact cut_plot_congr_M05a (room Ω pos) (fun p => hv' (ieval w p)) X h1
    · have hgr : ∀ x y : Ω, x = y → Grained (X y).cut (s q) → Grained (X x).cut (s q) :=
        fun x y h hx => by subst h; exact hx
      exact hgr _ _ (hv' q) (hs_gr q)

@[simp] theorem pull_d2 {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    {pos : 0 < V.dim} (X Y : (room Ω pos).Ray) (g : HPerm Ω) :
    (X.pull g).d2 (Y.pull g) = X.d2 Y := by
  change (room Ω pos).mean (fun w => (fun x => (X x).d (Y x) ^ 2) (hpermApply g w)) =
    (room Ω pos).mean (fun x => (X x).d (Y x) ^ 2)
  exact room_perm (f := fun x => (X x).d (Y x) ^ 2) pos g ((room Ω pos).ray_d2_approx X Y)

@[simp] theorem pull_pair {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    {pos : 0 < V.dim} (X Y : (room Ω pos).Ray) (g : HPerm Ω) :
    (X.pull g).pair (Y.pull g) = X.pair Y := by
  change (room Ω pos).mean (fun w => (fun x => R12EngineLift.Flag.pairCuts (X x).cut (Y x).cut) (hpermApply g w)) =
    (room Ω pos).mean (fun x => R12EngineLift.Flag.pairCuts (X x).cut (Y x).cut)
  exact room_perm (f := fun x => R12EngineLift.Flag.pairCuts (X x).cut (Y x).cut) pos g ((room Ω pos).ray_pair_approx X Y)

@[simp] theorem pull_energy {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    {pos : 0 < V.dim} (X : (room Ω pos).Ray) (g : HPerm Ω) :
    (X.pull g).energy = X.energy := pull_pair X X g

theorem Near.pull {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    {pos : 0 < V.dim} {p : G.R} {X Y : (room Ω pos).Ray} (g : HPerm Ω) (h : Near p X Y) :
    Near p (X.pull g) (Y.pull g) := by
  unfold Near at *; rwa [pull_d2]

end Ray

/-- Pullback of a `Cut` on `room Ω pos`. -/
def Cut.pull {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    (a : (room Ω pos).Cut) (g : HPerm Ω) : (room Ω pos).Cut where
  val w := a (hpermApply g w)
  legal Q u := by
    obtain ⟨v, hv⟩ := internalComp (hpermArr_internal g) ⟨u, rfl⟩
    have hv' : ∀ q : Q, hpermApply g (ieval u q) = ieval v q := fun q => congrFun hv q
    have h1 := a.legal Q v
    convert h1 using 1; funext q; dsimp only
    have hcode : ∀ x y : Ω, x = y → Law.code (a.val x).zone = Law.code (a.val y).zone :=
      fun x y h => by subst h; rfl
    exact hcode _ _ (hv' q)

@[simp] theorem Cut.pull_dim {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    {pos : 0 < V.dim} (a : (room Ω pos).Cut) (g : HPerm Ω) :
    (a.pull g).dim = a.dim := by
  change (room Ω pos).mean (fun w => (fun x => (a x).dim) (hpermApply g w)) =
    (room Ω pos).mean (fun x => (a x).dim)
  exact room_perm (f := fun x => (a x).dim) pos g ((room Ω pos).cut_dim_approx a)

@[simp] theorem Cut.pull_leak {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    {pos : 0 < V.dim} (a b : (room Ω pos).Cut) (g : HPerm Ω) :
    (a.pull g).leak (b.pull g) = a.leak b := by
  change (room Ω pos).mean (fun w => (fun x => subLeak (a x) (b x)) (hpermApply g w)) =
    (room Ω pos).mean (fun x => subLeak (a x) (b x))
  exact room_perm (f := fun x => subLeak (a x) (b x)) pos g ((room Ω pos).cut_leak_approx a b)

theorem wall_pull {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    {pos : 0 < V.dim} {p : G.R} {a b : (room Ω pos).Cut}
    (e : wall p a = wall p b) (g : HPerm Ω) :
    wall p (a.pull g) = wall p (b.pull g) := by
  rw [← gap_wall, Cut.gap, Cut.pull_leak, Cut.pull_leak]; exact gap_wall.mpr e

end Lab
end LabCore

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
