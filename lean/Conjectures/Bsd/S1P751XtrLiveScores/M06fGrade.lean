import Conjectures.Bsd.S1P751XtrLiveScores.M06f1GradeMetrics

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Parametric Mesh Integration, Slices, and Loss (Grade/Slices + Grade/Loss). -/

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
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject PlayerDials
open scoped Classical

namespace GradeOps

/-! ## 3. Parametric Mesh Integration, `Slices`, and `Loss` (`Grade/Slices` + `Grade/Loss`) -/

section MeshFubiniAndSlices
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

private theorem reindexGermG {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

theorem mesh_param_approx {I : Obj.{0}} {f : I → Hy ℝ → G.R} {b : Hy ℝ}
    (hsupp : ∀ i, Mesh.Supported (f i) b)
    (u : Arr (ProdObj I (fixed ℝ)) (fixed ℝ))
    (hrep : ∀ i (k : Hy ℤ), -b < Mesh.tick k → Mesh.tick k ≤ b →
      G.EqMod (ieval u (zip i (Mesh.tick k))) (f i (Mesh.tick k)).val) :
    ∃ w : Arr I (fixed ℝ), Approx (fun i => Mesh.integral (f i)) w := by
  obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩
    (zip_internal (StackOps.internal_ifst I (fixed ℝ)) (StackOps.internal_isnd I (fixed ℝ)))
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨r1, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok (prodTok hI (fixedTok ℝ j0)) (fixedTok ℝ j0)))
  obtain ⟨j1, es0, bs0, he0, hb0⟩ := hy_pair_germ Mesh.mesh b
  let m := r1.stage.joint j1
  let q1 := Reidx.grow (Stage.le_joint_left r1.stage j1)
  let q2 := Reidx.grow (Stage.le_joint_right r1.stage j1)
  let hIm := atStage (atStage hI r1) q1
  let es := fun k => es0 (q2 k)
  let bs := fun k => bs0 (q2 k)
  let usm := fun k => us (q1 k)
  have hem : Mesh.mesh = germ m es := reindexGermG he0.symm q2
  have hbm : b = germ m bs := reindexGermG hb0.symm q2
  have husm : payload u' = pay m usm := payAt hus.symm q1
  let ws : ∀ k, α (r1 (q1 k)) → ℝ := fun k a => Mesh.integralAt (es k) (bs k) (fun t => usm k (a, t))
  let w : Arr I (fixed ℝ) := pack (arrTok hIm (fixedTok ℝ m)) ws
  have hw_pay : payload w = pay m ws := payPack _ _
  refine ⟨w, fun i => ?_⟩
  obtain ⟨r, is, his⟩ := exists_pay ((tok_payload i).trans hIm)
  let ui : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r.stage) (fixedTok ℝ r.stage))
    (fun k t => usm (r k) (is k, t))
  have hui_pay : payload ui = pay r.stage (fun k t => usm (r k) (is k, t)) := payPack _ _
  have hrui : Mesh.Represents b (f i) ui := by
    intro k h1 h2
    obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick k)).trans (fixedTok ℝ r.stage))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hui_pay q) hts.symm)
    have hzp : payload (ipair i (Mesh.tick k)) = pay q.stage (fun m' => (is (q m'), ts m')) :=
      Rep.pair (j := q.stage) (payAt his.symm q) hts.symm
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt husm r) q) hzp)
    have e3 : ieval u' (ipair i (Mesh.tick k)) = ieval u (zip i (Mesh.tick k)) := by
      rw [← congrFun hu' (ipair i (Mesh.tick k)), ifst_ipair, isnd_ipair]
    rw [e1, ← e2, e3]
    exact hrep i k h1 h2
  have hls : Mesh.lineSum b ui = ieval w i := by
    rw [lineSum_at (reindexGermG hem r) (reindexGermG hbm r) hui_pay]
    exact (fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hw_pay r) his.symm)).symm
  dsimp only
  rw [mesh_integral_eq (hsupp i) hrui, ← hls]
  exact res_approx (lineSum_mod (hsupp i) hrui)

private theorem mesh_integral_hsum {I : Obj.{0}} (sm : G.Small I)
    {f : I → Hy ℝ → G.R} {b : Hy ℝ} (mb : G.Mod b)
    (hsupp : ∀ i, Mesh.Supported (f i) b)
    (u : Arr (ProdObj I (fixed ℝ)) (fixed ℝ))
    (hrep : ∀ i (k : Hy ℤ), -b < Mesh.tick k → Mesh.tick k ≤ b →
      G.EqMod (ieval u (zip i (Mesh.tick k))) (f i (Mesh.tick k)).val) :
    hsum (I := I) (fun i => Mesh.integral (f i)) =
      Mesh.integral (fun t => hsum (I := I) (fun i => f i t)) := by
  let _ : HFinite I := ⟨sm.1⟩
  obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩
    (zip_internal (StackOps.internal_ifst I (fixed ℝ)) (StackOps.internal_isnd I (fixed ℝ)))
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨r1, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok (prodTok hI (fixedTok ℝ j0)) (fixedTok ℝ j0)))
  obtain ⟨j1, es0, bs0, he0, hb0⟩ := hy_pair_germ Mesh.mesh b
  let m := r1.stage.joint j1
  let q1 := Reidx.grow (Stage.le_joint_left r1.stage j1)
  let q2 := Reidx.grow (Stage.le_joint_right r1.stage j1)
  let hIm := atStage (atStage hI r1) q1
  let αm := fun k => α (r1 (q1 k))
  let es := fun k => es0 (q2 k)
  let bs := fun k => bs0 (q2 k)
  let usm := fun k => us (q1 k)
  have hem : Mesh.mesh = germ m es := reindexGermG he0.symm q2
  have hbm : b = germ m bs := reindexGermG hb0.symm q2
  have husm : payload u' = pay m usm := payAt hus.symm q1
  have hfin : ∀ᶠ k in base m, Finite (αm k) := (finiteAt hIm).mp sm.1
  let ws : ∀ k, αm k → ℝ := fun k a => Mesh.integralAt (es k) (bs k) (fun t => usm k (a, t))
  let w : Arr I (fixed ℝ) := pack (arrTok hIm (fixedTok ℝ m)) ws
  have hw_pay : payload w = pay m ws := payPack _ _
  have hw_app : Approx (fun i => Mesh.integral (f i)) w := by
    intro i
    obtain ⟨r, is, his⟩ := exists_pay ((tok_payload i).trans hIm)
    let ui : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r.stage) (fixedTok ℝ r.stage))
      (fun k t => usm (r k) (is k, t))
    have hui_pay : payload ui = pay r.stage (fun k t => usm (r k) (is k, t)) := payPack _ _
    have hrui : Mesh.Represents b (f i) ui := by
      intro k h1 h2
      obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick k)).trans (fixedTok ℝ r.stage))
      have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hui_pay q) hts.symm)
      have hzp : payload (ipair i (Mesh.tick k)) = pay q.stage (fun m' => (is (q m'), ts m')) :=
        Rep.pair (j := q.stage) (payAt his.symm q) hts.symm
      have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt husm r) q) hzp)
      have e3 : ieval u' (ipair i (Mesh.tick k)) = ieval u (zip i (Mesh.tick k)) := by
        rw [← congrFun hu' (ipair i (Mesh.tick k)), ifst_ipair, isnd_ipair]
      rw [e1, ← e2, e3]; exact hrep i k h1 h2
    have hls : Mesh.lineSum b ui = ieval w i := by
      rw [lineSum_at (reindexGermG hem r) (reindexGermG hbm r) hui_pay]
      exact (fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hw_pay r) his.symm)).symm
    dsimp only
    rw [mesh_integral_eq (hsupp i) hrui, ← hls]
    exact res_approx (lineSum_mod (hsupp i) hrui)
  let vs : Sample → ℝ → ℝ := fun k t =>
    if h : Finite (αm k) then letI := Fintype.ofFinite (αm k); ∑ a : αm k, usm k (a, t) else 0
  let v : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ m) (fixedTok ℝ m)) vs
  have hv_pay : payload v = pay m vs := payPack _ _
  have hsupp_sum : Mesh.Supported (fun t => hsum (I := I) (fun i => f i t)) b := by
    refine ⟨mb, fun t ht => ?_⟩
    dsimp only
    have h0 : (fun i : I => f i t) = fun _ => 0 := funext fun i => (hsupp i).2 t ht
    rw [h0, hsum_zero sm]
  have hrep_sum : Mesh.Represents b (fun t => hsum (I := I) (fun i => f i t)) v := by
    intro k h1 h2
    obtain ⟨r, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick k)).trans (fixedTok ℝ m))
    let ut : Arr I (fixed ℝ) := pack (arrTok (atStage hIm r) (fixedTok ℝ r.stage))
      (fun m' a => usm (r m') (a, ts m'))
    have hut_pay : payload ut = pay r.stage (fun m' a => usm (r m') (a, ts m')) := payPack _ _
    have hut_app : Approx (fun i => f i (Mesh.tick k)) ut := by
      intro i
      obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hIm r))
      have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hut_pay q) his.symm)
      have hzp : payload (ipair i (Mesh.tick k)) = pay q.stage (fun m' => (is m', ts (q m'))) :=
        Rep.pair (j := q.stage) his.symm (payAt hts.symm q)
      have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt husm r) q) hzp)
      have e3 : ieval u' (ipair i (Mesh.tick k)) = ieval u (zip i (Mesh.tick k)) := by
        rw [← congrFun hu' (ipair i (Mesh.tick k)), ifst_ipair, isnd_ipair]
      rw [e1, ← e2, e3]; exact hrep i k h1 h2
    have hsum_eq : sumInternal ut = ieval v (Mesh.tick k) := by
      rw [sumAt (atStage hIm r) hut_pay, fixedPay (evalPay (fixedTok ℝ r.stage) (payAt hv_pay r) hts.symm)]
      apply germ_eq.mpr
      have hfin_r : ∀ᶠ m' in base r.stage, Finite (αm (r m')) := (finiteAt (atStage hIm r)).mp sm.1
      filter_upwards [hfin_r] with m' hfm
      let _ := Fintype.ofFinite (αm (r m'))
      dsimp only [vs]; rw [dite_eq_left hfm, tsum_fintype]
    dsimp only
    rw [← hsum_eq, Approx.hsum_eq sm hut_app]
    exact res_approx (Approx.sum_mod sm hut_app)
  rw [Approx.hsum_eq sm hw_app, mesh_integral_eq hsupp_sum hrep_sum]
  congr 1
  rw [sumAt hIm hw_pay, lineSum_at hem hbm hv_pay]
  apply germ_eq.mpr
  filter_upwards [hfin] with k hfk
  let _ := Fintype.ofFinite (αm k)
  rw [tsum_fintype]
  unfold ws vs Mesh.integralAt
  simp only [dite_eq_left hfk, Finset.mul_sum]
  exact Finset.sum_comm

/-- Lift an `Approx` family on `ProdObj I (ZSeg atick btick)` to a `Mesh.Represents` array on `ProdObj I (fixed ℝ)`. -/
theorem mesh_lift_param {I : Obj.{0}} (tI : Testable I)
    {f : I → Hy ℝ → G.R} {b : Hy ℝ} (mb : G.Mod b) (hnn : 0 ≤ b)
    (happrox : ∃ u0 : Arr (ProdObj I (ZSeg (hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh))
      (hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)))) (fixed ℝ),
      Approx (fun p => f (left p) (Mesh.tick (ZSeg.val (right p)))) u0) :
    ∃ u : Arr (ProdObj I (fixed ℝ)) (fixed ℝ),
      ∀ i (k : Hy ℤ), -b < Mesh.tick k → Mesh.tick k ≤ b →
        G.EqMod (ieval u (zip i (Mesh.tick k))) (f i (Mesh.tick k)).val := by
  let atick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh)
  let btick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)
  obtain ⟨u0, hu0⟩ := happrox
  obtain ⟨u0', hu0'⟩ := internalComp ⟨u0, rfl⟩
    (zip_internal (StackOps.internal_ifst I (ZSeg atick btick)) (StackOps.internal_isnd I (ZSeg atick btick)))
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨j1, fa0, fb0, ha0, hb0⟩ := hy_pair_germ atick btick
  obtain ⟨j2, es0, bs0, he0, hbs0⟩ := hy_pair_germ Mesh.mesh b
  let jA := j0.joint (j1.joint j2)
  let q0 := Reidx.grow (Stage.le_joint_left j0 (j1.joint j2))
  let q12 := Reidx.grow (Stage.le_joint_right j0 (j1.joint j2))
  let q1 := (Reidx.grow (Stage.le_joint_left j1 j2)).comp q12
  let q2 := (Reidx.grow (Stage.le_joint_right j1 j2)).comp q12
  have hIa := atStage hI q0
  have hfa : atick = germ jA (fun k => fa0 (q1 k)) := reindexGermG ha0.symm q1
  have hfb : btick = germ jA (fun k => fb0 (q1 k)) := reindexGermG hb0.symm q1
  have hes : Mesh.mesh = germ jA (fun k => es0 (q2 k)) := reindexGermG he0.symm q2
  have hbs : b = germ jA (fun k => bs0 (q2 k)) := reindexGermG hbs0.symm q2
  have hlen : zsegLen atick btick = germ jA (fun k => (fb0 (q1 k) - fa0 (q1 k) + 1).toNat) := by
    unfold zsegLen; rw [hfa, hfb]
    exact hyMap₂_germ (fun x y : ℤ => (y - x + 1).toNat) jA (fun k => fa0 (q1 k)) (fun k => fb0 (q1 k))
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u0').trans (arrTok (prodTok hIa (fin_token hlen)) (fixedTok ℝ jA)))
  let j := r.stage
  let αj := fun k => α (q0 (r k))
  let faj := fun k => fa0 (q1 (r k))
  let fbj := fun k => fb0 (q1 (r k))
  let esj := fun k => es0 (q2 (r k))
  let bsj := fun k => bs0 (q2 (r k))
  have hIj := atStage hIa r
  have hfaj : atick = germ j faj := reindexGermG hfa r
  have hfbj : btick = germ j fbj := reindexGermG hfb r
  have hesj : Mesh.mesh = germ j esj := reindexGermG hes r
  have hbsj : b = germ j bsj := reindexGermG hbs r
  have hlenj : zsegLen atick btick = germ j (fun k => (fbj k - faj k + 1).toNat) := reindexNat hlen r
  let liftFn : ∀ k, αj k × ℝ → ℝ := fun k p =>
    let idx : ℤ := ⌊p.2 / esj k + 1 / 2⌋
    if h : faj k ≤ idx ∧ idx ≤ fbj k then
      us k (p.1, ⟨(idx - faj k).toNat, (Int.toNat_lt_toNat (by linarith [h.1, h.2])).mpr (by linarith [h.1, h.2])⟩)
    else 0
  let u_ip : Arr (ProdObj I (fixed ℝ)) (fixed ℝ) := pack (arrTok (prodTok hIj (fixedTok ℝ j)) (fixedTok ℝ j)) liftFn
  have hu_pay : payload u_ip = pay j liftFn := payPack _ _
  obtain ⟨u, hu_zip⟩ := internalComp ⟨u_ip, rfl⟩ (StackOps.internal_ipair in_left in_right)
  refine ⟨u, fun i k hlo hhi => ?_⟩
  have hi_lo : atick ≤ k := by
    have hlt : -b / Mesh.mesh < hyMap (fun n : ℤ => (n : ℝ)) k := by
      rw [div_lt_iff₀ mesh_pos]; exact hlo
    obtain ⟨q, fk, hfk⟩ := exists_pay ((tok_payload (I := fixed ℤ) k).trans (fixedTok ℤ j))
    have hk_eq : k = germ q.stage fk := fixedPay (x := (k : fixed ℤ)) hfk.symm
    have hat : atick = germ q.stage (fun m => ⌊-(bsj (q m)) / esj (q m)⌋) := by
      simp only [atick, reindexGermG hbsj q, reindexGermG hesj q]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) = _
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    rw [reindexGermG hbsj q, reindexGermG hesj q, hk_eq] at hlt
    change hyPred₂ (· < ·) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) (hyMap _ _) at hlt
    rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ] at hlt
    rw [hat, hk_eq]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt).mono fun m hm =>
      Int.cast_le.mp ((Int.floor_le _).trans (le_of_lt hm)))
  have hi_hi : k ≤ btick := by
    have hle' : hyMap (fun n : ℤ => (n : ℝ)) k ≤ b / Mesh.mesh := by
      rw [le_div_iff₀ mesh_pos]; exact hhi
    obtain ⟨q, fk, hfk⟩ := exists_pay ((tok_payload (I := fixed ℤ) k).trans (fixedTok ℤ j))
    have hk_eq : k = germ q.stage fk := fixedPay (x := (k : fixed ℤ)) hfk.symm
    have hbt : btick = germ q.stage (fun m => ⌊bsj (q m) / esj (q m)⌋) := by
      simp only [btick, reindexGermG hbsj q, reindexGermG hesj q]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) _ _) = _
      rw [hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    rw [reindexGermG hbsj q, reindexGermG hesj q, hk_eq] at hle'
    change hyPred₂ (· ≤ ·) (hyMap _ _) (hyMap₂ (fun x y : ℝ => x / y) _ _) at hle'
    rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y)] at hle'
    rw [hbt, hk_eq]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hle').mono fun m hm => Int.le_floor.mpr hm)
  obtain ⟨q1', is, his⟩ := exists_pay ((tok_payload i).trans hIj)
  obtain ⟨q2', fk, hfk⟩ := exists_pay ((tok_payload (I := fixed ℤ) k).trans (fixedTok ℤ q1'.stage))
  let q := q1'.comp q2'
  have hi_q : payload i = pay q.stage (fun m => is (q2' m)) := payAt his.symm q2'
  have hk_q : k = germ q.stage fk := fixedPay (x := (k : fixed ℤ)) hfk.symm
  have hlo_q : ∀ᶠ m in base q.stage, faj (q m) ≤ fk m := by
    rw [reindexGermG hfaj q, hk_q] at hi_lo; exact (hyPred₂_iff (· ≤ ·)).mp hi_lo
  have hhi_q : ∀ᶠ m in base q.stage, fk m ≤ fbj (q m) := by
    rw [reindexGermG hfbj q, hk_q] at hi_hi; exact (hyPred₂_iff (· ≤ ·)).mp hi_hi
  have hpos_q : ∀ᶠ m in base q.stage, 0 < esj (q m) := by
    have hp := mesh_pos
    rw [reindexGermG hesj q, show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm] at hp
    exact (hyPred₂_iff (· < ·)).mp hp
  obtain ⟨q3, _, hok⟩ := reindex_of_eventually (hlo_q.and (hhi_q.and hpos_q))
  let q' := q.comp q3
  have hi_q' : payload i = pay q'.stage (fun m => is (q2' (q3 m))) := payAt hi_q q3
  have hk_q' : k = germ q'.stage (fun m => fk (q3 m)) := reindexGermG hk_q q3
  let tIdx : ∀ m, Fin (fbj (q' m) - faj (q' m) + 1).toNat := fun m =>
    ⟨(fk (q3 m) - faj (q' m)).toNat,
      (Int.toNat_lt_toNat (by
        have h1 : faj (q' m) ≤ fk (q3 m) := (hok m).1
        have h2 : fk (q3 m) ≤ fbj (q' m) := (hok m).2.1
        linarith)).mpr (by
        have h1 : faj (q' m) ≤ fk (q3 m) := (hok m).1
        have h2 : fk (q3 m) ≤ fbj (q' m) := (hok m).2.1
        linarith)⟩
  let ti : ZSeg atick btick := pack (fin_token (reindexNat hlenj q')) tIdx
  have hti_pay : payload ti = pay q'.stage tIdx := payPack _ _
  have hval_ti : ZSeg.val ti = k := by
    have hv := valPay (reindexNat hlenj q') hti_pay
    unfold ZSeg.val
    rw [hv, hnatToInt, hyMap_germ, reindexGermG hfaj q', hk_q']
    change hyMap₂ (fun x y : ℤ => x + y) _ _ = _
    rw [hyMap₂_germ (fun x y : ℤ => x + y)]
    apply germ_eq.mpr
    refine Eventually.of_forall fun m => ?_
    have h1 : faj (q' m) ≤ fk (q3 m) := (hok m).1
    dsimp only [tIdx]
    have hsub : ((fk (q3 m) - faj (q' m)).toNat : ℤ) = fk (q3 m) - faj (q' m) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr h1)
    linarith
  have htick_eq : Mesh.tick k = germ q'.stage (fun m => (fk (q3 m) : ℝ) * esj (q' m)) := by
    rw [Mesh.tick, hk_q', reindexGermG hesj q']
    change hyMap₂ (fun x y : ℝ => x * y) (hyMap (fun z : ℤ => (z : ℝ)) _) _ = _
    rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x * y)]
  have hev_u0 : (ieval u0' (ipair i ti) : Hy ℝ) = germ q'.stage (fun m => us (q' m) (is (q2' (q3 m)), tIdx m)) :=
    fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt hus.symm q') (Rep.pair (j := q'.stage) hi_q' hti_pay))
  have hev_u : (ieval u_ip (ipair i (Mesh.tick k)) : Hy ℝ) =
      germ q'.stage (fun m => liftFn (q' m) (is (q2' (q3 m)), (fk (q3 m) : ℝ) * esj (q' m))) :=
    fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt hu_pay q') (Rep.pair (j := q'.stage) hi_q' (payFixed (Mesh.tick k) htick_eq)))
  have heq : ieval u_ip (ipair i (Mesh.tick k)) = ieval u0' (ipair i ti) := by
    rw [hev_u, hev_u0]
    apply germ_eq.mpr
    refine Eventually.of_forall fun m => ?_
    have h1 : faj (q' m) ≤ fk (q3 m) := (hok m).1
    have h2 : fk (q3 m) ≤ fbj (q' m) := (hok m).2.1
    have hpos : 0 < esj (q' m) := (hok m).2.2
    dsimp only [liftFn, tIdx]
    have hfl : ⌊(fk (q3 m) : ℝ) * esj (q' m) / esj (q' m) + 1 / 2⌋ = fk (q3 m) := by
      rw [mul_div_cancel_right₀ _ hpos.ne']
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hcond : faj (q' m) ≤ ⌊(fk (q3 m) : ℝ) * esj (q' m) / esj (q' m) + 1 / 2⌋ ∧
        ⌊(fk (q3 m) : ℝ) * esj (q' m) / esj (q' m) + 1 / 2⌋ ≤ fbj (q' m) := by
      rw [hfl]; exact ⟨h1, h2⟩
    rw [dite_eq_left hcond]
    congr 2; exact Fin.ext (by simp only [hfl])
  have heq_u : ieval u (zip i (Mesh.tick k)) = ieval u_ip (ipair i (Mesh.tick k)) := by
    rw [← congrFun hu_zip (zip i (Mesh.tick k)), left_zip, right_zip]
  have heq_u0 : ieval u0' (ipair i ti) = ieval u0 (zip i ti) := by
    rw [← congrFun hu0' (ipair i ti), ifst_ipair, isnd_ipair]
  rw [heq_u, heq, heq_u0, ← hval_ti]
  have h := hu0 (zip i ti)
  dsimp only at h
  rwa [left_zip, right_zip] at h

private theorem zsegVal_int_G {a b : Hy ℤ} :
    IsInternal (A := ZSeg a b) (B := fixed ℤ) (fun i => ZSeg.val i) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y)
    (internalConst (ZSeg a b) (B := fixed ℤ) a)
    (unaryInternalG (fun n : ℕ => (n : ℤ)) (hval_internal (zsegLen a b)))
  exact ⟨u, funext fun i => by rw [← congrFun hu i]; rfl⟩

theorem zseg_tick_internal_G (a b : Hy ℤ) :
    IsInternal (A := ZSeg a b) (B := fixed ℝ) (fun t : ZSeg a b => Mesh.tick (ZSeg.val t)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun (z : ℤ) (e : ℝ) => (z : ℝ) * e)
    (zsegVal_int_G (a := a) (b := b)) (internalConst (ZSeg a b) (B := fixed ℝ) Mesh.mesh)
  refine ⟨u, funext fun t => ?_⟩
  rw [← congrFun hu t]
  obtain ⟨j, fz, fe, hfz, hfe⟩ := hy_pair_germ (ZSeg.val t) Mesh.mesh
  unfold Mesh.tick; rw [← hfz, ← hfe]
  change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j fz)) (germ j fe) =
    hyMap₂ (fun (z : ℤ) (e : ℝ) => (z : ℝ) * e) (germ j fz) (germ j fe)
  rw [hyMap_germ, hyMap₂_germ (· * ·), hyMap₂_germ (fun (z : ℤ) (e : ℝ) => (z : ℝ) * e)]

theorem legalSubVal_flagMoment (X : Flag V) : LegalSubVal (flagMoment X) := by
  intro I tI a ha
  obtain ⟨s, hs⟩ := X.support
  obtain ⟨b, mb, hnn, hcut_eq⟩ := grain_bound_exists_G (C := C) s
  let atick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh)
  let btick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)
  let T : Obj.{0} := ZSeg atick btick
  have tT : Testable T := testable_zseg_ticks mb hnn
  have htick_int := zseg_tick_internal_G atick btick
  have hP_test : Testable (ProdObj I T) := testable_prod tI tT
  have hA_leg : LegalFam (fun p : ProdObj I T => (a (left p)).zone) := fun Q u => by
    obtain ⟨w, hw⟩ := internalComp in_left ⟨u, rfl⟩
    have heq : (fun q => Law.code (a (left (ieval u q))).zone) = fun q => Law.code (a (ieval w q)).zone :=
      funext fun q => by rw [← congrFun hw q]
    rw [heq]; exact ha Q w
  have hX_leg : LegalFam (fun p : ProdObj I T => (X.cut (Mesh.tick (ZSeg.val (right p)))).zone) := fun Q u => by
    obtain ⟨w, hw⟩ := internalComp htick_int (internalComp in_right ⟨u, rfl⟩)
    have heq : (fun q => Law.code (X.cut (Mesh.tick (ZSeg.val (right (ieval u q))))).zone) =
        fun q => Law.code (X.cut (ieval w q)).zone :=
      funext fun q => by rw [← congrFun hw q]
    rw [heq]; exact ErXtrClean.legal_iff.mp X.legal Q w
  have hZ_leg : LegalFam (fun p : ProdObj I T => (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (right p)))).zone) := fun Q u => by
    obtain ⟨w, hw⟩ := internalComp htick_int (internalComp in_right ⟨u, rfl⟩)
    have heq : (fun q => Law.code (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (right (ieval u q))))).zone) =
        fun q => Law.code ((flagZero V).cut (ieval w q)).zone :=
      funext fun q => by rw [← congrFun hw q]; rfl
    rw [heq]; exact ErXtrClean.legal_iff.mp (flagZero V).legal Q w
  have h1 := legalSubVal_dim hP_test (legalFam_inf_sub hA_leg hX_leg)
  have h2 := legalSubVal_dim hP_test (legalFam_inf_sub hA_leg hZ_leg)
  obtain ⟨u, hu⟩ := mesh_lift_param (f := fun i t => (a i ⊓ X.cut t).dim - (a i ⊓ R12EngineLift.Flag.zeroCut V t).dim)
    tI mb hnn (approx_sub h1 h2)
  have hsupp (i : I) : Mesh.Supported (fun t => (a i ⊓ X.cut t).dim - (a i ⊓ R12EngineLift.Flag.zeroCut V t).dim) b :=
    ⟨mb, fun t ht => by dsimp only; rw [hcut_eq V X hs t ht, sub_self]⟩
  exact mesh_param_approx hsupp u hu

/-- Stepwise descending cuts `U j` with `U 0 = ⊤` and `U n = ⊥` (`Grade/Slices.lean`). -/
structure Slices (V : C.Obj) (n : Hy ℕ) where
  U : Hy ℕ → V.Sub
  desc (j : Hy ℕ) : U (j + 1) ≤ U j
  start : U 0 = ⊤
  stop : U n = ⊥
  legal_U : LegalFam (fun j : fixed ℕ => (U j).zone)

namespace Slices
variable {n : Hy ℕ} (s : Slices V n)

def atLevel (j : Hy ℕ) : Sector V := ⟨s.U (j + 1), s.U j, s.desc j⟩
def slice (i : HFin n) : Sector V := s.atLevel (hval i)

private theorem hFinOfClamp_internal (n : Hy ℕ) :
    IsInternal (A := fixed ℕ) (B := HFin (n + 1)) (hFinOfClamp n) := by
  obtain ⟨j, fn, hfn⟩ := hy_single_germ n
  have hn1 : n + 1 = germ j (fun k => fn k + 1) := by
    rw [← hfn, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    exact hyMap₂_germ (· + ·) j fn (fun _ => 1)
  let f : ∀ k, ℕ → Fin (fn k + 1) := fun k m => ⟨min m (fn k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let u : Arr (fixed ℕ) (HFin (n + 1)) := pack (arrTok (fixedTok ℕ j) (fin_token hn1)) f
  have hu_pay : payload u = pay j f := payPack _ _
  refine ⟨u, funext fun m => ?_⟩
  apply hFin_val_inj
  rw [hFinOfClamp_val]
  obtain ⟨r, fm, hfm⟩ := exists_pay ((tok_payload (I := fixed ℕ) m).trans (fixedTok ℕ j))
  have hm_eq : m = germ r.stage fm := fixedPay (x := (m : fixed ℕ)) hfm.symm
  have hev := evalPay (fin_token (reindexNat hn1 r)) (payAt hu_pay r) hfm.symm
  rw [valPay (reindexNat hn1 r) hev, hm_eq, reindexGermG hfn.symm r]
  exact hyMap₂_germ min r.stage fm (fun k => fn (r k))

omit [EngineHxLaws C] in
theorem sum_drop (mn : G.Mod (hnatToReal n)) {f : V.Sub → G.R} (lf : LegalSubVal f) :
    hsum (I := HFin n) (fun i => f (s.slice i).hi - f (s.slice i).lo) = f ⊤ - f ⊥ := by
  have sm1 : G.Small (HFin (n + 1)) := small_hFin (by rw [real_add_nat, real_one_nat]; exact mod_add mn (mod_one G))
  have hleg : LegalFam (fun i : HFin (n + 1) => (s.U (hval i)).zone) := fun Q u => by
    obtain ⟨w, hw⟩ := internalComp (hval_internal (n + 1)) ⟨u, rfl⟩
    have heq : (fun q => Law.code (s.U (hval (ieval u q))).zone) = fun q => Law.code (s.U (ieval w q)).zone :=
      funext fun q => by rw [← congrFun hw q]
    rw [heq]; exact s.legal_U Q w
  obtain ⟨u0, hu0⟩ := lf (small_testable sm1) hleg
  obtain ⟨w, hw⟩ := internalComp ⟨u0, rfl⟩ (hFinOfClamp_internal n)
  have hu : ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval w k) (f (s.U k)).val := fun k hk => by
    rw [← congrFun hw k]
    have h := hu0 (hFinOfClamp n k)
    dsimp only at h
    rwa [hFinOfClamp_val, min_eq_left hk] at h
  have htel := hsum_hFin_step mn (f := fun k => f (s.U k)) hu
  rw [s.stop, s.start] at htel
  have smN : G.Small (HFin n) := small_hFin mn
  have hsub_app : ∃ u, Approx (I := HFin n) (fun i => f (s.U (hval i + 1)) - f (s.U (hval i))) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨w, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u2, hu2⟩ := internalComp ⟨w, rfl⟩ (hval_internal n)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact hu _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u2, fun i => by rw [← congrFun hu2 i]; exact hu _ (hFin_val_lt i).le⟩
  have hneg : hsum (I := HFin n) (fun i => f (s.slice i).hi - f (s.slice i).lo) =
      -hsum (I := HFin n) (fun i => f (s.U (hval i + 1)) - f (s.U (hval i))) := by
    rw [← hsum_neg_G smN hsub_app]
    refine congrArg (hsum (I := HFin n)) (funext fun i => ?_)
    change f (s.U (hval i)) - f (s.U (hval i + 1)) = -(f (s.U (hval i + 1)) - f (s.U (hval i))); ring
  rw [hneg, htel]; ring

theorem dim (mn : G.Mod (hnatToReal n)) :
    hsum (I := HFin n) (fun i => (s.slice i).obj.dim) = V.dim := by
  have heq : (fun i : HFin n => (s.slice i).obj.dim) = fun i => (s.slice i).hi.dim - (s.slice i).lo.dim :=
    funext fun i => SectorOps.dim_obj (s.slice i)
  rw [heq, s.sum_drop mn legalSubVal_dim, sub_top_dim, sub_bot_dim, sub_zero]

theorem dim_down (mn : G.Mod (hnatToReal n)) (A : V.Sub) :
    hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) A).dim) = A.dim := by
  have heq : (fun i : HFin n => (SectorOps.down (s.slice i) A).dim) =
      fun i => (A ⊓ (s.slice i).hi).dim - (A ⊓ (s.slice i).lo).dim := funext fun i => by
    rw [SectorOps.dim_down, inf_comm A, inf_comm A]
  rw [heq, s.sum_drop mn (f := fun U => (A ⊓ U).dim) (legalSubVal_inf_dim A), inf_top_eq, inf_bot_eq, sub_bot_dim, sub_zero]

set_option maxHeartbeats 600000 in
theorem tr (mn : G.Mod (hnatToReal n)) (X : Flag V) :
    hsum (I := HFin n) (fun i => flagTr (sectorSee (s.slice i) X)) = flagTr X := by
  have heq : (fun i : HFin n => flagTr (sectorSee (s.slice i) X)) =
      fun i => flagMoment X (s.slice i).hi - flagMoment X (s.slice i).lo :=
    funext fun i => sectorSee_tr (s.slice i) X
  rw [heq]; rw [s.sum_drop mn (f := flagMoment X) (legalSubVal_flagMoment X), flagMoment_top, flagMoment_bot, sub_zero]

omit [EngineHxLaws C] in
private theorem down_zero_inf (sec : Sector V) (A : V.Sub) (t : Hy ℝ) :
    SectorOps.down sec A ⊓ R12EngineLift.Flag.zeroCut sec.obj t =
      SectorOps.down sec (A ⊓ R12EngineLift.Flag.zeroCut V t) := by
  unfold R12EngineLift.Flag.zeroCut; split
  · rw [inf_top_eq, inf_top_eq]
  · rw [inf_bot_eq, inf_bot_eq, sec_down_bot']

private theorem zero_down_inf (sec : Sector V) (A : V.Sub) (t : Hy ℝ) :
    R12EngineLift.Flag.zeroCut sec.obj t ⊓ SectorOps.down sec A =
      SectorOps.down sec (R12EngineLift.Flag.zeroCut V t ⊓ A) := by
  rw [inf_comm, inf_comm _ A]; exact down_zero_inf sec A t

private theorem zero_zero_inf (sec : Sector V) (t u : Hy ℝ) :
    R12EngineLift.Flag.zeroCut sec.obj t ⊓ R12EngineLift.Flag.zeroCut sec.obj u =
      SectorOps.down sec (R12EngineLift.Flag.zeroCut V t ⊓ R12EngineLift.Flag.zeroCut V u) := by
  have hz : R12EngineLift.Flag.zeroCut sec.obj t = SectorOps.down sec (R12EngineLift.Flag.zeroCut V t) := by
    unfold R12EngineLift.Flag.zeroCut; split
    · exact (sec_down_top' sec).symm
    · exact (sec_down_bot' sec).symm
  rw [hz]; exact down_zero_inf sec _ u

theorem pair_integrand_eq (W : C.Obj) (A B : Flag W) (t : Hy ℝ) :
    R12EngineLift.Flag.liftCuts B.cut (fun b => (A.cut t ⊓ b).dim) -
      R12EngineLift.Flag.liftCuts B.cut (fun b => (R12EngineLift.Flag.zeroCut W t ⊓ b).dim) =
    Mesh.integral (fun u =>
      ((A.cut t ⊓ B.cut u).dim - (A.cut t ⊓ R12EngineLift.Flag.zeroCut W u).dim) -
      ((R12EngineLift.Flag.zeroCut W t ⊓ B.cut u).dim -
       (R12EngineLift.Flag.zeroCut W t ⊓ R12EngineLift.Flag.zeroCut W u).dim)) := by
  obtain ⟨b1, u1, hs1, hr1⟩ := flag_supp_rep_G B (A.cut t)
  obtain ⟨b2, u2, hs2, hr2⟩ := flag_supp_rep_G B (R12EngineLift.Flag.zeroCut W t)
  let b := max b1 b2
  have mb : G.Mod b := mod_maxG hs1.1 hs2.1
  obtain ⟨v1, hv1⟩ := mesh_represents_of_supported (b := b) hs1 hr1
  obtain ⟨v2, hv2⟩ := mesh_represents_of_supported (b := b) hs2 hr2
  exact (mesh_integral_sub (mesh_supported_mono hs1 mb (le_max_left _ _))
    (mesh_supported_mono hs2 mb (le_max_right _ _)) hv1 hv2).symm

private theorem legalFam_slice_down {J : Obj.{0}} {idx : J → HFin n}
    (hi : IsInternal (A := J) (B := HFin n) idx)
    {A : J → V.Sub} (hA : LegalFam (fun j => (A j).zone)) :
    LegalFam (fun j => (SectorOps.down (s.slice (idx j)) (A j)).zone) := by
  intro Q u
  obtain ⟨wi, hwi⟩ := internalComp hi ⟨u, rfl⟩
  obtain ⟨w0, hw0⟩ := internalComp (hval_internal n) ⟨wi, rfl⟩
  obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) ⟨w0, rfl⟩ (internalConst Q.obj (B := fixed ℕ) 1)
  have hhi : C.zoneSpace.plot (I := Q) (fun q => Law.code ((s.slice (idx (ieval u q))).hi).zone) := by
    have heq : (fun q => Law.code ((s.slice (idx (ieval u q))).hi).zone) = fun q => Law.code (s.U (ieval w0 q)).zone :=
      funext fun q => congrArg Law.code (congrArg Sub.zone (congrArg s.U (by rw [← congrFun hw0 q, ← congrFun hwi q])))
    rw [heq]; exact s.legal_U Q w0
  have hlo : C.zoneSpace.plot (I := Q) (fun q => Law.code ((s.slice (idx (ieval u q))).lo).zone) := by
    have heq : (fun q => Law.code ((s.slice (idx (ieval u q))).lo).zone) = fun q => Law.code (s.U (ieval w1 q)).zone :=
      funext fun q => congrArg Law.code (congrArg Sub.zone (congrArg s.U (by
        have h1 : ieval w1 q = ieval w0 q + 1 := (congrFun hw1 q).symm
        have h0 : ieval w0 q = hval (idx (ieval u q)) := by
          rw [← congrFun hw0 q, ← congrFun hwi q]
        rw [h1, h0])))
    rw [heq]; exact s.legal_U Q w1
  have hW : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
  have hp1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hW hW (hA Q u) hhi
  have hc1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) hW hp1 ((κ.allArr _ _).legal_all _ Q)
  have hinf := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) hW hc1 ((κ.allArr _ _).legal_all _ Q)
  have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hW hW hinf hlo
  exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
    (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) hW hp2 ((κ.allArr _ _).legal_all _ Q)

private theorem approx_slice_dim_inf {J : Obj.{0}} (tJ : Testable J) {idx : J → HFin n}
    (hi : IsInternal (A := J) (B := HFin n) idx)
    {A B : J → V.Sub} (hA : LegalFam (fun j => (A j).zone)) (hB : LegalFam (fun j => (B j).zone)) :
    ∃ u : Arr J (fixed ℝ), Approx (fun j => (SectorOps.down (s.slice (idx j)) (A j) ⊓
      SectorOps.down (s.slice (idx j)) (B j)).dim) u := by
  let P : Probe := ⟨J, tJ⟩
  have hW : Plot (I := P) (fun _ => V.wire) := κ.allWire.legal_all V.wire P
  have hA' := s.legalFam_slice_down hi hA
  have hB' := s.legalFam_slice_down hi hB
  have hInf : LegalFam (fun j => (SectorOps.down (s.slice (idx j)) (A j) ⊓
      SectorOps.down (s.slice (idx j)) (B j)).zone) := fun Q u => by
    have hWq : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hWq hWq (hA' Q u) (hB' Q u)
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) hWq hp ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) hWq hc ((κ.allArr _ _).legal_all _ Q)
  have hLo : LegalFam (fun j => (s.slice (idx j)).lo.zone) := fun Q u => by
    obtain ⟨wi, hwi⟩ := internalComp hi ⟨u, rfl⟩
    obtain ⟨w0, hw0⟩ := internalComp (hval_internal n) ⟨wi, rfl⟩
    obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) ⟨w0, rfl⟩ (internalConst Q.obj (B := fixed ℕ) 1)
    have heq : (fun q => Law.code ((s.slice (idx (ieval u q))).lo).zone) = fun q => Law.code (s.U (ieval w1 q)).zone :=
      funext fun q => congrArg Law.code (congrArg Sub.zone (congrArg s.U (by
        have h1 : ieval w1 q = ieval w0 q + 1 := (congrFun hw1 q).symm
        have h0 : ieval w0 q = hval (idx (ieval u q)) := by
          rw [← congrFun hw0 q, ← congrFun hwi q]
        rw [h1, h0])))
    rw [heq]; exact s.legal_U Q w1
  have hInf_p : C.zoneSpace.plot (I := P) (fun j => Law.code (SectorOps.down (s.slice (idx j)) (A j) ⊓
      SectorOps.down (s.slice (idx j)) (B j)).zone) := by
    have heq : (fun j => Law.code (SectorOps.down (s.slice (idx j)) (A j) ⊓
        SectorOps.down (s.slice (idx j)) (B j)).zone) =
        fun j => Law.code (SectorOps.down (s.slice (idx (ieval (iid J) j))) (A (ieval (iid J) j)) ⊓
          SectorOps.down (s.slice (idx (ieval (iid J) j))) (B (ieval (iid J) j))).zone :=
      funext fun j => by rw [idEval J j]
    rw [heq]; exact hInf P (iid J)
  have hLo_p : C.zoneSpace.plot (I := P) (fun j => Law.code (s.slice (idx j)).lo.zone) := by
    have heq : (fun j => Law.code (s.slice (idx j)).lo.zone) =
        fun j => Law.code (s.slice (idx (ieval (iid J) j))).lo.zone :=
      funext fun j => by rw [idEval J j]
    rw [heq]; exact hLo P (iid J)
  exact approx_sub (C.legal_length (P := P) _ _ hW hInf_p) (C.legal_length (P := P) _ _ hW hLo_p)

set_option maxHeartbeats 1200000 in
private theorem slices_pair_prep (mn : G.Mod (hnatToReal n)) (X Y : Flag V) :
    ∃ (b : Hy ℝ) (mb : G.Mod b), 0 ≤ b ∧
      (∃ w : Arr (HFin n) (fixed ℝ), Approx (fun i => R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut) w) ∧
      (∀ t u,
        ((X.cut t ⊓ Y.cut u).dim - (X.cut t ⊓ R12EngineLift.Flag.zeroCut V u).dim) -
        ((R12EngineLift.Flag.zeroCut V t ⊓ Y.cut u).dim - (R12EngineLift.Flag.zeroCut V t ⊓ R12EngineLift.Flag.zeroCut V u).dim) ≤
        hsum (I := HFin n) (fun i =>
          ((SectorOps.down (s.slice i) (X.cut t) ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim -
           (SectorOps.down (s.slice i) (X.cut t) ⊓ R12EngineLift.Flag.zeroCut (s.slice i).obj u).dim) -
          ((R12EngineLift.Flag.zeroCut (s.slice i).obj t ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim -
           (R12EngineLift.Flag.zeroCut (s.slice i).obj t ⊓ R12EngineLift.Flag.zeroCut (s.slice i).obj u).dim))) ∧
      R12EngineLift.Flag.pairCuts X.cut Y.cut ≤
        hsum (I := HFin n) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut) ∧
      (X = Y → hsum (I := HFin n) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut) =
        R12EngineLift.Flag.pairCuts X.cut Y.cut) := by
  have smN : G.Small (HFin n) := small_hFin mn
  obtain ⟨g, hgx, hgy⟩ := flag_common_grain X Y
  obtain ⟨b, mb, hnn, hcut_eq'⟩ := grain_bound_exists_G (C := C) g
  have hcut_eq (Z : Flag V) (hz : Grained Z.cut g) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) :
      Z.cut t = R12EngineLift.Flag.zeroCut V t := hcut_eq' V Z hz t ht
  let Gf (i : HFin n) (t u : Hy ℝ) : G.R :=
    ((SectorOps.down (s.slice i) (X.cut t) ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim -
     (SectorOps.down (s.slice i) (X.cut t) ⊓ R12EngineLift.Flag.zeroCut (s.slice i).obj u).dim) -
    ((R12EngineLift.Flag.zeroCut (s.slice i).obj t ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim -
     (R12EngineLift.Flag.zeroCut (s.slice i).obj t ⊓ R12EngineLift.Flag.zeroCut (s.slice i).obj u).dim)
  let Ff (t u : Hy ℝ) : G.R :=
    ((X.cut t ⊓ Y.cut u).dim - (X.cut t ⊓ R12EngineLift.Flag.zeroCut V u).dim) -
    ((R12EngineLift.Flag.zeroCut V t ⊓ Y.cut u).dim - (R12EngineLift.Flag.zeroCut V t ⊓ R12EngineLift.Flag.zeroCut V u).dim)
  have hGf_supp_u (i : HFin n) (t : Hy ℝ) : Mesh.Supported (fun u => Gf i t u) b :=
    ⟨mb, fun u hu => by
      dsimp only [Gf]; rw [hcut_eq Y hgy u hu]
      have hz : SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V u) = R12EngineLift.Flag.zeroCut (s.slice i).obj u := by
        unfold R12EngineLift.Flag.zeroCut; split
        · exact sec_down_top' _
        · exact sec_down_bot' _
      rw [hz, sub_self, sub_self, sub_zero]⟩
  have hFf_supp_u (t : Hy ℝ) : Mesh.Supported (fun u => Ff t u) b :=
    ⟨mb, fun u hu => by dsimp only [Ff]; rw [hcut_eq Y hgy u hu, sub_self, sub_self, sub_zero]⟩
  have hIn_supp (i : HFin n) : Mesh.Supported (fun t => Mesh.integral (fun u => Gf i t u)) b :=
    ⟨mb, fun t ht => by
      dsimp only
      have h0 : (fun u => Gf i t u) = fun _ => 0 := funext fun u => by
        dsimp only [Gf]; rw [hcut_eq X hgx t ht]
        have hz : SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t) = R12EngineLift.Flag.zeroCut (s.slice i).obj t := by
          unfold R12EngineLift.Flag.zeroCut; split
          · exact sec_down_top' _
          · exact sec_down_bot' _
        rw [hz, sub_self]
      rw [h0, mesh_integral_zero G]⟩
  have hFIn_supp : Mesh.Supported (fun t => Mesh.integral (fun u => Ff t u)) b :=
    ⟨mb, fun t ht => by
      dsimp only
      have h0 : (fun u => Ff t u) = fun _ => 0 := funext fun u => by
        dsimp only [Ff]; rw [hcut_eq X hgx t ht, sub_self]
      rw [h0, mesh_integral_zero G]⟩
  -- Build representations on `T = ZSeg atick btick`!
  let atick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh)
  let btick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)
  let T : Obj.{0} := ZSeg atick btick
  have tT : Testable T := testable_zseg_ticks mb hnn
  have htick_int := zseg_tick_internal_G atick btick
  let J1 := ProdObj (HFin n) T
  have tJ1 : Testable J1 := testable_prod (small_testable smN) tT
  let J2 := ProdObj J1 T
  have tJ2 : Testable J2 := testable_prod tJ1 tT
  have hFlagLeg {A : Obj.{0}} (Z : Flag V) {g : A → T} (hg : IsInternal (A := A) (B := T) g) :
      LegalFam (fun a : A => (Z.cut (Mesh.tick (ZSeg.val (g a)))).zone) := fun Q u => by
    obtain ⟨w, hw⟩ := internalComp htick_int (internalComp hg ⟨u, rfl⟩)
    have heq : (fun q => Law.code (Z.cut (Mesh.tick (ZSeg.val (g (ieval u q))))).zone) =
        fun q => Law.code (Z.cut (ieval w q)).zone :=
      funext fun q => by rw [← congrFun hw q]
    rw [heq]; exact ErXtrClean.legal_iff.mp Z.legal Q w
  have hZLeg {A : Obj.{0}} {g : A → T} (hg : IsInternal (A := A) (B := T) g) :
      LegalFam (fun a : A => (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (g a)))).zone) :=
    hFlagLeg (flagZero V) hg
  -- Approximate `Gf (left (left q)) (tick (right (left q))) (tick (right q))` on `J2 = (HFin n × T) × T`!
  have hidx2 : IsInternal (A := J2) (B := HFin n) (fun q => left (left q)) := internalComp in_left in_left
  have ht2 : IsInternal (A := J2) (B := T) (fun q => right (left q)) := internalComp in_right in_left
  have hu2 : IsInternal (A := J2) (B := T) (fun q => right q) := in_right
  have hG_app2 : ∃ u0 : Arr J2 (fixed ℝ), Approx (fun q => Gf (left (left q)) (Mesh.tick (ZSeg.val (right (left q)))) (Mesh.tick (ZSeg.val (right q)))) u0 := by
    have ha1 := s.approx_slice_dim_inf tJ2 hidx2 (hFlagLeg X ht2) (hFlagLeg Y hu2)
    have ha2 := s.approx_slice_dim_inf tJ2 hidx2 (hFlagLeg X ht2) (hZLeg hu2)
    have ha3 := s.approx_slice_dim_inf tJ2 hidx2 (hZLeg ht2) (hFlagLeg Y hu2)
    have ha4 := s.approx_slice_dim_inf tJ2 hidx2 (hZLeg ht2) (hZLeg hu2)
    obtain ⟨u0, hu0⟩ := approx_sub (approx_sub ha1 ha2) (approx_sub ha3 ha4)
    refine ⟨u0, fun q => ?_⟩
    have hq := hu0 q; dsimp only at hq ⊢; dsimp only [Gf]
    have hzt : SectorOps.down (s.slice (left (left q))) (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (right (left q))))) =
        R12EngineLift.Flag.zeroCut (s.slice (left (left q))).obj (Mesh.tick (ZSeg.val (right (left q)))) := by
      unfold R12EngineLift.Flag.zeroCut; split
      · exact sec_down_top' _
      · exact sec_down_bot' _
    have hzu : SectorOps.down (s.slice (left (left q))) (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (right q)))) =
        R12EngineLift.Flag.zeroCut (s.slice (left (left q))).obj (Mesh.tick (ZSeg.val (right q))) := by
      unfold R12EngineLift.Flag.zeroCut; split
      · exact sec_down_top' _
      · exact sec_down_bot' _
    rwa [hzt, hzu] at hq
  obtain ⟨uG_in, huG_in⟩ := mesh_lift_param (f := fun p u => Gf (left p) (Mesh.tick (ZSeg.val (right p))) u)
    tJ1 mb hnn hG_app2
  obtain ⟨wG_in, hwG_in⟩ := mesh_param_approx (I := J1) (f := fun p u => Gf (left p) (Mesh.tick (ZSeg.val (right p))) u)
    (fun p => hGf_supp_u (left p) (Mesh.tick (ZSeg.val (right p)))) uG_in huG_in
  obtain ⟨uG_out, huG_out⟩ := mesh_lift_param (f := fun i t => Mesh.integral (fun u => Gf i t u))
    (small_testable smN) mb hnn ⟨wG_in, hwG_in⟩
  have hwG_outer := mesh_param_approx (I := HFin n) (f := fun i t => Mesh.integral (fun u => Gf i t u)) hIn_supp uG_out huG_out
  have hPairG (i : HFin n) : R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut =
      Mesh.integral (fun t => Mesh.integral (fun u => Gf i t u)) := by
    unfold R12EngineLift.Flag.pairCuts R12EngineLift.Flag.liftCuts
    refine congrArg Mesh.integral (funext fun t => ?_)
    exact pair_integrand_eq (s.slice i).obj (sectorSee (s.slice i) X) (sectorSee (s.slice i) Y) t
  have hPairF : R12EngineLift.Flag.pairCuts X.cut Y.cut =
      Mesh.integral (fun t => Mesh.integral (fun u => Ff t u)) := by
    unfold R12EngineLift.Flag.pairCuts R12EngineLift.Flag.liftCuts
    refine congrArg Mesh.integral (funext fun t => ?_)
    exact pair_integrand_eq V X Y t
  -- Approximate `Ff` on `T × T`!
  let TT := ProdObj T T
  have tTT : Testable TT := testable_prod tT tT
  have hF_app2 : ∃ u0 : Arr TT (fixed ℝ), Approx (fun p => Ff (Mesh.tick (ZSeg.val (left p))) (Mesh.tick (ZSeg.val (right p)))) u0 := by
    have ha1 := legalSubVal_dim tTT (legalFam_inf_sub (hFlagLeg X in_left) (hFlagLeg Y in_right))
    have ha2 := legalSubVal_dim tTT (legalFam_inf_sub (hFlagLeg X in_left) (hZLeg in_right))
    have ha3 := legalSubVal_dim tTT (legalFam_inf_sub (hZLeg in_left) (hFlagLeg Y in_right))
    have ha4 := legalSubVal_dim tTT (legalFam_inf_sub (hZLeg in_left) (hZLeg in_right))
    exact approx_sub (approx_sub ha1 ha2) (approx_sub ha3 ha4)
  obtain ⟨uF_in, huF_in⟩ := mesh_lift_param (f := fun t u => Ff (Mesh.tick (ZSeg.val t)) u)
    tT mb hnn hF_app2
  obtain ⟨wF_in, hwF_in⟩ := mesh_param_approx (I := T) (f := fun t u => Ff (Mesh.tick (ZSeg.val t)) u)
    (fun t => hFf_supp_u (Mesh.tick (ZSeg.val t))) uF_in huF_in
  obtain ⟨uF_out, huF_out⟩ := mesh_lift_param (I := Solo) (f := fun _ t => Mesh.integral (fun u => Ff t u))
    (small_testable (solo_small G)) mb hnn (by
    obtain ⟨w, hw⟩ := internalComp ⟨wF_in, rfl⟩ (in_right (I := Solo) (J := T))
    exact ⟨w, fun p => by rw [← congrFun hw p]; exact hwF_in (right p)⟩)
  -- Pointwise sum inequality `Ff t u ≤ hsum (fun i => Gf i t u)` (and equality when `X = Y`)!
  have hpt_le (t u : Hy ℝ) : Ff t u ≤ hsum (I := HFin n) (fun i => Gf i t u) := by
    have ha1 := s.approx_slice_dim_inf (small_testable smN) (internalId (HFin n))
      (legalFam_const_sub (X.cut t)) (legalFam_const_sub (Y.cut u))
    have ha2 := s.approx_slice_dim_inf (small_testable smN) (internalId (HFin n))
      (legalFam_const_sub (X.cut t)) (legalFam_const_sub (R12EngineLift.Flag.zeroCut V u))
    have ha3 := s.approx_slice_dim_inf (small_testable smN) (internalId (HFin n))
      (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (legalFam_const_sub (Y.cut u))
    have ha4 := s.approx_slice_dim_inf (small_testable smN) (internalId (HFin n))
      (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (legalFam_const_sub (R12EngineLift.Flag.zeroCut V u))
    have hzt (i : HFin n) : SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t) =
        R12EngineLift.Flag.zeroCut (s.slice i).obj t := by
      unfold R12EngineLift.Flag.zeroCut; split
      · exact sec_down_top' _
      · exact sec_down_bot' _
    have hzu (i : HFin n) : SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V u) =
        R12EngineLift.Flag.zeroCut (s.slice i).obj u := by
      unfold R12EngineLift.Flag.zeroCut; split
      · exact sec_down_top' _
      · exact sec_down_bot' _
    have hsum_split : hsum (I := HFin n) (fun i => Gf i t u) =
        (hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (X.cut t) ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim) -
         hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (X.cut t) ⊓ SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V u)).dim)) -
        (hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t) ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim) -
         hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t) ⊓ SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V u)).dim)) := by
      rw [← hsum_sub smN ha1 ha2, ← hsum_sub smN ha3 ha4, ← hsum_sub smN (approx_sub ha1 ha2) (approx_sub ha3 ha4)]
      refine congrArg (hsum (I := HFin n)) (funext fun i => ?_)
      dsimp only [Gf]; rw [hzt i, hzu i]
    have he2 : hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (X.cut t) ⊓ SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V u)).dim) =
        (X.cut t ⊓ R12EngineLift.Flag.zeroCut V u).dim := by
      rw [← s.dim_down mn (X.cut t ⊓ R12EngineLift.Flag.zeroCut V u)]
      refine congrArg (hsum (I := HFin n)) (funext fun i => ?_)
      rw [hzu i, down_zero_inf]
    have he3 : hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t) ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim) =
        (R12EngineLift.Flag.zeroCut V t ⊓ Y.cut u).dim := by
      rw [← s.dim_down mn (R12EngineLift.Flag.zeroCut V t ⊓ Y.cut u)]
      refine congrArg (hsum (I := HFin n)) (funext fun i => ?_)
      rw [hzt i, zero_down_inf]
    have he4 : hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t) ⊓ SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V u)).dim) =
        (R12EngineLift.Flag.zeroCut V t ⊓ R12EngineLift.Flag.zeroCut V u).dim := by
      rw [← s.dim_down mn (R12EngineLift.Flag.zeroCut V t ⊓ R12EngineLift.Flag.zeroCut V u)]
      refine congrArg (hsum (I := HFin n)) (funext fun i => ?_)
      rw [hzt i, hzu i, zero_zero_inf]
    have hge1 : (X.cut t ⊓ Y.cut u).dim ≤ hsum (I := HFin n) (fun i => (SectorOps.down (s.slice i) (X.cut t) ⊓ SectorOps.down (s.slice i) (Y.cut u)).dim) := by
      rw [← s.dim_down mn (X.cut t ⊓ Y.cut u)]
      have hd_app : ∃ v, Approx (I := HFin n) (fun i => (SectorOps.down (s.slice i) (X.cut t ⊓ Y.cut u)).dim) v := by
        obtain ⟨v, hv⟩ := s.approx_slice_dim_inf (small_testable smN) (internalId (HFin n))
          (legalFam_const_sub (X.cut t ⊓ Y.cut u)) (legalFam_const_sub (X.cut t ⊓ Y.cut u))
        exact ⟨v, fun i => by have h := hv i; dsimp only at h ⊢; rwa [inf_idem] at h⟩
      exact hsum_le smN hd_app ha1 fun i =>
        sub_dim_mono (le_inf (SectorOps.down_mono _ inf_le_left) (SectorOps.down_mono _ inf_le_right))
    rw [hsum_split, he2, he3, he4]; dsimp only [Ff]; linarith only [hge1]
  -- Fubini on outer integral (`hsum` vs `Mesh.integral` over `t`)!
  have houter_eq : hsum (I := HFin n) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut) =
      Mesh.integral (fun t => hsum (I := HFin n) (fun i => Mesh.integral (fun u => Gf i t u))) := by
    have hrew : (fun i : HFin n => R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut) =
        fun i => Mesh.integral (fun t => Mesh.integral (fun u => Gf i t u)) := funext hPairG
    rw [hrew]
    exact mesh_integral_hsum smN mb hIn_supp uG_out huG_out
  -- For any `t`, Fubini on inner integral (`hsum` vs `Mesh.integral` over `u`)!
  have hinner_eq (t : Hy ℝ) : hsum (I := HFin n) (fun i => Mesh.integral (fun u => Gf i t u)) =
      Mesh.integral (fun u => hsum (I := HFin n) (fun i => Gf i t u)) := by
    have hG_t : ∃ u0 : Arr (ProdObj (HFin n) T) (fixed ℝ), Approx (fun q => Gf (left q) t (Mesh.tick (ZSeg.val (right q)))) u0 := by
      have ha1 := s.approx_slice_dim_inf tJ1 in_left (legalFam_const_sub (X.cut t)) (hFlagLeg Y in_right)
      have ha2 := s.approx_slice_dim_inf tJ1 in_left (legalFam_const_sub (X.cut t)) (hZLeg in_right)
      have ha3 := s.approx_slice_dim_inf tJ1 in_left (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (hFlagLeg Y in_right)
      have ha4 := s.approx_slice_dim_inf tJ1 in_left (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (hZLeg in_right)
      obtain ⟨u0, hu0⟩ := approx_sub (approx_sub ha1 ha2) (approx_sub ha3 ha4)
      refine ⟨u0, fun q => ?_⟩
      have hq := hu0 q; dsimp only at hq ⊢; dsimp only [Gf]
      have hzt : SectorOps.down (s.slice (left q)) (R12EngineLift.Flag.zeroCut V t) = R12EngineLift.Flag.zeroCut (s.slice (left q)).obj t := by
        unfold R12EngineLift.Flag.zeroCut; split
        · exact sec_down_top' _
        · exact sec_down_bot' _
      have hzu : SectorOps.down (s.slice (left q)) (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (right q)))) =
          R12EngineLift.Flag.zeroCut (s.slice (left q)).obj (Mesh.tick (ZSeg.val (right q))) := by
        unfold R12EngineLift.Flag.zeroCut; split
        · exact sec_down_top' _
        · exact sec_down_bot' _
      rwa [hzt, hzu] at hq
    obtain ⟨uGt, huGt⟩ := mesh_lift_param (f := fun i u => Gf i t u) (small_testable smN) mb hnn hG_t
    exact mesh_integral_hsum smN mb (fun i => hGf_supp_u i t) uGt huGt
  -- Represent `fun t => hsum (fun i => Mesh.integral (fun u => Gf i t u))` and `fun t => Mesh.integral (fun u => Ff t u)` on `(-b, b]`!
  have hrep_out_F : ∃ v : Arr (fixed ℝ) (fixed ℝ), Mesh.Represents b (fun t => Mesh.integral (fun u => Ff t u)) v := by
    obtain ⟨v, hv⟩ := internalComp ⟨uF_out, rfl⟩ (zip_internal (internalConst (fixed ℝ) solo) (internalId (fixed ℝ)))
    exact ⟨v, fun k h1 h2 => by rw [← congrFun hv (Mesh.tick k)]; exact huF_out solo k h1 h2⟩
  have hrep_out_G : ∃ v : Arr (fixed ℝ) (fixed ℝ), Mesh.Represents b (fun t => hsum (I := HFin n) (fun i => Mesh.integral (fun u => Gf i t u))) v := by
    obtain ⟨wS, hwS⟩ := approx_hsum smN (f := fun p : ProdObj T (HFin n) => Mesh.integral (fun u => Gf (right p) (Mesh.tick (ZSeg.val (left p))) u)) (by
      obtain ⟨w, hw⟩ := internalComp ⟨wG_in, rfl⟩ (zip_internal in_right in_left)
      exact ⟨w, fun p => by
        have hp := hwG_in (zip (right p) (left p)); dsimp only at hp ⊢
        rw [← congrFun hw p]; rwa [left_zip, right_zip] at hp⟩)
    obtain ⟨v0, hv0⟩ := mesh_lift_param (I := Solo) (f := fun _ t => hsum (I := HFin n) (fun i => Mesh.integral (fun u => Gf i t u)))
      (small_testable (solo_small G)) mb hnn (by
      obtain ⟨w, hw⟩ := internalComp ⟨wS, rfl⟩ (in_right (I := Solo) (J := T))
      exact ⟨w, fun p => by
        rw [← congrFun hw p]; have hp := hwS (right p); dsimp only at hp ⊢
        have heq : (fun i => Mesh.integral (fun u => Gf (right (zip (right p) i)) (Mesh.tick (ZSeg.val (left (zip (right p) i)))) u)) =
            (fun i => Mesh.integral (fun u => Gf i (Mesh.tick (ZSeg.val (right p))) u)) :=
          funext fun i => by rw [left_zip, right_zip]
        rwa [heq] at hp⟩)
    obtain ⟨v, hv⟩ := internalComp ⟨v0, rfl⟩ (zip_internal (internalConst (fixed ℝ) solo) (internalId (fixed ℝ)))
    exact ⟨v, fun k h1 h2 => by rw [← congrFun hv (Mesh.tick k)]; exact hv0 solo k h1 h2⟩
  have hsupp_out_G : Mesh.Supported (fun t => hsum (I := HFin n) (fun i => Mesh.integral (fun u => Gf i t u))) b :=
    ⟨mb, fun t ht => by
      dsimp only
      have h0 : (fun i : HFin n => Mesh.integral (fun u => Gf i t u)) = fun _ => 0 := funext fun i => (hIn_supp i).2 t ht
      rw [h0, hsum_zero smN]⟩
  refine ⟨b, mb, hnn, ?_, hpt_le, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hwG_outer
    exact ⟨w, fun i => by dsimp only; rw [hPairG i]; exact hw i⟩
  · rw [hPairF, houter_eq]
    obtain ⟨vF, hvF⟩ := hrep_out_F
    obtain ⟨vG, hvG⟩ := hrep_out_G
    refine mesh_integral_le hFIn_supp hsupp_out_G hvF hvG fun t => ?_
    rw [hinner_eq t]
    have hF_t : ∃ v : Arr (fixed ℝ) (fixed ℝ), Mesh.Represents b (fun u => Ff t u) v := by
      have h1 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (X.cut t)) (hFlagLeg Y (internalId T)))
      have h2 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (X.cut t)) (hZLeg (internalId T)))
      have h3 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (hFlagLeg Y (internalId T)))
      have h4 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (hZLeg (internalId T)))
      obtain ⟨u0, hu0⟩ := approx_sub (approx_sub h1 h2) (approx_sub h3 h4)
      obtain ⟨v0, hv0⟩ := mesh_lift_param (I := Solo) (f := fun _ u => Ff t u)
        (small_testable (solo_small G)) mb hnn (by
        obtain ⟨w, hw⟩ := internalComp ⟨u0, rfl⟩ (in_right (I := Solo) (J := T))
        exact ⟨w, fun p => by rw [← congrFun hw p]; exact hu0 (right p)⟩)
      obtain ⟨v, hv⟩ := internalComp ⟨v0, rfl⟩ (zip_internal (internalConst (fixed ℝ) solo) (internalId (fixed ℝ)))
      exact ⟨v, fun k h1 h2 => by rw [← congrFun hv (Mesh.tick k)]; exact hv0 solo k h1 h2⟩
    have hG_t_sum : ∃ v : Arr (fixed ℝ) (fixed ℝ), Mesh.Represents b (fun u => hsum (I := HFin n) (fun i => Gf i t u)) v := by
      have hG_t : ∃ u0 : Arr (ProdObj T (HFin n)) (fixed ℝ), Approx (fun q => Gf (right q) t (Mesh.tick (ZSeg.val (left q)))) u0 := by
        let tJT := testable_prod tT (small_testable smN)
        have ha1 := s.approx_slice_dim_inf tJT in_right (legalFam_const_sub (X.cut t)) (hFlagLeg Y in_left)
        have ha2 := s.approx_slice_dim_inf tJT in_right (legalFam_const_sub (X.cut t)) (hZLeg in_left)
        have ha3 := s.approx_slice_dim_inf tJT in_right (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (hFlagLeg Y in_left)
        have ha4 := s.approx_slice_dim_inf tJT in_right (legalFam_const_sub (R12EngineLift.Flag.zeroCut V t)) (hZLeg in_left)
        obtain ⟨u0, hu0⟩ := approx_sub (approx_sub ha1 ha2) (approx_sub ha3 ha4)
        refine ⟨u0, fun q => ?_⟩
        have hq := hu0 q; dsimp only at hq ⊢; dsimp only [Gf]
        have hzt : SectorOps.down (s.slice (right q)) (R12EngineLift.Flag.zeroCut V t) = R12EngineLift.Flag.zeroCut (s.slice (right q)).obj t := by
          unfold R12EngineLift.Flag.zeroCut; split
          · exact sec_down_top' _
          · exact sec_down_bot' _
        have hzu : SectorOps.down (s.slice (right q)) (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (left q)))) =
            R12EngineLift.Flag.zeroCut (s.slice (right q)).obj (Mesh.tick (ZSeg.val (left q))) := by
          unfold R12EngineLift.Flag.zeroCut; split
          · exact sec_down_top' _
          · exact sec_down_bot' _
        rwa [hzt, hzu] at hq
      obtain ⟨wS, hwS⟩ := approx_hsum smN (f := fun p : ProdObj T (HFin n) => Gf (right p) t (Mesh.tick (ZSeg.val (left p)))) hG_t
      obtain ⟨v0, hv0⟩ := mesh_lift_param (I := Solo) (f := fun _ u => hsum (I := HFin n) (fun i => Gf i t u))
        (small_testable (solo_small G)) mb hnn (by
        obtain ⟨w, hw⟩ := internalComp ⟨wS, rfl⟩ (in_right (I := Solo) (J := T))
        exact ⟨w, fun p => by
          rw [← congrFun hw p]; have hp := hwS (right p); dsimp only at hp ⊢
          have heq : (fun i => Gf (right (zip (right p) i)) t (Mesh.tick (ZSeg.val (left (zip (right p) i))))) =
              (fun i => Gf i t (Mesh.tick (ZSeg.val (right p)))) := funext fun i => by rw [left_zip, right_zip]
          rwa [heq] at hp⟩)
      obtain ⟨v, hv⟩ := internalComp ⟨v0, rfl⟩ (zip_internal (internalConst (fixed ℝ) solo) (internalId (fixed ℝ)))
      exact ⟨v, fun k h1 h2 => by rw [← congrFun hv (Mesh.tick k)]; exact hv0 solo k h1 h2⟩
    have hG_supp_sum : Mesh.Supported (fun u => hsum (I := HFin n) (fun i => Gf i t u)) b :=
      ⟨mb, fun u hu => by
        dsimp only
        have h0 : (fun i : HFin n => Gf i t u) = fun _ => 0 := funext fun i => (hGf_supp_u i t).2 u hu
        rw [h0, hsum_zero smN]⟩
    obtain ⟨vFt, hvFt⟩ := hF_t
    obtain ⟨vGt, hvGt⟩ := hG_t_sum
    exact mesh_integral_le (hFf_supp_u t) hG_supp_sum hvFt hvGt (hpt_le t)
  · intro hXY; subst hXY
    rw [hPairF, houter_eq]
    refine congrArg Mesh.integral (funext fun t => ?_)
    rw [hinner_eq t]
    refine congrArg Mesh.integral (funext fun u => ?_)
    have heq_cut (W : C.Obj) (Z : Flag W) : Z.cut t ⊓ Z.cut u = Z.cut (max t u) := by
      rcases le_total t u with h | h
      · rw [max_eq_right h]; exact inf_eq_right.mpr (Z.antitone h)
      · rw [max_eq_left h]; exact inf_eq_left.mpr (Z.antitone h)
    have h1 : ∀ i : HFin n, Gf i t u =
        ((SectorOps.down (s.slice i) (X.cut (max t u))).dim - (SectorOps.down (s.slice i) (X.cut t ⊓ R12EngineLift.Flag.zeroCut V u)).dim) -
        ((SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t ⊓ X.cut u)).dim -
         (SectorOps.down (s.slice i) (R12EngineLift.Flag.zeroCut V t ⊓ R12EngineLift.Flag.zeroCut V u)).dim) := fun i => by
      dsimp only [Gf]
      have hsec := heq_cut (s.slice i).obj (sectorSee (s.slice i) X)
      change (SectorOps.down (s.slice i) (X.cut t) ⊓ SectorOps.down (s.slice i) (X.cut u)) =
        SectorOps.down (s.slice i) (X.cut (max t u)) at hsec
      rw [hsec, down_zero_inf, zero_down_inf, zero_zero_inf]
    simp_rw [h1]
    have hd_app (A : V.Sub) : ∃ v, Approx (I := HFin n) (fun i => (SectorOps.down (s.slice i) A).dim) v := by
      obtain ⟨v, hv⟩ := s.approx_slice_dim_inf (small_testable smN) (internalId (HFin n))
        (legalFam_const_sub A) (legalFam_const_sub A)
      exact ⟨v, fun i => by have h := hv i; dsimp only at h ⊢; rwa [inf_idem] at h⟩
    rw [hsum_sub smN (approx_sub (hd_app _) (hd_app _)) (approx_sub (hd_app _) (hd_app _)),
      hsum_sub smN (hd_app _) (hd_app _), hsum_sub smN (hd_app _) (hd_app _),
      s.dim_down mn, s.dim_down mn, s.dim_down mn, s.dim_down mn, ← heq_cut V X]

theorem approx_slice_pair (mn : G.Mod (hnatToReal n)) (X Y : Flag V) :
    ∃ w : Arr (HFin n) (fixed ℝ),
      Approx (fun i => R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut) w := by
  obtain ⟨_, _, _, h, _, _, _⟩ := s.slices_pair_prep mn X Y
  exact h

theorem approx_slice_d_sq (mn : G.Mod (hnatToReal n)) (X Y : Flag V) :
    ∃ w : Arr (HFin n) (fixed ℝ),
      Approx (fun i => (sectorSee (s.slice i) X).d (sectorSee (s.slice i) Y) ^ 2) w := by
  obtain ⟨u, hu⟩ := approx_sub (approx_add (s.approx_slice_pair mn X X) (s.approx_slice_pair mn Y Y))
    (approx_mul 2 (s.approx_slice_pair mn X Y))
  exact ⟨u, fun i => by dsimp only; rw [flag_d_sq_pair]; exact hu i⟩

theorem norm_sq (mn : G.Mod (hnatToReal n)) (X : Flag V) :
    hsum (I := HFin n) (fun i => flagNormSq (sectorSee (s.slice i) X)) = flagNormSq X := by
  obtain ⟨_, _, _, _, _, _, h⟩ := s.slices_pair_prep mn X X
  exact h rfl

theorem pair_ge (mn : G.Mod (hnatToReal n)) (X Y : Flag V) :
    R12EngineLift.Flag.pairCuts X.cut Y.cut ≤
      hsum (I := HFin n) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut) := by
  obtain ⟨_, _, _, _, _, h, _⟩ := s.slices_pair_prep mn X Y
  exact h

theorem d_sq (mn : G.Mod (hnatToReal n)) (X Y : Flag V) :
    hsum (I := HFin n) (fun i => (sectorSee (s.slice i) X).d (sectorSee (s.slice i) Y) ^ 2) ≤ X.d Y ^ 2 := by
  have smN : G.Small (HFin n) := small_hFin mn
  have heq : (fun i : HFin n => (sectorSee (s.slice i) X).d (sectorSee (s.slice i) Y) ^ 2) =
      fun i => (R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) X).cut +
        R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) Y).cut (sectorSee (s.slice i) Y).cut) -
        2 * R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) Y).cut :=
    funext fun i => flag_d_sq_pair _ _
  rw [heq, hsum_sub smN (approx_add (s.approx_slice_pair mn X X) (s.approx_slice_pair mn Y Y))
      (approx_mul 2 (s.approx_slice_pair mn X Y)),
    hsum_add smN (s.approx_slice_pair mn X X) (s.approx_slice_pair mn Y Y),
    hsum_mul_left smN 2 (s.approx_slice_pair mn X Y)]
  have h1 := s.norm_sq mn X
  have h2 := s.norm_sq mn Y
  unfold flagNormSq at h1 h2
  rw [h1, h2, flag_d_sq_pair X Y]
  linarith only [s.pair_ge mn X Y]

set_option maxHeartbeats 1200000 in
/-- Monotonicity of `d(B, A)^2` in `B` when `A ≤ B ≤ C`: proved directly via the double mesh integral
    with zero 3-flag apartment needed. -/
theorem flag_d_sq_mono_of_le {W : C.Obj} {A B C' : Flag W}
    (hAB : ∀ t, A.cut t ≤ B.cut t) (hBC : ∀ t, B.cut t ≤ C'.cut t) :
    B.d A ^ 2 ≤ C'.d A ^ 2 := by
  obtain ⟨g1, hga, hgb⟩ := flag_common_grain A B
  obtain ⟨g2, hgb', hgc⟩ := flag_common_grain B C'
  let g := grainUnion g1 g2
  have hgA : Grained A.cut g := grained_mono hga (by
    obtain ⟨g0, _, _⟩ := flag_common_grain A B
    intro x hx
    unfold g grainUnion; dsimp only
    let t1 := exists_pay ((tok_payload g1.points).trans (finsetTok (fixedTok ℝ Stage.first)))
    let t2 := exists_pay ((tok_payload g2.points).trans (finsetTok (fixedTok ℝ t1.choose.stage)))
    let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ t2.choose.stage))
      (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k)
    have hpts : payload pts = pay t2.choose.stage
        (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k) := payPack _ _
    obtain ⟨q, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t2.choose.stage))
    have hm := (memPay (x := (x : fixed ℝ)) hxp.symm
      (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) q)).mp hx
    exact (memPay (x := (x : fixed ℝ)) hxp.symm (payAt hpts q)).mpr
      (hm.mono fun _ h => Finset.mem_union_left _ h))
  have hgB : Grained B.cut g := grained_mono hgb (by
    intro x hx
    unfold g grainUnion; dsimp only
    let t1 := exists_pay ((tok_payload g1.points).trans (finsetTok (fixedTok ℝ Stage.first)))
    let t2 := exists_pay ((tok_payload g2.points).trans (finsetTok (fixedTok ℝ t1.choose.stage)))
    let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ t2.choose.stage))
      (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k)
    have hpts : payload pts = pay t2.choose.stage
        (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k) := payPack _ _
    obtain ⟨q, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t2.choose.stage))
    have hm := (memPay (x := (x : fixed ℝ)) hxp.symm
      (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) q)).mp hx
    exact (memPay (x := (x : fixed ℝ)) hxp.symm (payAt hpts q)).mpr
      (hm.mono fun _ h => Finset.mem_union_left _ h))
  have hgC : Grained C'.cut g := grained_mono hgc (by
    intro x hx
    unfold g grainUnion; dsimp only
    let t1 := exists_pay ((tok_payload g1.points).trans (finsetTok (fixedTok ℝ Stage.first)))
    let t2 := exists_pay ((tok_payload g2.points).trans (finsetTok (fixedTok ℝ t1.choose.stage)))
    let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ t2.choose.stage))
      (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k)
    have hpts : payload pts = pay t2.choose.stage
        (fun k => t1.choose_spec.choose (t2.choose k) ∪ t2.choose_spec.choose k) := payPack _ _
    obtain ⟨q, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t2.choose.stage))
    have hm := (memPay (x := (x : fixed ℝ)) hxp.symm
      (payAt t2.choose_spec.choose_spec.symm q)).mp hx
    exact (memPay (x := (x : fixed ℝ)) hxp.symm (payAt hpts q)).mpr
      (hm.mono fun _ h => Finset.mem_union_right _ h))
  obtain ⟨b, mb, hnn, hcut_eq'⟩ := grain_bound_exists_G (C := C) g
  have hcut_eq (Z : Flag W) (hz : Grained Z.cut g) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) :
      Z.cut t = R12EngineLift.Flag.zeroCut W t := hcut_eq' W Z hz t ht
  let atick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh)
  let btick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)
  let T : Obj.{0} := ZSeg atick btick
  have tT : Testable T := testable_zseg_ticks mb hnn
  have htick_int := zseg_tick_internal_G atick btick
  have hFL {I : Obj.{0}} (Z : Flag W) {f : I → T} (hf : IsInternal (A := I) (B := T) f) :
      LegalFam (fun i : I => (Z.cut (Mesh.tick (ZSeg.val (f i)))).zone) := fun Q u => by
    obtain ⟨w, hw⟩ := internalComp htick_int (internalComp hf ⟨u, rfl⟩)
    have heq : (fun q => Law.code (Z.cut (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
        fun q => Law.code (Z.cut (ieval w q)).zone :=
      funext fun q => by rw [← congrFun hw q]
    rw [heq]; exact ErXtrClean.legal_iff.mp Z.legal Q w
  have hPairFormula (X Y : Flag W) (hx : Grained X.cut g) (hy : Grained Y.cut g) :
      X.d Y ^ 2 = Mesh.integral (fun t => Mesh.integral (fun u =>
        (X.cut t ⊓ X.cut u).dim + (Y.cut t ⊓ Y.cut u).dim - (X.cut t ⊓ Y.cut u).dim - (Y.cut t ⊓ X.cut u).dim)) ∧
      Mesh.Supported (fun t => Mesh.integral (fun u =>
        (X.cut t ⊓ X.cut u).dim + (Y.cut t ⊓ Y.cut u).dim - (X.cut t ⊓ Y.cut u).dim - (Y.cut t ⊓ X.cut u).dim)) b ∧
      (∃ v, Mesh.Represents b (fun t => Mesh.integral (fun u =>
        (X.cut t ⊓ X.cut u).dim + (Y.cut t ⊓ Y.cut u).dim - (X.cut t ⊓ Y.cut u).dim - (Y.cut t ⊓ X.cut u).dim)) v) := by
    let P2 (P Q : Flag W) (t u : Hy ℝ) : G.R :=
      ((P.cut t ⊓ Q.cut u).dim - (P.cut t ⊓ R12EngineLift.Flag.zeroCut W u).dim) -
      ((R12EngineLift.Flag.zeroCut W t ⊓ Q.cut u).dim - (R12EngineLift.Flag.zeroCut W t ⊓ R12EngineLift.Flag.zeroCut W u).dim)
    have hP_sr (P Q : Flag W) (hp : Grained P.cut g) (hq : Grained Q.cut g) :
        R12EngineLift.Flag.pairCuts P.cut Q.cut = Mesh.integral (fun t => Mesh.integral (fun u => P2 P Q t u)) ∧
        Mesh.Supported (fun t => Mesh.integral (fun u => P2 P Q t u)) b ∧
        (∃ v, Mesh.Represents b (fun t => Mesh.integral (fun u => P2 P Q t u)) v) ∧
        (∀ t, Mesh.Supported (fun u => P2 P Q t u) b ∧ ∃ v, Mesh.Represents b (fun u => P2 P Q t u) v) := by
      have hsu (t : Hy ℝ) : Mesh.Supported (fun u => P2 P Q t u) b :=
        ⟨mb, fun u hu => by dsimp only [P2]; rw [hcut_eq Q hq u hu, sub_self, sub_self, sub_zero]⟩
      have hst : Mesh.Supported (fun t => Mesh.integral (fun u => P2 P Q t u)) b :=
        ⟨mb, fun t ht => by
          dsimp only
          have h0 : (fun u => P2 P Q t u) = fun _ => 0 := funext fun u => by dsimp only [P2]; rw [hcut_eq P hp t ht, sub_self]
          rw [h0, mesh_integral_zero G]⟩
      let TT := ProdObj T T
      have tTT : Testable TT := testable_prod tT tT
      have happ2 : ∃ u0 : Arr TT (fixed ℝ), Approx (fun p => P2 P Q (Mesh.tick (ZSeg.val (left p))) (Mesh.tick (ZSeg.val (right p)))) u0 := by
        have h1 := legalSubVal_dim tTT (legalFam_inf_sub (hFL P in_left) (hFL Q in_right))
        have h2 := legalSubVal_dim tTT (legalFam_inf_sub (hFL P in_left) (hFL (flagZero W) in_right))
        have h3 := legalSubVal_dim tTT (legalFam_inf_sub (hFL (flagZero W) in_left) (hFL Q in_right))
        have h4 := legalSubVal_dim tTT (legalFam_inf_sub (hFL (flagZero W) in_left) (hFL (flagZero W) in_right))
        exact approx_sub (approx_sub h1 h2) (approx_sub h3 h4)
      obtain ⟨u_in, hu_in⟩ := mesh_lift_param (f := fun t u => P2 P Q (Mesh.tick (ZSeg.val t)) u)
        tT mb hnn happ2
      obtain ⟨w_in, hw_in⟩ := mesh_param_approx (I := T) (f := fun t u => P2 P Q (Mesh.tick (ZSeg.val t)) u)
        (fun t => hsu (Mesh.tick (ZSeg.val t))) u_in hu_in
      obtain ⟨u_out, hu_out⟩ := mesh_lift_param (I := Solo) (f := fun _ t => Mesh.integral (fun u => P2 P Q t u))
        (small_testable (solo_small G)) mb hnn (by
        obtain ⟨w, hw⟩ := internalComp ⟨w_in, rfl⟩ (in_right (I := Solo) (J := T))
        exact ⟨w, fun p => by rw [← congrFun hw p]; exact hw_in (right p)⟩)
      obtain ⟨v_out, hv_out⟩ := internalComp ⟨u_out, rfl⟩ (zip_internal (internalConst (fixed ℝ) solo) (internalId (fixed ℝ)))
      refine ⟨?_, hst, ⟨v_out, fun k h1 h2 => by rw [← congrFun hv_out (Mesh.tick k)]; exact hu_out solo k h1 h2⟩, fun t => ⟨hsu t, ?_⟩⟩
      · unfold R12EngineLift.Flag.pairCuts R12EngineLift.Flag.liftCuts
        exact congrArg Mesh.integral (funext fun t => pair_integrand_eq W P Q t)
      · have h1 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (P.cut t)) (hFL Q (internalId T)))
        have h2 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (P.cut t)) (hFL (flagZero W) (internalId T)))
        have h3 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (R12EngineLift.Flag.zeroCut W t)) (hFL Q (internalId T)))
        have h4 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (R12EngineLift.Flag.zeroCut W t)) (hFL (flagZero W) (internalId T)))
        obtain ⟨u0, hu0⟩ := approx_sub (approx_sub h1 h2) (approx_sub h3 h4)
        obtain ⟨v0, hv0⟩ := mesh_lift_param (I := Solo) (f := fun _ u => P2 P Q t u)
          (small_testable (solo_small G)) mb hnn (by
          obtain ⟨w, hw⟩ := internalComp ⟨u0, rfl⟩ (in_right (I := Solo) (J := T))
          exact ⟨w, fun p => by rw [← congrFun hw p]; exact hu0 (right p)⟩)
        obtain ⟨v, hv⟩ := internalComp ⟨v0, rfl⟩ (zip_internal (internalConst (fixed ℝ) solo) (internalId (fixed ℝ)))
        exact ⟨v, fun k h1 h2 => by rw [← congrFun hv (Mesh.tick k)]; exact hv0 solo k h1 h2⟩
    have hXX := hP_sr X X hx hx
    have hYY := hP_sr Y Y hy hy
    have hXY := hP_sr X Y hx hy
    have hYX := hP_sr Y X hy hx
    obtain ⟨vXX, hvXX⟩ := hXX.2.2.1; obtain ⟨vYY, hvYY⟩ := hYY.2.2.1
    obtain ⟨vXY, hvXY⟩ := hXY.2.2.1; obtain ⟨vYX, hvYX⟩ := hYX.2.2.1
    have hadd_s {f1 f2 : Hy ℝ → G.R} (s1 : Mesh.Supported f1 b) (s2 : Mesh.Supported f2 b) :
        Mesh.Supported (fun t => f1 t + f2 t) b := ⟨s1.1, fun t ht => by dsimp only; rw [s1.2 t ht, s2.2 t ht, zero_add]⟩
    have hadd_r {f1 f2 : Hy ℝ → G.R} {u1 u2 : Arr (fixed ℝ) (fixed ℝ)} (r1 : Mesh.Represents b f1 u1) (r2 : Mesh.Represents b f2 u2) :
        ∃ w, Mesh.Represents b (fun t => f1 t + f2 t) w := by
      obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨u1, rfl⟩ ⟨u2, rfl⟩
      refine ⟨w, fun i h1 h2 => ?_⟩
      change G.Tiny (ieval w (Mesh.tick i) - ((f1 (Mesh.tick i)).val + (f2 (Mesh.tick i)).val))
      rw [← congrFun hw (Mesh.tick i)]
      change G.Tiny ((ieval u1 (Mesh.tick i) : Hy ℝ) + ieval u2 (Mesh.tick i) - ((f1 (Mesh.tick i)).val + (f2 (Mesh.tick i)).val))
      rw [show (ieval u1 (Mesh.tick i) : Hy ℝ) + ieval u2 (Mesh.tick i) - ((f1 (Mesh.tick i)).val + (f2 (Mesh.tick i)).val) =
        (ieval u1 (Mesh.tick i) - (f1 (Mesh.tick i)).val) + (ieval u2 (Mesh.tick i) - (f2 (Mesh.tick i)).val) by ring]
      exact tiny_add (r1 i h1 h2) (r2 i h1 h2)
    obtain ⟨v1, hv1⟩ := hadd_r hvXX hvYY
    obtain ⟨v2, hv2⟩ := mesh_represents_subG hv1 hvXY
    obtain ⟨v3, hv3⟩ := mesh_represents_subG hv2 hvYX
    have hinner (t : Hy ℝ) :
        Mesh.integral (fun u => P2 X X t u) + Mesh.integral (fun u => P2 Y Y t u) -
          Mesh.integral (fun u => P2 X Y t u) - Mesh.integral (fun u => P2 Y X t u) =
        Mesh.integral (fun u => (X.cut t ⊓ X.cut u).dim + (Y.cut t ⊓ Y.cut u).dim - (X.cut t ⊓ Y.cut u).dim - (Y.cut t ⊓ X.cut u).dim) := by
      obtain ⟨u1, hu1⟩ := (hXX.2.2.2 t).2; obtain ⟨u2, hu2⟩ := (hYY.2.2.2 t).2
      obtain ⟨u3, hu3⟩ := (hXY.2.2.2 t).2; obtain ⟨u4, hu4⟩ := (hYX.2.2.2 t).2
      obtain ⟨w1, hw1⟩ := hadd_r hu1 hu2; obtain ⟨w2, hw2⟩ := mesh_represents_subG hw1 hu3
      rw [← mesh_integral_add (hXX.2.2.2 t).1 (hYY.2.2.2 t).1 hu1 hu2,
        ← mesh_integral_sub (hadd_s (hXX.2.2.2 t).1 (hYY.2.2.2 t).1) (hXY.2.2.2 t).1 hw1 hu3,
        ← mesh_integral_sub (mesh_supported_subG (hadd_s (hXX.2.2.2 t).1 (hYY.2.2.2 t).1) (hXY.2.2.2 t).1) (hYX.2.2.2 t).1 hw2 hu4]
      refine congrArg Mesh.integral (funext fun u => ?_); dsimp only [P2]; ring
    have hcomb_eq : (fun t => Mesh.integral (fun u => P2 X X t u) + Mesh.integral (fun u => P2 Y Y t u) -
          Mesh.integral (fun u => P2 X Y t u) - Mesh.integral (fun u => P2 Y X t u)) =
        fun t => Mesh.integral (fun u => (X.cut t ⊓ X.cut u).dim + (Y.cut t ⊓ Y.cut u).dim - (X.cut t ⊓ Y.cut u).dim - (Y.cut t ⊓ X.cut u).dim) :=
      funext hinner
    have hd_eq : X.d Y ^ 2 = R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut -
        R12EngineLift.Flag.pairCuts X.cut Y.cut - R12EngineLift.Flag.pairCuts Y.cut X.cut := by
      rw [flag_d_sq_pair, flag_pair_comm Y X]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hd_eq, hXX.1, hYY.1, hXY.1, hYX.1, ← mesh_integral_add hXX.2.1 hYY.2.1 hvXX hvYY,
        ← mesh_integral_sub (hadd_s hXX.2.1 hYY.2.1) hXY.2.1 hv1 hvXY,
        ← mesh_integral_sub (mesh_supported_subG (hadd_s hXX.2.1 hYY.2.1) hXY.2.1) hYX.2.1 hv2 hvYX, hcomb_eq]
    · rw [← hcomb_eq]; exact mesh_supported_subG (mesh_supported_subG (hadd_s hXX.2.1 hYY.2.1) hXY.2.1) hYX.2.1
    · exact ⟨v3, by rw [← hcomb_eq]; exact hv3⟩
  have hBA := hPairFormula B A hgB hgA
  have hCA := hPairFormula C' A hgC hgA
  rw [hBA.1, hCA.1]
  obtain ⟨vBA, hvBA⟩ := hBA.2.2; obtain ⟨vCA, hvCA⟩ := hCA.2.2
  refine mesh_integral_le hBA.2.1 hCA.2.1 hvBA hvCA fun t => ?_
  have hsupp_in (X : Flag W) (hx : Grained X.cut g) :
      Mesh.Supported (fun u => (X.cut t ⊓ X.cut u).dim + (A.cut t ⊓ A.cut u).dim - (X.cut t ⊓ A.cut u).dim - (A.cut t ⊓ X.cut u).dim) b :=
    ⟨mb, fun u hu => by dsimp only; rw [hcut_eq X hx u hu, hcut_eq A hgA u hu]; ring⟩
  have hrep_in (X : Flag W) :
      ∃ v, Mesh.Represents b (fun u => (X.cut t ⊓ X.cut u).dim + (A.cut t ⊓ A.cut u).dim - (X.cut t ⊓ A.cut u).dim - (A.cut t ⊓ X.cut u).dim) v := by
    have h1 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (X.cut t)) (hFL X (internalId T)))
    have h2 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (A.cut t)) (hFL A (internalId T)))
    have h3 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (X.cut t)) (hFL A (internalId T)))
    have h4 := legalSubVal_dim tT (legalFam_inf_sub (legalFam_const_sub (A.cut t)) (hFL X (internalId T)))
    obtain ⟨u0, hu0⟩ := approx_sub (approx_sub (approx_add h1 h2) h3) h4
    obtain ⟨v0, hv0⟩ := mesh_lift_param (I := Solo)
      (f := fun _ u => (X.cut t ⊓ X.cut u).dim + (A.cut t ⊓ A.cut u).dim - (X.cut t ⊓ A.cut u).dim - (A.cut t ⊓ X.cut u).dim)
      (small_testable (solo_small G)) mb hnn (by
      obtain ⟨w, hw⟩ := internalComp ⟨u0, rfl⟩ (in_right (I := Solo) (J := T))
      exact ⟨w, fun p => by rw [← congrFun hw p]; exact hu0 (right p)⟩)
    obtain ⟨v, hv⟩ := internalComp ⟨v0, rfl⟩ (zip_internal (internalConst (fixed ℝ) solo) (internalId (fixed ℝ)))
    exact ⟨v, fun k h1 h2 => by rw [← congrFun hv (Mesh.tick k)]; exact hv0 solo k h1 h2⟩
  obtain ⟨vB, hvB⟩ := hrep_in B; obtain ⟨vC, hvC⟩ := hrep_in C'
  refine mesh_integral_le (hsupp_in B hgB) (hsupp_in C' hgC) hvB hvC fun u => ?_
  have hAC (x : Hy ℝ) : A.cut x ≤ C'.cut x := (hAB x).trans (hBC x)
  rcases le_total t u with htu | hut
  · have hBt : B.cut t ⊓ B.cut u = B.cut u := inf_eq_right.mpr (B.antitone htu)
    have hCt : C'.cut t ⊓ C'.cut u = C'.cut u := inf_eq_right.mpr (C'.antitone htu)
    have hAt : A.cut t ⊓ A.cut u = A.cut u := inf_eq_right.mpr (A.antitone htu)
    have hBAu : B.cut t ⊓ A.cut u = A.cut u := inf_eq_right.mpr ((A.antitone htu).trans (hAB t))
    have hCAu : C'.cut t ⊓ A.cut u = A.cut u := inf_eq_right.mpr ((A.antitone htu).trans (hAC t))
    rw [hBt, hCt, hAt, hBAu, hCAu]
    have hmB := sub_dim_inf_add_sup (A.cut t) (B.cut u)
    have hmC := sub_dim_inf_add_sup (A.cut t) (C'.cut u)
    have hsup := sub_dim_mono (sup_le_sup_left (hBC u) (A.cut t))
    linarith only [hmB, hmC, hsup]
  · have hBt : B.cut t ⊓ B.cut u = B.cut t := inf_eq_left.mpr (B.antitone hut)
    have hCt : C'.cut t ⊓ C'.cut u = C'.cut t := inf_eq_left.mpr (C'.antitone hut)
    have hAt : A.cut t ⊓ A.cut u = A.cut t := inf_eq_left.mpr (A.antitone hut)
    have hABt : A.cut t ⊓ B.cut u = A.cut t := inf_eq_left.mpr ((A.antitone hut).trans (hAB u))
    have hACt : A.cut t ⊓ C'.cut u = A.cut t := inf_eq_left.mpr ((A.antitone hut).trans (hAC u))
    rw [hBt, hCt, hAt, hABt, hACt]
    have hmB := sub_dim_inf_add_sup (B.cut t) (A.cut u)
    have hmC := sub_dim_inf_add_sup (C'.cut t) (A.cut u)
    have hsup := sub_dim_mono (sup_le_sup_right (hBC t) (A.cut u))
    linarith only [hmB, hmC, hsup]

set_option maxHeartbeats 1200000 in
theorem excess_and_approx (mn : G.Mod (hnatToReal n)) (X Y : Flag V) (r : G.R) :
    (∃ w, Approx (I := HFin n) (fun i => (sectorSee (s.slice i) X).excess (sectorSee (s.slice i) Y) r) w) ∧
    hsum (I := HFin n) (fun i => (sectorSee (s.slice i) X).excess (sectorSee (s.slice i) Y) r) ≤
      X.excess Y r := by
  have smN : G.Small (HFin n) := small_hFin mn
  have htail (A B : Flag V) :
      (∃ w, Approx (I := HFin n) (fun i => (sectorSee (s.slice i) A).tail (sectorSee (s.slice i) B) (-r) ^ 2) w) ∧
      hsum (I := HFin n) (fun i => (sectorSee (s.slice i) A).tail (sectorSee (s.slice i) B) (-r) ^ 2) ≤
        A.tail B (-r) ^ 2 := by
    let U := flagSup (flagShift A (-r).val (mod_mem (-r).property)) B
    have hle_i (i : HFin n) :
        (sectorSee (s.slice i) A).tail (sectorSee (s.slice i) B) (-r) ^ 2 ≤
          (sectorSee (s.slice i) U).d (sectorSee (s.slice i) B) ^ 2 := by
      rw [flag_tail_eq, ← sectorSee_shift]
      refine flag_d_sq_mono_of_le (fun t => le_sup_right) fun t => ?_
      change SectorOps.down (s.slice i) ((flagShift A (-r).val (mod_mem (-r).property)).cut t) ⊔
          SectorOps.down (s.slice i) (B.cut t) ≤
        SectorOps.down (s.slice i) ((flagShift A (-r).val (mod_mem (-r).property)).cut t ⊔ B.cut t)
      exact sup_le (SectorOps.down_mono _ le_sup_left) (SectorOps.down_mono _ le_sup_right)
    have happ_tail : ∃ w, Approx (I := HFin n) (fun i => (sectorSee (s.slice i) A).tail (sectorSee (s.slice i) B) (-r) ^ 2) w := by
      obtain ⟨g, hga, hgb⟩ := flag_common_grain (flagShift A (-r).val (mod_mem (-r).property)) B
      obtain ⟨b, mb, hnn, hcut_eq'⟩ := grain_bound_exists_G (C := C) g
      let atick : Hy ℤ := hyMap (fun x : ℝ => ⌊x⌋) (-b / Mesh.mesh)
      let btick : Hy ℤ := hyMap (fun x : ℝ => ⌊x⌋) (b / Mesh.mesh)
      let T : Obj.{0} := ZSeg atick btick
      have tT : Testable T := testable_zseg_ticks mb hnn
      have htick_int := zseg_tick_internal_G atick btick
      let J1 := ProdObj (HFin n) T
      have tJ1 : Testable J1 := testable_prod (small_testable smN) tT
      let J2 := ProdObj J1 T
      have tJ2 : Testable J2 := testable_prod tJ1 tT
      have hcut_eq (Z : Flag V) (hz : Grained Z.cut g) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) :
          Z.cut t = R12EngineLift.Flag.zeroCut V t := hcut_eq' V Z hz t ht
      let Ash := flagShift A (-r).val (mod_mem (-r).property)
      let Ui (i : HFin n) : Flag (s.slice i).obj := flagSup (sectorSee (s.slice i) Ash) (sectorSee (s.slice i) B)
      let Bi (i : HFin n) : Flag (s.slice i).obj := sectorSee (s.slice i) B
      have hUi_eq (i : HFin n) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : (Ui i).cut t = R12EngineLift.Flag.zeroCut (s.slice i).obj t := by
        change SectorOps.down (s.slice i) (Ash.cut t) ⊔ SectorOps.down (s.slice i) (B.cut t) = _
        rw [hcut_eq Ash hga t ht, hcut_eq B hgb t ht, sup_idem]
        unfold R12EngineLift.Flag.zeroCut; split
        · exact sec_down_top' _
        · exact sec_down_bot' _
      have hBi_eq (i : HFin n) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : (Bi i).cut t = R12EngineLift.Flag.zeroCut (s.slice i).obj t := by
        change SectorOps.down (s.slice i) (B.cut t) = _
        rw [hcut_eq B hgb t ht]
        unfold R12EngineLift.Flag.zeroCut; split
        · exact sec_down_top' _
        · exact sec_down_bot' _
      have hFL {I : Obj.{0}} (Z : Flag V) {f : I → T} (hf : IsInternal (A := I) (B := T) f) :
          LegalFam (fun i : I => (Z.cut (Mesh.tick (ZSeg.val (f i)))).zone) := fun Q u => by
        obtain ⟨w, hw⟩ := internalComp htick_int (internalComp hf ⟨u, rfl⟩)
        have heq : (fun q => Law.code (Z.cut (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
            fun q => Law.code (Z.cut (ieval w q)).zone :=
          funext fun q => by rw [← congrFun hw q]
        rw [heq]; exact ErXtrClean.legal_iff.mp Z.legal Q w
      have hidx2 : IsInternal (A := J2) (B := HFin n) (fun q => left (left q)) := internalComp in_left in_left
      have ht2 : IsInternal (A := J2) (B := T) (fun q => right (left q)) := internalComp in_right in_left
      have hu2 : IsInternal (A := J2) (B := T) (fun q => right q) := in_right
      have hLegUi {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
          LegalFam (fun q : J2 => ((Ui (left (left q))).cut (Mesh.tick (ZSeg.val (f q)))).zone) := fun Q u => by
        have hWq : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
        have h1 := s.legalFam_slice_down hidx2 (hFL Ash hf) Q u
        have h2 := s.legalFam_slice_down hidx2 (hFL B hf) Q u
        have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hWq hWq h1 h2
        exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) hWq hp ((κ.allArr _ _).legal_all _ Q)
      have hLegBi {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
          LegalFam (fun q : J2 => ((Bi (left (left q))).cut (Mesh.tick (ZSeg.val (f q)))).zone) :=
        s.legalFam_slice_down hidx2 (hFL B hf)
      have hLegZ {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
          LegalFam (fun q : J2 => (R12EngineLift.Flag.zeroCut (s.slice (left (left q))).obj (Mesh.tick (ZSeg.val (f q)))).zone) := by
        have h := s.legalFam_slice_down hidx2 (hFL (flagZero V) hf)
        intro Q u
        have heq : (fun q => Law.code (R12EngineLift.Flag.zeroCut (s.slice (left (left (ieval u q)))).obj (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
            fun q => Law.code (SectorOps.down (s.slice (left (left (ieval u q)))) ((flagZero V).cut (Mesh.tick (ZSeg.val (f (ieval u q)))))).zone :=
          funext fun q => congrArg Law.code (congrArg Sub.zone (by
            change R12EngineLift.Flag.zeroCut (s.slice (left (left (ieval u q)))).obj (Mesh.tick (ZSeg.val (f (ieval u q)))) =
              SectorOps.down (s.slice (left (left (ieval u q)))) (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (f (ieval u q)))))
            unfold R12EngineLift.Flag.zeroCut; split
            · exact (sec_down_top' _).symm
            · exact (sec_down_bot' _).symm))
        rw [heq]; exact h Q u
      have hLo : LegalFam (fun q : J2 => (s.slice (left (left q))).lo.zone) := fun Q u => by
        obtain ⟨wi, hwi⟩ := internalComp hidx2 ⟨u, rfl⟩
        obtain ⟨w0, hw0⟩ := internalComp (hval_internal n) ⟨wi, rfl⟩
        obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) ⟨w0, rfl⟩ (internalConst Q.obj (B := fixed ℕ) 1)
        have heq : (fun q => Law.code ((s.slice (left (left (ieval u q)))).lo).zone) = fun q => Law.code (s.U (ieval w1 q)).zone :=
          funext fun q => congrArg Law.code (congrArg Sub.zone (congrArg s.U (by
            have h1 : ieval w1 q = ieval w0 q + 1 := (congrFun hw1 q).symm
            have h0 : ieval w0 q = hval (left (left (ieval u q))) := by
              rw [← congrFun hw0 q, ← congrFun hwi q]
            rw [h1, h0])))
        rw [heq]; exact s.legal_U Q w1
      have hInfApp {S1 S2 : (q : J2) → (s.slice (left (left q))).obj.Sub}
          (l1 : LegalFam (fun q => (S1 q).zone)) (l2 : LegalFam (fun q => (S2 q).zone)) :
          ∃ u, Approx (I := J2) (fun q => (S1 q ⊓ S2 q).dim) u := by
        let P : Probe := ⟨J2, tJ2⟩
        have hW : Plot (I := P) (fun _ => V.wire) := κ.allWire.legal_all V.wire P
        have hInf : LegalFam (fun q => (S1 q ⊓ S2 q).zone) := fun Q u => by
          have hWq : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
          have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hWq hWq (l1 Q u) (l2 Q u)
          have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) hWq hp ((κ.allArr _ _).legal_all _ Q)
          exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
            (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) hWq hc ((κ.allArr _ _).legal_all _ Q)
        have hInf_p : C.zoneSpace.plot (I := P) (fun q => Law.code (S1 q ⊓ S2 q).zone) := by
          have heq : (fun q => Law.code (S1 q ⊓ S2 q).zone) =
              fun q => Law.code (S1 (ieval (iid J2) q) ⊓ S2 (ieval (iid J2) q)).zone :=
            funext fun q => by rw [idEval J2 q]
          rw [heq]; exact hInf P (iid J2)
        have hLo_p : C.zoneSpace.plot (I := P) (fun q => Law.code (s.slice (left (left q))).lo.zone) := by
          have heq : (fun q => Law.code (s.slice (left (left q))).lo.zone) =
              fun q => Law.code (s.slice (left (left (ieval (iid J2) q)))).lo.zone :=
            funext fun q => by rw [idEval J2 q]
          rw [heq]; exact hLo P (iid J2)
        exact approx_sub (C.legal_length (P := P) _ _ hW hInf_p) (C.legal_length (P := P) _ _ hW hLo_p)
      have hPairApp (F1 F2 : (i : HFin n) → Flag (s.slice i).obj)
          (h1eq : ∀ i t, ¬ (-b < t ∧ t ≤ b) → (F1 i).cut t = R12EngineLift.Flag.zeroCut (s.slice i).obj t)
          (h2eq : ∀ i t, ¬ (-b < t ∧ t ≤ b) → (F2 i).cut t = R12EngineLift.Flag.zeroCut (s.slice i).obj t)
          (l1 : LegalFam (fun q : J2 => ((F1 (left (left q))).cut (Mesh.tick (ZSeg.val (right (left q))))).zone))
          (l2 : LegalFam (fun q : J2 => ((F2 (left (left q))).cut (Mesh.tick (ZSeg.val (right q)))).zone)) :
          ∃ w, Approx (I := HFin n) (fun i => R12EngineLift.Flag.pairCuts (F1 i).cut (F2 i).cut) w := by
        let G2 (i : HFin n) (t u : Hy ℝ) : G.R :=
          (((F1 i).cut t ⊓ (F2 i).cut u).dim - ((F1 i).cut t ⊓ R12EngineLift.Flag.zeroCut (s.slice i).obj u).dim) -
          ((R12EngineLift.Flag.zeroCut (s.slice i).obj t ⊓ (F2 i).cut u).dim -
           (R12EngineLift.Flag.zeroCut (s.slice i).obj t ⊓ R12EngineLift.Flag.zeroCut (s.slice i).obj u).dim)
        have hsu (i : HFin n) (t : Hy ℝ) : Mesh.Supported (fun u => G2 i t u) b :=
          ⟨mb, fun u hu => by dsimp only [G2]; rw [h2eq i u hu, sub_self, sub_self, sub_zero]⟩
        have hst (i : HFin n) : Mesh.Supported (fun t => Mesh.integral (fun u => G2 i t u)) b :=
          ⟨mb, fun t ht => by
            dsimp only
            have h0 : (fun u => G2 i t u) = fun _ => 0 := funext fun u => by dsimp only [G2]; rw [h1eq i t ht, sub_self]
            rw [h0, mesh_integral_zero G]⟩
        have ha := approx_sub (approx_sub (hInfApp l1 l2) (hInfApp l1 (hLegZ hu2)))
          (approx_sub (hInfApp (hLegZ ht2) l2) (hInfApp (hLegZ ht2) (hLegZ hu2)))
        obtain ⟨u_in, hu_in⟩ := mesh_lift_param (f := fun p u => G2 (left p) (Mesh.tick (ZSeg.val (right p))) u)
          tJ1 mb hnn ha
        obtain ⟨w_in, hw_in⟩ := mesh_param_approx (I := J1) (f := fun p u => G2 (left p) (Mesh.tick (ZSeg.val (right p))) u)
          (fun p => hsu (left p) (Mesh.tick (ZSeg.val (right p)))) u_in hu_in
        obtain ⟨u_out, hu_out⟩ := mesh_lift_param (f := fun i t => Mesh.integral (fun u => G2 i t u))
          (small_testable smN) mb hnn ⟨w_in, hw_in⟩
        obtain ⟨w, hw⟩ := mesh_param_approx (I := HFin n) (f := fun i t => Mesh.integral (fun u => G2 i t u)) hst u_out hu_out
        exact ⟨w, fun i => by
          have heq : R12EngineLift.Flag.pairCuts (F1 i).cut (F2 i).cut = Mesh.integral (fun t => Mesh.integral (fun u => G2 i t u)) := by
            unfold R12EngineLift.Flag.pairCuts R12EngineLift.Flag.liftCuts
            exact congrArg Mesh.integral (funext fun t => pair_integrand_eq (s.slice i).obj (F1 i) (F2 i) t)
          dsimp only; rw [heq]; exact hw i⟩
      have hUU := hPairApp Ui Ui hUi_eq hUi_eq (hLegUi ht2) (hLegUi hu2)
      have hBB := hPairApp Bi Bi hBi_eq hBi_eq (hLegBi ht2) (hLegBi hu2)
      have hUB := hPairApp Ui Bi hUi_eq hBi_eq (hLegUi ht2) (hLegBi hu2)
      obtain ⟨w, hw⟩ := approx_sub (approx_add hUU hBB) (approx_mul 2 hUB)
      exact ⟨w, fun i => by
        dsimp only; rw [flag_tail_eq, ← sectorSee_shift, flag_d_sq_pair]; exact hw i⟩
    have h1 := hsum_le smN happ_tail (s.approx_slice_d_sq mn U B) hle_i
    have h2 := s.d_sq mn U B
    rw [flag_tail_eq]
    exact ⟨happ_tail, h1.trans h2⟩
  unfold R12EngineLift.Flag.excess
  refine ⟨approx_add (htail X Y).1 (htail Y X).1, ?_⟩
  rw [hsum_add smN (htail X Y).1 (htail Y X).1]
  exact add_le_add (htail X Y).2 (htail Y X).2

theorem approx_slice_excess (mn : G.Mod (hnatToReal n)) (X Y : Flag V) (r : G.R) :
    ∃ w, Approx (I := HFin n) (fun i => (sectorSee (s.slice i) X).excess (sectorSee (s.slice i) Y) r) w :=
  (s.excess_and_approx mn X Y r).1

theorem excess (mn : G.Mod (hnatToReal n)) (X Y : Flag V) (r : G.R) :
    hsum (I := HFin n) (fun i => (sectorSee (s.slice i) X).excess (sectorSee (s.slice i) Y) r) ≤
      X.excess Y r :=
  (s.excess_and_approx mn X Y r).2

/-- Squared distance loss during a grading (`Grade/Loss.lean`). -/
def loss (X Y : Flag V) : G.R :=
  X.d Y ^ 2 - hsum (I := HFin n) (fun i => (sectorSee (s.slice i) X).d (sectorSee (s.slice i) Y) ^ 2)

theorem loss_nonneg (mn : G.Mod (hnatToReal n)) (X Y : Flag V) : 0 ≤ s.loss X Y :=
  sub_nonneg.mpr (s.d_sq mn X Y)

theorem sum_quadGap (mn : G.Mod (hnatToReal n)) (X Y Z W : Flag V) :
    hsum (I := HFin n) (fun i => (sectorSee (s.slice i) X).quadGap (sectorSee (s.slice i) Y)
      (sectorSee (s.slice i) Z) (sectorSee (s.slice i) W)) =
    X.quadGap Y Z W + s.loss X Z + s.loss Y W -
      s.loss X Y - s.loss Y Z - s.loss Z W - s.loss W X := by
  have smN : G.Small (HFin n) := small_hFin mn
  unfold loss R12EngineLift.Flag.quadGap
  have h1 := s.approx_slice_d_sq mn X Y
  have h2 := s.approx_slice_d_sq mn Y Z
  have h3 := s.approx_slice_d_sq mn Z W
  have h4 := s.approx_slice_d_sq mn W X
  have h5 := s.approx_slice_d_sq mn X Z
  have h6 := s.approx_slice_d_sq mn Y W
  rw [hsum_sub smN (approx_sub (approx_add (approx_add (approx_add h1 h2) h3) h4) h5) h6,
    hsum_sub smN (approx_add (approx_add (approx_add h1 h2) h3) h4) h5,
    hsum_add smN (approx_add (approx_add h1 h2) h3) h4,
    hsum_add smN (approx_add h1 h2) h3,
    hsum_add smN h1 h2]
  ring

theorem loss_edge (mn : G.Mod (hnatToReal n)) (X Y Z W : Flag V) :
    s.loss X Y ≤ X.quadGap Y Z W + s.loss X Z + s.loss Y W := by
  have smN : G.Small (HFin n) := small_hFin mn
  have h1 := s.approx_slice_d_sq mn X Y
  have h2 := s.approx_slice_d_sq mn Y Z
  have h3 := s.approx_slice_d_sq mn Z W
  have h4 := s.approx_slice_d_sq mn W X
  have h5 := s.approx_slice_d_sq mn X Z
  have h6 := s.approx_slice_d_sq mn Y W
  have hq_app : ∃ u, Approx (I := HFin n) (fun i => (sectorSee (s.slice i) X).quadGap (sectorSee (s.slice i) Y)
      (sectorSee (s.slice i) Z) (sectorSee (s.slice i) W)) u :=
    approx_sub (approx_sub (approx_add (approx_add (approx_add h1 h2) h3) h4) h5) h6
  have hnn : 0 ≤ hsum (I := HFin n) (fun i => (sectorSee (s.slice i) X).quadGap (sectorSee (s.slice i) Y)
      (sectorSee (s.slice i) Z) (sectorSee (s.slice i) W)) := by
    rw [← hsum_zero smN]
    exact hsum_le smN (approx_const _ 0) hq_app fun i => flag_quadGap_nonneg _ _ _ _
  rw [s.sum_quadGap mn] at hnn
  linarith only [hnn, s.loss_nonneg mn Y Z, s.loss_nonneg mn Z W, s.loss_nonneg mn W X]

theorem sum_gain (mn : G.Mod (hnatToReal n)) (X Y : Flag V) :
    s.loss X Y = 4 * hsum (I := HFin n) (fun i => sectorGain (s.slice i) X Y) := by
  have smN : G.Small (HFin n) := small_hFin mn
  have hd : X.d Y ^ 2 = 4 * ((flagNormSq X + flagNormSq Y) / 2 - flagNormSq (flagMid X Y)) := by
    rw [flagMid_normSq]; ring
  have hgi (i : HFin n) : sectorGain (s.slice i) X Y =
      ((R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) X).cut (sectorSee (s.slice i) X).cut +
        R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) Y).cut (sectorSee (s.slice i) Y).cut) / 2 -
       (sectorSee (s.slice i) X).d (sectorSee (s.slice i) Y) ^ 2 / 4) -
      R12EngineLift.Flag.pairCuts (sectorSee (s.slice i) (flagMid X Y)).cut (sectorSee (s.slice i) (flagMid X Y)).cut := by
    unfold sectorGain; rw [flagMid_normSq]; rfl
  simp_rw [hgi]
  have hX := s.approx_slice_pair mn X X
  have hY := s.approx_slice_pair mn Y Y
  have hD := s.approx_slice_d_sq mn X Y
  have hM := s.approx_slice_pair mn (flagMid X Y) (flagMid X Y)
  rw [hsum_sub smN (approx_sub (approx_div 2 (approx_add hX hY)) (approx_div 4 hD)) hM,
    hsum_sub smN (approx_div 2 (approx_add hX hY)) (approx_div 4 hD),
    hsum_div smN 2 (approx_add hX hY), hsum_add smN hX hY,
    hsum_div smN 4 hD]
  have hnX := s.norm_sq mn X; have hnY := s.norm_sq mn Y; have hnM := s.norm_sq mn (flagMid X Y)
  unfold flagNormSq at hnX hnY hnM
  rw [hnX, hnY, hnM]
  unfold loss; unfold flagNormSq at hd; rw [hd]; ring

theorem legalSubVal_flagFat (X Y : Flag V) : LegalSubVal (flagFat X Y) := by
  have h1 : LegalSubVal (flagMoment (flagMid X Y)) := legalSubVal_flagMoment (flagMid X Y)
  have h2 : LegalSubVal (fun A => flagMoment X A + flagMoment Y A) :=
    legalSubVal_add (legalSubVal_flagMoment X) (legalSubVal_flagMoment Y)
  intro I tI u hu
  obtain ⟨a1, ha1⟩ := h1 tI hu
  obtain ⟨a2, ha2⟩ := h2 tI hu
  exact approx_sub ⟨a1, ha1⟩ (approx_div 2 ⟨a2, ha2⟩)

theorem loss_bound (mn : G.Mod (hnatToReal n)) (X Y : Flag V)
    (c : Hy ℕ → Hy ℝ) (m : ∀ j, G.Mod (c j)) (mc : ∀ j, c j ≤ c (j + 1))
    {r : G.R} (hr : 0 ≤ r) (lc : IsInternal (A := fixed ℕ) (B := fixed ℝ) c)
    (hcX : ∃ u, Approx (I := HFin n) (fun i => sectorCharge (s.slice i) X (c (hval i)) (m (hval i)) r) u)
    (hcY : ∃ u, Approx (I := HFin n) (fun i => sectorCharge (s.slice i) Y (c (hval i)) (m (hval i)) r) u) :
    s.loss X Y ≤
      16 * r * hsum (I := HFin n) (fun i => flagFat X Y (s.slice i).lo) +
      2 * hsum (I := HFin n) (fun i => sectorCharge (s.slice i) X (c (hval i)) (m (hval i)) r) +
      2 * hsum (I := HFin n) (fun i => sectorCharge (s.slice i) Y (c (hval i)) (m (hval i)) r) := by
  have smN : G.Small (HFin n) := small_hFin mn
  have sm1 : G.Small (HFin (n + 1)) := small_hFin (by rw [real_add_nat, real_one_nat]; exact mod_add mn (mod_one G))
  let f : Hy ℕ → G.R := fun j => 8 * (res G (c j) - r) * flagFat X Y (s.U j)
  have hf_eq : f n - f 0 = 0 := by dsimp only [f]; rw [s.start, s.stop, flagFat_top, flagFat_bot, mul_zero, mul_zero, sub_self]
  have hf_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (f k).val := by
    have hleg : LegalFam (fun i : HFin (n + 1) => (s.U (hval i)).zone) := fun Q u => by
      obtain ⟨w, hw⟩ := internalComp (hval_internal (n + 1)) ⟨u, rfl⟩
      have heq : (fun q => Law.code (s.U (hval (ieval u q))).zone) = fun q => Law.code (s.U (ieval w q)).zone :=
        funext fun q => by rw [← congrFun hw q]
      rw [heq]; exact s.legal_U Q w
    obtain ⟨uF, huF⟩ := legalSubVal_flagFat X Y (small_testable sm1) hleg
    obtain ⟨uC, huC⟩ := internalComp lc (hval_internal (n + 1))
    obtain ⟨uSub, huSub⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a - b) ⟨uC, rfl⟩ (internalConst (HFin (n + 1)) (B := fixed ℝ) r.val)
    obtain ⟨u8, hu8⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) (internalConst (HFin (n + 1)) (B := fixed ℝ) 8) ⟨uSub, rfl⟩
    obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u8, rfl⟩ ⟨uF, rfl⟩
    obtain ⟨w, hw⟩ := internalComp ⟨w1, rfl⟩ (hFinOfClamp_internal n)
    refine ⟨w, fun k hk => ?_⟩
    let ik := hFinOfClamp n k
    have hkv : hval ik = k := by rw [hFinOfClamp_val, min_eq_left hk]
    have hweq : (ieval w k : Hy ℝ) = 8 * (c k - r.val) * ieval uF ik := by
      have h1 : (ieval w k : Hy ℝ) = ieval w1 ik := (congrFun hw k).symm
      have h2 : (ieval w1 ik : Hy ℝ) = ieval u8 ik * ieval uF ik := (congrFun hw1 ik).symm
      have h3 : (ieval u8 ik : Hy ℝ) = 8 * ieval uSub ik := (congrFun hu8 ik).symm
      have h4 : (ieval uSub ik : Hy ℝ) = ieval uC ik - r.val := (congrFun huSub ik).symm
      have h5 : (ieval uC ik : Hy ℝ) = c k := by rw [← congrFun huC ik, hkv]
      rw [h1, h2, h3, h4, h5]
    rw [hweq]
    have hF1 : G.Tiny (ieval uF ik - (flagFat X Y (s.U k)).val) := by
      have h := huF ik; dsimp only at h; rwa [hkv] at h
    have hC1 : G.Tiny (c k - (res G (c k)).val) := res_approx (m k)
    have hm2_c : G.Mod (2 : Hy ℝ) := by simpa only [one_add_one_eq_two] using mod_add (mod_one G) (mod_one G)
    have hm8 : G.Mod (8 : Hy ℝ) := by
      have heq8 : (2 : Hy ℝ) * (2 * 2) = 8 := by norm_num
      rw [← heq8]; exact mod_mul hm2_c (mod_mul hm2_c hm2_c)
    have hm1 : G.Mod (8 * (c k - r.val)) := mod_mul hm8 (mod_sub (m k) (mod_mem r.property))
    have hm2 : G.Mod (flagFat X Y (s.U k)).val := mod_mem (flagFat X Y (s.U k)).property
    have ht1 : G.Tiny (8 * (c k - r.val) - 8 * ((res G (c k)).val - r.val)) := by
      rw [show 8 * (c k - r.val) - 8 * ((res G (c k)).val - r.val) = (c k - (res G (c k)).val) * 8 by ring]
      exact tiny_mul_mod hC1 hm8
    change G.Tiny (8 * (c k - r.val) * ieval uF ik - 8 * ((res G (c k)).val - r.val) * (flagFat X Y (s.U k)).val)
    rw [show 8 * (c k - r.val) * ieval uF ik - 8 * ((res G (c k)).val - r.val) * (flagFat X Y (s.U k)).val =
      (ieval uF ik - (flagFat X Y (s.U k)).val) * (8 * (c k - r.val)) +
      (8 * (c k - r.val) - 8 * ((res G (c k)).val - r.val)) * (flagFat X Y (s.U k)).val by ring]
    exact tiny_add (tiny_mul_mod hF1 hm1) (tiny_mul_mod ht1 hm2)
  obtain ⟨u_f, hu_f⟩ := hf_app
  have htel := hsum_hFin_step mn (f := f) hu_f
  rw [hf_eq] at htel
  have hstep_app : ∃ u, Approx (I := HFin n) (fun i => f (hval i + 1) - f (hval i)) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨u_f, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u2, hu2⟩ := internalComp ⟨u_f, rfl⟩ (hval_internal n)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact hu_f _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u2, fun i => by rw [← congrFun hu2 i]; exact hu_f _ (hFin_val_lt i).le⟩
  have hfat_app : ∃ u, Approx (I := HFin n) (fun i => flagFat X Y (s.slice i).lo) u := by
    have hleg : LegalFam (fun i : HFin n => (s.slice i).lo.zone) := fun Q u => by
      obtain ⟨w0, hw0⟩ := internalComp (hval_internal n) ⟨u, rfl⟩
      obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) ⟨w0, rfl⟩ (internalConst Q.obj (B := fixed ℕ) 1)
      have heq : (fun q => Law.code ((s.slice (ieval u q)).lo).zone) = fun q => Law.code (s.U (ieval w1 q)).zone :=
        funext fun q => by
          change Law.code (s.U (hval (ieval u q) + 1)).zone = Law.code (s.U (ieval w1 q)).zone
          have h1 : ieval w1 q = ieval w0 q + 1 := (congrFun hw1 q).symm
          have h0 : ieval w0 q = hval (ieval u q) := (congrFun hw0 q).symm
          rw [h1, h0]
      rw [heq]; exact s.legal_U Q w1
    exact legalSubVal_flagFat X Y (small_testable smN) hleg
  have hgain_app : ∃ u, Approx (I := HFin n) (fun i => sectorGain (s.slice i) X Y) u := by
    obtain ⟨u, hu⟩ := approx_sub (approx_sub (approx_div 2 (approx_add (s.approx_slice_pair mn X X) (s.approx_slice_pair mn Y Y)))
      (approx_div 4 (s.approx_slice_d_sq mn X Y))) (s.approx_slice_pair mn (flagMid X Y) (flagMid X Y))
    exact ⟨u, fun i => by
      have h1 := hu i
      dsimp only at h1 ⊢
      unfold sectorGain
      rw [flagMid_normSq]
      unfold flagNormSq
      exact h1⟩
  rw [← sub_zero (s.loss X Y), ← htel, s.sum_gain mn X Y,
    ← hsum_mul_left smN 4 hgain_app, ← hsum_sub smN (approx_mul 4 hgain_app) hstep_app,
    ← hsum_mul_left smN (16 * r) hfat_app, ← hsum_mul_left smN 2 hcX, ← hsum_mul_left smN 2 hcY,
    ← hsum_add smN (approx_mul (16 * r) hfat_app) (approx_mul 2 hcX),
    ← hsum_add smN (approx_add (approx_mul (16 * r) hfat_app) (approx_mul 2 hcX)) (approx_mul 2 hcY)]
  refine hsum_le smN (approx_sub (approx_mul 4 hgain_app) hstep_app)
    (approx_add (approx_add (approx_mul (16 * r) hfat_app) (approx_mul 2 hcX)) (approx_mul 2 hcY)) fun i => ?_
  have hd := sectorGain_bound (s.slice i) X Y (c (hval i)) (m (hval i)) hr
  have hg : res G (c (hval i)) ≤ res G (c (hval i + 1)) := res_mono (m (hval i)) (m (hval i + 1)) (mc (hval i))
  have hmul := mul_le_mul_of_nonneg_right hg (flagFat_nonneg X Y (s.U (hval i + 1)))
  dsimp only [f, slice, atLevel] at hd ⊢
  linarith only [hd, hmul]

theorem loss_bound_zero (mn : G.Mod (hnatToReal n)) (X Y : Flag V) {r : G.R} (hr : 0 ≤ r) :
    s.loss X Y ≤
      16 * r * hsum (I := HFin n) (fun i => flagFat X Y (s.slice i).lo) +
      2 * X.excess (flagZero V) r + 2 * Y.excess (flagZero V) r := by
  have smN : G.Small (HFin n) := small_hFin mn
  have hcz (Z : Flag V) :
      (∃ u, Approx (I := HFin n) (fun i => sectorCharge (s.slice i) Z 0 (mod_zero G) r) u) ∧
      hsum (I := HFin n) (fun i => sectorCharge (s.slice i) Z 0 (mod_zero G) r) ≤ Z.excess (flagZero V) r := by
    have hch (i : HFin n) : sectorCharge (s.slice i) Z 0 (mod_zero G) r =
        (sectorSee (s.slice i) Z).excess (sectorSee (s.slice i) (flagZero V)) r := by
      unfold sectorCharge; rw [sectorSee_zero]; rfl
    simp_rw [hch]
    exact s.excess_and_approx mn Z (flagZero V) r
  have h1 := s.loss_bound mn X Y (fun _ => 0) (fun _ => mod_zero G) (fun _ => le_rfl) hr
    (internalConst (fixed ℕ) (B := fixed ℝ) 0) (hcz X).1 (hcz Y).1
  linarith only [h1, (hcz X).2, (hcz Y).2]

end Slices

end MeshFubiniAndSlices

end GradeOps

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
