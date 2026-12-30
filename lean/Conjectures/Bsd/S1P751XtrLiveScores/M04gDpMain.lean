import Conjectures.Bsd.S1P751XtrLiveScores.M04fDpLift

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Completion of the Depth-1 DP Spectral-Sum Graph (G_poly) engine:
   - Explicit lift L_{r,w} from GtrZ (S.E r w) r into Gtr (r + 1)
   - Backward containment: subLeak (Rtr (r + 1) m') (⋁_w (Rtr r (m' - w) ⊓ S.E r w)) ≤ δ_r
   - Sum of layer dims: ∑_m (Rtr r m).dim ≤ V.dim + η_r
   - Tail cuts Ucut r t: complementarity compErr (Ucut r t) (Ucut' r (1 - t)) ≤ err
   - Ports propagation: portsLeak (Ucut r t) D D' ≤ err (for ANY wall (D, D'), and 2-layer for Ucut₂!)
   - Exact step-addition (both directions): subLeak (Ucut (r + 1) t) ((P_r + a_r).cut t) ≤ err
     AND subLeak ((P_r + a_r).cut t) (Ucut (r + 1) t) ≤ err. -/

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
open SubOps HomOps PiOps SectorOps DpCore SubtotalOps DpGraph DpConstruct DpBounds DpKerAndLift DpLift
open scoped Classical

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem abs_germ (j : Stage) (f : Sample → ℤ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap (fun z : ℤ => -z) (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

private theorem neg_le_self_of_nonneg {x : Hy ℤ} (hx : 0 ≤ x) : -x ≤ x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hx
  change hyMap (fun z : ℤ => -z) (germ j fx) ≤ germ j fx
  rw [hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hx).mono fun _ h => by omega)

private theorem abs_le_of_bounds {x b : Hy ℤ} (h1 : -b ≤ x) (h2 : x ≤ b) : |x| ≤ b := by
  obtain ⟨j, fx, fb, rfl, rfl⟩ := hy_pair_germ x b
  change hyMap (fun z : ℤ => -z) (germ j fb) ≤ germ j fx at h1
  rw [hyMap_germ] at h1
  rw [abs_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp h1, (hyPred₂_iff (· ≤ ·)).mp h2] with s g1 g2
  exact abs_le.mpr ⟨g1, g2⟩

private theorem abs_sub_add_le_succ {a b R : Hy ℤ} {k : Hy ℕ}
    (h1 : |a - b| ≤ hnatToInt k * R) (h2 : -R ≤ b) (h3 : b ≤ R) :
    |a| ≤ hnatToInt (k + 1) * R := by
  obtain ⟨j1, fa, fb, ha, hb⟩ := hy_pair_germ a b
  obtain ⟨j2, fk, fR, hfk, hfR⟩ := hy_pair_germ k R
  let j := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have ea : a = germ j (fun s => fa (q1 s)) := reindexGerm ha.symm q1
  have eb : b = germ j (fun s => fb (q1 s)) := reindexGerm hb.symm q1
  have ek : k = germ j (fun s => fk (q2 s)) := reindexGerm hfk.symm q2
  have eR : R = germ j (fun s => fR (q2 s)) := reindexGerm hfR.symm q2
  have h1g : ∀ᶠ s in base j, |fa (q1 s) - fb (q1 s)| ≤ (fk (q2 s) : ℤ) * fR (q2 s) := by
    rw [ea, eb, ek, eR] at h1
    change |hyMap₂ (· - ·) (germ j _) (germ j _)| ≤ hnatToInt (germ j _) * germ j _ at h1
    rw [hyMap₂_germ, abs_germ] at h1
    have hmul : hnatToInt (germ j (fun s => fk (q2 s))) * germ j (fun s => fR (q2 s)) =
        germ j (fun s => (fk (q2 s) : ℤ) * fR (q2 s)) := by
      simp only [hnatToInt, hyMap_germ]
      change hyMap₂ (fun x y : ℤ => x * y) (germ j _) (germ j _) = _; rw [hyMap₂_germ]
    rw [hmul] at h1; exact (hyPred₂_iff (· ≤ ·)).mp h1
  have h2g : ∀ᶠ s in base j, -fR (q2 s) ≤ fb (q1 s) := by
    rw [eb, eR] at h2
    change hyMap (fun z : ℤ => -z) (germ j _) ≤ germ j _ at h2
    rw [hyMap_germ] at h2; exact (hyPred₂_iff (· ≤ ·)).mp h2
  have h3g : ∀ᶠ s in base j, fb (q1 s) ≤ fR (q2 s) := by
    rw [eb, eR] at h3; exact (hyPred₂_iff (· ≤ ·)).mp h3
  rw [ea, ek, eR, abs_germ]
  have hrhs : hnatToInt (germ j (fun s => fk (q2 s)) + 1) * germ j (fun s => fR (q2 s)) =
      germ j (fun s => ((fk (q2 s) + 1 : ℕ) : ℤ) * fR (q2 s)) := by
    rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hnatToInt (hyMap₂ (· + ·) (germ j _) (germ j _)) * germ j _ = _
    rw [hyMap₂_germ]; simp only [hnatToInt, hyMap_germ]
    change hyMap₂ (fun x y : ℤ => x * y) (germ j _) (germ j _) = _; rw [hyMap₂_germ]
  rw [hrhs]; refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [h1g, h2g, h3g] with s g1 g2 g3
  have g1' := abs_le.mp g1
  have h4 : ((fk (q2 s) + 1 : ℕ) : ℤ) * fR (q2 s) = (fk (q2 s) : ℤ) * fR (q2 s) + fR (q2 s) := by
    push_cast; ring
  rw [h4]; exact abs_le.mpr ⟨by omega, by omega⟩

private theorem abs_le_mul_N_of_le {a R : Hy ℤ} {k N : Hy ℕ}
    (hk : k ≤ N) (h1 : |a| ≤ hnatToInt k * R) (hR : 0 ≤ R) :
    |a| ≤ hnatToInt N * R := by
  obtain ⟨j1, fk, fN, hfk, hfN⟩ := hy_pair_germ k N
  obtain ⟨j2, fa, fR, hfa, hfR⟩ := hy_pair_germ a R
  let j := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have ek : k = germ j (fun s => fk (q1 s)) := reindexGerm hfk.symm q1
  have eN : N = germ j (fun s => fN (q1 s)) := reindexGerm hfN.symm q1
  have ea : a = germ j (fun s => fa (q2 s)) := reindexGerm hfa.symm q2
  have eR : R = germ j (fun s => fR (q2 s)) := reindexGerm hfR.symm q2
  have hkg : ∀ᶠ s in base j, fk (q1 s) ≤ fN (q1 s) := by rw [ek, eN] at hk; exact (hyPred₂_iff (· ≤ ·)).mp hk
  have hRg : ∀ᶠ s in base j, 0 ≤ fR (q2 s) := by
    rw [eR, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hR; exact (hyPred₂_iff (· ≤ ·)).mp hR
  have h1g : ∀ᶠ s in base j, |fa (q2 s)| ≤ (fk (q1 s) : ℤ) * fR (q2 s) := by
    rw [ea, ek, eR, abs_germ] at h1
    have hmul : hnatToInt (germ j (fun s => fk (q1 s))) * germ j (fun s => fR (q2 s)) =
        germ j (fun s => (fk (q1 s) : ℤ) * fR (q2 s)) := by
      simp only [hnatToInt, hyMap_germ]
      change hyMap₂ (fun x y : ℤ => x * y) (germ j _) (germ j _) = _; rw [hyMap₂_germ]
    rw [hmul] at h1; exact (hyPred₂_iff (· ≤ ·)).mp h1
  rw [ea, eN, eR, abs_germ]
  have hrhs : hnatToInt (germ j (fun s => fN (q1 s))) * germ j (fun s => fR (q2 s)) =
      germ j (fun s => (fN (q1 s) : ℤ) * fR (q2 s)) := by
    simp only [hnatToInt, hyMap_germ]
    change hyMap₂ (fun x y : ℤ => x * y) (germ j _) (germ j _) = _; rw [hyMap₂_germ]
  rw [hrhs]; refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [hkg, hRg, h1g] with s g1 g2 g3
  have hle : (fk (q1 s) : ℤ) ≤ (fN (q1 s) : ℤ) := by exact_mod_cast g1
  nlinarith

private theorem abs_add_le_mul_N {a b R : Hy ℤ} {k N : Hy ℕ}
    (hk : k < N) (h1 : |a| ≤ hnatToInt k * R) (h2 : -R ≤ b) (h3 : b ≤ R) (hR : 0 ≤ R) :
    |a + b| ≤ hnatToInt N * R := by
  have hk1 : k + 1 ≤ N := nat_succ_le_of_lt hk
  have hstep : |a + b| ≤ hnatToInt (k + 1) * R := by
    have h1' : |(a + b) - b| ≤ hnatToInt k * R := by rwa [add_sub_cancel_right]
    exact abs_sub_add_le_succ h1' h2 h3
  exact abs_le_mul_N_of_le hk1 hstep hR

namespace DpMain

section MainTheorems
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

def cardV : G.R := res G (hnatToReal (hcard (Vset S)))

theorem cardV_nonneg : 0 ≤ cardV S :=
  res_nonneg_of_mod S.smV.2 (real_nat_nn _)

/-- Total complementarity error across steps `< r`. -/
def cumCompErr (r : Tset S) : G.R :=
  hsum (I := Kset S) (fun k => if hval k < hval r then S.stepCompErr k else 0)

/-- Total `Ports` error of `Z` across steps `< r`. -/
def cumPortsErr (Z : V.Sub) (r : Tset S) : G.R :=
  hsum (I := Kset S) (fun k => if hval k < hval r then S.stepPortsErr Z k else 0)

/-- Step-`r` lift defect `δ_r := S.stepCompErr r + 2 * cardM * cumCompErr (succ r) + cardM * ∑_w cumPortsErr (E r w) (cast r)`. -/
def stepLiftErr (r : Kset S) : G.R :=
  S.stepCompErr r +
  2 * cardM S * cumCompErr S (hFinSucc r) +
  cardM S * hsum (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r))

/-- Joint internal shift-by-`w` subtraction map `(w, m') ↦ clamp(m' - w)` on `Vset S × Mset S → Mset S`. -/
private theorem exists_shiftSubMArr :
    ∃ f : Arr (ProdObj (Vset S) (Mset S)) (Mset S),
      ∀ (w : Vset S) (m' : Mset S),
        |ZSeg.val m' - ZSeg.val w| ≤ S.M →
          ZSeg.val (ieval f (zip w m')) = ZSeg.val m' - ZSeg.val w := by
  have hv_diff : IsInternal (A := ProdObj (Vset S) (Mset S)) (B := fixed ℤ)
      (fun wm => ZSeg.val (right wm) - ZSeg.val (left wm)) := by
    obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
      (internalComp CutSeq.zsegVal_internal in_right) (internalComp CutSeq.zsegVal_internal in_left)
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hv_diff
  obtain ⟨jWM, αWM, hWM⟩ := obj_single_tok (ProdObj (Vset S) (Mset S))
  obtain ⟨jM, fM, hfM⟩ := hy_single_germ S.M
  let j := jWM.joint jM
  let qWM := Reidx.grow (Stage.le_joint_left jWM jM)
  let qM := Reidx.grow (Stage.le_joint_right jWM jM)
  have hWM_j : (ProdObj (Vset S) (Mset S)).token = g j (fun s => αWM (qWM s)) := atStage hWM qWM
  have hM_j : S.M = germ j (fun s => fM (qM s)) := reindexGerm hfM.symm qM
  obtain ⟨r, vs, hvs⟩ := exists_pay ((tok_payload u).trans (arrTok hWM_j (fixedTok ℤ j)))
  have hnnM : ∀ᶠ s in base r.stage, 0 ≤ fM (qM (r s)) := by
    have h1 := S.nnM
    rw [reindexGerm hM_j r, show (0 : Hy ℤ) = germ r.stage (fun _ => 0) from (germ_const _ _).symm] at h1
    exact (hyPred₂_iff (· ≤ ·)).mp h1
  have hlenM : zsegLen (-S.M) S.M = germ r.stage (fun s => max (fM (qM (r s)) - (-fM (qM (r s))) + 1).toNat 1) := by
    rw [reindexGerm hM_j r, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
    refine germ_eq.mpr (hnnM.mono fun s hs => ?_)
    have ht := Int.toNat_of_nonneg (a := fM (qM (r s)) - -fM (qM (r s)) + 1) (by omega)
    exact (Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega))).symm
  let fFn : ∀ s, αWM (qWM (r s)) → Fin (max (fM (qM (r s)) - (-fM (qM (r s))) + 1).toNat 1) :=
    fun s wm =>
      if h : -fM (qM (r s)) ≤ vs s wm ∧ vs s wm ≤ fM (qM (r s)) then
        ⟨(vs s wm + fM (qM (r s))).toNat, by
          have ht1 := Int.toNat_of_nonneg (a := vs s wm + fM (qM (r s))) (by omega)
          have ht2 := Int.toNat_of_nonneg (a := fM (qM (r s)) - -fM (qM (r s)) + 1) (by omega)
          exact (Int.ofNat_lt.mp (by rw [ht1, ht2]; omega)).trans_le (Nat.le_max_left _ _)⟩
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
  let f : Arr (ProdObj (Vset S) (Mset S)) (Mset S) :=
    pack (arrTok (atStage hWM_j r) (fin_token hlenM)) fFn
  refine ⟨f, fun w m' hbd => ?_⟩
  let wm := zip w m'
  obtain ⟨q, wms, hwms⟩ := exists_pay ((tok_payload wm).trans (atStage hWM_j r))
  have hf_pay : payload f = pay r.stage fFn := payPack _ _
  have he := evalPay (atStage (fin_token hlenM) q) (payAt hf_pay q) hwms.symm
  have hv_out := valPay (reindexNat hlenM q) he
  have hv_u : ZSeg.val m' - ZSeg.val w = germ q.stage (fun s => vs (q s) (wms s)) := by
    have h1 : ZSeg.val m' - ZSeg.val w = ieval u wm := by
      have h2 := congrFun hu wm
      dsimp only [wm] at h2 ⊢; rw [left_zip, right_zip] at h2; exact h2
    exact h1.trans (fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hvs.symm q) hwms.symm))
  have hM_q : S.M = germ q.stage (fun s => fM (qM (r (q s)))) := reindexGerm (reindexGerm hM_j r) q
  have hbd' : ∀ᶠ s in base q.stage, |vs (q s) (wms s)| ≤ fM (qM (r (q s))) := by
    rw [hv_u, hM_q, abs_germ] at hbd
    exact (hyPred₂_iff (· ≤ ·)).mp hbd
  rw [hv_u]
  unfold ZSeg.val
  rw [hv_out, hM_q, hnatToInt, hyMap_germ]
  change hyMap₂ (fun a b : ℤ => a + b) (hyMap (fun z : ℤ => -z) (germ q.stage _)) (germ q.stage _) = _
  rw [hyMap_germ, hyMap₂_germ]
  refine germ_eq.mpr ?_
  filter_upwards [hbd'] with s hs
  have h1 : -fM (qM (r (q s))) ≤ vs (q s) (wms s) ∧ vs (q s) (wms s) ≤ fM (qM (r (q s))) := abs_le.mp hs
  dsimp only [fFn]; rw [dite_eq_left h1, Int.toNat_of_nonneg (by omega)]; ring

def shiftSubMArr : Arr (ProdObj (Vset S) (Mset S)) (Mset S) := (exists_shiftSubMArr S).choose

/-- Explicit shift-by-`w` subtraction map `m' ↦ clamp(m' - w)` on `Mset S`. -/
def shiftSubM (w : Vset S) : Arr (Mset S) (Mset S) :=
  (internalComp ⟨shiftSubMArr S, rfl⟩ (zip_internal (internalConst (Mset S) w) (internalId (Mset S)))).choose

theorem shiftSubM_eq_arr (w : Vset S) (m' : Mset S) :
    ieval (shiftSubM S w) m' = ieval (shiftSubMArr S) (zip w m') :=
  (congrFun (internalComp ⟨shiftSubMArr S, rfl⟩ (zip_internal (internalConst (Mset S) w) (internalId (Mset S)))).choose_spec m').symm

theorem shiftSubM_val (w : Vset S) (m' : Mset S)
    (hbd : |ZSeg.val m' - ZSeg.val w| ≤ S.M) :
    ZSeg.val (ieval (shiftSubM S w) m') = ZSeg.val m' - ZSeg.val w := by
  rw [shiftSubM_eq_arr]; exact (exists_shiftSubMArr S).choose_spec w m' hbd

private def zeroCoordWire : WireMap (Amb S) V :=
  ⟨0, fun _ => by rw [C.act_zero_map]; exact (C.repr _ V.num).zero_mem,
      fun _ => by rw [C.act_zero_map]; exact (C.repr _ V.den).zero_mem⟩

private theorem wireMap_comp_apply {X Y Z : C.Obj} (g : WireMap Y Z) (f : WireMap X Y) (z : X.El ⊤) :
    (g.comp f).hom z = g.hom (f.hom z) := by
  obtain ⟨p, hp, rfl⟩ := view_exists z
  refine view_eq_iff.mpr ?_
  have h : C.act (g.comp f).op p = C.act g.op (C.act f.op p) := C.act_comp g.op f.op p
  change C.act (g.comp f).op p - C.act g.op (C.act f.op p) ∈ C.repr ⊤ Z.den
  rw [h, sub_self]; exact (C.repr ⊤ Z.den).zero_mem

private def liftStepUWire (r : Kset S) (w : Vset S) : WireMap (Amb S) (objPow (smNode S) V) :=
  tupleWireMap (smNode S)
    (fun nm =>
      if hval (left nm) ≤ hval r then coordUWire S nm
      else if left nm = hFinSucc r ∧ |ZSeg.val (right nm) - ZSeg.val w| ≤ hnatToInt (hval r) * R then
        coordUWire S (zip (hFinCast r) (ieval (shiftSubM S w) (right nm)))
      else zeroCoordWire S)
    (by
      obtain ⟨p1, hp1⟩ := internal_nat_le (internalComp (hval_internal (N + 1)) in_left)
        (internalConst (Node S) (B := fixed ℕ) (hval r))
      obtain ⟨p2a, hp2a⟩ := internal_equal (Q := ⟨Node S, small_testable (smNode S)⟩) in_left (hFinSucc r)
      obtain ⟨p2b, hp2b⟩ := internal_int_abs_le
        (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
          (internalComp CutSeq.zsegVal_internal in_right) (internalConst (Node S) (B := fixed ℤ) (ZSeg.val w)))
        (internalConst (Node S) (B := fixed ℤ) (hnatToInt (hval r) * R))
      obtain ⟨p2, hp2⟩ := internal_and_pred ⟨p2a, hp2a⟩ ⟨p2b, hp2b⟩
      have hp2' : ∀ nm : Node S, Truth (ieval p2 nm) ↔
          left nm = hFinSucc r ∧ |ZSeg.val (right nm) - ZSeg.val w| ≤ hnatToInt (hval r) * R := hp2
      intro Q u
      obtain ⟨v1, hv1⟩ := legalMap_of_internal ⟨p1, rfl⟩ Q u
      obtain ⟨v2, hv2⟩ := legalMap_of_internal ⟨p2, rfl⟩ Q u
      have hA : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S (ieval u q)).op) :=
        EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
            (row_const V.wire) (boxedU_of_internal ⟨u, rfl⟩))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op Q)
      have hB : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S (zip (hFinCast r) (ieval (shiftSubM S w) (right (ieval u q))))).op) := by
        have hidx := zip_internal (internalConst Q.obj (hFinCast r))
          (internalComp ⟨shiftSubM S w, rfl⟩ (internalComp in_right ⟨u, rfl⟩))
        exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
            (row_const V.wire) (boxedU_of_internal hidx))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op Q)
      have h0 := EnginePlot.Coherent.legal_zero (κ.allWire.legal_all (Amb S).wire Q) (κ.allWire.legal_all V.wire Q)
      have hElse : κ.arrSpace.plot (I := Q) (fun q => Law.code
          ((if left (ieval u q) = hFinSucc r ∧ |ZSeg.val (right (ieval u q)) - ZSeg.val w| ≤ hnatToInt (hval r) * R then
            coordUWire S (zip (hFinCast r) (ieval (shiftSubM S w) (right (ieval u q))))
          else zeroCoordWire S).op)) :=
        κ.arrSpace.patch v2 hB h0
          (fun q hq => by rw [ite_eq_left ((hp2' _).mp (by rwa [← congrFun hv2 q] at hq))])
          (fun q hq => by rw [ite_eq_right (fun h => hq (by rw [← congrFun hv2 q]; exact (hp2' _).mpr h))]; rfl)
      exact κ.arrSpace.patch v1 hA hElse
        (fun q hq => by dsimp only; rw [ite_eq_left ((hp1 _).mp (by rwa [← congrFun hv1 q] at hq))])
        (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv1 q]; exact (hp1 _).mpr h))]))

private def liftStepFWire (r : Kset S) (w : Vset S) : WireMap (Amb S) (objPow (smEdge S) V) :=
  tupleWireMap (smEdge S)
    (fun e =>
      if hval (left e) < hval r then coordFWire S e
      else if left e = r ∧ right (right e) = w then coordUWire S (zip (hFinCast r) (left (right e)))
      else zeroCoordWire S)
    (by
      obtain ⟨p1, hp1⟩ := internal_nat_lt (internalComp (hval_internal N) in_left)
        (internalConst (Edge S) (B := fixed ℕ) (hval r))
      obtain ⟨p2a, hp2a⟩ := internal_equal (Q := ⟨Edge S, small_testable (smEdge S)⟩) in_left r
      obtain ⟨p2b, hp2b⟩ := internal_equal (Q := ⟨Edge S, small_testable (smEdge S)⟩) (internalComp in_right in_right) w
      obtain ⟨p2, hp2⟩ := internal_and_pred ⟨p2a, hp2a⟩ ⟨p2b, hp2b⟩
      intro Q u
      obtain ⟨v1, hv1⟩ := legalMap_of_internal ⟨p1, rfl⟩ Q u
      obtain ⟨v2, hv2⟩ := legalMap_of_internal ⟨p2, rfl⟩ Q u
      have hA : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordFWire S (ieval u q)).op) :=
        EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Edge S)) (fun _ => κ.arity (smEdge S))
            (row_const V.wire) (boxedU_of_internal ⟨u, rfl⟩))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Edge S => V.wire))).legal_all (projFWire S).op Q)
      have hB : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S (zip (hFinCast r) (left (right (ieval u q))))).op) := by
        have hidx := zip_internal (internalConst Q.obj (hFinCast r)) (internalComp in_left (internalComp in_right ⟨u, rfl⟩))
        exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
            (row_const V.wire) (boxedU_of_internal hidx))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op Q)
      have h0 := EnginePlot.Coherent.legal_zero (κ.allWire.legal_all (Amb S).wire Q) (κ.allWire.legal_all V.wire Q)
      have hElse : κ.arrSpace.plot (I := Q) (fun q => Law.code
          ((if left (ieval u q) = r ∧ right (right (ieval u q)) = w then
            coordUWire S (zip (hFinCast r) (left (right (ieval u q))))
          else zeroCoordWire S).op)) :=
        κ.arrSpace.patch v2 hB h0
          (fun q hq => by rw [ite_eq_left ((hp2 _).mp (by rwa [← congrFun hv2 q] at hq))])
          (fun q hq => by rw [ite_eq_right (fun h => hq (by rw [← congrFun hv2 q]; exact (hp2 _).mpr h))]; rfl)
      exact κ.arrSpace.patch v1 hA hElse
        (fun q hq => by dsimp only; rw [ite_eq_left ((hp1 _).mp (by rwa [← congrFun hv1 q] at hq))])
        (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv1 q]; exact (hp1 _).mpr h))]))

/-- Explicit wire lift `L_{r, w} : WireMap (Amb S) (Amb S)` sending `GtrZ S (S.E r w) (cast r)` into `Gtr S (succ r)`. -/
def liftStepWire (r : Kset S) (w : Vset S) : WireMap (Amb S) (Amb S) :=
  WireMap.pair (projXWire S) (WireMap.pair (liftStepUWire S r w) (liftStepFWire S r w))

private theorem liftStepWire_projX (r : Kset S) (w : Vset S) (z : (Amb S).El ⊤) :
    projX S ((liftStepWire S r w).hom z) = projX S z := by
  obtain ⟨p, hp, rfl⟩ := view_exists z
  refine view_eq_iff.mpr ?_
  have h1 : C.act (projXWire S).op (C.act (liftStepWire S r w).op p) =
      C.act (Knobs.Arr.comp (projXWire S).op (liftStepWire S r w).op) p := (C.act_comp _ _ p).symm
  have h2 : Knobs.Arr.comp (projXWire S).op (liftStepWire S r w).op = (projXWire S).op := κ.coherent.fst_pair _ _
  rw [h1, h2, sub_self]; exact (C.repr ⊤ V.den).zero_mem

private theorem liftStepWire_coordU (r : Kset S) (w : Vset S) (nm : Node S) (z : (Amb S).El ⊤) :
    coordU S nm ((liftStepWire S r w).hom z) =
      if hval (left nm) ≤ hval r then coordU S nm z
      else if left nm = hFinSucc r ∧ |ZSeg.val (right nm) - ZSeg.val w| ≤ hnatToInt (hval r) * R then
        coordU S (zip (hFinCast r) (ieval (shiftSubM S w) (right nm))) z
      else 0 := by
  have h1 : projU S ((liftStepWire S r w).hom z) = (liftStepUWire S r w).hom z := by
    obtain ⟨p, hp, rfl⟩ := view_exists z
    refine view_eq_iff.mpr ?_
    have hb : C.act (projUWire S).op (C.act (liftStepWire S r w).op p) =
        C.act (Knobs.fst (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
            (C.act (liftStepWire S r w).op p)) := C.act_comp _ _ _
    have hc : C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
          (C.act (liftStepWire S r w).op p) =
        C.act (WireMap.pair (liftStepUWire S r w) (liftStepFWire S r w)).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
    have hd : C.act (Knobs.fst (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (WireMap.pair (liftStepUWire S r w) (liftStepFWire S r w)).op p) =
        C.act (liftStepUWire S r w).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.fst_pair _ _))
    rw [hb, hc, hd, sub_self]; exact (C.repr ⊤ _).zero_mem
  have h2 : coordU S nm ((liftStepWire S r w).hom z) =
      (evalWireMap (smNode S) V nm).hom (projU S ((liftStepWire S r w).hom z)) :=
    wireMap_comp_apply _ _ ((liftStepWire S r w).hom z)
  rw [h2, h1, liftStepUWire, tupleWireMap_eval]
  split_ifs <;> try rfl
  obtain ⟨p, hp, rfl⟩ := view_exists z
  refine view_eq_zero_iff.mpr ?_
  change C.act (0 : κ.Arr (Amb S).wire V.wire) p ∈ C.repr ⊤ V.den
  rw [C.act_zero_map]; exact (C.repr ⊤ V.den).zero_mem

private theorem liftStepWire_coordF (r : Kset S) (w : Vset S) (e : Edge S) (z : (Amb S).El ⊤) :
    coordF S e ((liftStepWire S r w).hom z) =
      if hval (left e) < hval r then coordF S e z
      else if left e = r ∧ right (right e) = w then coordU S (zip (hFinCast r) (left (right e))) z
      else 0 := by
  have h1 : projF S ((liftStepWire S r w).hom z) = (liftStepFWire S r w).hom z := by
    obtain ⟨p, hp, rfl⟩ := view_exists z
    refine view_eq_iff.mpr ?_
    have hb : C.act (projFWire S).op (C.act (liftStepWire S r w).op p) =
        C.act (Knobs.snd (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
            (C.act (liftStepWire S r w).op p)) := C.act_comp _ _ _
    have hc : C.act (Knobs.snd V.wire ((objPow (smNode S) V).prod (objPow (smEdge S) V)).wire)
          (C.act (liftStepWire S r w).op p) =
        C.act (WireMap.pair (liftStepUWire S r w) (liftStepFWire S r w)).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
    have hd : C.act (Knobs.snd (objPow (smNode S) V).wire (objPow (smEdge S) V).wire)
          (C.act (WireMap.pair (liftStepUWire S r w) (liftStepFWire S r w)).op p) =
        C.act (liftStepFWire S r w).op p :=
      (C.act_comp _ _ p).symm.trans (congrArg (fun op => C.act op p) (κ.coherent.snd_pair _ _))
    rw [hb, hc, hd, sub_self]; exact (C.repr ⊤ _).zero_mem
  have h2 : coordF S e ((liftStepWire S r w).hom z) =
      (evalWireMap (smEdge S) V e).hom (projF S ((liftStepWire S r w).hom z)) :=
    wireMap_comp_apply _ _ ((liftStepWire S r w).hom z)
  rw [h2, h1, liftStepFWire, tupleWireMap_eval]
  split_ifs <;> try rfl
  obtain ⟨p, hp, rfl⟩ := view_exists z
  refine view_eq_zero_iff.mpr ?_
  change C.act (0 : κ.Arr (Amb S).wire V.wire) p ∈ C.repr ⊤ V.den
  rw [C.act_zero_map]; exact (C.repr ⊤ V.den).zero_mem

/-- `liftStepWire S r w` maps `GtrZ S (S.E r w) (cast r)` INTO `Gtr S (succ r)`, preserves `projX`,
    and shifts `coordU (succ r, m')` to `coordU (cast r, m' - w)`! -/
theorem liftStep_maps_Gtr (r : Kset S) (w : Vset S) :
    (liftStepWire S r w).hom.image (GtrZ S (S.E r w) (hFinCast r)) ≤ Gtr S (hFinSucc r) := by
  apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
  obtain ⟨hxE, hU, hF, heq1, hout, hin⟩ := (mem_GtrZ S).mp hz
  rw [Hom.mem_preimage]
  apply (mem_GtrZ S).mpr
  have hpx : projX S ((liftStepWire S r w).hom z) = projX S z := liftStepWire_projX S r w z
  have hcu (nm : Node S) : coordU S nm ((liftStepWire S r w).hom z) =
      if hval (left nm) ≤ hval r then coordU S nm z
      else if left nm = hFinSucc r ∧ |ZSeg.val (right nm) - ZSeg.val w| ≤ hnatToInt (hval r) * R then
        coordU S (zip (hFinCast r) (ieval (shiftSubM S w) (right nm))) z
      else 0 := liftStepWire_coordU S r w nm z
  have hcf (e : Edge S) : coordF S e ((liftStepWire S r w).hom z) =
      if hval (left e) < hval r then coordF S e z
      else if left e = r ∧ right (right e) = w then coordU S (zip (hFinCast r) (left (right e))) z
      else 0 := liftStepWire_coordF S r w e z
  have hW_E : LegalFam (fun _ : Edge S => V.wire) := fun Q _ => κ.allWire.legal_all V.wire Q
  have hN_E : LegalFam (fun _ : Edge S => V.num) := fun Q _ => (C.zoneAll _).legal_all V.num Q
  have hsub_old (p : IPred (Edge S)) (hp : ∀ e, Truth (ieval p e) → hval (left e) < hval r) :
      (subtotalWireMap (smEdge S) V p).hom (projF S ((liftStepWire S r w).hom z)) =
      (subtotalWireMap (smEdge S) V p).hom (projF S z) := by
    obtain ⟨pf1, hpf1, he1⟩ := view_exists (projF S ((liftStepWire S r w).hom z))
    obtain ⟨pf2, hpf2, he2⟩ := view_exists (projF S z)
    rw [← he1, ← he2]; refine view_eq_iff.mpr ?_
    have hsub0 : C.act (Knobs.subtotal V.wire p) pf1 - C.act (Knobs.subtotal V.wire p) pf2 =
        C.act (Knobs.subtotal V.wire p) (pf1 - pf2) := (C.act_sub _ pf1 pf2).symm
    change C.act (Knobs.subtotal V.wire p) pf1 - C.act (Knobs.subtotal V.wire p) pf2 ∈ C.repr ⊤ V.den
    rw [hsub0]
    have hleg : LegalFam (fun e : Edge S => if Truth (ieval p e) then V.den else V.num) := by
      intro Q u; obtain ⟨v, hv⟩ := legalMap_of_internal ⟨p, rfl⟩ Q u
      exact C.zoneSpace.patch v ((C.zoneAll _).legal_all V.den Q) ((C.zoneAll _).legal_all V.num Q)
        (fun q hq => by dsimp only; rw [ite_eq_left (by rwa [← congrFun hv q] at hq)])
        (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact h))])
    refine zone_image_subtotal_mask_le (smEdge S) hleg p V.den (fun e he => by rw [ite_eq_left he])
      ⊤ ((C.repr_image _ _ _).mpr ⟨pf1 - pf2, ?_, rfl⟩)
    refine (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hleg (pf1 - pf2)).mpr fun e => ?_
    have hsub_act : C.act (Knobs.eval (fun _ : Edge S => V.wire) e) (pf1 - pf2) =
        C.act (Knobs.eval (fun _ : Edge S => V.wire) e) pf1 -
        C.act (Knobs.eval (fun _ : Edge S => V.wire) e) pf2 := C.act_sub _ pf1 pf2
    rw [hsub_act]; split_ifs with he
    · have h1 := hcf e; rw [ite_eq_left (hp e he)] at h1
      have hev1 : coordF S e ((liftStepWire S r w).hom z) = (evalWireMap (smEdge S) V e).hom (projF S ((liftStepWire S r w).hom z)) :=
        wireMap_comp_apply _ _ ((liftStepWire S r w).hom z)
      have hev2 : coordF S e z = (evalWireMap (smEdge S) V e).hom (projF S z) :=
        wireMap_comp_apply _ _ z
      rw [hev1, hev2, ← he1, ← he2] at h1; exact view_eq_iff.mp h1
    · have hp1 : pf1 ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
        (congrArg (fun Z => pf1 ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp hpf1
      have hp2 : pf2 ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
        (congrArg (fun Z => pf2 ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp hpf2
      exact (C.repr ⊤ V.num).sub_mem
        ((C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf1).mp hp1 e)
        ((C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf2).mp hp2 e)
  have hsub_layer_r (p : IPred (Edge S)) (hp_r : ∀ e, Truth (ieval p e) → left e = r)
      (q : IPred (Edge S)) (hq : ∀ e, Truth (ieval q e) ↔ Truth (ieval p e) ∧ right (right e) = w) :
      (subtotalWireMap (smEdge S) V p).hom (projF S ((liftStepWire S r w).hom z)) =
      (subtotalWireMap (smEdge S) V q).hom (projF S ((liftStepWire S r w).hom z)) := by
    obtain ⟨pf1, hpf1, he1⟩ := view_exists (projF S ((liftStepWire S r w).hom z))
    rw [← he1]; refine view_eq_iff.mpr ?_
    have hleg : LegalFam (fun e : Edge S => if left e = r ∧ right (right e) ≠ w then V.den else V.num) := by
      obtain ⟨pa, hpa⟩ := internal_equal (Q := ⟨Edge S, small_testable (smEdge S)⟩) in_left r
      obtain ⟨pb, hpb⟩ := internal_equal (Q := ⟨Edge S, small_testable (smEdge S)⟩) (internalComp in_right in_right) w
      let pnb := ipredNot pb
      obtain ⟨pc, hpc⟩ := internal_and_pred ⟨pa, hpa⟩ ⟨pnb, fun e => by rw [truth_ipredNot, hpb]⟩
      intro Q u; obtain ⟨v, hv⟩ := legalMap_of_internal ⟨pc, rfl⟩ Q u
      exact C.zoneSpace.patch v ((C.zoneAll _).legal_all V.den Q) ((C.zoneAll _).legal_all V.num Q)
        (fun q' hq' => by dsimp only; rw [ite_eq_left ((hpc _).mp (by rwa [← congrFun hv q'] at hq'))])
        (fun q' hq' => by dsimp only; rw [ite_eq_right (fun h => hq' (by rw [← congrFun hv q']; exact (hpc _).mpr h))])
    have hpf1_pi : pf1 ∈ C.repr ⊤ (C.piZone (smEdge S) (fun e => if left e = r ∧ right (right e) ≠ w then V.den else V.num)) := by
      refine (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hleg pf1).mpr fun e => ?_
      split_ifs with hcond
      · have h1 := hcf e
        rw [ite_eq_right (by rw [hcond.1]; exact lt_irrefl _), ite_eq_right (fun h => hcond.2 h.2)] at h1
        have hev1 : coordF S e ((liftStepWire S r w).hom z) = (evalWireMap (smEdge S) V e).hom (projF S ((liftStepWire S r w).hom z)) :=
          wireMap_comp_apply _ _ ((liftStepWire S r w).hom z)
        rw [hev1, ← he1] at h1; exact view_eq_zero_iff.mp h1
      · have hp1 : pf1 ∈ C.repr ⊤ (C.piZone (smEdge S) (fun _ => V.num)) :=
          (congrArg (fun Z => pf1 ∈ C.repr ⊤ Z) (HXSysGlobal.Obj.piNum_eq (smEdge S) (fun _ => V) (HXSysGlobal.Obj.legal_const V))).mp hpf1
        exact (C.repr_pi (s := ⊤) (smEdge S) (smEdge S) hW_E hN_E pf1).mp hp1 e
    refine act_subtotal_mask_sub (smEdge S) hleg V.den p q (fun e => ?_) hpf1_pi
    by_cases hw : right (right e) = w
    · left; rw [hq e]; exact ⟨fun h => ⟨h, hw⟩, fun h => h.1⟩
    · by_cases hr : left e = r
      · right; rw [ite_eq_left ⟨hr, hw⟩]
      · left; rw [hq e]; exact ⟨fun h => (hr (hp_r e h)).elim, fun h => (hw h.2).elim⟩
  have hsing_st (e0 : Edge S) (qSing : IPred (Edge S))
      (hsing_iff : ∀ e : Edge S, Truth (ieval qSing e) ↔ e = e0) :
      (subtotalWireMap (smEdge S) V qSing).hom (projF S ((liftStepWire S r w).hom z)) =
      coordF S e0 ((liftStepWire S r w).hom z) := by
    have hsing := subtotal_singleton (smEdge S) V.wire qSing e0 hsing_iff
    obtain ⟨q, hq, hq'⟩ := view_exists ((liftStepWire S r w).hom z)
    rw [← hq']; refine view_eq_iff.mpr ?_
    letI : κ.Ar (Edge S) := κ.arity (smEdge S)
    have hc1 : C.act (coordFWire S e0).op q =
        C.act (Knobs.eval (fun _ : Edge S => V.wire) e0) (C.act (projFWire S).op q) := C.act_comp _ _ q
    change C.act (Knobs.subtotal V.wire qSing) (C.act (projFWire S).op q) - C.act (coordFWire S e0).op q ∈ C.repr ⊤ V.den
    rw [hsing, hc1, sub_self]; exact (C.repr ⊤ V.den).zero_mem
  refine ⟨sub_mem_top _, fun nm => ?_, fun e => ?_, ?_, fun km hlt => ?_, fun km hlt => ?_⟩
  · -- `boxU` at `succ r`:
    rw [hcu nm]
    rcases le_or_gt (hval (left nm)) (hval r) with hle | hgt
    · rw [ite_eq_left hle]
      have hle_s : hval (left nm) ≤ hval (hFinSucc r) := by rw [hFinSucc_val r]; exact hle.trans (nat_le_succ _)
      have h1 := hU nm; rw [hFinCast_val r] at h1
      by_cases hm : |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R
      · rw [ite_eq_left ⟨hle_s, hm⟩]; exact sub_mem_top _
      · rw [ite_eq_right (fun h => hm h.2)]; rw [ite_eq_right (fun h => hm h.2)] at h1; exact h1
    · rw [ite_eq_right (not_le.mpr hgt)]
      by_cases hc : left nm = hFinSucc r ∧ |ZSeg.val (right nm) - ZSeg.val w| ≤ hnatToInt (hval r) * R
      · rw [ite_eq_left hc]
        have hm' : |ZSeg.val (right nm)| ≤ hnatToInt (hval (left nm)) * R := by
          rw [hc.1, hFinSucc_val r]
          exact abs_sub_add_le_succ hc.2 (zseg_lo w) (zseg_hi (neg_le_self_of_nonneg S.nnR) w)
        rw [ite_eq_left ⟨by rw [hc.1], hm'⟩]; exact sub_mem_top _
      · rw [ite_eq_right hc]; split_ifs <;> exact sub_mem_zero _
  · -- `boxF` at `succ r`:
    rw [hcf e]
    rcases lt_trichotomy (hval (left e)) (hval r) with hlt | heq | hgt
    · rw [ite_eq_left hlt]
      have hlt_s : hval (left e) < hval (hFinSucc r) := by rw [hFinSucc_val r]; exact hlt.trans (nat_lt_succ _)
      have h1 := hF e; rw [hFinCast_val r] at h1
      by_cases hm : |ZSeg.val (left (right e))| ≤ hnatToInt (hval (left e)) * R
      · rw [ite_eq_left ⟨hlt_s, hm⟩]; rw [ite_eq_left ⟨hlt, hm⟩] at h1
        exact Sub.mem_inf.mpr ⟨sub_mem_top _, (Sub.mem_inf.mp h1).2⟩
      · rw [ite_eq_right (fun h => hm h.2)]; rw [ite_eq_right (fun h => hm h.2)] at h1; exact h1
    · have hr_eq : left e = r := hFin_val_inj heq
      rw [heq, ite_eq_right (lt_irrefl _)]
      by_cases hw : right (right e) = w
      · rw [ite_eq_left (c := left e = r ∧ right (right e) = w) ⟨hr_eq, hw⟩]
        have hlt_s : hval r < hval (hFinSucc r) := by rw [hFinSucc_val r]; exact nat_lt_succ _
        have h1 := hU (zip (hFinCast r) (left (right e)))
        simp only [left_zip, right_zip, hFinCast_val r, le_rfl, true_and] at h1
        by_cases hm : |ZSeg.val (left (right e))| ≤ hnatToInt (hval r) * R
        · rw [ite_eq_left ⟨hlt_s, hm⟩, hr_eq, hw]
          rw [ite_eq_left hm] at h1
          exact Sub.mem_inf.mpr ⟨sub_mem_top _, h1⟩
        · rw [ite_eq_right (fun h : hval r < hval (hFinSucc r) ∧ _ => hm h.2)]
          rw [ite_eq_right hm] at h1; exact h1
      · rw [ite_eq_right (fun h : left e = r ∧ right (right e) = w => hw h.2)]; split_ifs <;> exact sub_mem_zero _
    · have hnot : ¬ (hval (left e) < hval (hFinSucc r)) := by
        rw [hFinSucc_val r]; exact not_lt.mpr (nat_succ_le_of_lt hgt)
      rw [ite_eq_right (not_lt.mpr hgt.le),
        ite_eq_right (fun h : left e = r ∧ right (right e) = w => by rw [h.1] at hgt; exact lt_irrefl _ hgt),
        ite_eq_right (fun h : hval (left e) < hval (hFinSucc r) ∧ _ => hnot h.1)]; exact sub_mem_zero _
  · rw [hcu, left_zip, hFinZero_val N, ite_eq_left (nat_zero_le _), hpx]; exact heq1
  · -- `eq2` at `hval (left km) < hval r + 1`:
    rw [hFinSucc_val r] at hlt
    rcases (nat_le_of_lt_succ hlt).lt_or_eq with hlt' | heq
    · rw [hcu, left_zip, hFinCast_val, ite_eq_left hlt'.le,
        hsub_old (ieval (outPred S) km) (fun e he => by rw [((truth_outPred S km e).mp he).1]; exact hlt')]
      exact hout km (by rwa [hFinCast_val r])
    · have hr_eq : left km = r := hFin_val_inj heq
      rw [hr_eq, hcu, left_zip, hFinCast_val r, ite_eq_left le_rfl]
      let e0 : Edge S := zip r (zip (right km) w)
      let qSing : IPred (Edge S) := Knobs.plusIPred e0 (Knobs.emptyIPred (Edge S))
      have hq_iff (e : Edge S) : Truth (ieval qSing e) ↔ Truth (ieval (ieval (outPred S) km) e) ∧ right (right e) = w := by
        rw [truth_plusIPred, eq_false (truth_emptyIPred e), or_false, truth_outPred, hr_eq]
        constructor
        · rintro rfl; simp [e0, left_zip, right_zip]
        · rintro ⟨⟨h1, h2⟩, h3⟩; rw [← prod_eta e, ← prod_eta (right e), h1, h2, h3]
      rw [hsub_layer_r (ieval (outPred S) km) (fun e he => by rw [((truth_outPred S km e).mp he).1, hr_eq]) qSing hq_iff]
      rw [hsing_st e0 qSing (fun e => by rw [truth_plusIPred, eq_false (truth_emptyIPred e), or_false]), hcf e0]
      simp only [e0, left_zip, right_zip, lt_irrefl, ite_false, and_self, ite_true]
  · -- `eq3` at `hval (left km) < hval r + 1`:
    rw [hFinSucc_val r] at hlt
    rcases (nat_le_of_lt_succ hlt).lt_or_eq with hlt' | heq
    · have hle_s : hval (hFinSucc (left km)) ≤ hval r := by rw [hFinSucc_val]; exact nat_succ_le_of_lt hlt'
      rw [hcu, left_zip, ite_eq_left hle_s,
        hsub_old (ieval (inPred S) km) (fun e he => by rw [((truth_inPred S km e).mp he).1]; exact hlt')]
      exact hin km (by rwa [hFinCast_val r])
    · have hr_eq : left km = r := hFin_val_inj heq
      rw [hr_eq, hcu, left_zip, right_zip, ite_eq_right (by rw [hFinSucc_val r]; exact not_le.mpr (nat_lt_succ _))]
      by_cases hbd : |ZSeg.val (right km) - ZSeg.val w| ≤ hnatToInt (hval r) * R
      · rw [ite_eq_left ⟨rfl, hbd⟩]
        have hbdM : |ZSeg.val (right km) - ZSeg.val w| ≤ S.M :=
          abs_le_mul_N_of_le (hFin_val_lt r).le hbd S.nnR
        let e0 : Edge S := zip r (zip (ieval (shiftSubM S w) (right km)) w)
        let qSing : IPred (Edge S) := Knobs.plusIPred e0 (Knobs.emptyIPred (Edge S))
        have hq_iff (e : Edge S) : Truth (ieval qSing e) ↔ Truth (ieval (ieval (inPred S) km) e) ∧ right (right e) = w := by
          rw [truth_plusIPred, eq_false (truth_emptyIPred e), or_false, truth_inPred, hr_eq]
          constructor
          · rintro rfl; dsimp only [e0]; rw [left_zip, right_zip, left_zip, right_zip, shiftSubM_val S w _ hbdM]; exact ⟨⟨rfl, by ring⟩, rfl⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have hm_eq : left (right e) = ieval (shiftSubM S w) (right km) :=
              zseg_val_inj (by rw [shiftSubM_val S w _ hbdM, ← h2, h3]; ring)
            rw [← prod_eta e, ← prod_eta (right e), h1, hm_eq, h3]
        rw [hsub_layer_r (ieval (inPred S) km) (fun e he => by rw [((truth_inPred S km e).mp he).1, hr_eq]) qSing hq_iff]
        rw [hsing_st e0 qSing (fun e => by rw [truth_plusIPred, eq_false (truth_emptyIPred e), or_false]), hcf e0]
        simp only [e0, left_zip, right_zip, lt_irrefl, ite_false, and_self, ite_true]
      · rw [ite_eq_right (fun h : hFinSucc r = hFinSucc r ∧ _ => hbd h.2)]
        by_cases hbdM : |ZSeg.val (right km) - ZSeg.val w| ≤ S.M
        · let e0 : Edge S := zip r (zip (ieval (shiftSubM S w) (right km)) w)
          let qSing : IPred (Edge S) := Knobs.plusIPred e0 (Knobs.emptyIPred (Edge S))
          have hq_iff (e : Edge S) : Truth (ieval qSing e) ↔ Truth (ieval (ieval (inPred S) km) e) ∧ right (right e) = w := by
            rw [truth_plusIPred, eq_false (truth_emptyIPred e), or_false, truth_inPred, hr_eq]
            constructor
            · rintro rfl; dsimp only [e0]; rw [left_zip, right_zip, left_zip, right_zip, shiftSubM_val S w _ hbdM]; exact ⟨⟨rfl, by ring⟩, rfl⟩
            · rintro ⟨⟨h1, h2⟩, h3⟩
              have hm_eq : left (right e) = ieval (shiftSubM S w) (right km) :=
                zseg_val_inj (by rw [shiftSubM_val S w _ hbdM, ← h2, h3]; ring)
              rw [← prod_eta e, ← prod_eta (right e), h1, hm_eq, h3]
          rw [hsub_layer_r (ieval (inPred S) km) (fun e he => by rw [((truth_inPred S km e).mp he).1, hr_eq]) qSing hq_iff]
          rw [hsing_st e0 qSing (fun e => by rw [truth_plusIPred, eq_false (truth_emptyIPred e), or_false]), hcf e0]
          simp only [e0, left_zip, right_zip, lt_irrefl, ite_false, and_self, ite_true]
          have h1 := hU (zip (hFinCast r) (ieval (shiftSubM S w) (right km)))
          simp only [left_zip, right_zip, hFinCast_val r, shiftSubM_val S w _ hbdM, le_rfl, true_and, ite_eq_right hbd] at h1
          exact (sub_mem_bot.mp h1).symm
        · have hq_iff (e : Edge S) : Truth (ieval (Knobs.emptyIPred (Edge S)) e) ↔
              Truth (ieval (ieval (inPred S) km) e) ∧ right (right e) = w := by
            rw [eq_false (truth_emptyIPred e), false_iff]; rintro ⟨he, hw⟩
            obtain ⟨_, hsum⟩ := (truth_inPred S km e).mp he
            rw [hw] at hsum
            have hmem : |ZSeg.val (left (right e))| ≤ S.M :=
              abs_le_of_bounds (zseg_lo _) (zseg_hi (neg_le_self_of_nonneg S.nnM) _)
            exact hbdM (by rw [← hsum, add_sub_cancel_right]; exact hmem)
          rw [hsub_layer_r (ieval (inPred S) km) (fun e he => by rw [((truth_inPred S km e).mp he).1, hr_eq])
            (Knobs.emptyIPred (Edge S)) hq_iff]
          obtain ⟨q, hq, hq'⟩ := view_exists (projF S ((liftStepWire S r w).hom z))
          rw [← hq']; symm; refine view_eq_zero_iff.mpr ?_
          letI : κ.Ar (Edge S) := κ.arity (smEdge S)
          have h0 : C.act (0 : κ.Arr (Knobs.pi (fun _ : Edge S => V.wire)) V.wire) q = 0 := C.act_zero_map q
          change C.act (Knobs.subtotal V.wire (Knobs.emptyIPred (Edge S))) q ∈ C.repr ⊤ V.den
          rw [κ.coherent.subtotal_empty, h0]
          exact (C.repr ⊤ V.den).zero_mem

theorem liftStep_coordU_succ (r : Kset S) (w : Vset S) (m' : Mset S) (z : (Amb S).El ⊤) :
    coordU S (zip (hFinSucc r) m') ((liftStepWire S r w).hom z) =
      if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R then
        coordU S (zip (hFinCast r) (ieval (shiftSubM S w) m')) z
      else 0 := by
  rw [liftStepWire_coordU S r w (zip (hFinSucc r) m') z, left_zip, right_zip,
    ite_eq_right (by rw [hFinSucc_val r]; exact not_le.mpr (nat_lt_succ _))]
  by_cases h1 : |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R
  · rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left h1]
  · rw [ite_eq_right (fun h : hFinSucc r = hFinSucc r ∧ _ => h1 h.2), ite_eq_right h1]

theorem legal_liftStep_op (r : Kset S) :
    LegalFam (fun w : Vset S => (liftStepWire S r w).op) := by
  intro Q u
  have hlU : κ.arrSpace.plot (I := Q) (fun q => Law.code (liftStepUWire S r (ieval u q)).op) := by
    apply EnginePlot.Coherent.legal_tuple (κ.allWire.legal_all (Amb S).wire Q) (indexPlot_const Q (Node S))
      (fun _ => κ.arity (smNode S)) (row_const V.wire)
    intro P v k hk
    by_cases hneP : Nonempty P
    · obtain ⟨p0⟩ := hneP
      obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
      have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
      have hvu : IsInternal (A := P.obj) (fun p => ieval u (ieval v p)) := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
      obtain ⟨p1, hp1⟩ := internal_nat_le (internalComp (hval_internal (N + 1)) (internalComp in_left ⟨ka, rfl⟩))
        (internalConst P.obj (B := fixed ℕ) (hval r))
      obtain ⟨p2a, hp2a⟩ := internal_equal (Q := P) (internalComp in_left ⟨ka, rfl⟩) (hFinSucc r)
      obtain ⟨p2b, hp2b⟩ := internal_int_abs_le
        (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
          (internalComp CutSeq.zsegVal_internal (internalComp in_right ⟨ka, rfl⟩))
          (internalComp CutSeq.zsegVal_internal hvu))
        (internalConst P.obj (B := fixed ℤ) (hnatToInt (hval r) * R))
      obtain ⟨p2, hp2⟩ := internal_and_pred ⟨p2a, hp2a⟩ ⟨p2b, hp2b⟩
      have hp2' : ∀ p : P, Truth (ieval p2 p) ↔
          left (ieval ka p) = hFinSucc r ∧ |ZSeg.val (right (ieval ka p)) - ZSeg.val (ieval u (ieval v p))| ≤ hnatToInt (hval r) * R := hp2
      have hA : κ.arrSpace.plot (I := P) (fun p => Law.code (coordUWire S (ieval ka p)).op) :=
        EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
          (EnginePlot.Coherent.legal_eval (indexPlot_const P (Node S)) (fun _ => κ.arity (smNode S))
            (row_const V.wire) (boxedU_of_internal ⟨ka, rfl⟩))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op P)
      have hB : κ.arrSpace.plot (I := P) (fun p => Law.code
          (coordUWire S (zip (hFinCast r) (ieval (shiftSubM S (ieval u (ieval v p))) (right (ieval ka p))))).op) := by
        have hidx : IsInternal (A := P.obj) (fun p => zip (hFinCast r) (ieval (shiftSubMArr S) (zip (ieval u (ieval v p)) (right (ieval ka p))))) :=
          zip_internal (internalConst P.obj (hFinCast r))
            (internalComp ⟨shiftSubMArr S, rfl⟩ (zip_internal hvu (internalComp in_right ⟨ka, rfl⟩)))
        have h1 := EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
          (EnginePlot.Coherent.legal_eval (indexPlot_const P (Node S)) (fun _ => κ.arity (smNode S))
            (row_const V.wire) (boxedU_of_internal hidx))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op P)
        have heq : (fun p : P => Law.code (coordUWire S (zip (hFinCast r) (ieval (shiftSubM S (ieval u (ieval v p))) (right (ieval ka p))))).op) =
            (fun p : P => Law.code (coordUWire S (zip (hFinCast r) (ieval (shiftSubMArr S) (zip (ieval u (ieval v p)) (right (ieval ka p)))))).op) :=
          funext fun p => by rw [shiftSubM_eq_arr]
        exact heq ▸ h1
      have h0 := EnginePlot.Coherent.legal_zero (κ.allWire.legal_all (Amb S).wire P) (κ.allWire.legal_all V.wire P)
      have hElse : κ.arrSpace.plot (I := P) (fun p => Law.code
          ((if left (k p) = hFinSucc r ∧ |ZSeg.val (right (k p)) - ZSeg.val (ieval u (ieval v p))| ≤ hnatToInt (hval r) * R then
            coordUWire S (zip (hFinCast r) (ieval (shiftSubM S (ieval u (ieval v p))) (right (k p))))
          else zeroCoordWire S).op)) :=
        κ.arrSpace.patch p2 hB h0
          (fun p hp => by rw [hkeq p, ite_eq_left ((hp2' p).mp hp)])
          (fun p hp => by rw [hkeq p, ite_eq_right (mt (hp2' p).mpr hp)]; rfl)
      exact κ.arrSpace.patch p1 hA hElse
        (fun p hp => by dsimp only; rw [hkeq p, ite_eq_left ((hp1 p).mp hp)])
        (fun p hp => by dsimp only; rw [hkeq p, ite_eq_right (mt (hp1 p).mpr hp)])
    · exact κ.arrSpace.empty hneP _
  have hlF : κ.arrSpace.plot (I := Q) (fun q => Law.code (liftStepFWire S r (ieval u q)).op) := by
    apply EnginePlot.Coherent.legal_tuple (κ.allWire.legal_all (Amb S).wire Q) (indexPlot_const Q (Edge S))
      (fun _ => κ.arity (smEdge S)) (row_const V.wire)
    intro P v k hk
    by_cases hneP : Nonempty P
    · obtain ⟨p0⟩ := hneP
      obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
      have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
      have hvu : IsInternal (A := P.obj) (fun p => ieval u (ieval v p)) := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
      obtain ⟨p1, hp1⟩ := internal_nat_lt (internalComp (hval_internal N) (internalComp in_left ⟨ka, rfl⟩))
        (internalConst P.obj (B := fixed ℕ) (hval r))
      obtain ⟨p2a, hp2a⟩ := internal_equal (Q := P) (internalComp in_left ⟨ka, rfl⟩) r
      obtain ⟨p2b, hp2b⟩ := internal_equal_pair (internalComp in_right (internalComp in_right ⟨ka, rfl⟩)) hvu
      obtain ⟨p2, hp2⟩ := internal_and_pred ⟨p2a, hp2a⟩ ⟨p2b, hp2b⟩
      have hA : κ.arrSpace.plot (I := P) (fun p => Law.code (coordFWire S (ieval ka p)).op) :=
        EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
          (EnginePlot.Coherent.legal_eval (indexPlot_const P (Edge S)) (fun _ => κ.arity (smEdge S))
            (row_const V.wire) (boxedU_of_internal ⟨ka, rfl⟩))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Edge S => V.wire))).legal_all (projFWire S).op P)
      have hB : κ.arrSpace.plot (I := P) (fun p => Law.code (coordUWire S (zip (hFinCast r) (left (right (ieval ka p))))).op) := by
        have hidx := zip_internal (internalConst P.obj (hFinCast r)) (internalComp in_left (internalComp in_right ⟨ka, rfl⟩))
        exact EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P)
          (EnginePlot.Coherent.legal_eval (indexPlot_const P (Node S)) (fun _ => κ.arity (smNode S))
            (row_const V.wire) (boxedU_of_internal hidx))
          ((κ.allArr (Amb S).wire (Knobs.pi (fun _ : Node S => V.wire))).legal_all (projUWire S).op P)
      have h0 := EnginePlot.Coherent.legal_zero (κ.allWire.legal_all (Amb S).wire P) (κ.allWire.legal_all V.wire P)
      have hElse : κ.arrSpace.plot (I := P) (fun p => Law.code
          ((if left (k p) = r ∧ right (right (k p)) = ieval u (ieval v p) then
            coordUWire S (zip (hFinCast r) (left (right (k p))))
          else zeroCoordWire S).op)) :=
        κ.arrSpace.patch p2 hB h0
          (fun p hp => by rw [hkeq p, ite_eq_left ((hp2 p).mp hp)])
          (fun p hp => by rw [hkeq p, ite_eq_right (mt (hp2 p).mpr hp)]; rfl)
      exact κ.arrSpace.patch p1 hA hElse
        (fun p hp => by dsimp only; rw [hkeq p, ite_eq_left ((hp1 p).mp hp)])
        (fun p hp => by dsimp only; rw [hkeq p, ite_eq_right (mt (hp1 p).mpr hp)])
    · exact κ.arrSpace.empty hneP _
  have hp1 := EnginePlot.Coherent.legal_pair (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    (κ.allWire.legal_all _ Q) hlU hlF
  exact EnginePlot.Coherent.legal_pair (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
    (κ.allWire.legal_all _ Q) ((κ.allArr _ _).legal_all (projXWire S).op Q) hp1

theorem legal_liftStep_image_aux (r : Kset S) :
    LegalFam (fun w : Vset S => ((liftStepWire S r w).hom.image (GtrZ S (S.E r w) (hFinCast r))).zone) := by
  intro Q u
  have hG := (legal_GtrZ_param S (S.legal_E r) (internalConst (Vset S) (hFinCast r))) Q u
  have hOp := legal_liftStep_op S r Q u
  have him := C.legal_imageZone (fun _ => (Amb S).wire) (fun _ => (Amb S).wire) _ _
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hG hOp
  have hp := C.legal_prodZone (fun _ => (Amb S).wire) (fun _ => (Amb S).wire) _ (fun _ => (Amb S).den)
    (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all _ Q)
  have hsum := C.legal_imageZone (fun _ => Knobs.prod (Amb S).wire (Amb S).wire) (fun _ => (Amb S).wire) _
    (fun _ => Knobs.add (Amb S).wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp ((κ.allArr _ _).legal_all _ Q)
  convert hsum using 1; funext q; congr 1
  exact Hom.wireMap_image_zone (liftStepWire S r (ieval u q)) (GtrZ S (S.E r (ieval u q)) (hFinCast r))

theorem cumPortsErr_E_approx_aux (r : Kset S) :
    ∃ u, Approx (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r)) u := by
  have smP3 : G.Small (ProdObj (ProdObj (Vset S) (Kset S)) (Vset S)) := prod_small (prod_small S.smV S.smN) S.smV
  have hZ : LegalFam (fun p : ProdObj (ProdObj (Vset S) (Kset S)) (Vset S) => (S.E r (left (left p))).zone) :=
    legalFam_comp (S.legal_E r) (internalComp in_left in_left)
  have hkv : IsInternal (A := ProdObj (ProdObj (Vset S) (Kset S)) (Vset S)) (B := ProdObj (Kset S) (Vset S))
      (fun p => zip (right (left p)) (right p)) :=
    zip_internal (internalComp in_right in_left) in_right
  have hA : LegalFam (fun p : ProdObj (ProdObj (Vset S) (Kset S)) (Vset S) =>
      (S.A (right (left p)) (ZSeg.val (right p) + 1)).zone) := by
    have h1 := legalFam_comp S.legal_A_val_add_one hkv
    convert h1 using 1; funext p; simp only [left_zip, right_zip]
  have hA' : LegalFam (fun p : ProdObj (ProdObj (Vset S) (Kset S)) (Vset S) =>
      (S.A' (right (left p)) (-ZSeg.val (right p))).zone) := by
    have h1 := legalFam_comp S.legal_A'_neg_val hkv
    convert h1 using 1; funext p; simp only [left_zip, right_zip]
  have hports := approx_subLeak_of_legal (small_testable smP3) hZ
    (legalFam_sup_sub (legalFam_inf_sub hZ hA) (legalFam_inf_sub hZ hA'))
  have hstep : ∃ u, Approx (I := ProdObj (Vset S) (Kset S)) (fun wk => S.stepPortsErr (S.E r (left wk)) (right wk)) u := by
    obtain ⟨u, hu⟩ := approx_hsum S.smV hports
    exact ⟨u, fun wk => by simpa only [CutSeq.stepPortsErr, portsLeak, left_zip, right_zip] using hu wk⟩
  have hpred := internal_nat_lt (internalComp (hval_internal N) in_right)
    (internalConst (ProdObj (Vset S) (Kset S)) (B := fixed ℕ) (hval (hFinCast r)))
  have hite := approx_ite hpred hstep (approx_const _ 0)
  obtain ⟨u, hu⟩ := approx_hsum S.smN hite
  exact ⟨u, fun w => by simpa only [cumPortsErr, left_zip, right_zip] using hu w⟩

/-- **Theorem 5 (`Rtr_backward_leak`)**: For every `r : Kset S` and `m' : Mset S`,
    `subLeak (Rtr S (succ r) m') (⋁_w (Rtr S (cast r) (m' - w) ⊓ S.E r w)) ≤ stepLiftErr S r`! -/
theorem Rtr_backward_leak (r : Kset S) (m' : Mset S)
    (hleg : LegalFam (fun w : Vset S =>
      (if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R
       then Rtr S (hFinCast r) (ieval (shiftSubM S w) m') ⊓ S.E r w else ⊥).zone)) :
    subLeak (Rtr S (hFinSucc r) m')
      (subJoin S.smV (fun w =>
        if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R
        then Rtr S (hFinCast r) (ieval (shiftSubM S w) m') ⊓ S.E r w else ⊥) hleg) ≤
      stepLiftErr S r := by
  -- Define `H_r := subJoin_{w : Vset S} ((liftStepWire S r w).hom.image (GtrZ S (S.E r w) (cast r))) ≤ Gtr S (succ r)`!
  have hL_leg : LegalFam (fun w : Vset S => ((liftStepWire S r w).hom.image (GtrZ S (S.E r w) (hFinCast r))).zone) :=
    legal_liftStep_image_aux S r
  let H_r : (Amb S).Sub := subJoin S.smV (fun w => (liftStepWire S r w).hom.image (GtrZ S (S.E r w) (hFinCast r))) hL_leg
  have hH_le : H_r ≤ Gtr S (hFinSucc r) := subJoin_le S.smV fun w => liftStep_maps_Gtr S r w
  -- 1. Lower bound on `H_r.dim` via `projX.image H_r`:
  have hH_dim : V.dim - S.stepCompErr r -
      cardM S * hsum (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r)) ≤ H_r.dim := by
    have h1 : ((projX S).image H_r).dim ≤ H_r.dim := by
      have hr := dim_inf_ker_add_image (projX S) H_r
      linarith [sub_dim_nonneg (H_r ⊓ ker (projX S))]
    have h2 : subLeak ⊤ ((projX S).image H_r) ≤
        S.stepCompErr r + cardM S * hsum (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r)) := by
      -- Compare `⊤ → subJoin_w (E r w) → subJoin_w ((projX).image (GtrZ (E r w) (cast r))) ≤ (projX).image H_r`!
      have him_leg : LegalFam (fun w : Vset S => ((projX S).image (GtrZ S (S.E r w) (hFinCast r))).zone) :=
        S.legal_projX_GtrZ_E r
      have hsub_im : subJoin S.smV (fun w => (projX S).image (GtrZ S (S.E r w) (hFinCast r))) him_leg ≤ (projX S).image H_r := by
        apply subJoin_le S.smV; intro w
        apply sub_le_iff_top.mpr; intro x hx
        obtain ⟨z, hz, rfl⟩ := (Hom.mem_image _ _ x).mp hx
        refine (Hom.mem_image _ _ _).mpr ⟨(liftStepWire S r w).hom z,
          (le_subJoin S.smV _ hL_leg w) ((Hom.mem_image _ _ _).mpr ⟨z, hz, rfl⟩),
          liftStepWire_projX S r w z⟩
      have htri := subLeak_triangle (⊤ : V.Sub) (subJoin S.smV (S.E r) (S.legal_E r)) ((projX S).image H_r)
      have ht1 : subLeak (⊤ : V.Sub) (subJoin S.smV (S.E r) (S.legal_E r)) ≤ S.stepCompErr r := by
        have hsp := step_spectral_decomp S ⊤ r
        have htopE : LegalFam (fun w : Vset S => ((⊤ : V.Sub) ⊓ S.E r w).zone) :=
          legalFam_inf_sub (legalFam_const_sub ⊤) (S.legal_E r)
        have heq : subJoin S.smV (fun w => (⊤ : V.Sub) ⊓ S.E r w) htopE = subJoin S.smV (S.E r) (S.legal_E r) := by
          apply le_antisymm
          · apply subJoin_le S.smV; intro w; rw [top_inf_eq]; exact le_subJoin S.smV (S.E r) (S.legal_E r) w
          · apply subJoin_le S.smV; intro w
            have h1 := le_subJoin S.smV (fun u => (⊤ : V.Sub) ⊓ S.E r u) htopE w
            rwa [top_inf_eq] at h1
        rw [heq] at hsp
        exact hsp.trans (S.stepPortsErr_top_le_compErr r)
      have ht2 : subLeak (subJoin S.smV (S.E r) (S.legal_E r)) ((projX S).image H_r) ≤
          cardM S * hsum (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r)) := by
        refine (subLeak_mono_right _ hsub_im).trans ?_
        refine (subJoin_leak_le S.smV (S.legal_E r) him_leg).trans ?_
        have hstep_b (w : Vset S) :
            subLeak (S.E r w) ((projX S).image (GtrZ S (S.E r w) (hFinCast r))) ≤
            cardM S * cumPortsErr S (S.E r w) (hFinCast r) :=
          GtrZ_image_leak_le S (S.E r w) (hFinCast r)
        have hlhs_app := S.leak_E_GtrZ_approx r
        have hrhs_app := cumPortsErr_E_approx_aux S r
        obtain ⟨u, hu⟩ := hrhs_app
        have hmul_app : ∃ a, Approx (fun w : Vset S => cardM S * cumPortsErr S (S.E r w) (hFinCast r)) a := by
          obtain ⟨a, ha⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y)
            (internalConst (Vset S) (B := fixed ℝ) (cardM S).val) ⟨u, rfl⟩
          exact ⟨a, fun w => by
            change G.Tiny (ieval a w - (cardM S).val * (cumPortsErr S (S.E r w) (hFinCast r)).val)
            rw [← congrFun ha w]
            change G.Tiny ((cardM S).val * ieval u w - (cardM S).val * (cumPortsErr S (S.E r w) (hFinCast r)).val)
            rw [← mul_sub, mul_comm]; exact tiny_mul_mod (hu w) (mod_mem (cardM S).property)⟩
        exact (hsum_le S.smV hlhs_app hmul_app hstep_b).trans_eq
          (hsum_mul_left S.smV (cardM S) ⟨u, hu⟩)
      linarith
    rw [top_subLeak] at h2
    linarith
  -- 2. Upper bound on `subLeak (Gtr S (succ r)) H_r ≤ stepLiftErr S r`!
  have hleak_H : subLeak (Gtr S (hFinSucc r)) H_r ≤ stepLiftErr S r := by
    unfold subLeak; rw [inf_of_le_right hH_le]
    have hd := Gtr_dim_le S (hFinSucc r)
    unfold stepLiftErr cumCompErr at *
    linarith
  -- 3. Image of `H_r` under `coordU (succ r, m')` lands INSIDE `subJoin_w (Rtr (cast r) (m' - w) ⊓ E r w)`!
  have him_H : (coordU S (zip (hFinSucc r) m')).image H_r ≤
      subJoin S.smV (fun w =>
        if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R
        then Rtr S (hFinCast r) (ieval (shiftSubM S w) m') ⊓ S.E r w else ⊥) hleg := by
    apply (image_le_iff _).mpr
    apply subJoin_le S.smV; intro w
    apply (image_le_iff _).mpr
    apply sub_le_iff_top.mpr; intro z hz
    rw [Hom.mem_preimage, Hom.mem_preimage, liftStep_coordU_succ S r w m' z]
    by_cases hbd : |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R
    · rw [ite_eq_left hbd]
      have hle_j := le_subJoin S.smV _ hleg w
      rw [ite_eq_left hbd] at hle_j
      apply hle_j
      refine Sub.mem_inf.mpr ⟨(Hom.mem_image _ _ _).mpr ⟨z, GtrZ_le_Gtr S (S.E r w) (hFinCast r) hz, rfl⟩, ?_⟩
      have hU := ((mem_GtrZ S).mp hz).2.1 (zip (hFinCast r) (ieval (shiftSubM S w) m'))
      simp only [left_zip, right_zip, hFinCast_val r, le_rfl, true_and] at hU
      have hbdM : |ZSeg.val m' - ZSeg.val w| ≤ S.M :=
        abs_le_mul_N_of_le (hFin_val_lt r).le hbd S.nnR
      rw [shiftSubM_val S w m' hbdM, ite_eq_left hbd] at hU
      exact hU
    · rw [ite_eq_right hbd]; exact sub_mem_zero _
  exact (subLeak_mono_right _ him_H).trans ((leak_image_le _ _ _).trans hleak_H)

end MainTheorems

end DpMain

namespace DpCore.CutSeq
open DpConstruct DpKerAndLift DpMain
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

theorem cumCompErr_term_approx (r : Tset S) :
    ∃ u, Approx (I := Kset S) (fun k => if hval k < hval r then S.stepCompErr k else 0) u := by
  have heq : (fun k : Kset S => @ite G.R (hval k < hval r) (Classical.propDecidable _) (S.stepCompErr k) 0) =
      (fun k : Kset S => if hval k < hval r then S.stepCompErr k else 0) :=
    funext fun k => by split_ifs <;> rfl
  exact heq ▸ approx_ite (internal_nat_lt (hval_internal N) (internalConst (Kset S) (B := fixed ℕ) (hval r)))
    S.stepCompErr_approx (approx_const _ 0)

theorem cumCompErr_nonneg (r : Tset S) : 0 ≤ cumCompErr S r := by
  unfold cumCompErr
  refine (hsum_zero S.smN).symm.trans_le (hsum_le S.smN (approx_const _ 0) (S.cumCompErr_term_approx r) fun k => ?_)
  split_ifs
  · exact S.stepCompErr_nonneg k
  · exact le_rfl

theorem cumCompErr_mono_step (r : Kset S) :
    cumCompErr S (hFinCast r) ≤ cumCompErr S (hFinSucc r) := by
  unfold cumCompErr
  refine hsum_le S.smN (S.cumCompErr_term_approx (hFinCast r)) (S.cumCompErr_term_approx (hFinSucc r)) fun k => ?_
  rw [hFinCast_val r, hFinSucc_val r]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h1.trans (nat_lt_succ _))).elim
  · exact S.stepCompErr_nonneg k
  · exact le_rfl

theorem cumPortsErr_term_approx (Z : V.Sub) (r : Tset S) :
    ∃ u, Approx (I := Kset S) (fun k => if hval k < hval r then S.stepPortsErr Z k else 0) u := by
  have heq : (fun k : Kset S => @ite G.R (hval k < hval r) (Classical.propDecidable _) (S.stepPortsErr Z k) 0) =
      (fun k : Kset S => if hval k < hval r then S.stepPortsErr Z k else 0) :=
    funext fun k => by split_ifs <;> rfl
  exact heq ▸ approx_ite (internal_nat_lt (hval_internal N) (internalConst (Kset S) (B := fixed ℕ) (hval r)))
    (S.stepPortsErr_approx Z) (approx_const _ 0)

theorem cumPortsErr_nonneg (Z : V.Sub) (r : Tset S) : 0 ≤ cumPortsErr S Z r := by
  unfold cumPortsErr
  refine (hsum_zero S.smN).symm.trans_le (hsum_le S.smN (approx_const _ 0) (S.cumPortsErr_term_approx Z r) fun k => ?_)
  split_ifs
  · exact S.stepPortsErr_nonneg Z k
  · exact le_rfl

theorem cumPortsErr_E_approx (r : Kset S) :
    ∃ u, Approx (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r)) u :=
  cumPortsErr_E_approx_aux S r

theorem mul_cumPortsErr_E_approx (r : Kset S) :
    ∃ u, Approx (I := Vset S) (fun w => cardM S * cumPortsErr S (S.E r w) (hFinCast r)) u :=
  approx_mul (cardM S) (S.cumPortsErr_E_approx r)

theorem cumPortsErr_E_sum_nonneg (r : Kset S) :
    0 ≤ hsum (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r)) :=
  (hsum_zero S.smV).symm.trans_le (hsum_le S.smV (approx_const _ 0) (S.cumPortsErr_E_approx r) fun w => S.cumPortsErr_nonneg _ _)

theorem stepLiftErr_nonneg (r : Kset S) : 0 ≤ stepLiftErr S r := by
  unfold stepLiftErr
  have h1 := S.stepCompErr_nonneg r
  have h2 := S.cumCompErr_nonneg (hFinSucc r)
  have h3 := S.cumPortsErr_E_sum_nonneg r
  have hm := cardM_nonneg S
  nlinarith

theorem legal_Rtr_shift_inf_E (r : Kset S) (m' : Mset S) :
    LegalFam (fun w : Vset S =>
      (if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R
       then Rtr S (hFinCast r) (ieval (shiftSubM S w) m') ⊓ S.E r w else ⊥).zone) := by
  have hsh : IsInternal (A := Vset S) (B := Mset S) (fun w => ieval (shiftSubM S w) m') := by
    have h1 := internalComp ⟨shiftSubMArr S, rfl⟩ (zip_internal (internalId (Vset S)) (internalConst (Vset S) m'))
    convert h1 using 1; funext w; exact shiftSubM_eq_arr S w m'
  have hR : LegalFam (fun w : Vset S => (Rtr S (hFinCast r) (ieval (shiftSubM S w) m')).zone) :=
    legalFam_comp (S.legal_Rtr (hFinCast r)) hsh
  have hp := internal_int_abs_le
    (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
      (internalConst (Vset S) (B := fixed ℤ) (ZSeg.val m')) CutSeq.zsegVal_internal)
    (internalConst (Vset S) (B := fixed ℤ) (hnatToInt (hval r) * R))
  convert legalFam_ite_sub hp (legalFam_inf_sub hR (S.legal_E r)) (legalFam_const_sub ⊥)

theorem Rtr_dim_approx (r : Tset S) :
    ∃ u, Approx (I := Mset S) (fun m => (Rtr S r m).dim) u :=
  approx_dim_of_legal (small_testable S.smM) (S.legal_Rtr r)

theorem Rtr_dim_add_const_approx (r : Tset S) (c : G.R) :
    ∃ u, Approx (I := Mset S) (fun m => (Rtr S r m).dim + c) u :=
  approx_add (S.Rtr_dim_approx r) (approx_const _ c)

theorem Rtr_ge_dim_approx (r : Tset S) (t : Hy ℤ) :
    ∃ u, Approx (I := Mset S) (fun m => (if t ≤ ZSeg.val m then Rtr S r m else ⊥).dim) u := by
  have hleg : LegalFam (fun m : Mset S => (if t ≤ ZSeg.val m then Rtr S r m else ⊥).zone) := by
    convert legalFam_ite_sub (internal_int_le (internalConst _ (B := fixed ℤ) t) CutSeq.zsegVal_internal)
      (S.legal_Rtr r) (legalFam_const_sub ⊥)
  exact approx_dim_of_legal (small_testable S.smM) hleg

theorem Rtr_lt_dim_approx (r : Tset S) (t : Hy ℤ) :
    ∃ u, Approx (I := Mset S) (fun m => (if ZSeg.val m < t then Rtr S r m else ⊥).dim) u := by
  have hleg : LegalFam (fun m : Mset S => (if ZSeg.val m < t then Rtr S r m else ⊥).zone) := by
    convert legalFam_ite_sub (internal_int_lt CutSeq.zsegVal_internal (internalConst _ (B := fixed ℤ) t))
      (S.legal_Rtr r) (legalFam_const_sub ⊥)
  exact approx_dim_of_legal (small_testable S.smM) hleg

theorem Rtr_ge_leak_const_approx (r : Tset S) (t : Hy ℤ) (W : V.Sub) :
    ∃ u, Approx (I := Mset S) (fun m => subLeak (if t ≤ ZSeg.val m then Rtr S r m else ⊥) W) u := by
  have hleg : LegalFam (fun m : Mset S => (if t ≤ ZSeg.val m then Rtr S r m else ⊥).zone) := by
    convert legalFam_ite_sub (internal_int_le (internalConst _ (B := fixed ℤ) t) CutSeq.zsegVal_internal)
      (S.legal_Rtr r) (legalFam_const_sub ⊥)
  exact approx_subLeak_of_legal (small_testable S.smM) hleg (legalFam_const_sub W)

theorem Rtr_inf_E_approx (k : Kset S) :
    ∃ u, Approx (I := ProdObj (Mset S) (Vset S))
      (fun mw => (Rtr S (hFinCast k) (left mw) ⊓ S.E k (right mw)).dim) u := by
  have smMV : G.Small (ProdObj (Mset S) (Vset S)) := prod_small S.smM S.smV
  exact approx_dim_of_legal (small_testable smMV)
    (legalFam_inf_sub (legalFam_comp (S.legal_Rtr (hFinCast k)) in_left) (legalFam_comp (S.legal_E k) in_right))

theorem Rtr_inf_E_masked_approx (k : Kset S) :
    ∃ u, Approx (I := ProdObj (Mset S) (Vset S))
      (fun mw => if |ZSeg.val (left mw)| ≤ hnatToInt (hval k) * R
        then (Rtr S (hFinCast k) (left mw) ⊓ S.E k (right mw)).dim else 0) u := by
  obtain ⟨u, hu⟩ := approx_ite (internal_int_abs_le (internalComp CutSeq.zsegVal_internal in_left)
    (internalConst _ (B := fixed ℤ) (hnatToInt (hval k) * R))) (S.Rtr_inf_E_approx k) (approx_const _ 0)
  exact ⟨u, fun mw => by convert hu mw⟩

theorem Rtr_inf_E_sumV_approx (k : Kset S) :
    ∃ u, Approx (I := Mset S) (fun m => hsum (I := Vset S) (fun w => (Rtr S (hFinCast k) m ⊓ S.E k w).dim)) u := by
  obtain ⟨u, hu⟩ := approx_hsum S.smV (S.Rtr_inf_E_approx k)
  exact ⟨u, fun m => by simpa only [left_zip, right_zip] using hu m⟩

theorem shift_pair_approx (k : Kset S) :
    ∃ u, Approx (I := ProdObj (Mset S) (Vset S))
      (fun mw => if |ZSeg.val (left mw) - ZSeg.val (right mw)| ≤ hnatToInt (hval k) * R
        then (Rtr S (hFinCast k) (ieval (shiftSubM S (right mw)) (left mw)) ⊓ S.E k (right mw)).dim else 0) u := by
  have smMV : G.Small (ProdObj (Mset S) (Vset S)) := prod_small S.smM S.smV
  have hsh : IsInternal (A := ProdObj (Mset S) (Vset S)) (B := Mset S)
      (fun mw => ieval (shiftSubM S (right mw)) (left mw)) := by
    have h1 := internalComp ⟨shiftSubMArr S, rfl⟩ (zip_internal in_right in_left)
    convert h1 using 1; funext mw; exact shiftSubM_eq_arr S (right mw) (left mw)
  have hdim := approx_dim_of_legal (small_testable smMV)
    (legalFam_inf_sub (legalFam_comp (S.legal_Rtr (hFinCast k)) hsh) (legalFam_comp (S.legal_E k) in_right))
  obtain ⟨u, hu⟩ := approx_ite (internal_int_abs_le
    (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
      (internalComp CutSeq.zsegVal_internal in_left) (internalComp CutSeq.zsegVal_internal in_right))
    (internalConst _ (B := fixed ℤ) (hnatToInt (hval k) * R))) hdim (approx_const _ 0)
  exact ⟨u, fun mw => by convert hu mw⟩

theorem shift_sum_approx (k : Kset S) :
    ∃ u, Approx (I := Mset S) (fun m' => hsum (I := Vset S) (fun w =>
      if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval k) * R
      then (Rtr S (hFinCast k) (ieval (shiftSubM S w) m') ⊓ S.E k w).dim else 0)) u := by
  obtain ⟨u, hu⟩ := approx_hsum S.smV (S.shift_pair_approx k)
  exact ⟨u, fun m' => by simpa only [left_zip, right_zip] using hu m'⟩

theorem shift_sum_add_const_approx (k : Kset S) :
    ∃ u, Approx (I := Mset S) (fun m' => hsum (I := Vset S) (fun w =>
      if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval k) * R
      then (Rtr S (hFinCast k) (ieval (shiftSubM S w) m') ⊓ S.E k w).dim else 0) + stepLiftErr S k) u :=
  approx_add (S.shift_sum_approx k) (approx_const _ _)

theorem Rtr_sum_dim_approx {n : Hy ℕ} (emb : Arr (HFin (n + 1)) (Tset S)) :
    ∃ u, Approx (I := HFin (n + 1)) (fun i => hsum (I := Mset S) (fun m => (Rtr S (ieval emb i) m).dim)) u := by
  have smTM : G.Small (ProdObj (Tset S) (Mset S)) := prod_small S.smN1 S.smM
  have h1 : ∃ u, Approx (I := Tset S) (fun t => hsum (I := Mset S) (fun m => (Rtr S t m).dim)) u := by
    obtain ⟨u, hu⟩ := approx_hsum S.smM (approx_dim_of_legal (small_testable smTM) (legal_Rtr_pair S))
    exact ⟨u, fun t => by simpa only [left_zip, right_zip] using hu t⟩
  exact approx_comp h1 ⟨emb, rfl⟩

theorem Rtr_sum_dim_step_approx {n : Hy ℕ} (emb : Arr (HFin (n + 1)) (Tset S)) :
    ∃ u, Approx (I := HFin n) (fun i =>
      hsum (I := Mset S) (fun m => (Rtr S (ieval emb (hFinSucc i)) m).dim) -
      hsum (I := Mset S) (fun m => (Rtr S (ieval emb (hFinCast i)) m).dim)) u :=
  approx_sub (approx_comp (S.Rtr_sum_dim_approx emb) (hFinSucc_internal n))
    (approx_comp (S.Rtr_sum_dim_approx emb) (hFinCast_internal n))

theorem stepLiftErr_approx : ∃ u, Approx (I := Kset S) (stepLiftErr S) u := by
  have hcum_T : ∃ u, Approx (I := Tset S) (cumCompErr S) u := by
    have hpred := internal_nat_lt (internalComp (hval_internal N) in_right) (internalComp (hval_internal (N + 1)) in_left)
    obtain ⟨u, hu⟩ := approx_hsum S.smN (approx_ite hpred (approx_comp S.stepCompErr_approx in_right) (approx_const _ 0))
    exact ⟨u, fun t => by simpa only [cumCompErr, left_zip, right_zip] using hu t⟩
  have smK : G.Small (Kset S) := S.smN
  have smV : G.Small (Vset S) := S.smV
  have smP4 : G.Small (ProdObj (ProdObj (ProdObj (Kset S) (Vset S)) (Kset S)) (Vset S)) :=
    prod_small (prod_small (prod_small smK smV) smK) smV
  have hE_pair : LegalFam (fun rw : ProdObj (Kset S) (Vset S) => (S.E (left rw) (right rw)).zone) := by
    intro Q u
    have hk := internalComp in_left ⟨u, rfl⟩
    have hv := internalComp CutSeq.zsegVal_internal (internalComp in_right ⟨u, rfl⟩)
    have hnv : IsInternal (A := Q.obj) (B := fixed ℤ) (fun q => -ZSeg.val (right (ieval u q))) := by
      obtain ⟨a, ha⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b) (internalConst Q.obj (B := fixed ℤ) 0) hv
      refine ⟨a, funext fun q => ?_⟩
      have hsub0 (z0 : Hy ℤ) : hyMap₂ (fun x y : ℤ => x - y) 0 z0 = -z0 := by
        obtain ⟨j, fz, rfl⟩ := hy_single_germ z0
        rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm, hyMap₂_germ]
        change germ j _ = hyMap (fun x : ℤ => -x) (germ j fz)
        rw [hyMap_germ]; exact germ_eq.mpr (Eventually.of_forall fun _ => zero_sub _)
      exact (hsub0 _).symm.trans (congrFun ha q)
    have hA1 := S.legalA Q _ _ hk hv; have hA2 := S.legalA' Q _ _ hk hnv
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hA1 hA2
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _ (fun _ => Knobs.sub V.wire)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _ (fun _ => Knobs.fst V.wire V.wire)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc ((κ.allArr _ _).legal_all _ Q)
  have hZ : LegalFam (fun p : ProdObj (ProdObj (ProdObj (Kset S) (Vset S)) (Kset S)) (Vset S) =>
      (S.E (left (left (left p))) (right (left (left p)))).zone) :=
    legalFam_comp hE_pair (internalComp in_left in_left)
  have hkv4 : IsInternal (A := ProdObj (ProdObj (ProdObj (Kset S) (Vset S)) (Kset S)) (Vset S)) (B := ProdObj (Kset S) (Vset S))
      (fun p => zip (right (left p)) (right p)) :=
    zip_internal (internalComp in_right in_left) in_right
  have hA : LegalFam (fun p : ProdObj (ProdObj (ProdObj (Kset S) (Vset S)) (Kset S)) (Vset S) =>
      (S.A (right (left p)) (ZSeg.val (right p) + 1)).zone) := by
    have h1 := legalFam_comp S.legal_A_val_add_one hkv4
    convert h1 using 1; funext p; simp only [left_zip, right_zip]
  have hA' : LegalFam (fun p : ProdObj (ProdObj (ProdObj (Kset S) (Vset S)) (Kset S)) (Vset S) =>
      (S.A' (right (left p)) (-ZSeg.val (right p))).zone) := by
    have h1 := legalFam_comp S.legal_A'_neg_val hkv4
    convert h1 using 1; funext p; simp only [left_zip, right_zip]
  have hports := approx_subLeak_of_legal (small_testable smP4) hZ
    (legalFam_sup_sub (legalFam_inf_sub hZ hA) (legalFam_inf_sub hZ hA'))
  have hstep : ∃ u, Approx (I := ProdObj (ProdObj (Kset S) (Vset S)) (Kset S))
      (fun rwk => S.stepPortsErr (S.E (left (left rwk)) (right (left rwk))) (right rwk)) u := by
    obtain ⟨u, hu⟩ := approx_hsum smV hports
    exact ⟨u, fun rwk => by simpa only [CutSeq.stepPortsErr, portsLeak, left_zip, right_zip] using hu rwk⟩
  have hpred : ∃ q : Arr (ProdObj (ProdObj (Kset S) (Vset S)) (Kset S)) (fixed Prop),
      ∀ rwk, Truth (ieval q rwk) ↔ hval (right rwk) < hval (left (left rwk)) :=
    internal_nat_lt (internalComp (hval_internal N) in_right)
      (internalComp (hval_internal N) (internalComp in_left in_left))
  have hcum_rw : ∃ u, Approx (I := ProdObj (Kset S) (Vset S))
      (fun rw => cumPortsErr S (S.E (left rw) (right rw)) (hFinCast (left rw))) u := by
    obtain ⟨u, hu⟩ := approx_hsum smK (approx_ite hpred hstep (approx_const _ 0))
    exact ⟨u, fun rw => by simpa only [cumPortsErr, hFinCast_val, left_zip, right_zip] using hu rw⟩
  have hsum_r : ∃ u, Approx (I := Kset S)
      (fun r => hsum (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r))) u := by
    obtain ⟨u, hu⟩ := approx_hsum smV hcum_rw
    exact ⟨u, fun r => by simpa only [left_zip, right_zip] using hu r⟩
  exact approx_add (approx_add S.stepCompErr_approx (approx_mul (2 * cardM S) (approx_comp hcum_T (hFinSucc_internal N))))
    (approx_mul (cardM S) hsum_r)

theorem sumDimErr_term_approx :
    ∃ u, Approx (I := Kset S) (fun k => 2 * cardM S * S.stepCompErr k + cardM S * stepLiftErr S k) u :=
  approx_add (approx_mul (2 * cardM S) S.stepCompErr_approx) (approx_mul (cardM S) S.stepLiftErr_approx)

theorem sumDimErr_ite_approx (r : Tset S) :
    ∃ u, Approx (I := Kset S) (fun k => if hval k < hval r
      then 2 * cardM S * S.stepCompErr k + cardM S * stepLiftErr S k else 0) u := by
  have heq : (fun k : Kset S => @ite G.R (hval k < hval r) (Classical.propDecidable _)
      (2 * cardM S * S.stepCompErr k + cardM S * stepLiftErr S k) 0) =
      (fun k : Kset S => if hval k < hval r
      then 2 * cardM S * S.stepCompErr k + cardM S * stepLiftErr S k else 0) :=
    funext fun k => by split_ifs <;> rfl
  exact heq ▸ approx_ite (internal_nat_lt (hval_internal N) (internalConst _ (B := fixed ℕ) (hval r)))
    S.sumDimErr_term_approx (approx_const _ 0)

theorem sumDimErr_step_approx {n : Hy ℕ} (embK : Arr (HFin n) (Kset S)) :
    ∃ u, Approx (I := HFin n) (fun i =>
      2 * cardM S * S.stepCompErr (ieval embK i) + cardM S * stepLiftErr S (ieval embK i)) u :=
  approx_comp S.sumDimErr_term_approx ⟨embK, rfl⟩

/-- Cyclic shift `(m, w) ↦ (m + sg * w) mod (2M + 1)` on `ProdObj (Mset S) (Vset S) → Mset S` without `prodTok`. -/
private theorem exists_cyclic_shift_pair :
    ∃ (fAdd fSub : Arr (ProdObj (Mset S) (Vset S)) (Mset S)),
      (∀ mw, ieval fSub (zip (ieval fAdd mw) (right mw)) = left mw) ∧
      (∀ mw, ieval fAdd (zip (ieval fSub mw) (right mw)) = left mw) ∧
      (∀ mw, |ZSeg.val (left mw) + ZSeg.val (right mw)| ≤ S.M →
        ZSeg.val (ieval fAdd mw) = ZSeg.val (left mw) + ZSeg.val (right mw)) := by
  obtain ⟨uL, huL⟩ := internalComp CutSeq.zsegVal_internal (in_left (I := Mset S) (J := Vset S))
  obtain ⟨uR, huR⟩ := internalComp CutSeq.zsegVal_internal (in_right (I := Mset S) (J := Vset S))
  obtain ⟨jMW, αMW, hMW⟩ := obj_single_tok (ProdObj (Mset S) (Vset S))
  obtain ⟨jM, fM, hfM⟩ := hy_single_germ S.M
  let j := jMW.joint jM
  let qMW := Reidx.grow (Stage.le_joint_left jMW jM)
  let qM := Reidx.grow (Stage.le_joint_right jMW jM)
  have hMW_j : (ProdObj (Mset S) (Vset S)).token = g j (fun s => αMW (qMW s)) := atStage hMW qMW
  have hM_j : S.M = germ j (fun s => fM (qM s)) := reindexGerm hfM.symm qM
  obtain ⟨r1, ls0, hls0⟩ := exists_pay ((tok_payload uL).trans (arrTok hMW_j (fixedTok ℤ j)))
  obtain ⟨r2, rs, hrs0⟩ := exists_pay ((tok_payload uR).trans (arrTok (atStage hMW_j r1) (fixedTok ℤ r1.stage)))
  let r := r1.comp r2
  let ls := fun s => ls0 (r2 s)
  have hls : payload uL = pay r.stage ls := payAt hls0.symm r2
  have hrs : payload uR = pay r.stage rs := hrs0.symm
  have hMW_r : (ProdObj (Mset S) (Vset S)).token = g r.stage (fun s => αMW (qMW (r s))) := atStage hMW_j r
  have hM_r : S.M = germ r.stage (fun s => fM (qM (r s))) := reindexGerm hM_j r
  have hnnM : ∀ᶠ s in base r.stage, 0 ≤ fM (qM (r s)) := by
    have h1 := S.nnM
    rw [hM_r, show (0 : Hy ℤ) = germ r.stage (fun _ => 0) from (germ_const _ _).symm] at h1
    exact (hyPred₂_iff (· ≤ ·)).mp h1
  let lenM := fun s => max (fM (qM (r s)) - (-fM (qM (r s))) + 1).toNat 1
  have hposM (s : Sample) : 0 < lenM s := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  have hlenM : zsegLen (-S.M) S.M = germ r.stage lenM := by
    rw [hM_r, zsegLen]
    change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
    refine germ_eq.mpr (hnnM.mono fun s hs => ?_)
    have ht := Int.toNat_of_nonneg (a := fM (qM (r s)) - -fM (qM (r s)) + 1) (by omega)
    exact (Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega))).symm
  let addFn : ∀ s, αMW (qMW (r s)) → Fin (lenM s) := fun s p =>
    let idx := ((ls s p + fM (qM (r s)) + rs s p) % (lenM s : ℤ)).toNat
    ⟨idx, by
      have hp := hposM s
      have h1 := Int.emod_nonneg (ls s p + fM (qM (r s)) + rs s p) (Int.natCast_ne_zero.mpr hp.ne')
      have h2 := Int.emod_lt_of_pos (ls s p + fM (qM (r s)) + rs s p) (Int.natCast_pos.mpr hp)
      have hc := Int.toNat_of_nonneg h1; exact Int.ofNat_lt.mp (by rw [hc]; exact h2)⟩
  let subFn : ∀ s, αMW (qMW (r s)) → Fin (lenM s) := fun s p =>
    let idx := ((ls s p + fM (qM (r s)) - rs s p) % (lenM s : ℤ)).toNat
    ⟨idx, by
      have hp := hposM s
      have h1 := Int.emod_nonneg (ls s p + fM (qM (r s)) - rs s p) (Int.natCast_ne_zero.mpr hp.ne')
      have h2 := Int.emod_lt_of_pos (ls s p + fM (qM (r s)) - rs s p) (Int.natCast_pos.mpr hp)
      have hc := Int.toNat_of_nonneg h1; exact Int.ofNat_lt.mp (by rw [hc]; exact h2)⟩
  let fAdd : Arr (ProdObj (Mset S) (Vset S)) (Mset S) := pack (arrTok hMW_r (fin_token hlenM)) addFn
  let fSub : Arr (ProdObj (Mset S) (Vset S)) (Mset S) := pack (arrTok hMW_r (fin_token hlenM)) subFn
  have hfAdd_pay : payload fAdd = pay r.stage addFn := payPack _ _
  have hfSub_pay : payload fSub = pay r.stage subFn := payPack _ _
  have hval_add (mw : ProdObj (Mset S) (Vset S)) :
      ∃ (q : Reidx r.stage) (mws : ∀ s : Sample, αMW (qMW (r (q s)))),
        ZSeg.val (left mw) = germ q.stage (fun s => ls (q s) (mws s)) ∧
        ZSeg.val (right mw) = germ q.stage (fun s => rs (q s) (mws s)) ∧
        ZSeg.val (ieval fAdd mw) = germ q.stage (fun s => -fM (qM (r (q s))) + ((ls (q s) (mws s) + fM (qM (r (q s))) + rs (q s) (mws s)) % (lenM (q s) : ℤ))) := by
    obtain ⟨q, mws, hmws⟩ := exists_pay ((tok_payload mw).trans hMW_r)
    have hL : ZSeg.val (left mw) = germ q.stage (fun s => ls (q s) (mws s)) :=
      (congrFun huL mw).trans (fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hls q) hmws.symm))
    have hR : ZSeg.val (right mw) = germ q.stage (fun s => rs (q s) (mws s)) :=
      (congrFun huR mw).trans (fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hrs q) hmws.symm))
    have he := evalPay (atStage (fin_token hlenM) q) (payAt hfAdd_pay q) hmws.symm
    have hv := valPay (reindexNat hlenM q) he
    refine ⟨q, mws, hL, hR, ?_⟩
    unfold ZSeg.val; rw [hv, reindexGerm hM_r q, hnatToInt, hyMap_germ]
    change hyMap₂ (· + ·) (hyMap (fun z : ℤ => -z) (germ q.stage _)) (germ q.stage _) = _
    rw [hyMap_germ, hyMap₂_germ]
    refine germ_eq.mpr (Eventually.of_forall fun s => ?_)
    dsimp only [addFn]
    have h1 := Int.emod_nonneg (ls (q s) (mws s) + fM (qM (r (q s))) + rs (q s) (mws s))
      (Int.natCast_ne_zero.mpr (hposM (q s)).ne')
    rw [Int.toNat_of_nonneg h1]
  have hval_sub (mw : ProdObj (Mset S) (Vset S)) :
      ∃ (q : Reidx r.stage) (mws : ∀ s : Sample, αMW (qMW (r (q s)))),
        ZSeg.val (left mw) = germ q.stage (fun s => ls (q s) (mws s)) ∧
        ZSeg.val (right mw) = germ q.stage (fun s => rs (q s) (mws s)) ∧
        ZSeg.val (ieval fSub mw) = germ q.stage (fun s => -fM (qM (r (q s))) + ((ls (q s) (mws s) + fM (qM (r (q s))) - rs (q s) (mws s)) % (lenM (q s) : ℤ))) := by
    obtain ⟨q, mws, hmws⟩ := exists_pay ((tok_payload mw).trans hMW_r)
    have hL : ZSeg.val (left mw) = germ q.stage (fun s => ls (q s) (mws s)) :=
      (congrFun huL mw).trans (fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hls q) hmws.symm))
    have hR : ZSeg.val (right mw) = germ q.stage (fun s => rs (q s) (mws s)) :=
      (congrFun huR mw).trans (fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hrs q) hmws.symm))
    have he := evalPay (atStage (fin_token hlenM) q) (payAt hfSub_pay q) hmws.symm
    have hv := valPay (reindexNat hlenM q) he
    refine ⟨q, mws, hL, hR, ?_⟩
    unfold ZSeg.val; rw [hv, reindexGerm hM_r q, hnatToInt, hyMap_germ]
    change hyMap₂ (· + ·) (hyMap (fun z : ℤ => -z) (germ q.stage _)) (germ q.stage _) = _
    rw [hyMap_germ, hyMap₂_germ]
    refine germ_eq.mpr (Eventually.of_forall fun s => ?_)
    dsimp only [subFn]
    have h1 := Int.emod_nonneg (ls (q s) (mws s) + fM (qM (r (q s))) - rs (q s) (mws s))
      (Int.natCast_ne_zero.mpr (hposM (q s)).ne')
    rw [Int.toNat_of_nonneg h1]
  refine ⟨fAdd, fSub, fun mw => ?_, fun mw => ?_, fun mw hbd => ?_⟩
  · apply zseg_val_inj
    obtain ⟨q1, mws1, hL1, hR1, hA1⟩ := hval_add mw
    obtain ⟨q2, mws2, hL2, hR2, hS2⟩ := hval_sub (zip (ieval fAdd mw) (right mw))
    rw [left_zip] at hL2; rw [right_zip] at hR2
    let j0 := q1.stage.joint q2.stage
    let p1 := Reidx.grow (Stage.le_joint_left q1.stage q2.stage)
    let p2 := Reidx.grow (Stage.le_joint_right q1.stage q2.stage)
    have hL1' := reindexGerm hL1 p1; have hR1' := reindexGerm hR1 p1; have hA1' := reindexGerm hA1 p1
    have hL2' := reindexGerm hL2 p2; have hR2' := reindexGerm hR2 p2; have hS2' := reindexGerm hS2 p2
    have hM1' : S.M = germ j0 (fun s => fM (qM (r (q1 (p1 s))))) := reindexGerm (reindexGerm hM_r q1) p1
    have hM2' : S.M = germ j0 (fun s => fM (qM (r (q2 (p2 s))))) := reindexGerm (reindexGerm hM_r q2) p2
    have hMeq : ∀ᶠ s in base j0, fM (qM (r (q1 (p1 s)))) = fM (qM (r (q2 (p2 s)))) := germ_eq.mp (hM1'.symm.trans hM2')
    have hAeq : ∀ᶠ s in base j0, ls (q2 (p2 s)) (mws2 (p2 s)) =
        -fM (qM (r (q1 (p1 s)))) + ((ls (q1 (p1 s)) (mws1 (p1 s)) + fM (qM (r (q1 (p1 s)))) + rs (q1 (p1 s)) (mws1 (p1 s))) % (lenM (q1 (p1 s)) : ℤ)) :=
      germ_eq.mp (hL2'.symm.trans hA1')
    have hReq : ∀ᶠ s in base j0, rs (q2 (p2 s)) (mws2 (p2 s)) = rs (q1 (p1 s)) (mws1 (p1 s)) :=
      germ_eq.mp (hR2'.symm.trans hR1')
    have hlo : ∀ᶠ s in base j0, -fM (qM (r (q1 (p1 s)))) ≤ ls (q1 (p1 s)) (mws1 (p1 s)) := by
      have h := zseg_lo (left mw); rw [hL1', hM1'] at h
      change hyMap (fun z : ℤ => -z) (germ j0 _) ≤ germ j0 _ at h
      rw [hyMap_germ] at h; exact (hyPred₂_iff (· ≤ ·)).mp h
    have hhi : ∀ᶠ s in base j0, ls (q1 (p1 s)) (mws1 (p1 s)) ≤ fM (qM (r (q1 (p1 s)))) := by
      have h := zseg_hi (neg_le_self_of_nonneg S.nnM) (left mw); rw [hL1', hM1'] at h
      exact (hyPred₂_iff (· ≤ ·)).mp h
    have hnn1 : ∀ᶠ s in base j0, 0 ≤ fM (qM (r (q1 (p1 s)))) := (base_reidx (q1.comp p1)).mpr hnnM
    rw [hS2', hL1']; refine germ_eq.mpr ?_
    filter_upwards [hMeq, hAeq, hReq, hlo, hhi, hnn1] with s hme hae hre hlo' hhi' hnn'
    have hlen_eq : (lenM (q1 (p1 s)) : ℤ) = 2 * fM (qM (r (q1 (p1 s)))) + 1 := by
      dsimp only [lenM]; have ht := Int.toNat_of_nonneg (a := fM (qM (r (q1 (p1 s)))) - -fM (qM (r (q1 (p1 s)))) + 1) (by omega)
      rw [Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega)), ht]; omega
    have hlen_eq2 : (lenM (q2 (p2 s)) : ℤ) = (lenM (q1 (p1 s)) : ℤ) := by
      dsimp only [lenM]; rw [hme]
    rw [← hme, hae, hre, hlen_eq2, neg_add_cancel_comm, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · apply zseg_val_inj
    obtain ⟨q1, mws1, hL1, hR1, hS1⟩ := hval_sub mw
    obtain ⟨q2, mws2, hL2, hR2, hA2⟩ := hval_add (zip (ieval fSub mw) (right mw))
    rw [left_zip] at hL2; rw [right_zip] at hR2
    let j0 := q1.stage.joint q2.stage
    let p1 := Reidx.grow (Stage.le_joint_left q1.stage q2.stage)
    let p2 := Reidx.grow (Stage.le_joint_right q1.stage q2.stage)
    have hL1' := reindexGerm hL1 p1; have hR1' := reindexGerm hR1 p1; have hS1' := reindexGerm hS1 p1
    have hL2' := reindexGerm hL2 p2; have hR2' := reindexGerm hR2 p2; have hA2' := reindexGerm hA2 p2
    have hM1' : S.M = germ j0 (fun s => fM (qM (r (q1 (p1 s))))) := reindexGerm (reindexGerm hM_r q1) p1
    have hM2' : S.M = germ j0 (fun s => fM (qM (r (q2 (p2 s))))) := reindexGerm (reindexGerm hM_r q2) p2
    have hMeq : ∀ᶠ s in base j0, fM (qM (r (q1 (p1 s)))) = fM (qM (r (q2 (p2 s)))) := germ_eq.mp (hM1'.symm.trans hM2')
    have hSeq : ∀ᶠ s in base j0, ls (q2 (p2 s)) (mws2 (p2 s)) =
        -fM (qM (r (q1 (p1 s)))) + ((ls (q1 (p1 s)) (mws1 (p1 s)) + fM (qM (r (q1 (p1 s)))) - rs (q1 (p1 s)) (mws1 (p1 s))) % (lenM (q1 (p1 s)) : ℤ)) :=
      germ_eq.mp (hL2'.symm.trans hS1')
    have hReq : ∀ᶠ s in base j0, rs (q2 (p2 s)) (mws2 (p2 s)) = rs (q1 (p1 s)) (mws1 (p1 s)) :=
      germ_eq.mp (hR2'.symm.trans hR1')
    have hlo : ∀ᶠ s in base j0, -fM (qM (r (q1 (p1 s)))) ≤ ls (q1 (p1 s)) (mws1 (p1 s)) := by
      have h := zseg_lo (left mw); rw [hL1', hM1'] at h
      change hyMap (fun z : ℤ => -z) (germ j0 _) ≤ germ j0 _ at h
      rw [hyMap_germ] at h; exact (hyPred₂_iff (· ≤ ·)).mp h
    have hhi : ∀ᶠ s in base j0, ls (q1 (p1 s)) (mws1 (p1 s)) ≤ fM (qM (r (q1 (p1 s)))) := by
      have h := zseg_hi (neg_le_self_of_nonneg S.nnM) (left mw); rw [hL1', hM1'] at h
      exact (hyPred₂_iff (· ≤ ·)).mp h
    have hnn1 : ∀ᶠ s in base j0, 0 ≤ fM (qM (r (q1 (p1 s)))) := (base_reidx (q1.comp p1)).mpr hnnM
    rw [hA2', hL1']; refine germ_eq.mpr ?_
    filter_upwards [hMeq, hSeq, hReq, hlo, hhi, hnn1] with s hme hse hre hlo' hhi' hnn'
    have hlen_eq : (lenM (q1 (p1 s)) : ℤ) = 2 * fM (qM (r (q1 (p1 s)))) + 1 := by
      dsimp only [lenM]; have ht := Int.toNat_of_nonneg (a := fM (qM (r (q1 (p1 s)))) - -fM (qM (r (q1 (p1 s)))) + 1) (by omega)
      rw [Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega)), ht]; omega
    have hlen_eq2 : (lenM (q2 (p2 s)) : ℤ) = (lenM (q1 (p1 s)) : ℤ) := by
      dsimp only [lenM]; rw [hme]
    rw [← hme, hse, hre, hlen_eq2, neg_add_cancel_comm, Int.add_emod, Int.emod_emod, ← Int.add_emod,
      sub_add_cancel, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · obtain ⟨q, mws, hL, hR, hA⟩ := hval_add mw
    have hMq : S.M = germ q.stage (fun s => fM (qM (r (q s)))) := reindexGerm hM_r q
    have hbd' : ∀ᶠ s in base q.stage, |ls (q s) (mws s) + rs (q s) (mws s)| ≤ fM (qM (r (q s))) := by
      rw [hL, hR, hMq] at hbd
      change |hyMap₂ (· + ·) (germ q.stage _) (germ q.stage _)| ≤ germ q.stage _ at hbd
      rw [hyMap₂_germ, abs_germ] at hbd; exact (hyPred₂_iff (· ≤ ·)).mp hbd
    have hnnq : ∀ᶠ s in base q.stage, 0 ≤ fM (qM (r (q s))) := (base_reidx q).mpr hnnM
    rw [hA, hL, hR]
    change germ q.stage _ = hyMap₂ (· + ·) (germ q.stage _) (germ q.stage _)
    rw [hyMap₂_germ]; refine germ_eq.mpr ?_
    filter_upwards [hbd', hnnq] with s hbe hnn'
    have h1 := abs_le.mp hbe
    have hlen_eq : (lenM (q s) : ℤ) = 2 * fM (qM (r (q s))) + 1 := by
      dsimp only [lenM]; have ht := Int.toNat_of_nonneg (a := fM (qM (r (q s))) - -fM (qM (r (q s))) + 1) (by omega)
      rw [Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega)), ht]; omega
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring

/-- Bijection `(m, w) ↦ (m + w, w)` on `{|m| ≤ k * R} × Vset` (extended via cyclic shift `(m + w) mod (2M + 1)`!). -/
theorem exists_shift_bijection (k : Kset S) :
    ∃ bij : Arr (ProdObj (Mset S) (Vset S)) (ProdObj (Mset S) (Vset S)),
      Function.Bijective (ieval bij) ∧
      ∀ mw : ProdObj (Mset S) (Vset S),
        (if |ZSeg.val (left (ieval bij mw)) - ZSeg.val (right (ieval bij mw))| ≤ hnatToInt (hval k) * R
         then (Rtr S (hFinCast k) (ieval (shiftSubM S (right (ieval bij mw))) (left (ieval bij mw))) ⊓ S.E k (right (ieval bij mw))).dim else 0) =
        (if |ZSeg.val (left mw)| ≤ hnatToInt (hval k) * R
         then (Rtr S (hFinCast k) (left mw) ⊓ S.E k (right mw)).dim else 0) := by
  obtain ⟨fAdd, fSub, hSubAdd, hAddSub, hAddVal⟩ := exists_cyclic_shift_pair S
  obtain ⟨bij, hbij_fun⟩ := zip_internal ⟨fAdd, rfl⟩ (in_right (I := Mset S) (J := Vset S))
  obtain ⟨inv, hinv_fun⟩ := zip_internal ⟨fSub, rfl⟩ (in_right (I := Mset S) (J := Vset S))
  have hbij_eq (mw : ProdObj (Mset S) (Vset S)) : ieval bij mw = zip (ieval fAdd mw) (right mw) :=
    (congrFun hbij_fun mw).symm
  have hinv_eq (mw : ProdObj (Mset S) (Vset S)) : ieval inv mw = zip (ieval fSub mw) (right mw) :=
    (congrFun hinv_fun mw).symm
  have hbij_bij : Function.Bijective (ieval bij) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ieval inv, fun mw => ?_, fun mw => ?_⟩
    · rw [hinv_eq, hbij_eq, right_zip, hSubAdd mw, prod_eta]
    · rw [hbij_eq, hinv_eq, right_zip, hAddSub mw, prod_eta]
  refine ⟨bij, hbij_bij, fun mw => ?_⟩
  have hReq : right (ieval bij mw) = right mw := by rw [hbij_eq, right_zip]
  have hLeq : left (ieval bij mw) = ieval fAdd mw := by rw [hbij_eq, left_zip]
  rw [hReq]
  have hbd_iff (h : |ZSeg.val (left mw)| ≤ hnatToInt (hval k) * R) :
      ZSeg.val (left (ieval bij mw)) = ZSeg.val (left mw) + ZSeg.val (right mw) := by
    rw [hLeq]
    exact hAddVal mw (abs_add_le_mul_N (hFin_val_lt k) h (zseg_lo _) (zseg_hi (neg_le_self_of_nonneg S.nnR) _) S.nnR)
  by_cases hm : |ZSeg.val (left mw)| ≤ hnatToInt (hval k) * R
  · have heq_v := hbd_iff hm
    have hsub_eq : ZSeg.val (left (ieval bij mw)) - ZSeg.val (right mw) = ZSeg.val (left mw) := by
      rw [heq_v, add_sub_cancel_right]
    have hbdM : |ZSeg.val (left (ieval bij mw)) - ZSeg.val (right mw)| ≤ S.M := by
      rw [hsub_eq]; exact abs_le_of_bounds (zseg_lo _) (zseg_hi (neg_le_self_of_nonneg S.nnM) _)
    have hsh_eq : ieval (shiftSubM S (right mw)) (left (ieval bij mw)) = left mw :=
      zseg_val_inj (by rw [shiftSubM_val S _ _ hbdM, hsub_eq])
    rw [ite_eq_left hm, ite_eq_left (by rwa [hsub_eq]), hsh_eq]
  · rw [ite_eq_right hm]
    by_cases hm' : |ZSeg.val (left (ieval bij mw)) - ZSeg.val (right mw)| ≤ hnatToInt (hval k) * R
    · exfalso; apply hm
      have hbdM' : |ZSeg.val (left (ieval bij mw)) - ZSeg.val (right mw)| ≤ S.M :=
        abs_le_mul_N_of_le (hFin_val_lt k).le hm' S.nnR
      let m_back := ieval (shiftSubM S (right mw)) (left (ieval bij mw))
      have hmb_val : ZSeg.val m_back = ZSeg.val (left (ieval bij mw)) - ZSeg.val (right mw) :=
        shiftSubM_val S _ _ hbdM'
      have hmb_bd : |ZSeg.val m_back| ≤ hnatToInt (hval k) * R := by rwa [hmb_val]
      have hsum_bd : |ZSeg.val (left (zip m_back (right mw))) + ZSeg.val (right (zip m_back (right mw)))| ≤ S.M := by
        rw [left_zip, right_zip, hmb_val, sub_add_cancel]
        exact abs_le_of_bounds (zseg_lo _) (zseg_hi (neg_le_self_of_nonneg S.nnM) _)
      have hadd_back : ieval fAdd (zip m_back (right mw)) = left (ieval bij mw) := by
        apply zseg_val_inj
        rw [hAddVal (zip m_back (right mw)) hsum_bd, left_zip, right_zip, hmb_val, sub_add_cancel]
      have hinv_eq2 : ieval bij (zip m_back (right mw)) = ieval bij mw := by
        rw [hbij_eq, right_zip, hadd_back, ← hReq, prod_eta]
      have hsame_mw : zip m_back (right mw) = mw := hbij_bij.1 hinv_eq2
      have hlmw : left mw = m_back := by rw [← hsame_mw, left_zip]
      rw [hlmw]; exact hmb_bd
    · rw [ite_eq_right hm']

end DpCore.CutSeq

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
