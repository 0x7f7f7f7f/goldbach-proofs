import Conjectures.Bsd.S1P751XtrLiveScores.M04gDpMain
import Conjectures.Bsd.S1P751XtrLiveScores.M03cFlagCombine

/- Copyright (c) 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Completion of the G_poly Depth-1 DP Spectral-Sum Graph engine:
   - General integer-cut flag constructor `flagOfZCut` with `Flag.ZOn`
   - Theorem 6 (`Rtr_sum_dim_le`): `∑_m (Rtr r m).dim ≤ V.dim + sumDimErr r`
   - Theorem 7 (`dpCut_compErr_le`): `compErr (dpCut S r t) (dpCut S.swap r (1 - t)) ≤ err`
   - Theorem 8 (`dpCut_portsLeak_le` & `dpCut_portsLeak_dpCut_le`): 1-layer and 2-layer `Ports` propagation
   - Theorem 9 (`dpFlag_step_add_le_fwd` & `dpFlag_step_add_le_bwd`): both directions of
     `dpFlag S (succ r) ≈ flagAdd (stepFlag S r) (dpFlag S (cast r))`! -/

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
open SubOps HomOps PiOps SectorOps FlagCombine
open DpCore SubtotalOps DpGraph DpConstruct DpBounds DpKerAndLift DpLift DpMain
open scoped Classical

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem hyZ_neg_le_self {z : Hy ℤ} (hz : 0 ≤ z) : -z ≤ z := by
  obtain ⟨j, fz, rfl⟩ := hy_single_germ z
  rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hz
  change hyMap (fun a : ℤ => -a) (germ j fz) ≤ germ j fz
  rw [hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hz).mono fun _ h => by omega)

private theorem hyZ_abs_eq_zero {z : Hy ℤ} (hz : |z| ≤ 0) : z = 0 := by
  obtain ⟨j, fz, rfl⟩ := hy_single_germ z
  rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hz ⊢
  change hyMap₂ max (germ j fz) (hyMap (fun a : ℤ => -a) (germ j fz)) ≤ _ at hz
  rw [hyMap_germ, hyMap₂_germ] at hz
  exact germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp hz).mono fun s h => by
    change max (fz s) (-fz s) ≤ 0 at h
    have h1 : fz s ≤ 0 := (le_max_left _ _).trans h
    have h2 : -fz s ≤ 0 := (le_max_right _ _).trans h
    change fz s = 0; omega)

private theorem hyZ_lt_of_one_sub_le_neg {t x : Hy ℤ} (h : 1 - t ≤ -x) : x < t := by
  obtain ⟨j, ft, fx, rfl, rfl⟩ := hy_pair_germ t x
  rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm] at h
  change hyMap₂ (· - ·) (germ j _) (germ j ft) ≤ hyMap (fun a : ℤ => -a) (germ j fx) at h
  rw [hyMap₂_germ, hyMap_germ] at h
  exact (hyPred₂_iff (· < ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => by omega)

private theorem hyZ_one_sub_le_neg_of_lt {t x : Hy ℤ} (h : x < t) : 1 - t ≤ -x := by
  obtain ⟨j, ft, fx, rfl, rfl⟩ := hy_pair_germ t x
  rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change hyMap₂ (· - ·) (germ j _) (germ j ft) ≤ hyMap (fun a : ℤ => -a) (germ j fx)
  rw [hyMap₂_germ, hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h).mono fun _ hk => by omega)

private theorem hyZ_lt_one_sub_of_le_neg {t M : Hy ℤ} (h : t ≤ -M) : M < 1 - t := by
  obtain ⟨j, ft, fM, rfl, rfl⟩ := hy_pair_germ t M
  rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change germ j ft ≤ hyMap (fun a : ℤ => -a) (germ j fM) at h
  rw [hyMap_germ] at h
  change germ j fM < hyMap₂ (· - ·) (germ j _) (germ j ft)
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· < ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => by omega)

private theorem hyZ_not_one_sub_le_neg {t M : Hy ℤ} (h : t ≤ M) : ¬ (1 - t ≤ -M) := by
  intro h2
  have hlt := hyZ_lt_of_one_sub_le_neg h2
  exact not_lt.mpr h hlt

private theorem hyZ_add_le_of_bounds {t M R m r : Hy ℤ} (ht : t ≤ -M) (hR : 0 ≤ R)
    (hm : |m| ≤ r * R) (hM : (r + 1) * R ≤ M) : t + R ≤ m := by
  obtain ⟨j1, ft, fM, h1, h2⟩ := hy_pair_germ t M
  obtain ⟨j2, fR, fm, h3, h4⟩ := hy_pair_germ R m
  obtain ⟨j3, fr, h5⟩ := hy_single_germ r
  let j := (j1.joint j2).joint j3
  let p1 := (Reidx.grow (Stage.le_joint_left j1 j2)).comp (Reidx.grow (Stage.le_joint_left (j1.joint j2) j3))
  let p2 := (Reidx.grow (Stage.le_joint_right j1 j2)).comp (Reidx.grow (Stage.le_joint_left (j1.joint j2) j3))
  let p3 := Reidx.grow (Stage.le_joint_right (j1.joint j2) j3)
  have ht' := reindexGerm h1.symm p1; have hM' := reindexGerm h2.symm p1
  have hR' := reindexGerm h3.symm p2; have hm' := reindexGerm h4.symm p2
  have hr' := reindexGerm h5.symm p3
  rw [ht', hM'] at ht; change germ j _ ≤ hyMap (fun a : ℤ => -a) (germ j _) at ht; rw [hyMap_germ] at ht
  rw [hR'] at hR; rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hR
  rw [hm', hr', hR'] at hm
  change hyMap₂ max (germ j _) (hyMap (fun a : ℤ => -a) (germ j _)) ≤ hyMap₂ (· * ·) (germ j _) (germ j _) at hm
  rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ] at hm
  rw [hr', hR', hM'] at hM
  rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm] at hM
  change hyMap₂ (· * ·) (hyMap₂ (· + ·) (germ j _) (germ j _)) (germ j _) ≤ germ j _ at hM
  rw [hyMap₂_germ, hyMap₂_germ] at hM
  rw [ht', hR', hm']
  change hyMap₂ (· + ·) (germ j _) (germ j _) ≤ germ j _
  rw [hyMap₂_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp ht, (hyPred₂_iff (· ≤ ·)).mp hR,
    (hyPred₂_iff (· ≤ ·)).mp hm, (hyPred₂_iff (· ≤ ·)).mp hM] with s h1s h2s h3s h4s
  have hneg : -fm (p2 s) ≤ fr (p3 s) * fR (p2 s) := (le_max_right _ _).trans h3s
  nlinarith

private theorem hyZ_sub_le_sub_right {a b c : Hy ℤ} (h : a ≤ b) : a - c ≤ b - c := by
  obtain ⟨j1, fa, fb, h1, h2⟩ := hy_pair_germ a b
  obtain ⟨j2, fc, h3⟩ := hy_single_germ c
  let j := j1.joint j2
  let p1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let p2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have ha' := reindexGerm h1.symm p1; have hb' := reindexGerm h2.symm p1; have hc' := reindexGerm h3.symm p2
  rw [ha', hb'] at h; rw [ha', hb', hc']
  change hyMap₂ (· - ·) (germ j _) (germ j _) ≤ hyMap₂ (· - ·) (germ j _) (germ j _)
  rw [hyMap₂_germ, hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => by omega)

private theorem hyZ_mul_le_mul_of_nonneg_right {a b c : Hy ℤ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  obtain ⟨j1, fa, fb, h1, h2⟩ := hy_pair_germ a b
  obtain ⟨j2, fc, h3⟩ := hy_single_germ c
  let j := j1.joint j2
  let p1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let p2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have ha' := reindexGerm h1.symm p1; have hb' := reindexGerm h2.symm p1; have hc' := reindexGerm h3.symm p2
  rw [ha', hb'] at h; rw [hc', show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hc
  rw [ha', hb', hc']
  change hyMap₂ (· * ·) (germ j _) (germ j _) ≤ hyMap₂ (· * ·) (germ j _) (germ j _)
  rw [hyMap₂_germ, hyMap₂_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp h, (hyPred₂_iff (· ≤ ·)).mp hc] with s h1s h2s
  nlinarith

private theorem hyZ_le_add_nat (w : Hy ℤ) (n : Hy ℕ) : w ≤ w + hnatToInt n := by
  obtain ⟨j, fw, fn, rfl, rfl⟩ := hy_pair_germ w n
  simp only [hnatToInt, hyMap_germ]
  change germ j fw ≤ hyMap₂ (· + ·) (germ j fw) (germ j _)
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by omega)

private theorem hyZ_le_add_one (w : Hy ℤ) : w ≤ w + 1 := by
  obtain ⟨j, fw, rfl⟩ := hy_single_germ w
  rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change germ j fw ≤ hyMap₂ (· + ·) (germ j fw) (germ j _)
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by omega)

private theorem hyZ_abs_add_le_of_bounds {m v R r M : Hy ℤ}
    (hm : |m| ≤ r * R) (hv1 : -R ≤ v) (hv2 : v ≤ R) (hM : (r + 1) * R ≤ M) : |m + v| ≤ M := by
  obtain ⟨j1, fm, fv, h1, h2⟩ := hy_pair_germ m v
  obtain ⟨j2, fR, fr, h3, h4⟩ := hy_pair_germ R r
  obtain ⟨j3, fM, h5⟩ := hy_single_germ M
  let j := (j1.joint j2).joint j3
  let p1 := (Reidx.grow (Stage.le_joint_left j1 j2)).comp (Reidx.grow (Stage.le_joint_left (j1.joint j2) j3))
  let p2 := (Reidx.grow (Stage.le_joint_right j1 j2)).comp (Reidx.grow (Stage.le_joint_left (j1.joint j2) j3))
  let p3 := Reidx.grow (Stage.le_joint_right (j1.joint j2) j3)
  have hm' := reindexGerm h1.symm p1; have hv' := reindexGerm h2.symm p1
  have hR' := reindexGerm h3.symm p2; have hr' := reindexGerm h4.symm p2
  have hM' := reindexGerm h5.symm p3
  rw [hm', hr', hR'] at hm
  change hyMap₂ max (germ j _) (hyMap (fun a : ℤ => -a) (germ j _)) ≤ hyMap₂ (· * ·) (germ j _) (germ j _) at hm
  rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ] at hm
  rw [hR', hv'] at hv1; change hyMap (fun a : ℤ => -a) (germ j _) ≤ germ j _ at hv1; rw [hyMap_germ] at hv1
  rw [hv', hR'] at hv2
  rw [hr', hR', hM', show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm] at hM
  change hyMap₂ (· * ·) (hyMap₂ (· + ·) (germ j _) (germ j _)) (germ j _) ≤ germ j _ at hM
  rw [hyMap₂_germ, hyMap₂_germ] at hM
  rw [hm', hv', hM']
  change hyMap₂ max (hyMap₂ (· + ·) (germ j _) (germ j _)) (hyMap (fun a : ℤ => -a) (hyMap₂ (· + ·) (germ j _) (germ j _))) ≤ germ j _
  rw [hyMap₂_germ, hyMap_germ, hyMap₂_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp hm, (hyPred₂_iff (· ≤ ·)).mp hv1,
    (hyPred₂_iff (· ≤ ·)).mp hv2, (hyPred₂_iff (· ≤ ·)).mp hM] with s h1s h2s h3s h4s
  have hml : fm (p1 s) ≤ fr (p2 s) * fR (p2 s) := (le_max_left _ _).trans h1s
  have hmr : -fm (p1 s) ≤ fr (p2 s) * fR (p2 s) := (le_max_right _ _).trans h1s
  exact max_le (by nlinarith) (by nlinarith)

private theorem hyZ_le_add_of_sub_le_of_le {t w m v : Hy ℤ} (h1 : t - w ≤ m) (h2 : w ≤ v) : t ≤ m + v := by
  obtain ⟨j1, ft, fw, ht, hw⟩ := hy_pair_germ t w
  obtain ⟨j2, fm, fv, hm, hv⟩ := hy_pair_germ m v
  let j := j1.joint j2
  let p1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let p2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have ht' := reindexGerm ht.symm p1; have hw' := reindexGerm hw.symm p1
  have hm' := reindexGerm hm.symm p2; have hv' := reindexGerm hv.symm p2
  rw [ht', hw', hm'] at h1; change hyMap₂ (· - ·) (germ j _) (germ j _) ≤ germ j _ at h1; rw [hyMap₂_germ] at h1
  rw [hw', hv'] at h2
  rw [ht', hm', hv']; change germ j _ ≤ hyMap₂ (· + ·) (germ j _) (germ j _); rw [hyMap₂_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp h1, (hyPred₂_iff (· ≤ ·)).mp h2] with s h1s h2s
  omega

private theorem hyZ_abs_le_of_bounds {x M : Hy ℤ} (h1 : -M ≤ x) (h2 : x ≤ M) : |x| ≤ M := by
  obtain ⟨j, fx, fM, rfl, rfl⟩ := hy_pair_germ x M
  change hyMap (fun a : ℤ => -a) (germ j fM) ≤ germ j fx at h1; rw [hyMap_germ] at h1
  change hyMap₂ max (germ j fx) (hyMap (fun a : ℤ => -a) (germ j fx)) ≤ germ j fM
  rw [hyMap_germ, hyMap₂_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr ?_
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp h1, (hyPred₂_iff (· ≤ ·)).mp h2] with s h1s h2s
  exact max_le h2s (by omega)

private theorem hyZ_hnatToInt_add_one (n : Hy ℕ) : hnatToInt (n + 1) = hnatToInt n + 1 := by
  obtain ⟨j, fn, rfl⟩ := hy_single_germ n
  rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm,
    show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change hyMap (fun k : ℕ => (k : ℤ)) (hyMap₂ (· + ·) (germ j fn) (germ j _)) =
    hyMap₂ (· + ·) (hyMap (fun k : ℕ => (k : ℤ)) (germ j fn)) (germ j _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => by dsimp only; push_cast; omega)

namespace DpStepAdd

section ZCutFlag
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

/-- Integer ceiling `Hy ℝ → Hy ℤ`. -/
def hceil (t : Hy ℝ) : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) t

theorem hceil_int (z : Hy ℤ) : hceil (hintToReal z) = z := by
  obtain ⟨j, fz, rfl⟩ := hy_single_germ z
  simp only [hceil, hintToReal, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.ceil_intCast _)

theorem hceil_le_iff {t : Hy ℝ} {z : Hy ℤ} : hceil t ≤ z ↔ t ≤ hintToReal z := by
  obtain ⟨j, ft, fz, rfl, rfl⟩ := hy_pair_germ t z
  simp only [hceil, hintToReal, hyMap_germ]
  change hyPred₂ (· ≤ ·) _ _ ↔ hyPred₂ (· ≤ ·) _ _
  rw [hyPred₂_iff, hyPred₂_iff]
  exact ⟨fun h => h.mono fun _ hk => Int.ceil_le.mp hk,
    fun h => h.mono fun _ hk => Int.ceil_le.mpr hk⟩

theorem lt_hceil_iff {z : Hy ℤ} {t : Hy ℝ} : z < hceil t ↔ hintToReal z < t := by
  rw [← not_le, ← not_le, hceil_le_iff]

theorem hceil_ceilR (t : Hy ℝ) : hceil (ceilR t) = hceil t := by
  unfold ceilR; exact hceil_int (hceil t)

theorem hceil_internal {P : Probe} {u : P → fixed ℝ} (hu : IsInternal (A := P.obj) u) :
    IsInternal (A := P.obj) (B := fixed ℤ) (fun p => hceil (u p)) := by
  obtain ⟨w, rfl⟩ := hu
  obtain ⟨j, α, hP⟩ := obj_single_tok P.obj
  obtain ⟨r, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok hP (fixedTok ℝ j)))
  let arr : Arr P.obj (fixed ℤ) := pack (arrTok (atStage hP r) (fixedTok ℤ r.stage)) (fun k x => ⌈ws k x⌉)
  have harr : payload arr = pay r.stage (fun k x => ⌈ws k x⌉) := payPack _ _
  refine ⟨arr, funext fun p => ?_⟩
  obtain ⟨q, ps, hps⟩ := exists_pay ((tok_payload p).trans (atStage hP r))
  have e1 := fixedPay (evalPay (fixedTok ℤ q.stage) (payAt harr q) hps.symm)
  have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hws.symm q) hps.symm)
  rw [e1, e2]; simp only [hceil, hyMap_germ]

/-- Integer grain `{a, a + 1, ..., b}` for `a ≤ b` with `G.Mod a, G.Mod b`. -/
def grainZSeg {a b : Hy ℤ} (hle : a ≤ b) (ma : G.Mod (hintToReal a)) (mb : G.Mod (hintToReal b)) :
    W3.Grain G := by
  have sm := zseg_small ma mb
  have hne : Nonempty (ZSeg a b) := by
    obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
    have hle' := (hyPred₂_iff (· ≤ ·)).mp hle
    have hlen : zsegLen (germ j fa) (germ j fb) = germ j (fun k => max (fb k - fa k + 1).toNat 1) := by
      unfold zsegLen; rw [hyMap₂_germ]
      refine germ_eq.mpr (hle'.mono fun k hk => ?_)
      have ht := Int.toNat_of_nonneg (a := fb k - fa k + 1) (by omega)
      exact (Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega))).symm
    exact ⟨pack (fin_token hlen) (fun _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩)⟩
  have hf_int : IsInternal (A := ZSeg a b) (B := fixed ℝ) (fun i => hintToReal (ZSeg.val i)) := by
    obtain ⟨w, hw⟩ := CutSeq.zsegVal_internal (a := a) (b := b)
    obtain ⟨j, α, hZ⟩ := obj_single_tok (ZSeg a b)
    obtain ⟨r, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok hZ (fixedTok ℤ j)))
    let arr : Arr (ZSeg a b) (fixed ℝ) := pack (arrTok (atStage hZ r) (fixedTok ℝ r.stage)) (fun k x => (ws k x : ℝ))
    have harr : payload arr = pay r.stage (fun k x => (ws k x : ℝ)) := payPack _ _
    refine ⟨arr, funext fun i => ?_⟩
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hZ r))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt harr q) his.symm)
    have e2 := fixedPay (evalPay (fixedTok ℤ q.stage) (payAt hws.symm q) his.symm)
    rw [e1, congrFun hw i, e2]; simp only [hintToReal, hyMap_germ]
  exact @grainImage G (ZSeg a b) sm hne (fun i => hintToReal (ZSeg.val i)) hf_int (fun i => by
    have hlo : hintToReal a ≤ hintToReal (ZSeg.val i) := by
      have h1 := zseg_lo i
      generalize ZSeg.val i = v at h1 ⊢
      obtain ⟨j, fa, fv, rfl, rfl⟩ := hy_pair_germ a v
      simp only [hintToReal, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => by exact_mod_cast h)
    have hhi : hintToReal (ZSeg.val i) ≤ hintToReal b := by
      have h1 := zseg_hi hle i
      generalize ZSeg.val i = v at h1 ⊢
      obtain ⟨j, fv, fb, rfl, rfl⟩ := hy_pair_germ v b
      simp only [hintToReal, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => by exact_mod_cast h)
    have hab : G.Mod (|hintToReal a| + |hintToReal b|) := mod_add (mod_abs ma) (mod_abs mb)
    obtain ⟨n, hn⟩ := mod_iff.mp hab
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    have hle_sum : |hintToReal (ZSeg.val i)| ≤ |hintToReal a| + |hintToReal b| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (hintToReal a), abs_nonneg (hintToReal b)],
        by linarith [le_abs_self (hintToReal b), abs_nonneg (hintToReal a)]⟩
    exact hle_sum.trans (le_abs_self _))

theorem mem_grainZSeg {a b : Hy ℤ} (hle : a ≤ b) (ma : G.Mod (hintToReal a)) (mb : G.Mod (hintToReal b))
    {z : Hy ℤ} (hlo : a ≤ z) (hhi : z ≤ b) :
    HFinset.mem (hintToReal z) (grainZSeg hle ma mb).points := by
  obtain ⟨j1, fa0, fb0, h1, h2⟩ := hy_pair_germ a b
  obtain ⟨r, fz, h3⟩ := exists_pay ((tok_payload (I := fixed ℤ) z).trans (fixedTok ℤ j1))
  let j := r.stage; let fa := fun k => fa0 (r k); let fb := fun k => fb0 (r k)
  have hfa : germ j fa = a := (reindexGerm h1.symm r).symm
  have hfb : germ j fb = b := (reindexGerm h2.symm r).symm
  have hfz : germ j fz = z := (fixedPay (x := (z : fixed ℤ)) h3.symm).symm
  have hle' : ∀ᶠ k in base j, fa k ≤ fb k := by rw [← hfa, ← hfb] at hle; exact (hyPred₂_iff (· ≤ ·)).mp hle
  have hlo' : ∀ᶠ k in base j, fa k ≤ fz k := by rw [← hfa, ← hfz] at hlo; exact (hyPred₂_iff (· ≤ ·)).mp hlo
  have hhi' : ∀ᶠ k in base j, fz k ≤ fb k := by rw [← hfb, ← hfz] at hhi; exact (hyPred₂_iff (· ≤ ·)).mp hhi
  have hlen : zsegLen a b = germ j (fun k => max (fb k - fa k + 1).toNat 1) := by
    rw [← hfa, ← hfb, zsegLen, hyMap₂_germ]
    refine germ_eq.mpr (hle'.mono fun k hk => ?_)
    have ht := Int.toNat_of_nonneg (a := fb k - fa k + 1) (by omega)
    exact (Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega))).symm
  let fi : ∀ k, Fin (max (fb k - fa k + 1).toNat 1) := fun k =>
    if h : fa k ≤ fz k ∧ fz k ≤ fb k then
      ⟨(fz k - fa k).toNat, by
        have ht1 := Int.toNat_of_nonneg (a := fz k - fa k) (by omega)
        have ht2 := Int.toNat_of_nonneg (a := fb k - fa k + 1) (by omega)
        exact (Int.ofNat_lt.mp (by rw [ht1, ht2]; omega)).trans_le (Nat.le_max_left _ _)⟩
    else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
  let i : ZSeg a b := pack (fin_token hlen) fi
  have hi_pay : payload i = pay j fi := payPack (fin_token hlen) fi
  have hv : ZSeg.val i = z := by
    have h1 := valPay hlen hi_pay
    unfold ZSeg.val; rw [h1, hnatToInt, hyMap_germ, ← hfa, ← hfz]
    change hyMap₂ (· + ·) (germ j fa) (germ j _) = germ j fz
    rw [hyMap₂_germ]
    apply germ_eq.mpr; filter_upwards [hlo', hhi'] with k h1' h2'
    dsimp only [fi]; rw [dite_eq_left ⟨h1', h2'⟩, Int.toNat_of_nonneg (by omega)]; ring
  rw [← hv]
  haveI : Nonempty (ZSeg a b) := ⟨i⟩
  unfold grainZSeg
  exact (grainImage_mem _ _ _).mpr ⟨i, rfl⟩

/-- Construct a `Flag V` with `ZOn a b` from an antitone integer-indexed cut family `A : Hy ℤ → V.Sub`. -/
def flagOfZCut {a b : Hy ℤ} (hle : a ≤ b) (ma : G.Mod (hintToReal a)) (mb : G.Mod (hintToReal b))
    (A : Hy ℤ → V.Sub) (hanti : Antitone A)
    (hlow : ∀ z, z ≤ a → A z = ⊤) (hhigh : ∀ z, b < z → A z = ⊥)
    (hleg : ∀ (P : Probe) (u : P → fixed ℤ), IsInternal (A := P.obj) u →
      C.zoneSpace.plot (I := P) (fun p => Law.code (A (u p)).zone)) : Flag V where
  cut t := A (hceil t)
  legal := by
    apply ErXtrClean.legal_iff.mpr
    intro P u
    exact hleg P (fun p => hceil (ieval u p)) (hceil_internal ⟨u, rfl⟩)
  support := by
    refine ⟨grainZSeg hle ma mb, ?_, ?_, ?_⟩
    · intro t u h
      by_cases hu : hceil u ≤ a
      · rw [hlow _ hu]; exact le_top
      by_cases ht : b < hceil t
      · rw [hhigh _ ht]; exact bot_le
      have hta : a ≤ hceil t := by
        rcases le_or_gt a (hceil t) with h1 | h1
        · exact h1
        · exfalso; apply hu
          have hmem := mem_grainZSeg hle ma mb le_rfl hle
          have hta' : t ≤ hintToReal a := hceil_le_iff.mp h1.le
          exact hceil_le_iff.mpr (h (hintToReal a) hmem hta')
      have htb : hceil t ≤ b := not_lt.mp ht
      have hmem := mem_grainZSeg hle ma mb hta htb
      have htu : u ≤ hintToReal (hceil t) := h _ hmem (hceil_le_iff.mp le_rfl)
      exact hanti (hceil_le_iff.mpr htu)
    · intro t h
      apply hlow
      have hmem := mem_grainZSeg hle ma mb le_rfl hle
      exact hceil_le_iff.mpr (h (hintToReal a) hmem)
    · intro t h
      apply hhigh
      have hmem := mem_grainZSeg hle ma mb hle le_rfl
      exact lt_hceil_iff.mpr (h (hintToReal b) hmem)

theorem flagOfZCut_zOn {a b : Hy ℤ} (hle : a ≤ b) (ma : G.Mod (hintToReal a)) (mb : G.Mod (hintToReal b))
    (A : Hy ℤ → V.Sub) (hanti : Antitone A)
    (hlow : ∀ z, z ≤ a → A z = ⊤) (hhigh : ∀ z, b < z → A z = ⊥)
    (hleg : ∀ (P : Probe) (u : P → fixed ℤ), IsInternal (A := P.obj) u →
      C.zoneSpace.plot (I := P) (fun p => Law.code (A (u p)).zone)) :
    (flagOfZCut hle ma mb A hanti hlow hhigh hleg).ZOn a b where
  integral t := by change A (hceil (ceilR t)) = A (hceil t); rw [hceil_ceilR]
  within := ⟨fun ht => hlow _ (hceil_le_iff.mpr ht), fun ht => hhigh _ (lt_hceil_iff.mpr ht)⟩

theorem flagOfZCut_cut_int {a b : Hy ℤ} (hle : a ≤ b) (ma : G.Mod (hintToReal a)) (mb : G.Mod (hintToReal b))
    (A : Hy ℤ → V.Sub) (hanti : Antitone A)
    (hlow : ∀ z, z ≤ a → A z = ⊤) (hhigh : ∀ z, b < z → A z = ⊥)
    (hleg : ∀ (P : Probe) (u : P → fixed ℤ), IsInternal (A := P.obj) u →
      C.zoneSpace.plot (I := P) (fun p => Law.code (A (u p)).zone)) (z : Hy ℤ) :
    (flagOfZCut hle ma mb A hanti hlow hhigh hleg).cut (hintToReal z) = A z := by
  change A (hceil (hintToReal z)) = A z; rw [hceil_int]

end ZCutFlag

section SumDimAndCuts
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

/-- Cumulative sum-of-dimensions excess `η_r := ∑_{k < r} (2 * cardM * stepCompErr k + cardM * stepLiftErr k)`. -/
def sumDimErr (r : Tset S) : G.R :=
  hsum (I := Kset S) (fun k => if hval k < hval r then
    2 * cardM S * S.stepCompErr k + cardM S * stepLiftErr S k else 0)

/-- Legality of the `Ucut` summand family. -/
theorem legal_Ucut_term (r : Tset S) (t : Hy ℤ) :
    LegalFam (fun m : Mset S => (if t ≤ ZSeg.val m then Rtr S r m else (⊥ : V.Sub)).zone) := by
  obtain ⟨p, hp⟩ := internal_int_le (internalConst (Mset S) (B := fixed ℤ) t) CutSeq.zsegVal_internal
  intro Q u
  obtain ⟨v, hv⟩ := internalComp ⟨p, rfl⟩ ⟨u, rfl⟩
  have hR : C.zoneSpace.plot (I := Q) (fun q => Law.code (Rtr S r (ieval u q)).zone) := by
    have hidx := zip_internal (internalConst Q.obj r) ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := hidx
    have hcu : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S (zip r (ieval u q))).op) :=
      EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
        (κ.allWire.legal_all _ Q)
        (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
          (row_const V.wire) (boxedU_of_internal ⟨w, funext fun q => congrFun hw q⟩))
        ((κ.allArr _ _).legal_all (projUWire S).op Q)
    have him := C.legal_imageZone (fun _ => (Amb S).wire) (fun _ => V.wire)
      (fun _ => (Gtr S r).zone) (fun q => (coordUWire S (zip r (ieval u q))).op)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
      ((C.zoneAll _).legal_all (Gtr S r).zone Q) hcu
    have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ (fun _ => V.den)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all V.den Q)
    have hsum := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2
      ((κ.allArr _ _).legal_all _ Q)
    convert hsum using 1; funext q; congr 1
    exact Hom.wireMap_image_zone (coordUWire S (zip r (ieval u q))) (Gtr S r)
  exact C.zoneSpace.patch v hR ((C.zoneAll _).legal_all (⊥ : V.Sub).zone Q)
    (fun q hq => by dsimp only; rw [ite_eq_left ((hp _).mp (by rwa [← congrFun hv q] at hq))])
    (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact (hp _).mpr h))])

/-- Tail-sum cut `Ucut S r t := ⋁_{m ≥ t} Rtr S r m`. -/
def Ucut (r : Tset S) (t : Hy ℤ) : V.Sub :=
  subJoin S.smM (fun m => if t ≤ ZSeg.val m then Rtr S r m else ⊥) (legal_Ucut_term S r t)

/-- Clamped DP cut: literally `⊤` for `t ≤ -S.M`, `Ucut S r t` for `-S.M < t`, and `⊥` for `S.M < t`. -/
def dpCut (r : Tset S) (t : Hy ℤ) : V.Sub :=
  if t ≤ -S.M then ⊤ else Ucut S r t

theorem Ucut_high (r : Tset S) {t : Hy ℤ} (ht : S.M < t) : Ucut S r t = ⊥ := by
  apply bot_unique; apply subJoin_le S.smM; intro m
  have hle : ZSeg.val m ≤ S.M := zseg_hi (hyZ_neg_le_self S.nnM) m
  rw [ite_eq_right (not_le.mpr (hle.trans_lt ht))]

theorem dpCut_low (r : Tset S) {t : Hy ℤ} (ht : t ≤ -S.M) : dpCut S r t = ⊤ :=
  ite_eq_left ht

theorem dpCut_high (r : Tset S) {t : Hy ℤ} (ht : S.M < t) : dpCut S r t = ⊥ := by
  unfold dpCut; rw [ite_eq_right (not_le.mpr ((hyZ_neg_le_self S.nnM).trans_lt ht))]; exact Ucut_high S r ht

theorem dpCut_anti (r : Tset S) : Antitone (dpCut S r) := by
  intro t1 t2 h12
  unfold dpCut
  by_cases h1 : t1 ≤ -S.M
  · rw [ite_eq_left h1]; exact le_top
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (h12.trans h2))]
    apply subJoin_le S.smM; intro m
    split_ifs with hm
    · exact (by rw [ite_eq_left (h12.trans hm)] : Rtr S r m = _).trans_le (le_subJoin S.smM _ _ m)
    · exact bot_le

theorem Ucut_le_dpCut (r : Tset S) (t : Hy ℤ) : Ucut S r t ≤ dpCut S r t := by
  unfold dpCut
  split_ifs
  · exact le_top
  · exact le_rfl

/-- `Rtr S 0 m = ⊤` for `m = 0` and `⊥` for `m ≠ 0`. -/
theorem Rtr_zero_eq (m : Mset S) :
    Rtr S (hFinZero N) m = if m = mZero S then ⊤ else ⊥ := by
  split_ifs with hm
  · rw [hm]
    apply top_unique; rw [← GtrZ_zero_image S ⊤]
    apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
    rw [Hom.mem_preimage]
    have heq := ((mem_GtrZ S).mp hz).2.2.2.1
    rw [← heq]
    exact (Hom.mem_image _ _ _).mpr ⟨z, hz, rfl⟩
  · apply bot_unique; apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
    rw [Hom.mem_preimage]
    have hU := ((mem_GtrZ S).mp hz).2.1 (zip (hFinZero N) m)
    simp only [left_zip, right_zip, hFinZero_val N, le_rfl, true_and] at hU
    have hnz : ¬ (|ZSeg.val m| ≤ hnatToInt 0 * R) := fun h => by
      have h0 : hnatToInt (0 : Hy ℕ) = 0 := by
        rw [show (0 : Hy ℕ) = germ Stage.first (fun _ => 0) from (germ_const _ _).symm,
          show (0 : Hy ℤ) = germ Stage.first (fun _ => 0) from (germ_const _ _).symm]
        simp only [hnatToInt, hyMap_germ]; rfl
      rw [h0, zero_mul] at h
      have hzv : ZSeg.val m = 0 := hyZ_abs_eq_zero h
      exact hm (zseg_val_inj (hzv.trans (mZero_val S).symm))
    rw [ite_eq_right hnz] at hU; exact hU

theorem Rtr_zero_sum_dim : hsum (I := Mset S) (fun m => (Rtr S (hFinZero N) m).dim) = V.dim := by
  have heq : (fun m : Mset S => (Rtr S (hFinZero N) m).dim) =
      fun m => if m = mZero S then V.dim else 0 := funext fun m => by
    rw [Rtr_zero_eq S m]; split_ifs
    · exact sub_top_dim V
    · exact sub_bot_dim V
  rw [heq]
  exact hsum_ite_eq S.smM (mZero S) V.dim

/-- **Theorem 6 (`Rtr_sum_dim_le`)**: For every `r : Tset S`,
    `∑_{m ∈ Mset S} (Rtr S r m).dim ≤ V.dim + sumDimErr S r`! -/
theorem Rtr_sum_dim_le (r : Tset S) :
    hsum (I := Mset S) (fun m => (Rtr S r m).dim) ≤ V.dim + sumDimErr S r := by
  let rNat := hval r
  have mr : G.Mod (hnatToReal rNat) := by
    have hle : hnatToReal rNat ≤ hnatToReal N := by
      have h1 : rNat ≤ N := hFin_val_le r
      obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ rNat N
      rw [← hfr, ← hfN] at h1 ⊢
      simp only [hnatToReal, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => by exact_mod_cast h)
    obtain ⟨n, hn⟩ := mod_iff.mp S.modN
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    rw [abs_of_nonneg (real_nat_nn _)]; exact hle.trans (le_abs_self _)
  obtain ⟨emb, hemb⟩ : ∃ emb : Arr (HFin (rNat + 1)) (Tset S), ∀ i, hval (ieval emb i) = hval i :=
    hFin_embed (by
      have h1 : rNat ≤ N := hFin_val_le r
      obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ rNat N
      rw [← hfr, ← hfN] at h1 ⊢
      rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
      change hyMap₂ (· + ·) (germ j fr) (germ j _) ≤ hyMap₂ (· + ·) (germ j fN) (germ j _)
      rw [hyMap₂_germ, hyMap₂_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => Nat.succ_le_succ h))
  obtain ⟨embK, hembK⟩ : ∃ embK : Arr (HFin rNat) (Kset S), ∀ i, hval (ieval embK i) = hval i :=
    hFin_embed (hFin_val_le r)
  -- Single-step increase bound for every `k : Kset S`:
  have hstep (k : Kset S) :
      hsum (I := Mset S) (fun m' => (Rtr S (hFinSucc k) m').dim) -
      hsum (I := Mset S) (fun m => (Rtr S (hFinCast k) m).dim) ≤
        2 * cardM S * S.stepCompErr k + cardM S * stepLiftErr S k := by
    -- By `Rtr_backward_leak S k m'`, for each `m'`:
    -- `(Rtr (succ k) m').dim ≤ ∑_w (if |m' - w| ≤ k * R then (Rtr (cast k) (m' - w) ⊓ E k w).dim else 0) + stepLiftErr k`!
    have hpt (m' : Mset S) :
        (Rtr S (hFinSucc k) m').dim ≤
          hsum (I := Vset S) (fun w =>
            if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval k) * R
            then (Rtr S (hFinCast k) (ieval (shiftSubM S w) m') ⊓ S.E k w).dim else 0) +
          stepLiftErr S k := by
      have hbk := Rtr_backward_leak S k m' (S.legal_Rtr_shift_inf_E k m')
      let J := subJoin S.smV (fun w =>
        if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval k) * R
        then Rtr S (hFinCast k) (ieval (shiftSubM S w) m') ⊓ S.E k w else ⊥)
        (S.legal_Rtr_shift_inf_E k m')
      have h1 : (Rtr S (hFinSucc k) m').dim ≤ J.dim + stepLiftErr S k := by
        have hdm : (Rtr S (hFinSucc k) m' ⊓ J).dim ≤ J.dim := sub_dim_mono inf_le_right
        unfold subLeak at hbk
        linarith
      have h2 := subJoin_dim_le_hsum S.smV (S.legal_Rtr_shift_inf_E k m')
      have heq_f : (fun w : Vset S =>
          (if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval k) * R
           then Rtr S (hFinCast k) (ieval (shiftSubM S w) m') ⊓ S.E k w else ⊥).dim) =
          (fun w : Vset S =>
            if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval k) * R
            then (Rtr S (hFinCast k) (ieval (shiftSubM S w) m') ⊓ S.E k w).dim else 0) :=
        funext fun w => by
          split_ifs
          · rfl
          · exact sub_bot_dim V
      rw [heq_f] at h2
      linarith
    -- Sum over `m' ∈ Mset S`, reindex `(m', w) ↦ (m' - w, w)` via bijection on `Mset × Vset`,
    -- and apply `spectral_Z_sum_dim_le` for each `m`!
    have hsum1 : hsum (I := Mset S) (fun m' => (Rtr S (hFinSucc k) m').dim) ≤
        hsum (I := ProdObj (Mset S) (Vset S)) (fun mw =>
          if |ZSeg.val (left mw) - ZSeg.val (right mw)| ≤ hnatToInt (hval k) * R
          then (Rtr S (hFinCast k) (ieval (shiftSubM S (right mw)) (left mw)) ⊓ S.E k (right mw)).dim else 0) +
        cardM S * stepLiftErr S k := by
      have hle_m := hsum_le S.smM (S.Rtr_dim_approx (hFinSucc k)) (S.shift_sum_add_const_approx k) hpt
      rw [hsum_add S.smM (S.shift_sum_approx k) (approx_const (Mset S) (stepLiftErr S k)),
        hsum_const S.smM (stepLiftErr S k)] at hle_m
      have hfub := hsum_prod S.smM S.smV (S.shift_pair_approx k)
      simp only [left_zip, right_zip] at hfub
      rw [hfub] at hle_m
      exact hle_m
    -- Reindex `(m', w) ↔ (m, w)` with `m' = m + w` (bijection on `{|m| ≤ k * R} × Vset`, zero outside!):
    have hreidx : hsum (I := ProdObj (Mset S) (Vset S)) (fun mw =>
          if |ZSeg.val (left mw) - ZSeg.val (right mw)| ≤ hnatToInt (hval k) * R
          then (Rtr S (hFinCast k) (ieval (shiftSubM S (right mw)) (left mw)) ⊓ S.E k (right mw)).dim else 0) ≤
        hsum (I := ProdObj (Mset S) (Vset S)) (fun mw => (Rtr S (hFinCast k) (left mw) ⊓ S.E k (right mw)).dim) := by
      -- Build involution/bijection `(m, w) ↦ (m + w, w)` on `{|m| ≤ k * R} × Vset`!
      obtain ⟨bij, hbij, hbij_val⟩ := S.exists_shift_bijection k
      have heq_b : hsum (I := ProdObj (Mset S) (Vset S)) (fun mw =>
            if |ZSeg.val (left mw) - ZSeg.val (right mw)| ≤ hnatToInt (hval k) * R
            then (Rtr S (hFinCast k) (ieval (shiftSubM S (right mw)) (left mw)) ⊓ S.E k (right mw)).dim else 0) =
          hsum (I := ProdObj (Mset S) (Vset S)) (fun mw =>
            if |ZSeg.val (left mw)| ≤ hnatToInt (hval k) * R
            then (Rtr S (hFinCast k) (left mw) ⊓ S.E k (right mw)).dim else 0) :=
        hsum_reindex (prod_small S.smM S.smV) (prod_small S.smM S.smV) bij hbij (S.shift_pair_approx k) (fun mw => hbij_val mw)
      rw [heq_b]
      exact hsum_le (prod_small S.smM S.smV) (S.Rtr_inf_E_masked_approx k) (S.Rtr_inf_E_approx k) fun mw => by
        split_ifs
        · exact le_rfl
        · exact sub_dim_nonneg _
    -- Apply `hsum_prod` and `spectral_Z_sum_dim_le` for each `m`:
    have hsum2 : hsum (I := ProdObj (Mset S) (Vset S)) (fun mw => (Rtr S (hFinCast k) (left mw) ⊓ S.E k (right mw)).dim) ≤
        hsum (I := Mset S) (fun m => (Rtr S (hFinCast k) m).dim) + 2 * cardM S * S.stepCompErr k := by
      have hfub2 := hsum_prod S.smM S.smV (S.Rtr_inf_E_approx k)
      simp only [left_zip, right_zip] at hfub2
      rw [← hfub2]
      have hspec (m : Mset S) :
          hsum (I := Vset S) (fun w => (Rtr S (hFinCast k) m ⊓ S.E k w).dim) ≤
            (Rtr S (hFinCast k) m).dim + 2 * S.stepCompErr k :=
        spectral_Z_sum_dim_le S.smV (S.legal_E k) (Rtr S (hFinCast k) m) (step_ker_dim_le S k)
      have hle_m := hsum_le S.smM (S.Rtr_inf_E_sumV_approx k)
        (S.Rtr_dim_add_const_approx (hFinCast k) (2 * S.stepCompErr k)) hspec
      rw [hsum_add S.smM (S.Rtr_dim_approx (hFinCast k)) (approx_const (Mset S) (2 * S.stepCompErr k)),
        hsum_const S.smM (2 * S.stepCompErr k)] at hle_m
      have hmul : res G (hnatToReal (hcard (Mset S))) * (2 * S.stepCompErr k) = 2 * cardM S * S.stepCompErr k := by
        unfold cardM; ring
      linarith
    linarith
  -- Telescope from `0` to `r` via `hsum_hFin_step'`!
  have htel := hsum_hFin_step' mr (f := fun i => hsum (I := Mset S) (fun m => (Rtr S (ieval emb i) m).dim))
    (S.Rtr_sum_dim_approx emb)
  have h0 : ieval emb (hFinZero rNat) = hFinZero N := hFin_val_inj (by rw [hemb, hFinZero_val, hFinZero_val])
  have hr_eq : ieval emb (hFinLast rNat) = r := hFin_val_inj (by rw [hemb, hFinLast_val])
  rw [h0, hr_eq, Rtr_zero_sum_dim S] at htel
  have hsmR : G.Small (HFin rNat) := ⟨(finite_fin rNat).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mr⟩
  have hle_tel := hsum_le hsmR (S.Rtr_sum_dim_step_approx emb) (S.sumDimErr_step_approx embK) fun i => by
    have hc : ieval emb (hFinCast i) = hFinCast (ieval embK i) :=
      hFin_val_inj (by rw [hemb, hFinCast_val, hFinCast_val, hembK])
    have hs : ieval emb (hFinSucc i) = hFinSucc (ieval embK i) :=
      hFin_val_inj (by rw [hemb, hFinSucc_val, hFinSucc_val, hembK])
    rw [hc, hs]; exact hstep (ieval embK i)
  have hreidx_k : hsum (I := HFin rNat) (fun i =>
        2 * cardM S * S.stepCompErr (ieval embK i) + cardM S * stepLiftErr S (ieval embK i)) =
      sumDimErr S r := by
    unfold sumDimErr
    exact (hsum_hFin_init S.modN mr embK hembK S.sumDimErr_term_approx).trans (by congr 1)
  rw [hreidx_k] at hle_tel
  linarith

/-- Total complementarity error bound for `dpCut S r t` and `dpCut S.swap r (1 - t)`. -/
def dpCompErr (r : Tset S) : G.R :=
  sumDimErr S r + 2 * cardM S * cumCompErr S r

theorem legal_Ucut_lt_term (r : Tset S) (t : Hy ℤ) :
    LegalFam (fun m : Mset S => (if ZSeg.val m < t then Rtr S r m else (⊥ : V.Sub)).zone) := by
  obtain ⟨p, hp⟩ := internal_int_lt CutSeq.zsegVal_internal (internalConst (Mset S) (B := fixed ℤ) t)
  intro Q u
  obtain ⟨v, hv⟩ := internalComp ⟨p, rfl⟩ ⟨u, rfl⟩
  exact C.zoneSpace.patch v (S.legal_Rtr r Q u) ((C.zoneAll _).legal_all (⊥ : V.Sub).zone Q)
    (fun q hq => by dsimp only; rw [ite_eq_left ((hp _).mp (by rwa [← congrFun hv q] at hq))])
    (fun q hq => by dsimp only; rw [ite_eq_right (fun h => hq (by rw [← congrFun hv q]; exact (hp _).mpr h))])

theorem Ucut_swap_eq (r : Tset S) (t : Hy ℤ) :
    Ucut S.swap r (1 - t) =
      subJoin S.smM (fun m => if ZSeg.val m < t then Rtr S r m else ⊥) (legal_Ucut_lt_term S r t) := by
  apply le_antisymm
  · apply subJoin_le S.smM; intro m'
    split_ifs with h1
    · let m : Mset S := ieval (zsegNeg S.nnM) m'
      have hm_val : ZSeg.val m = -ZSeg.val m' := zsegNeg_val S.nnM m'
      have hlt : ZSeg.val m < t := by
        have h1' : 1 - t ≤ -ZSeg.val m := by rw [hm_val, neg_neg]; exact h1
        exact hyZ_lt_of_one_sub_le_neg h1'
      have hsw : Rtr S.swap r m' = Rtr S r m :=
        Rtr_swap S r m m' (by rw [hm_val]; exact (neg_neg (ZSeg.val m')).symm)
      rw [hsw]
      have hle : (if ZSeg.val m < t then Rtr S r m else ⊥) ≤ _ :=
        le_subJoin S.smM (fun m => if ZSeg.val m < t then Rtr S r m else ⊥) (legal_Ucut_lt_term S r t) m
      rwa [ite_eq_left hlt] at hle
    · exact bot_le
  · apply subJoin_le S.smM; intro m
    split_ifs with h1
    · let m' : Mset S.swap := ieval (zsegNeg S.nnM) m
      have hm'_val : ZSeg.val m' = -ZSeg.val m := zsegNeg_val S.nnM m
      have hge : 1 - t ≤ ZSeg.val m' := by
        rw [hm'_val]
        exact hyZ_one_sub_le_neg_of_lt h1
      have hsw : Rtr S.swap r m' = Rtr S r m := Rtr_swap S r m m' hm'_val
      rw [← hsw]
      have hle : (if 1 - t ≤ ZSeg.val m' then Rtr S.swap r m' else ⊥) ≤ Ucut S.swap r (1 - t) :=
        le_subJoin S.smM (fun m' => if 1 - t ≤ ZSeg.val m' then Rtr S.swap r m' else ⊥)
          (legal_Ucut_term S.swap r (1 - t)) m'
      rwa [ite_eq_left hge] at hle
    · exact bot_le

theorem Ucut_sup_swap (r : Tset S) (t : Hy ℤ) :
    Ucut S r t ⊔ Ucut S.swap r (1 - t) = subJoin S.smM (Rtr S r) (S.legal_Rtr r) := by
  rw [Ucut_swap_eq S r t]
  apply le_antisymm
  · refine sup_le (subJoin_le S.smM fun m => ?_) (subJoin_le S.smM fun m => ?_)
    · split_ifs
      · exact le_subJoin S.smM (Rtr S r) (S.legal_Rtr r) m
      · exact bot_le
    · split_ifs
      · exact le_subJoin S.smM (Rtr S r) (S.legal_Rtr r) m
      · exact bot_le
  · apply subJoin_le S.smM; intro m
    rcases le_or_gt t (ZSeg.val m) with h | h
    · have hle : (if t ≤ ZSeg.val m then Rtr S r m else ⊥) ≤ Ucut S r t :=
        le_subJoin S.smM (fun m => if t ≤ ZSeg.val m then Rtr S r m else ⊥) (legal_Ucut_term S r t) m
      rw [ite_eq_left h] at hle
      exact hle.trans le_sup_left
    · have hle : (if ZSeg.val m < t then Rtr S r m else ⊥) ≤ _ :=
        le_subJoin S.smM (fun m => if ZSeg.val m < t then Rtr S r m else ⊥) (legal_Ucut_lt_term S r t) m
      rw [ite_eq_left h] at hle
      exact hle.trans le_sup_right

theorem subLeak_top_join_Rtr (r : Tset S) :
    subLeak (⊤ : V.Sub) (subJoin S.smM (Rtr S r) (S.legal_Rtr r)) ≤ cardM S * cumCompErr S r := by
  have h1 : subLeak (⊤ : V.Sub) (subJoin S.smM (Rtr S r) (S.legal_Rtr r)) ≤
      subLeak (⊤ : V.Sub) ((projX S).image (Gtr S r)) :=
    subLeak_mono_right _ (GtrZ_image_le_join S ⊤ r (S.legal_Rtr r))
  have h2 : subLeak (⊤ : V.Sub) ((projX S).image (Gtr S r)) ≤ cardM S * cumPortsErr S ⊤ r :=
    GtrZ_image_leak_le S ⊤ r
  have h3 : cumPortsErr S ⊤ r ≤ cumCompErr S r := by
    unfold cumPortsErr cumCompErr
    exact hsum_le S.smN (S.cumPortsErr_term_approx ⊤ r) (S.cumCompErr_term_approx r) fun k => by
      split_ifs
      · exact S.stepPortsErr_top_le_compErr k
      · exact le_rfl
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (cardM_nonneg S)))

/-- **Theorem 7 (`dpCut_compErr_le`)**: For every `r : Tset S` and EVERY integer `t : Hy ℤ`,
    `compErr (dpCut S r t) (dpCut S.swap r (1 - t)) ≤ dpCompErr S r`! -/
theorem dpCut_compErr_le (r : Tset S) (t : Hy ℤ) :
    compErr (dpCut S r t) (dpCut S.swap r (1 - t)) ≤ dpCompErr S r := by
  have hnn : 0 ≤ dpCompErr S r := by
    unfold dpCompErr
    have h1 : 0 ≤ sumDimErr S r := by
      unfold sumDimErr
      refine (hsum_zero S.smN).symm.trans_le
        (hsum_le S.smN (approx_const (Kset S) 0) (S.sumDimErr_ite_approx r) fun k => ?_)
      split_ifs
      · have hc : 0 ≤ S.stepCompErr k := S.stepCompErr_nonneg k
        have hl : 0 ≤ stepLiftErr S k := S.stepLiftErr_nonneg k
        have hm : 0 ≤ cardM S := cardM_nonneg S
        nlinarith
      · exact le_rfl
    have h2 : 0 ≤ cumCompErr S r := S.cumCompErr_nonneg r
    have hm : 0 ≤ cardM S := cardM_nonneg S
    nlinarith
  by_cases hlo : t ≤ -S.M
  · rw [dpCut_low S r hlo, dpCut_high S.swap r (by show S.M < 1 - t; exact hyZ_lt_one_sub_of_le_neg hlo)]
    unfold compErr; rw [top_inf_eq, sub_bot_dim V, top_sup_eq, sub_top_dim V, sub_self, zero_add]; exact hnn
  by_cases hhi : S.M < t
  · rw [dpCut_high S r hhi, dpCut_low S.swap r (by show 1 - t ≤ -S.M; exact hyZ_one_sub_le_neg_of_lt hhi)]
    unfold compErr; rw [bot_inf_eq, sub_bot_dim V, bot_sup_eq, sub_top_dim V, sub_self, zero_add]; exact hnn
  -- Middle range: `-S.M < t ≤ S.M`, so BOTH `dpCut` equal `Ucut`!
  have hswap_lo : ¬ (1 - t ≤ -S.swap.M) := hyZ_not_one_sub_le_neg (not_lt.mp hhi)
  unfold dpCut; rw [ite_eq_right hlo, ite_eq_right hswap_lo]
  have hsup := Ucut_sup_swap S r t
  have hlk := subLeak_top_join_Rtr S r
  rw [top_subLeak, ← hsup] at hlk
  have hd1 : (Ucut S r t).dim ≤ hsum (I := Mset S) (fun m => (if t ≤ ZSeg.val m then Rtr S r m else ⊥).dim) :=
    subJoin_dim_le_hsum S.smM (legal_Ucut_term S r t)
  have hd2 : (Ucut S.swap r (1 - t)).dim ≤ hsum (I := Mset S) (fun m => (if ZSeg.val m < t then Rtr S r m else ⊥).dim) := by
    rw [Ucut_swap_eq S r t]; exact subJoin_dim_le_hsum S.smM (legal_Ucut_lt_term S r t)
  have hsum_add_eq :
      hsum (I := Mset S) (fun m => (if t ≤ ZSeg.val m then Rtr S r m else ⊥).dim) +
      hsum (I := Mset S) (fun m => (if ZSeg.val m < t then Rtr S r m else ⊥).dim) =
      hsum (I := Mset S) (fun m => (Rtr S r m).dim) := by
    rw [← hsum_add S.smM (S.Rtr_ge_dim_approx r t) (S.Rtr_lt_dim_approx r t)]
    congr 1; funext m
    rcases le_or_gt t (ZSeg.val m) with h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_bot_dim V, add_zero]
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left h, sub_bot_dim V, zero_add]
  have hsum_le_V := Rtr_sum_dim_le S r
  have hmod := sub_dim_inf_add_sup (Ucut S r t) (Ucut S.swap r (1 - t))
  have hsum_u : (Ucut S r t).dim + (Ucut S.swap r (1 - t)).dim ≤ V.dim + sumDimErr S r := by linarith
  unfold compErr dpCompErr
  linarith

/-- **Theorem 8 (`dpCut_portsLeak_le`)**: For ANY pair of subspaces `(D, D')` on `V`,
    `portsLeak (dpCut S r t) D D'` is bounded linearly in `compErr D D'`, `cumCompErr S r`,
    `cumPortsErr S D r`, and `cumPortsErr S D' r`! -/
theorem dpCut_portsLeak_le (r : Tset S) (t : Hy ℤ) (D D' : V.Sub) :
    portsLeak (dpCut S r t) D D' ≤
      cardM S * (compErr D D' + 2 * cardM S * cumCompErr S r +
        cardM S * (cumPortsErr S D r + cumPortsErr S D' r)) := by
  have hcardM_ge1 : (1 : G.R) ≤ cardM S := S.one_le_cardM
  have hnn_inner : 0 ≤ 2 * cardM S * cumCompErr S r + cardM S * (cumPortsErr S D r + cumPortsErr S D' r) := by
    have h1 := S.cumCompErr_nonneg r
    have h2 := S.cumPortsErr_nonneg D r
    have h3 := S.cumPortsErr_nonneg D' r
    have hm := cardM_nonneg S
    nlinarith
  by_cases hlo : t ≤ -S.M
  · rw [dpCut_low S r hlo, portsLeak_top]
    have h1 : V.dim - (D ⊔ D').dim ≤ compErr D D' := by unfold compErr; linarith [sub_dim_nonneg (D ⊓ D')]
    have hc := compErr_nonneg D D'
    nlinarith
  -- Otherwise `dpCut S r t = Ucut S r t`!
  unfold dpCut; rw [ite_eq_right hlo]
  let H : (Amb S).Sub := GtrZ S D r ⊔ GtrZ S D' r
  have hH_le : H ≤ Gtr S r := sup_le (GtrZ_le_Gtr S D r) (GtrZ_le_Gtr S D' r)
  -- 1. Bound `subLeak (Gtr S r) H`:
  have hH_dim : V.dim - compErr D D' - cardM S * (cumPortsErr S D r + cumPortsErr S D' r) ≤ H.dim := by
    have h1 : ((projX S).image H).dim ≤ H.dim := by
      have hr := dim_inf_ker_add_image (projX S) H; linarith [sub_dim_nonneg (H ⊓ ker (projX S))]
    have him_eq : (projX S).image H = (projX S).image (GtrZ S D r) ⊔ (projX S).image (GtrZ S D' r) :=
      image_sup (projX S) _ _
    have hlk : subLeak (⊤ : V.Sub) ((projX S).image H) ≤
        compErr D D' + cardM S * (cumPortsErr S D r + cumPortsErr S D' r) := by
      rw [him_eq]
      have htri := subLeak_triangle (⊤ : V.Sub) (D ⊔ D')
        ((projX S).image (GtrZ S D r) ⊔ (projX S).image (GtrZ S D' r))
      have ht1 : subLeak (⊤ : V.Sub) (D ⊔ D') ≤ compErr D D' := by
        rw [top_subLeak]; unfold compErr; linarith [sub_dim_nonneg (D ⊓ D')]
      have ht2 := subLeak_sup_le D D' ((projX S).image (GtrZ S D r)) ((projX S).image (GtrZ S D' r))
      have hd1 : subLeak D ((projX S).image (GtrZ S D r)) ≤ cardM S * cumPortsErr S D r :=
        GtrZ_image_leak_le S D r
      have hd2 : subLeak D' ((projX S).image (GtrZ S D' r)) ≤ cardM S * cumPortsErr S D' r :=
        GtrZ_image_leak_le S D' r
      linarith
    rw [top_subLeak] at hlk
    linarith
  have hleak_H : subLeak (Gtr S r) H ≤
      compErr D D' + 2 * cardM S * cumCompErr S r + cardM S * (cumPortsErr S D r + cumPortsErr S D' r) := by
    unfold subLeak; rw [inf_of_le_right hH_le]
    have hg : (Gtr S r).dim ≤ V.dim + 2 * cardM S * cumCompErr S r := Gtr_dim_le S r
    linarith
  -- 2. For every `m ≥ t`, `(coordU (r, m)).image H ≤ (Ucut S r t ⊓ D) ⊔ (Ucut S r t ⊓ D')`!
  let W : V.Sub := (Ucut S r t ⊓ D) ⊔ (Ucut S r t ⊓ D')
  have hpt (m : Mset S) :
      subLeak (if t ≤ ZSeg.val m then Rtr S r m else ⊥) W ≤ subLeak (Gtr S r) H := by
    split_ifs with hm
    · have him_sub : (coordU S (zip r m)).image H ≤ W := by
        rw [image_sup]
        refine sup_le (le_sup_left.trans' (le_inf ?_ ?_)) (le_sup_right.trans' (le_inf ?_ ?_))
        · have hle : (if t ≤ ZSeg.val m then Rtr S r m else ⊥) ≤ Ucut S r t :=
            le_subJoin S.smM (fun m => if t ≤ ZSeg.val m then Rtr S r m else ⊥) (legal_Ucut_term S r t) m
          rw [ite_eq_left hm] at hle
          exact (image_mono (coordU S (zip r m)) (GtrZ_le_Gtr S D r)).trans hle
        · apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
          rw [Hom.mem_preimage]
          have hU := ((mem_GtrZ S).mp hz).2.1 (zip r m)
          simp only [left_zip, right_zip, le_rfl, true_and] at hU
          split_ifs at hU
          · exact hU
          · dsimp only; rw [sub_mem_bot.mp hU]; exact sub_mem_zero D
        · have hle : (if t ≤ ZSeg.val m then Rtr S r m else ⊥) ≤ Ucut S r t :=
            le_subJoin S.smM (fun m => if t ≤ ZSeg.val m then Rtr S r m else ⊥) (legal_Ucut_term S r t) m
          rw [ite_eq_left hm] at hle
          exact (image_mono (coordU S (zip r m)) (GtrZ_le_Gtr S D' r)).trans hle
        · apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
          rw [Hom.mem_preimage]
          have hU := ((mem_GtrZ S).mp hz).2.1 (zip r m)
          simp only [left_zip, right_zip, le_rfl, true_and] at hU
          split_ifs at hU
          · exact hU
          · dsimp only; rw [sub_mem_bot.mp hU]; exact sub_mem_zero D'
      exact (subLeak_mono_right _ him_sub).trans (leak_image_le (coordU S (zip r m)) (Gtr S r) H)
    · rw [subLeak_bot_left]; exact subLeak_nonneg _ _
  -- 3. Sum over `m ∈ Mset S` via `subJoin_leak_const_le`!
  have htot := subJoin_leak_const_le S.smM (legal_Ucut_term S r t) W
  have hsum_le_c := hsum_le S.smM (S.Rtr_ge_leak_const_approx r t W) (approx_const (Mset S) (subLeak (Gtr S r) H)) hpt
  rw [hsum_const S.smM (subLeak (Gtr S r) H)] at hsum_le_c
  exact htot.trans (hsum_le_c.trans (mul_le_mul_of_nonneg_left hleak_H (cardM_nonneg S)))

end SumDimAndCuts

section FlagsAndStepAdd
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R)

/-- Step-`r` input flag `stepFlag S r : Flag V` with `ZOn (-R) R`. -/
def stepFlag (r : Kset S) : Flag V :=
  flagOfZCut (hyZ_neg_le_self S.nnR) (by rw [int_neg]; exact mod_neg S.modR) S.modR
    (S.A r) (S.anti r) (S.low r) (S.high r)
    (fun P u hu => S.legalA P (fun _ => r) u (internalConst P.obj r) hu)

theorem stepFlag_zOn (r : Kset S) : (stepFlag S r).ZOn (-R) R :=
  flagOfZCut_zOn _ _ _ _ _ _ _ _

theorem stepFlag_cut_int (r : Kset S) (z : Hy ℤ) :
    (stepFlag S r).cut (hintToReal z) = S.A r z :=
  flagOfZCut_cut_int _ _ _ _ _ _ _ _ z

/-- Legality of `t ↦ (dpCut S r t).zone` over any internal probe `u : P → fixed ℤ`. -/
theorem legal_dpCut_aux (r : Tset S) (P : Probe) (u : P → fixed ℤ) (hu : IsInternal (A := P.obj) u) :
    C.zoneSpace.plot (I := P) (fun p => Law.code (dpCut S r (u p)).zone) := by
  obtain ⟨ua, rfl⟩ := hu
  have hpi : C.zoneSpace.plot (I := P) (fun p => Law.code
      (C.piZone S.smM (A := fun _ : Mset S => V.wire)
        (fun m => (if ieval ua p ≤ ZSeg.val m then Rtr S r m else (⊥ : V.Sub)).zone))) := by
    apply EngineHxLaws.legalPiZoneU (indexPlot_const P (Mset S)) (fun _ => S.smM)
    · intro Q _ _ _; exact κ.allWire.legal_all V.wire Q
    · intro Q v k hk
      by_cases hneQ : Nonempty Q
      · obtain ⟨q0⟩ := hneQ
        obtain ⟨ka, hka⟩ := hk.2 q0 (fun _ => rfl)
        have hkeq : ∀ q : Q, k q = ieval ka q := fun q => payload_inj (hka q)
        obtain ⟨pt, hpt⟩ := internal_int_le (internalComp ⟨ua, rfl⟩ ⟨v, rfl⟩)
          (internalComp CutSeq.zsegVal_internal ⟨ka, rfl⟩)
        exact C.zoneSpace.patch pt (S.legal_Rtr r Q ka) ((C.zoneAll _).legal_all (⊥ : V.Sub).zone Q)
          (fun q hq => by dsimp only; rw [hkeq q, ite_eq_left ((hpt q).mp hq)])
          (fun q hq => by dsimp only; rw [hkeq q, ite_eq_right (mt (hpt q).mpr hq)])
      · exact C.zoneSpace.empty hneQ _
  have him : C.zoneSpace.plot (I := P) (fun p => Law.code (Ucut S r (ieval ua p)).zone) := by
    have hp1 := C.legal_prodZone (fun _ => (objPow S.smM V).wire) (fun _ => V.wire) _ (fun _ => V.num)
      (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hpi ((C.zoneAll _).legal_all _ P)
    have hp2 := C.legal_prodZone (fun _ => Knobs.prod (objPow S.smM V).wire V.wire)
      (fun _ => Knobs.prod (objPow S.smM V).wire V.wire) (fun _ => (codiagHom S.smM V).graph.zone) _
      (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) ((C.zoneAll _).legal_all _ P) hp1
    have hc := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (objPow S.smM V).wire V.wire))
      (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hp2 ((κ.allArr _ _).legal_all _ P)
    have hrg := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
      (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hc ((κ.allArr _ _).legal_all _ P)
    have hres := C.legal_imageZone _ _ _ (fun _ => Knobs.snd (objPow S.smM V).wire V.wire)
      (κ.allWire.legal_all _ P) (κ.allWire.legal_all _ P) hrg ((κ.allArr _ _).legal_all _ P)
    convert hres using 1; funext p; congr 1; exact Hom.image_zone (codiagHom S.smM V) _
  obtain ⟨ple, hple⟩ := internal_int_le ⟨ua, rfl⟩ (internalConst P.obj (B := fixed ℤ) (-S.M))
  exact C.zoneSpace.patch ple ((C.zoneAll _).legal_all (⊤ : V.Sub).zone P) him
    (fun p hp => by unfold dpCut; rw [ite_eq_left ((hple p).mp hp)])
    (fun p hp => by unfold dpCut; rw [ite_eq_right (mt (hple p).mpr hp)])

/-- DP-graph running-sum flag `dpFlag S r : Flag V` with `ZOn (-S.M) S.M`. -/
def dpFlag (r : Tset S) : Flag V :=
  flagOfZCut (hyZ_neg_le_self S.nnM) (by rw [int_neg]; exact mod_neg S.modM) S.modM
    (dpCut S r) (dpCut_anti S r) (fun _ h => dpCut_low S r h) (fun _ h => dpCut_high S r h)
    (legal_dpCut_aux S r)

theorem dpFlag_zOn (r : Tset S) : (dpFlag S r).ZOn (-S.M) S.M :=
  flagOfZCut_zOn _ _ _ _ _ _ _ _

theorem dpFlag_cut_int (r : Tset S) (z : Hy ℤ) :
    (dpFlag S r).cut (hintToReal z) = dpCut S r z :=
  flagOfZCut_cut_int _ _ _ _ _ _ _ _ z

/-- **Theorem 9a (Direction 1 of Step-Addition)**:
    `subLeak (dpCut S (succ r) t) ((flagAdd (stepFlag S r) (dpFlag S (cast r))).cut (hintToReal t)) ≤ cardM S * stepLiftErr S r`! -/
theorem dpFlag_step_add_le_bwd (r : Kset S) (t : Hy ℤ) :
    subLeak (dpCut S (hFinSucc r) t)
      ((flagAdd (stepFlag S r) (dpFlag S (hFinCast r))).cut (hintToReal t)) ≤
      cardM S * stepLiftErr S r := by
  let Target := (flagAdd (stepFlag S r) (dpFlag S (hFinCast r))).cut (hintToReal t)
  by_cases hlo : t ≤ -S.M
  · rw [dpCut_low S (hFinSucc r) hlo]
    -- Show `subJoin_m (Rtr (cast r) m) ≤ Target`: for `w = -R`, `stepFlag r (-R) = ⊤` and `t + R ≤ -r * R`!
    have hjoin_le : subJoin S.smM (Rtr S (hFinCast r)) (S.legal_Rtr (hFinCast r)) ≤ Target := by
      have h1 : dpCut S (hFinCast r) (t + R) ≤ Target := by
        have hadd := (flagAdd_adds (stepFlag S r) (dpFlag S (hFinCast r)) (hintToReal t) Target).mp le_rfl
          (hintToReal (-R)) (hintToReal (t + R)) (by
            obtain ⟨j, ft, fR, hft, hfR⟩ := hy_pair_germ t R
            rw [← hft, ← hfR]
            change hyMap (fun z : ℤ => (z : ℝ)) (germ j ft) ≤
              hyMap₂ (· + ·) (hyMap (fun z : ℤ => (z : ℝ)) (hyMap (fun z : ℤ => -z) (germ j fR)))
                (hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· + ·) (germ j ft) (germ j fR)))
            rw [hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ, hyMap_germ, hyMap₂_germ]
            exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by push_cast; linarith))
        rw [stepFlag_cut_int S r (-R), S.low r (-R) le_rfl, top_inf_eq, dpFlag_cut_int] at hadd
        exact hadd
      refine le_trans ?_ (le_trans (Ucut_le_dpCut S (hFinCast r) (t + R)) h1)
      apply subJoin_le S.smM; intro m
      by_cases hm : |ZSeg.val m| ≤ hnatToInt (hval r) * R
      · have hge : t + R ≤ ZSeg.val m := by
          have hr1 : hnatToInt (hval r) + 1 ≤ hnatToInt N := by
            have hrN := hFin_val_lt r
            obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ (hval r) N
            rw [← hfr, ← hfN] at hrN ⊢
            rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
            simp only [hnatToInt, hyMap_germ]
            change hyMap₂ (· + ·) (germ j _) (germ j _) ≤ germ j _
            rw [hyMap₂_germ]
            exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hrN).mono fun _ h => by omega)
          have hmul : (hnatToInt (hval r) + 1) * R ≤ S.M := hyZ_mul_le_mul_of_nonneg_right hr1 S.nnR
          exact hyZ_add_le_of_bounds hlo S.nnR hm hmul
        have hle : (if t + R ≤ ZSeg.val m then Rtr S (hFinCast r) m else ⊥) ≤ Ucut S (hFinCast r) (t + R) :=
          le_subJoin S.smM _ (legal_Ucut_term S (hFinCast r) (t + R)) m
        rwa [ite_eq_left hge] at hle
      · -- `Rtr S (cast r) m = ⊥` when `|m| > r * R`!
        have hbot : Rtr S (hFinCast r) m = ⊥ := by
          apply bot_unique; apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
          rw [Hom.mem_preimage]
          have hU := ((mem_GtrZ S).mp hz).2.1 (zip (hFinCast r) m)
          simp only [left_zip, right_zip, hFinCast_val r, le_rfl, true_and, ite_eq_right hm] at hU
          exact hU
        rw [hbot]; exact bot_le
    have hlk := (subLeak_mono_right _ hjoin_le).trans (subLeak_top_join_Rtr S (hFinCast r))
    have hcum_le : cumCompErr S (hFinCast r) ≤ stepLiftErr S r := by
      unfold stepLiftErr
      have h1 : cumCompErr S (hFinCast r) ≤ cumCompErr S (hFinSucc r) := S.cumCompErr_mono_step r
      have h2 := S.stepCompErr_nonneg r
      have h3 := S.cumPortsErr_E_sum_nonneg r
      have h4 : (1 : G.R) ≤ cardM S := S.one_le_cardM
      have h5 := S.cumCompErr_nonneg (hFinSucc r)
      have h6 : cumCompErr S (hFinSucc r) ≤ 2 * cardM S * cumCompErr S (hFinSucc r) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith [h4] : (1 : G.R) ≤ 2 * cardM S) h5
      have h7 : 0 ≤ cardM S * hsum (I := Vset S) (fun w => cumPortsErr S (S.E r w) (hFinCast r)) :=
        mul_nonneg (cardM_nonneg S) h3
      linarith
    exact hlk.trans (mul_le_mul_of_nonneg_left hcum_le (cardM_nonneg S))
  -- Main case: `-S.M < t`, so `dpCut S (succ r) t = Ucut S (succ r) t`!
  unfold dpCut; rw [ite_eq_right hlo]
  have hpt (m' : Mset S) :
      subLeak (if t ≤ ZSeg.val m' then Rtr S (hFinSucc r) m' else ⊥) Target ≤ stepLiftErr S r := by
    split_ifs with hm'
    · have hbk := Rtr_backward_leak S r m' (S.legal_Rtr_shift_inf_E r m')
      have hsub : subJoin S.smV (fun w =>
          if |ZSeg.val m' - ZSeg.val w| ≤ hnatToInt (hval r) * R
          then Rtr S (hFinCast r) (ieval (shiftSubM S w) m') ⊓ S.E r w else ⊥)
          (S.legal_Rtr_shift_inf_E r m') ≤ Target := by
        apply subJoin_le S.smV; intro w
        split_ifs with hbd
        · have hbdM : |ZSeg.val m' - ZSeg.val w| ≤ S.M := hbd.trans (hyZ_mul_le_mul_of_nonneg_right (by
            have hrN := (hFin_val_lt r).le
            obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ (hval r) N
            rw [← hfr, ← hfN] at hrN ⊢
            simp only [hnatToInt, hyMap_germ]
            exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hrN).mono fun _ h => by exact_mod_cast h)) S.nnR)
          have hge : t - ZSeg.val w ≤ ZSeg.val (ieval (shiftSubM S w) m') := by
            rw [shiftSubM_val S w m' hbdM]; exact hyZ_sub_le_sub_right hm'
          have hR_le : Rtr S (hFinCast r) (ieval (shiftSubM S w) m') ≤ dpCut S (hFinCast r) (t - ZSeg.val w) := by
            have hle : (if t - ZSeg.val w ≤ ZSeg.val (ieval (shiftSubM S w) m')
                then Rtr S (hFinCast r) (ieval (shiftSubM S w) m') else ⊥) ≤
                Ucut S (hFinCast r) (t - ZSeg.val w) :=
              le_subJoin S.smM _ (legal_Ucut_term S (hFinCast r) (t - ZSeg.val w)) (ieval (shiftSubM S w) m')
            rw [ite_eq_left hge] at hle
            exact hle.trans (Ucut_le_dpCut S (hFinCast r) (t - ZSeg.val w))
          have hE_le : S.E r w ≤ S.A r (ZSeg.val w) := inf_le_left
          have hadd := (flagAdd_adds (stepFlag S r) (dpFlag S (hFinCast r)) (hintToReal t) Target).mp le_rfl
            (hintToReal (ZSeg.val w)) (hintToReal (t - ZSeg.val w)) (by
              obtain ⟨j, ft, fw, hft, hfw⟩ := hy_pair_germ t (ZSeg.val w)
              rw [← hft, ← hfw]
              change hyMap (fun z : ℤ => (z : ℝ)) (germ j ft) ≤
                hyMap₂ (· + ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j fw))
                  (hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· - ·) (germ j ft) (germ j fw)))
              rw [hyMap_germ, hyMap_germ, hyMap₂_germ, hyMap_germ, hyMap₂_germ]
              exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by push_cast; linarith))
          rw [stepFlag_cut_int, dpFlag_cut_int] at hadd
          exact (inf_comm _ _).le.trans ((inf_le_inf hE_le hR_le).trans hadd)
        · exact bot_le
      exact (subLeak_mono_right _ hsub).trans hbk
    · rw [subLeak_bot_left]; exact S.stepLiftErr_nonneg r
  have htot := subJoin_leak_const_le S.smM (legal_Ucut_term S (hFinSucc r) t) Target
  have hsum_le_c := hsum_le S.smM (S.Rtr_ge_leak_const_approx (hFinSucc r) t Target)
    (approx_const (Mset S) (stepLiftErr S r)) hpt
  rw [hsum_const S.smM (stepLiftErr S r)] at hsum_le_c
  exact htot.trans hsum_le_c

private theorem exists_shift_embV {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R) (w : Vset S) :
    let kLen : Hy ℕ := hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (ZSeg.val w) R
    ∃ embV : Arr (HFin kLen) (Vset S), Function.Injective (ieval embV) ∧
      ∀ i : HFin kLen, ZSeg.val (ieval embV i) = ZSeg.val w + hnatToInt (hval i) := by
  intro kLen
  have hlo_v : ZSeg.val w ≤ R := zseg_hi (hyZ_neg_le_self S.nnR) w
  obtain ⟨j, fw, fR, hw, hR⟩ := hy_pair_germ (ZSeg.val w) R
  have hlo' : ∀ᶠ s in base j, -fR s ≤ fw s := by
    have h1 := zseg_lo w; rw [← hw, ← hR] at h1
    change hyMap (fun z : ℤ => -z) _ ≤ _ at h1; rw [hyMap_germ] at h1; exact (hyPred₂_iff (· ≤ ·)).mp h1
  have hhi' : ∀ᶠ s in base j, fw s ≤ fR s := by rw [← hw, ← hR] at hlo_v; exact (hyPred₂_iff (· ≤ ·)).mp hlo_v
  have hk_eq : kLen = germ j (fun s => (fR s - fw s + 1).toNat) := by
    dsimp only [kLen]; rw [← hw, ← hR]; exact hyMap₂_germ _ _ _ _
  have hlenV : zsegLen (-R) R = germ j (fun s => max (fR s - (-fR s) + 1).toNat 1) := by
    rw [← hR, zsegLen]; change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
    refine germ_eq.mpr ((hlo'.and hhi').mono fun s ⟨h1, h2⟩ => ?_)
    have ht := Int.toNat_of_nonneg (a := fR s - -fR s + 1) (by omega)
    exact (Nat.max_eq_left (Int.ofNat_le.mp (by rw [ht]; omega))).symm
  let embFn : ∀ s, Fin ((fR s - fw s + 1).toNat) → Fin (max (fR s - (-fR s) + 1).toNat 1) :=
    fun s x =>
      if h : -fR s ≤ fw s ∧ fw s ≤ fR s then
        ⟨(fw s + fR s).toNat + x.val, by
          have hx := x.isLt
          have ht1 := Int.toNat_of_nonneg (a := fw s + fR s) (by omega)
          have ht2 := Int.toNat_of_nonneg (a := fR s - fw s + 1) (by omega)
          have ht3 := Int.toNat_of_nonneg (a := fR s - -fR s + 1) (by omega)
          have hxz : (x.val : ℤ) < ((fR s - fw s + 1).toNat : ℤ) := Int.ofNat_lt.mpr hx
          rw [ht2] at hxz
          have hlt : (((fw s + fR s).toNat + x.val : ℕ) : ℤ) < ((fR s - -fR s + 1).toNat : ℤ) := by
            push_cast; rw [ht1, ht3]; omega
          exact (Int.ofNat_lt.mp hlt).trans_le (Nat.le_max_left _ _)⟩
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
  let emb : Arr (HFin kLen) (Vset S) := pack (arrTok (fin_token hk_eq) (fin_token hlenV)) embFn
  have hemb_pay : payload emb = pay j embFn := payPack _ _
  have hval_e : ∀ i : HFin kLen, ZSeg.val (ieval emb i) = ZSeg.val w + hnatToInt (hval i) := fun i => by
    obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hk_eq))
    have he := evalPay (atStage (fin_token hlenV) q) (payAt hemb_pay q) hxs.symm
    have he_val := valPay (reindexNat hlenV q) he
    have hi_val := valPay (reindexNat hk_eq q) hxs.symm
    rw [reindexGerm hw.symm q, hi_val]
    change -R + hnatToInt (hval (ieval emb i)) = _
    rw [he_val, reindexGerm hR.symm q]
    simp only [hnatToInt, hyMap_germ]
    change hyMap₂ (· + ·) (hyMap (fun z : ℤ => -z) _) _ = hyMap₂ (· + ·) _ _
    rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ]
    refine germ_eq.mpr ?_
    filter_upwards [(base_reidx q).mpr (hlo'.and hhi')] with s ⟨h1, h2⟩
    dsimp only [embFn]; rw [dite_eq_left ⟨h1, h2⟩]
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  refine ⟨emb, fun a b hab => ?_, hval_e⟩
  have hv := congrArg ZSeg.val hab
  rw [hval_e a, hval_e b] at hv
  have hnat : hnatToInt (hval a) = hnatToInt (hval b) := add_left_cancel hv
  apply hFin_val_inj
  obtain ⟨j1, fa, fb, hfa, hfb⟩ := hy_pair_germ (hval a) (hval b)
  rw [← hfa, ← hfb] at hnat ⊢
  simp only [hnatToInt, hyMap_germ] at hnat
  exact germ_eq.mpr ((germ_eq.mp hnat).mono fun _ h => Int.ofNat.inj h)

private theorem step_A_to_E_ge_leak_core {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {V : C.Obj} {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R) (r : Kset S) (w : Vset S)
    (kLen : Hy ℕ) (mkLen : G.Mod (hnatToReal kLen)) (J : V.Sub)
    (hJ_le : J ≤ S.A r (ZSeg.val w))
    (hE_le_J : ∀ v : Vset S, ZSeg.val w ≤ ZSeg.val v → S.E r v ≤ J)
    (hgt : R < ZSeg.val w + hnatToInt kLen)
    (embV : Arr (HFin kLen) (Vset S)) (hembV_inj : Function.Injective (ieval embV))
    (hembV_val : ∀ i : HFin kLen, ZSeg.val (ieval embV i) = ZSeg.val w + hnatToInt (hval i)) :
    subLeak (S.A r (ZSeg.val w)) J ≤ S.stepCompErr r := by
  have hsmK1 : G.Small (HFin (kLen + 1)) := ⟨(finite_fin (kLen + 1)).out, by
    change G.Mod (hnatToReal (hcard _)); rw [card_fin, real_add_nat, real_one_nat]; exact mod_add mkLen (mod_one G)⟩
  have hA_J_leg : LegalFam (fun i : HFin (kLen + 1) => (S.A r (ZSeg.val w + hnatToInt (hval i)) ⊔ J).zone) := by
    have hA_leg : LegalFam (fun i : HFin (kLen + 1) => (S.A r (ZSeg.val w + hnatToInt (hval i))).zone) := by
      intro Q u
      have hv : IsInternal (A := Q.obj) (B := fixed ℤ)
          (fun q => ZSeg.val w + hnatToInt (hval (ieval u q))) :=
        ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a + b)
          (internalConst Q.obj (B := fixed ℤ) (ZSeg.val w))
          (internalComp hnatToInt_internal (internalComp (hval_internal (kLen + 1)) ⟨u, rfl⟩))
      exact S.legalA Q (fun _ => r) (fun q => ZSeg.val w + hnatToInt (hval (ieval u q)))
        (internalConst Q.obj r) hv
    exact legalFam_sup_sub hA_leg (legalFam_const_sub J)
  have hAJ_neg_app : ∃ u, Approx (I := HFin (kLen + 1))
      (fun i => -(S.A r (ZSeg.val w + hnatToInt (hval i)) ⊔ J).dim) u :=
    approx_neg (approx_dim_of_legal (small_testable hsmK1) hA_J_leg)
  have htel := hsum_hFin_step' mkLen (f := fun i : HFin (kLen + 1) => -(S.A r (ZSeg.val w + hnatToInt (hval i)) ⊔ J).dim)
    hAJ_neg_app
  rw [hFinZero_val kLen, hFinLast_val kLen] at htel
  have h0 : S.A r (ZSeg.val w + hnatToInt 0) ⊔ J = S.A r (ZSeg.val w) := by
    have hz : hnatToInt (0 : Hy ℕ) = 0 := by
      rw [show (0 : Hy ℕ) = germ Stage.first (fun _ => 0) from (germ_const _ _).symm,
        show (0 : Hy ℤ) = germ Stage.first (fun _ => 0) from (germ_const _ _).symm]
      simp only [hnatToInt, hyMap_germ]; rfl
    rw [hz, add_zero]
    exact sup_eq_left.mpr hJ_le
  have hend : S.A r (ZSeg.val w + hnatToInt kLen) ⊔ J = J := by
    rw [S.high r _ hgt, bot_sup_eq]
  have hlk_eq : subLeak (S.A r (ZSeg.val w)) J = -(S.A r (ZSeg.val w + hnatToInt kLen) ⊔ J).dim -
      -(S.A r (ZSeg.val w + hnatToInt 0) ⊔ J).dim := by
    rw [h0, hend, neg_sub_neg]
    unfold subLeak; rw [inf_of_le_right hJ_le]
  rw [hlk_eq, ← htel]
  have hsmK : G.Small (HFin kLen) := ⟨(finite_fin kLen).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mkLen⟩
  have hstep_i (i : HFin kLen) :
      -(S.A r (ZSeg.val w + hnatToInt (hval (hFinSucc i))) ⊔ J).dim -
      -(S.A r (ZSeg.val w + hnatToInt (hval (hFinCast i))) ⊔ J).dim ≤
        compErr (S.A r (ZSeg.val (ieval embV i) + 1)) (S.A' r (-ZSeg.val (ieval embV i))) := by
    rw [hFinSucc_val i, hFinCast_val i, neg_sub_neg]
    have hv_eq : ZSeg.val (ieval embV i) = ZSeg.val w + hnatToInt (hval i) := hembV_val i
    have hv1_eq : ZSeg.val (ieval embV i) + 1 = ZSeg.val w + hnatToInt (hval i + 1) := by
      rw [hv_eq, hyZ_hnatToInt_add_one]; ring
    rw [← hv_eq, ← hv1_eq]
    have hE_le : S.E r (ieval embV i) ≤ J :=
      hE_le_J (ieval embV i) (by rw [hv_eq]; exact hyZ_le_add_nat _ _)
    have hsp1 := spectral_step_leak (⊤ : V.Sub) (S.A r (ZSeg.val (ieval embV i)))
      (S.A r (ZSeg.val (ieval embV i) + 1)) (S.A' r (-ZSeg.val (ieval embV i)))
      (S.anti r (hyZ_le_add_one _))
    simp only [top_inf_eq] at hsp1
    have hle_j : S.A r (ZSeg.val (ieval embV i) + 1) ⊔ S.E r (ieval embV i) ≤
        S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J := sup_le_sup_left hE_le _
    have hlk1 : subLeak (S.A r (ZSeg.val (ieval embV i)) ⊔ J) (S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J) ≤
        subLeak (S.A r (ZSeg.val (ieval embV i))) (S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J) := by
      have h := subLeak_sup_le (S.A r (ZSeg.val (ieval embV i))) J (S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J) J
      rw [sup_assoc, sup_idem, subLeak_self, add_zero] at h
      exact h
    have hlk2 : (S.A r (ZSeg.val (ieval embV i)) ⊔ J).dim - (S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J).dim ≤
        subLeak (S.A r (ZSeg.val (ieval embV i)) ⊔ J) (S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J) := by
      have hdm : ((S.A r (ZSeg.val (ieval embV i)) ⊔ J) ⊓ (S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J)).dim ≤
          (S.A r (ZSeg.val (ieval embV i) + 1) ⊔ J).dim := sub_dim_mono inf_le_right
      unfold subLeak; linarith
    have hp_le : portsLeak (⊤ : V.Sub) (S.A r (ZSeg.val (ieval embV i) + 1)) (S.A' r (-ZSeg.val (ieval embV i))) ≤
        compErr (S.A r (ZSeg.val (ieval embV i) + 1)) (S.A' r (-ZSeg.val (ieval embV i))) := by
      rw [portsLeak_top]; unfold compErr
      linarith [sub_dim_nonneg (S.A r (ZSeg.val (ieval embV i) + 1) ⊓ S.A' r (-ZSeg.val (ieval embV i)))]
    exact hlk2.trans (hlk1.trans ((subLeak_mono_right _ hle_j).trans (hsp1.trans hp_le)))
  have hstep_app := approx_sub (approx_comp hAJ_neg_app (hFinSucc_internal kLen))
    (approx_comp hAJ_neg_app (hFinCast_internal kLen))
  let embV' : Arr (HFin kLen) (ZSeg (-R) R) := embV
  have hcomp_emb_app : ∃ u, Approx (I := HFin kLen)
      (fun i => compErr (S.A r (ZSeg.val (ieval embV' i) + 1)) (S.A' r (-ZSeg.val (ieval embV' i)))) u :=
    approx_comp (S.compErr_V_approx r) ⟨embV', rfl⟩
  have hsum_k : hsum (I := HFin kLen)
      (fun i => -(S.A r (ZSeg.val w + hnatToInt (hval (hFinSucc i))) ⊔ J).dim -
        -(S.A r (ZSeg.val w + hnatToInt (hval (hFinCast i))) ⊔ J).dim) ≤
      hsum (I := HFin kLen)
        (fun i => compErr (S.A r (ZSeg.val (ieval embV' i) + 1)) (S.A' r (-ZSeg.val (ieval embV' i)))) :=
    hsum_le hsmK hstep_app hcomp_emb_app hstep_i
  have hsum_inj : hsum (I := HFin kLen)
      (fun i => compErr (S.A r (ZSeg.val (ieval embV' i) + 1)) (S.A' r (-ZSeg.val (ieval embV' i)))) ≤
      hsum (I := ZSeg (-R) R) (fun v => compErr (S.A r (ZSeg.val v + 1)) (S.A' r (-ZSeg.val v))) :=
    hsum_inj_le hsmK S.smV embV' hembV_inj
      (f := fun v : ZSeg (-R) R => compErr (S.A r (ZSeg.val v + 1)) (S.A' r (-ZSeg.val v)))
      (S.compErr_V_approx r)
      (fun v => compErr_nonneg (S.A r (ZSeg.val v + 1)) (S.A' r (-ZSeg.val v)))
  unfold CutSeq.stepCompErr
  exact le_trans hsum_k hsum_inj

/-- Helper: `subLeak (S.A r w) (subJoin_{v ≥ w} S.E r v) ≤ S.stepCompErr r` (pure spectral telescoping!). -/
theorem step_A_to_E_ge_leak (r : Kset S) (w : Vset S) :
    subLeak (S.A r (ZSeg.val w))
      (subJoin S.smV (fun v => if ZSeg.val w ≤ ZSeg.val v then S.E r v else ⊥) (S.legal_E_ge r w)) ≤
      S.stepCompErr r := by
  have hlo_v : ZSeg.val w ≤ R := zseg_hi (hyZ_neg_le_self S.nnR) w
  let kLen : Hy ℕ := hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (ZSeg.val w) R
  have mkLen : G.Mod (hnatToReal kLen) := by
    have hle : hnatToReal kLen ≤ hnatToReal (hcard (Vset S)) := by
      have h1 : kLen ≤ zsegLen (-R) R := by
        have hwlo : -R ≤ ZSeg.val w := zseg_lo w
        obtain ⟨j, fw, fR, hfw, hfR⟩ := hy_pair_germ (ZSeg.val w) R
        rw [← hfw, ← hfR] at hwlo hlo_v
        have hlo' : ∀ᶠ s in base j, -fR s ≤ fw s := by
          change hyMap (fun z : ℤ => -z) (germ j fR) ≤ germ j fw at hwlo
          rw [hyMap_germ] at hwlo; exact (hyPred₂_iff (· ≤ ·)).mp hwlo
        have hhi' := (hyPred₂_iff (· ≤ ·)).mp hlo_v
        change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (ZSeg.val w) R ≤
          hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (-R) R
        rw [← hfw, ← hfR]
        change hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (germ j fw) (germ j fR) ≤
          hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (hyMap (fun z : ℤ => -z) (germ j fR)) (germ j fR)
        rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ]
        refine (hyPred₂_iff (· ≤ ·)).mpr ((hlo'.and hhi').mono fun s ⟨h1, h2⟩ => ?_)
        have ht1 := Int.toNat_of_nonneg (a := fR s - fw s + 1) (by omega)
        have ht2 := Int.toNat_of_nonneg (a := fR s - -fR s + 1) (by omega)
        exact Int.ofNat_le.mp (by rw [ht1, ht2]; omega)
      rw [card_fin]
      obtain ⟨j, f1, f2, hf1, hf2⟩ := hy_pair_germ kLen (zsegLen (-R) R)
      rw [← hf1, ← hf2] at h1 ⊢
      simp only [hnatToReal, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h1).mono fun _ h => by exact_mod_cast h)
    obtain ⟨n, hn⟩ := mod_iff.mp S.smV.2
    refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
    rw [abs_of_nonneg (real_nat_nn _)]; exact hle.trans (le_abs_self _)
  have hgt : R < ZSeg.val w + hnatToInt kLen := by
    obtain ⟨j, fw, fR, hfw, hfR⟩ := hy_pair_germ (ZSeg.val w) R
    rw [← hfw, ← hfR] at hlo_v
    have hhi' := (hyPred₂_iff (· ≤ ·)).mp hlo_v
    change R < ZSeg.val w + hnatToInt (hyMap₂ (fun a b : ℤ => (b - a + 1).toNat) (ZSeg.val w) R)
    rw [← hfw, ← hfR]
    simp only [hnatToInt, hyMap₂_germ, hyMap_germ]
    change germ j fR < hyMap₂ (· + ·) (germ j fw) (germ j _)
    rw [hyMap₂_germ]
    refine (hyPred₂_iff (· < ·)).mpr (hhi'.mono fun s hk => ?_)
    rw [Int.toNat_of_nonneg (by omega)]; omega
  obtain ⟨embV, hembV_inj, hembV_val⟩ := exists_shift_embV S w
  refine step_A_to_E_ge_leak_core S r w kLen mkLen _ ?_ ?_ hgt embV hembV_inj hembV_val
  · apply subJoin_le S.smV; intro v
    split_ifs with hv
    · exact inf_le_left.trans (S.anti r hv)
    · exact bot_le
  · intro v hv
    have hle : (if ZSeg.val w ≤ ZSeg.val v then S.E r v else ⊥) ≤ _ :=
      le_subJoin S.smV _ (S.legal_E_ge r w) v
    rwa [ite_eq_left hv] at hle

/-- Step-`r` forward addition error bound:
    `cardV * (S.stepCompErr r + cardM * (2 * S.stepCompErr r + 3 * cardM * cumCompErr (cast r) + cardM * (∑_v cumPortsErr (E r v) (cast r) + max_w cumPortsErr (A' r (1 - w)) (cast r))))`.
    We express it as an exact sum over `w ∈ Vset S` so it is strictly linear in `compErr` and `portsLeak`! -/
def stepFwdErr (r : Kset S) : G.R :=
  hsum (I := Vset S) (fun w =>
    S.stepCompErr r + cardM S * cumCompErr S (hFinCast r) +
    cardM S * (2 * S.stepCompErr r + 2 * cardM S * cumCompErr S (hFinCast r) +
      cardM S * (hsum (I := Vset S) (fun v => cumPortsErr S (S.E r v) (hFinCast r)) +
        cumPortsErr S (S.A' r (1 - ZSeg.val w)) (hFinCast r))))

/-- **Theorem 9b (Direction 2 of Step-Addition)**:
    `subLeak ((flagAdd (stepFlag S r) (dpFlag S (cast r))).cut (hintToReal t)) (dpCut S (succ r) t) ≤ stepFwdErr S r`! -/
theorem dpFlag_step_add_le_fwd (r : Kset S) (t : Hy ℤ) :
    subLeak ((flagAdd (stepFlag S r) (dpFlag S (hFinCast r))).cut (hintToReal t))
      (dpCut S (hFinSucc r) t) ≤ stepFwdErr S r := by
  rw [flagAdd_cut_zOn (stepFlag_zOn S r) (hyZ_neg_le_self S.nnR)
    (by rw [int_neg]; exact mod_neg S.modR) S.modR (dpFlag S (hFinCast r)) t]
  have hfwd_app : ∃ u, Approx (I := Vset S) (fun w =>
      subLeak ((stepFlag S r).cut (hintToReal (ZSeg.val w)) ⊓
        (dpFlag S (hFinCast r)).cut (hintToReal (t - ZSeg.val w))) (dpCut S (hFinSucc r) t)) u := by
    have hL1 : LegalFam (fun w : Vset S => ((stepFlag S r).cut (hintToReal (ZSeg.val w))).zone) := by
      intro Q u
      have h1 := S.legalA Q (fun _ => r) (fun q => ZSeg.val (ieval u q))
        (internalConst Q.obj r) (internalComp CutSeq.zsegVal_internal ⟨u, rfl⟩)
      convert h1 using 1; funext q; dsimp only; rw [stepFlag_cut_int]
    have hL2 : LegalFam (fun w : Vset S => ((dpFlag S (hFinCast r)).cut (hintToReal (t - ZSeg.val w))).zone) := by
      intro Q u
      have hv := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
        (internalConst Q.obj (B := fixed ℤ) t) (internalComp CutSeq.zsegVal_internal ⟨u, rfl⟩)
      have h1 := legal_dpCut_aux S (hFinCast r) Q _ hv
      convert h1 using 1; funext q; dsimp only; rw [dpFlag_cut_int]; rfl
    exact approx_subLeak_of_legal (small_testable S.smV) (legalFam_inf_sub hL1 hL2)
      (legalFam_const_sub (dpCut S (hFinSucc r) t))
  have hrhs_app : ∃ u, Approx (I := Vset S) (fun w =>
      S.stepCompErr r + cardM S * cumCompErr S (hFinCast r) +
      cardM S * (2 * S.stepCompErr r + 2 * cardM S * cumCompErr S (hFinCast r) +
        cardM S * (hsum (I := Vset S) (fun v => cumPortsErr S (S.E r v) (hFinCast r)) +
          cumPortsErr S (S.A' r (1 - ZSeg.val w)) (hFinCast r)))) u := by
    have smP3 : G.Small (ProdObj (ProdObj (Vset S) (Kset S)) (Vset S)) := prod_small (prod_small S.smV S.smN) S.smV
    have hZ : LegalFam (fun p : ProdObj (ProdObj (Vset S) (Kset S)) (Vset S) =>
        (S.A' r (1 - ZSeg.val (left (left p)))).zone) := by
      intro Q u
      have hv := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b)
        (internalConst Q.obj (B := fixed ℤ) 1)
        (internalComp CutSeq.zsegVal_internal (internalComp in_left (internalComp in_left ⟨u, rfl⟩)))
      exact S.legalA' Q _ _ (internalConst Q.obj r) hv
    let P3 := ProdObj (ProdObj (Vset S) (Kset S)) (Vset S)
    have hA : LegalFam (I := P3) (fun p => (S.A (right (left p)) (ZSeg.val (right p) + 1)).zone) := by
      simpa only [left_zip, right_zip] using
        legalFam_comp (I := P3) (J := ProdObj (Kset S) (Vset S))
          S.legal_A_val_add_one
          (zip_internal (internalComp (A := P3) in_right in_left) in_right)
    have hA' : LegalFam (I := P3) (fun p => (S.A' (right (left p)) (-ZSeg.val (right p))).zone) := by
      simpa only [left_zip, right_zip] using
        legalFam_comp (I := P3) (J := ProdObj (Kset S) (Vset S))
          S.legal_A'_neg_val
          (zip_internal (internalComp (A := P3) in_right in_left) in_right)
    have hports := approx_subLeak_of_legal (small_testable smP3) hZ
      (legalFam_sup_sub (legalFam_inf_sub hZ hA) (legalFam_inf_sub hZ hA'))
    have hstep : ∃ u, Approx (I := ProdObj (Vset S) (Kset S))
        (fun p => S.stepPortsErr (S.A' r (1 - ZSeg.val (left p))) (right p)) u := by
      obtain ⟨u, hu⟩ := approx_hsum S.smV hports
      exact ⟨u, fun p => by simpa only [CutSeq.stepPortsErr, portsLeak, left_zip, right_zip] using hu p⟩
    have hpred := internal_nat_lt (I := ProdObj (Vset S) (Kset S))
      (internalComp (hval_internal N) in_right)
      (internalConst (ProdObj (Vset S) (Kset S)) (B := fixed ℕ) (hval (hFinCast r)))
    have hite : ∃ u, Approx (I := ProdObj (Vset S) (Kset S))
        (fun p => if hval (right p) < hval (hFinCast r)
          then S.stepPortsErr (S.A' r (1 - ZSeg.val (left p))) (right p) else 0) u := by
      have heq : (fun p : ProdObj (Vset S) (Kset S) =>
          @ite G.R (hval (right p) < hval (hFinCast r)) (Classical.propDecidable _)
            (S.stepPortsErr (S.A' r (1 - ZSeg.val (left p))) (right p)) 0) =
          (fun p => if hval (right p) < hval (hFinCast r)
            then S.stepPortsErr (S.A' r (1 - ZSeg.val (left p))) (right p) else 0) :=
        funext fun p => by split_ifs <;> rfl
      exact heq ▸ approx_ite hpred hstep (approx_const _ 0)
    have hcum_w : ∃ u, Approx (I := Vset S)
        (fun w => cumPortsErr S (S.A' r (1 - ZSeg.val w)) (hFinCast r)) u := by
      obtain ⟨u, hu⟩ := approx_hsum S.smN hite
      exact ⟨u, fun w => by simpa only [cumPortsErr, left_zip, right_zip] using hu w⟩
    exact approx_add (approx_const _ _)
      (approx_mul (cardM S) (approx_add (approx_const _ _)
        (approx_mul (cardM S) (approx_add (approx_const _ _) hcum_w))))
  refine (subJoin_leak_const_le S.smV _ (dpCut S (hFinSucc r) t)).trans
    (hsum_le S.smV hfwd_app hrhs_app fun w => ?_)
  rw [stepFlag_cut_int S r (ZSeg.val w), dpFlag_cut_int S (hFinCast r) (t - ZSeg.val w)]
  let D : V.Sub := S.A r (ZSeg.val w)
  let D' : V.Sub := S.A' r (1 - ZSeg.val w)
  -- `compErr D D' ≤ S.stepCompErr r`:
  have hcompD : compErr D D' ≤ S.stepCompErr r := by
    by_cases hw_min : ZSeg.val w = -R
    · have hD : D = ⊤ := S.low r _ hw_min.le
      have hD' : D' = ⊥ := S.high' r _ (by rw [hw_min]; exact hyZ_lt_one_sub_of_le_neg le_rfl)
      rw [hD, hD']; unfold compErr
      rw [top_inf_eq, sub_bot_dim V, top_sup_eq, sub_top_dim V, sub_self, zero_add]
      exact S.stepCompErr_nonneg r
    · have hgt : -R < ZSeg.val w := lt_of_le_of_ne (zseg_lo w) (Ne.symm hw_min)
      obtain ⟨w1, hw1⟩ : ∃ w1 : Vset S, ZSeg.val w1 = ZSeg.val w - 1 :=
        S.exists_pred_V w hgt
      have hterm : compErr D D' = compErr (S.A r (ZSeg.val w1 + 1)) (S.A' r (-ZSeg.val w1)) := by
        dsimp only [D, D']; rw [hw1]; congr 2 <;> ring
      rw [hterm]
      exact hsum_single_le S.smV (S.compErr_V_approx r) (fun _ => compErr_nonneg _ _) w1
  -- Build `K_w := subJoin_{v ≥ w} GtrZ S (E r v) (cast r)` and `H_w := K_w ⊔ GtrZ S D' (cast r)`!
  let K_w : (Amb S).Sub := subJoin S.smV
    (fun v => if ZSeg.val w ≤ ZSeg.val v then GtrZ S (S.E r v) (hFinCast r) else ⊥)
    (S.legal_GtrZ_E_ge r w)
  have hK_le_D : K_w ≤ GtrZ S D (hFinCast r) := by
    apply subJoin_le S.smV; intro v; split_ifs with hv
    · exact GtrZ_mono_Z S (inf_le_left.trans (S.anti r hv)) (hFinCast r)
    · exact bot_le
  let H_w : (Amb S).Sub := K_w ⊔ GtrZ S D' (hFinCast r)
  have hH_le : H_w ≤ Gtr S (hFinCast r) :=
    sup_le (hK_le_D.trans (GtrZ_le_Gtr S D (hFinCast r))) (GtrZ_le_Gtr S D' (hFinCast r))
  -- 1. Bound `subLeak (Gtr S (cast r)) H_w`:
  have hleak_H : subLeak (Gtr S (hFinCast r)) H_w ≤
      2 * S.stepCompErr r + 2 * cardM S * cumCompErr S (hFinCast r) +
      cardM S * (hsum (I := Vset S) (fun v => cumPortsErr S (S.E r v) (hFinCast r)) +
        cumPortsErr S D' (hFinCast r)) := by
    have h1 : ((projX S).image H_w).dim ≤ H_w.dim := by
      have hr := dim_inf_ker_add_image (projX S) H_w; linarith [sub_dim_nonneg (H_w ⊓ ker (projX S))]
    have hlk_K : subLeak D ((projX S).image K_w) ≤
        S.stepCompErr r + cardM S * hsum (I := Vset S) (fun v => cumPortsErr S (S.E r v) (hFinCast r)) := by
      let Jw := subJoin S.smV (fun v => if ZSeg.val w ≤ ZSeg.val v then S.E r v else ⊥) (S.legal_E_ge r w)
      have ht1 := step_A_to_E_ge_leak S r w
      have hsub_im : subJoin S.smV (fun v => if ZSeg.val w ≤ ZSeg.val v
          then (projX S).image (GtrZ S (S.E r v) (hFinCast r)) else ⊥) (S.legal_projX_GtrZ_E_ge r w) ≤
          (projX S).image K_w := by
        apply subJoin_le S.smV; intro v; split_ifs with hv
        · have hle : (if ZSeg.val w ≤ ZSeg.val v then GtrZ S (S.E r v) (hFinCast r) else ⊥) ≤ K_w :=
            le_subJoin S.smV _ (S.legal_GtrZ_E_ge r w) v
          rw [ite_eq_left hv] at hle
          exact image_mono (projX S) hle
        · exact bot_le
      have ht2 : subLeak Jw ((projX S).image K_w) ≤
          cardM S * hsum (I := Vset S) (fun v => cumPortsErr S (S.E r v) (hFinCast r)) := by
        refine (subLeak_mono_right _ hsub_im).trans ((subJoin_leak_le S.smV (S.legal_E_ge r w) (S.legal_projX_GtrZ_E_ge r w)).trans ?_)
        have hpt_v (v : Vset S) :
            subLeak (if ZSeg.val w ≤ ZSeg.val v then S.E r v else ⊥)
              (if ZSeg.val w ≤ ZSeg.val v then (projX S).image (GtrZ S (S.E r v) (hFinCast r)) else ⊥) ≤
              cardM S * cumPortsErr S (S.E r v) (hFinCast r) := by
          split_ifs
          · exact GtrZ_image_leak_le S (S.E r v) (hFinCast r)
          · rw [subLeak_self]; exact mul_nonneg (cardM_nonneg S) (S.cumPortsErr_nonneg _ _)
        exact (hsum_le S.smV (S.leak_E_ge_approx r w) (S.mul_cumPortsErr_E_approx r) hpt_v).trans_eq
          (hsum_mul_left S.smV (cardM S) (S.cumPortsErr_E_approx r))
      exact (subLeak_triangle D Jw ((projX S).image K_w)).trans (by linarith)
    have hlk_top : subLeak (⊤ : V.Sub) ((projX S).image H_w) ≤
        2 * S.stepCompErr r + cardM S * (hsum (I := Vset S) (fun v => cumPortsErr S (S.E r v) (hFinCast r)) +
          cumPortsErr S D' (hFinCast r)) := by
      rw [image_sup]
      have htri := subLeak_triangle (⊤ : V.Sub) (D ⊔ D') ((projX S).image K_w ⊔ (projX S).image (GtrZ S D' (hFinCast r)))
      have ht1 : subLeak (⊤ : V.Sub) (D ⊔ D') ≤ compErr D D' := by
        rw [top_subLeak]; unfold compErr; linarith [sub_dim_nonneg (D ⊓ D')]
      have ht2 := subLeak_sup_le D D' ((projX S).image K_w) ((projX S).image (GtrZ S D' (hFinCast r)))
      have hd' : subLeak D' ((projX S).image (GtrZ S D' (hFinCast r))) ≤ cardM S * cumPortsErr S D' (hFinCast r) :=
        GtrZ_image_leak_le S D' (hFinCast r)
      linarith
    rw [top_subLeak] at hlk_top
    unfold subLeak; rw [inf_of_le_right hH_le]
    have hg : (Gtr S (hFinCast r)).dim ≤ V.dim + 2 * cardM S * cumCompErr S (hFinCast r) :=
      Gtr_dim_le S (hFinCast r)
    linarith
  -- 2. Define `P := subJoin_{m ≥ t - w} (coordU (cast r, m)).image K_w`!
  -- Show `P ≤ D` AND `P ≤ dpCut S (succ r) t`!
  have hleg_P : LegalFam (fun m : Mset S =>
      (if t - ZSeg.val w ≤ ZSeg.val m then (coordU S (zip (hFinCast r) m)).image K_w else ⊥).zone) := by
    have him_K : LegalFam (fun m : Mset S => ((coordU S (zip (hFinCast r) m)).image K_w).zone) := by
      intro Q u
      obtain ⟨widx, hwidx⟩ := zip_internal (internalConst Q.obj (hFinCast r)) ⟨u, rfl⟩
      have hcu : κ.arrSpace.plot (I := Q) (fun q => Law.code (coordUWire S (zip (hFinCast r) (ieval u q))).op) :=
        EnginePlot.Coherent.legal_comp (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
          (EnginePlot.Coherent.legal_eval (indexPlot_const Q (Node S)) (fun _ => κ.arity (smNode S))
            (row_const V.wire) (boxedU_of_internal ⟨widx, funext fun q => congrFun hwidx q⟩))
          ((κ.allArr _ _).legal_all (projUWire S).op Q)
      have him := C.legal_imageZone (fun _ => (Amb S).wire) (fun _ => V.wire)
        (fun _ => K_w.zone) (fun q => (coordUWire S (zip (hFinCast r) (ieval u q))).op)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) ((C.zoneAll _).legal_all K_w.zone Q) hcu
      have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ (fun _ => V.den)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) him ((C.zoneAll _).legal_all V.den Q)
      have hsum := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp2 ((κ.allArr _ _).legal_all _ Q)
      convert hsum using 1; funext q; congr 1
      exact Hom.wireMap_image_zone (coordUWire S (zip (hFinCast r) (ieval u q))) K_w
    exact legalFam_ite_sub (internal_int_le (internalConst _ (B := fixed ℤ) (t - ZSeg.val w)) CutSeq.zsegVal_internal)
      him_K (legalFam_const_sub ⊥)
  let P : V.Sub := subJoin S.smM
    (fun m => if t - ZSeg.val w ≤ ZSeg.val m then (coordU S (zip (hFinCast r) m)).image K_w else ⊥)
    hleg_P
  have hP_le_D : P ≤ D := by
    apply subJoin_le S.smM; intro m
    split_ifs
    · apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
      rw [Hom.mem_preimage]
      have hU := ((mem_GtrZ S).mp (hK_le_D hz)).2.1 (zip (hFinCast r) m)
      simp only [left_zip, right_zip, hFinCast_val r, le_rfl, true_and] at hU
      split_ifs at hU
      · exact hU
      · dsimp only; rw [sub_mem_bot.mp hU]; exact sub_mem_zero D
    · exact bot_le
  have hP_le_dp : P ≤ dpCut S (hFinSucc r) t := by
    by_cases hlo : t ≤ -S.M
    · rw [dpCut_low S (hFinSucc r) hlo]; exact le_top
    unfold dpCut; rw [ite_eq_right hlo]
    apply subJoin_le S.smM; intro m; split_ifs with hm
    · apply (image_le_iff _).mpr; apply subJoin_le S.smV; intro v; split_ifs with hv
      · apply sub_le_iff_top.mpr; intro z hz
        rw [Hom.mem_preimage]
        by_cases hbd : |ZSeg.val m| ≤ hnatToInt (hval r) * R
        · have hbd' : |ZSeg.val m + ZSeg.val v| ≤ S.M := by
            have hr1 : hnatToInt (hval r) + 1 ≤ hnatToInt N := by
              have hrN := hFin_val_lt r
              obtain ⟨j, fr, fN, hfr, hfN⟩ := hy_pair_germ (hval r) N
              rw [← hfr, ← hfN] at hrN ⊢
              rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
              simp only [hnatToInt, hyMap_germ]
              change hyMap₂ (· + ·) (germ j _) (germ j _) ≤ germ j _
              rw [hyMap₂_germ]
              exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hrN).mono fun _ h => by omega)
            have hmul : (hnatToInt (hval r) + 1) * R ≤ S.M := hyZ_mul_le_mul_of_nonneg_right hr1 S.nnR
            exact hyZ_abs_add_le_of_bounds hbd (zseg_lo v) (zseg_hi (hyZ_neg_le_self S.nnR) v) hmul
          obtain ⟨m', hm'⟩ : ∃ m' : Mset S, ZSeg.val m' = ZSeg.val m + ZSeg.val v :=
            S.exists_M_of_abs_le hbd'
          have hge_t : t ≤ ZSeg.val m' := by rw [hm']; exact hyZ_le_add_of_sub_le_of_le hm hv
          have hle_u : (if t ≤ ZSeg.val m' then Rtr S (hFinSucc r) m' else ⊥) ≤ Ucut S (hFinSucc r) t :=
            le_subJoin S.smM _ (legal_Ucut_term S (hFinSucc r) t) m'
          rw [ite_eq_left hge_t] at hle_u
          apply hle_u
          -- Use `liftStep_maps_Gtr S r v`!
          refine (Hom.mem_image _ _ _).mpr ⟨(liftStepWire S r v).hom z,
            liftStep_maps_Gtr S r v ((Hom.mem_image _ _ _).mpr ⟨z, hz, rfl⟩), ?_⟩
          have hcu := liftStep_coordU_succ S r v m' z
          have hsub_bd : |ZSeg.val m' - ZSeg.val v| ≤ hnatToInt (hval r) * R := by
            rw [hm', add_sub_cancel_right]; exact hbd
          have hsh : ieval (shiftSubM S v) m' = m :=
            zseg_val_inj (by rw [shiftSubM_val S v m' (by rw [hm', add_sub_cancel_right]; exact hyZ_abs_le_of_bounds (zseg_lo m) (zseg_hi (hyZ_neg_le_self S.nnM) m)), hm', add_sub_cancel_right])
          rw [hcu, ite_eq_left hsub_bd, hsh]
        · have hU := ((mem_GtrZ S).mp hz).2.1 (zip (hFinCast r) m)
          simp only [left_zip, right_zip, hFinCast_val r, le_rfl, true_and, ite_eq_right hbd] at hU
          dsimp only; rw [sub_mem_bot.mp hU]; exact sub_mem_zero _
      · exact bot_le
    · exact bot_le
  -- 3. `subLeak (Ucut S (cast r) (t - w)) (P ⊔ D') ≤ cardM S * subLeak (Gtr S (cast r)) H_w`!
  have hlk_U : subLeak (Ucut S (hFinCast r) (t - ZSeg.val w)) (P ⊔ D') ≤
      cardM S * subLeak (Gtr S (hFinCast r)) H_w := by
    have hpt (m : Mset S) :
        subLeak (if t - ZSeg.val w ≤ ZSeg.val m then Rtr S (hFinCast r) m else ⊥) (P ⊔ D') ≤
          subLeak (Gtr S (hFinCast r)) H_w := by
      split_ifs with hm
      · have him_sub : (coordU S (zip (hFinCast r) m)).image H_w ≤ P ⊔ D' := by
          rw [image_sup]
          refine sup_le ?_ ?_
          · have hle : (if t - ZSeg.val w ≤ ZSeg.val m then (coordU S (zip (hFinCast r) m)).image K_w else ⊥) ≤ P :=
              le_subJoin S.smM _ hleg_P m
            rw [ite_eq_left hm] at hle
            exact hle.trans le_sup_left
          · apply le_sup_right.trans'; apply (image_le_iff _).mpr; apply sub_le_iff_top.mpr; intro z hz
            rw [Hom.mem_preimage]
            have hU := ((mem_GtrZ S).mp hz).2.1 (zip (hFinCast r) m)
            simp only [left_zip, right_zip, hFinCast_val r, le_rfl, true_and] at hU
            split_ifs at hU
            · exact hU
            · dsimp only; rw [sub_mem_bot.mp hU]; exact sub_mem_zero D'
        exact (subLeak_mono_right _ him_sub).trans (leak_image_le (coordU S (zip (hFinCast r) m)) _ _)
      · rw [subLeak_bot_left]; exact subLeak_nonneg _ _
    have htot := subJoin_leak_const_le S.smM (legal_Ucut_term S (hFinCast r) (t - ZSeg.val w)) (P ⊔ D')
    have hsum_c := hsum_le S.smM (S.Rtr_ge_leak_const_approx (hFinCast r) (t - ZSeg.val w) (P ⊔ D'))
      (approx_const (Mset S) (subLeak (Gtr S (hFinCast r)) H_w)) hpt
    rw [hsum_const S.smM (subLeak (Gtr S (hFinCast r)) H_w)] at hsum_c
    exact htot.trans hsum_c
  -- 4. Modularity: since `P ≤ D`, `(P ⊔ D') ⊓ D = P ⊔ (D' ⊓ D)`, so `subLeak (U ⊓ D) P ≤ subLeak U (P ⊔ D') + (D ⊓ D').dim`!
  have hmod_eq : (P ⊔ D') ⊓ D = P ⊔ (D ⊓ D') := by
    apply le_antisymm
    · apply sub_le_iff_top.mpr; intro x hx
      obtain ⟨hsup, hD⟩ := Sub.mem_inf.mp hx
      obtain ⟨u, hu, v, hv, rfl⟩ := sub_mem_sup.mp hsup
      have huD : D.contains u := hP_le_D hu
      have hvD : D.contains v := by
        obtain ⟨pu, hpu, rfl⟩ := huD; obtain ⟨px, hpx, hxe⟩ := hD
        obtain ⟨pv, hpv, rfl⟩ := view_exists v
        have hdiff : pu + pv - px ∈ C.repr ⊤ V.den := view_eq_iff.mp hxe
        have hpv_eq : pv = (px - pu) + (pu + pv - px) := by abel
        exact ⟨pv, hpv_eq ▸ (C.repr ⊤ D.zone).add_mem
          ((C.repr ⊤ D.zone).sub_mem hpx hpu) (D.lo ⊤ hdiff), rfl⟩
      exact sub_mem_sup.mpr ⟨u, hu, v, Sub.mem_inf.mpr ⟨hvD, hv⟩, rfl⟩
    · exact sup_le (le_inf le_sup_left hP_le_D) (le_inf (inf_le_right.trans le_sup_right) inf_le_left)
  have hlk_UD_P : subLeak (D ⊓ Ucut S (hFinCast r) (t - ZSeg.val w)) P ≤
      subLeak (Ucut S (hFinCast r) (t - ZSeg.val w)) (P ⊔ D') + (D ⊓ D').dim := by
    have ht1 : subLeak (D ⊓ Ucut S (hFinCast r) (t - ZSeg.val w)) (D ⊓ (P ⊔ D')) ≤
        subLeak (Ucut S (hFinCast r) (t - ZSeg.val w)) (P ⊔ D') := by
      simpa only [subLeak_self, zero_add] using
        subLeak_inf_le D (Ucut S (hFinCast r) (t - ZSeg.val w)) D (P ⊔ D')
    have ht2 : subLeak (D ⊓ (P ⊔ D')) P ≤ (D ⊓ D').dim := by
      rw [inf_comm, hmod_eq]
      have h1 := subLeak_sup_le P (D ⊓ D') P ⊥
      rw [sup_bot_eq, subLeak_self, zero_add, subLeak_bot] at h1
      exact h1
    exact (subLeak_triangle _ _ _).trans (by linarith)
  -- 5. Bridge `dpCut (cast r) (t - w)` to `Ucut (cast r) (t - w)` (difference `≤ cardM * cumCompErr (cast r)`):
  have hdp_to_U : subLeak (D ⊓ dpCut S (hFinCast r) (t - ZSeg.val w))
      (D ⊓ Ucut S (hFinCast r) (t - ZSeg.val w)) ≤ cardM S * cumCompErr S (hFinCast r) := by
    by_cases htw : t - ZSeg.val w ≤ -S.M
    · rw [dpCut_low S (hFinCast r) htw]
      have heq_U : Ucut S (hFinCast r) (t - ZSeg.val w) = subJoin S.smM (Rtr S (hFinCast r)) (S.legal_Rtr (hFinCast r)) := by
        apply le_antisymm
        · apply subJoin_le S.smM; intro m
          split_ifs
          · exact le_subJoin S.smM (Rtr S (hFinCast r)) (S.legal_Rtr (hFinCast r)) m
          · exact bot_le
        · apply subJoin_le S.smM; intro m
          have hge : t - ZSeg.val w ≤ ZSeg.val m := htw.trans (zseg_lo m)
          have hle : (if t - ZSeg.val w ≤ ZSeg.val m then Rtr S (hFinCast r) m else ⊥) ≤
              Ucut S (hFinCast r) (t - ZSeg.val w) :=
            le_subJoin S.smM _ (legal_Ucut_term S (hFinCast r) (t - ZSeg.val w)) m
          rwa [ite_eq_left hge] at hle
      rw [heq_U]
      have hinf : subLeak (D ⊓ ⊤) (D ⊓ subJoin S.smM (Rtr S (hFinCast r)) (S.legal_Rtr (hFinCast r))) ≤
          subLeak (⊤ : V.Sub) (subJoin S.smM (Rtr S (hFinCast r)) (S.legal_Rtr (hFinCast r))) := by
        simpa only [subLeak_self, zero_add] using
          subLeak_inf_le D ⊤ D (subJoin S.smM (Rtr S (hFinCast r)) (S.legal_Rtr (hFinCast r)))
      exact hinf.trans (subLeak_top_join_Rtr S (hFinCast r))
    · unfold dpCut; rw [ite_eq_right htw, subLeak_self]
      exact mul_nonneg (cardM_nonneg S) (S.cumCompErr_nonneg _)
  have hDD'_le : (D ⊓ D').dim ≤ S.stepCompErr r :=
    (by unfold compErr; linarith [sub_nonneg.mpr (sub_dim_le (D ⊔ D'))] : (D ⊓ D').dim ≤ compErr D D').trans hcompD
  have hM_mul := mul_le_mul_of_nonneg_left hleak_H (cardM_nonneg S)
  dsimp only [D'] at hM_mul
  refine (subLeak_mono_right _ hP_le_dp).trans
    ((subLeak_triangle (D ⊓ dpCut S (hFinCast r) (t - ZSeg.val w))
      (D ⊓ Ucut S (hFinCast r) (t - ZSeg.val w)) P).trans ?_)
  linarith [hdp_to_U, hlk_UD_P, hlk_U, hDD'_le, hM_mul]

end FlagsAndStepAdd

end DpStepAdd

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
