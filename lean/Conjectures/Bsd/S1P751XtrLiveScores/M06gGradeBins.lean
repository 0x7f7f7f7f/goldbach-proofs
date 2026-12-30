import Conjectures.Bsd.S1P751XtrLiveScores.M06fGrade

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Grading bins, discrete quadrature (`Tick`), moments (`Moment`), incidence and
   cut-leakage (`Incidence`), and expected loss bounds (`Pay`). -/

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
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject PlayerDials GradeOps
open scoped Classical

namespace GradeBins

/-! ## 1. `Bins` Grid, Slices, and `within` (`Grade/Bins.lean`) -/

/-- Spacing `h` on `[a, b]`; `n` thresholds and `k` shifts (`Grade/Bins.lean`). -/
structure Bins (G : Scale) where
  n : Hy ℕ
  k : Hy ℕ
  a : Hy ℝ
  h : Hy ℝ
  mn : G.Mod (hnatToReal n)
  mk' : G.Mod (hnatToReal k)
  ma : G.Mod a
  mh : G.Mod h
  pos : 0 < k
  nn : 0 ≤ h

namespace Bins
variable {G : Scale} (g : Bins G)

abbrev Row : Obj.{0} := HFin (g.n + 1)
abbrev Shift : Obj.{0} := HFin g.k

private theorem real_zero_nat_B : hnatToReal (0 : Hy ℕ) = 0 := by
  change hyMap (fun n : ℕ => (n : ℝ)) (std 0) = std 0
  rw [hyMap_std, Nat.cast_zero]

private theorem real_two_nat_B : hnatToReal (2 : Hy ℕ) = 2 := by
  change hyMap (fun n : ℕ => (n : ℝ)) (std 2) = std 2
  rw [hyMap_std, Nat.cast_ofNat]

private theorem mod_max_B {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) : G.Mod (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem mod_abs_B {a : Hy ℝ} (ha : G.Mod a) : G.Mod |a| :=
  mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp ha)

private theorem hsum_neg_B {I : Obj.{0}} (sm : G.Small I) {f : I → G.R} (hf : ∃ u, Approx f u) :
    hsum (I := I) (fun i => -f i) = -hsum (I := I) f := by
  have h := hsum_mul_left sm (-1 : G.R) hf
  simpa only [neg_one_mul] using h

private theorem eventually_or_base {st : Stage} {P Q : Sample → Prop}
    (h : ∀ᶠ k in base st, P k ∨ Q k) : (∀ᶠ k in base st, P k) ∨ (∀ᶠ k in base st, Q k) :=
  (Ultrafilter.eventually_or (f := uf.map (trim st))).mp h

private theorem hFinOfClamp_internal_B (n : Hy ℕ) :
    IsInternal (A := fixed ℕ) (B := HFin (n + 1)) (hFinOfClamp n) := by
  obtain ⟨j, fn, hfn⟩ := hy_single_germ n
  have hn1 : n + 1 = germ j (fun k => fn k + 1) := by
    rw [← hfn, show (1 : Hy ℕ) = germ j (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
    exact hyMap₂_germ (· + ·) j fn (fun _ => 1)
  let u : Arr (fixed ℕ) (HFin (n + 1)) :=
    pack (arrTok (fixedTok ℕ j) (fin_token hn1))
      (fun k (m : ℕ) => (⟨min m (fn k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (fn k + 1)))
  have hu_pay : payload u = pay j
      (fun k (m : ℕ) => (⟨min m (fn k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (fn k + 1))) := payPack _ _
  refine ⟨u, funext fun x => ?_⟩
  apply hFin_val_inj
  rw [hFinOfClamp_val]
  obtain ⟨q, fx, hfx⟩ := exists_pay ((tok_payload (I := fixed ℕ) x).trans (fixedTok ℕ j))
  have hx_eq : x = germ q.stage fx := fixedPay (x := (x : fixed ℕ)) hfx.symm
  have hev := evalPay (fin_token (reindexNat hn1 q)) (payAt hu_pay q) hfx.symm
  have hfn_q : n = germ q.stage (fun k => fn (q k)) :=
    hfn.symm.trans (congrArg (germEquiv ℕ).symm (g_reidx q fn).symm)
  rw [valPay (reindexNat hn1 q) hev, hx_eq, hfn_q]
  exact hyMap₂_germ min q.stage fx (fun k => fn (q k))

theorem mn1 : G.Mod (hnatToReal (g.n + 1)) := by
  rw [real_add_nat, real_one_nat]; exact mod_add g.mn (mod_one G)

theorem smRow : G.Small g.Row := small_hFin g.mn1
theorem smShift : G.Small g.Shift := small_hFin g.mk'

instance instHFiniteRow : HFinite g.Row := finite_fin _
instance instHFiniteShift : HFinite g.Shift := finite_fin _

instance instNonemptyRow : Nonempty g.Row := by
  have h : (0 : Hy ℕ) < g.n + 1 := by
    obtain ⟨j, fn, hfn⟩ := hy_single_germ g.n
    rw [← hfn, show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm,
      show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _)
    rw [hyMap₂_germ]
    exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => Nat.succ_pos (fn k))
  obtain ⟨i, _⟩ := hFin_of_lt h
  exact ⟨i⟩

instance instNonemptyShift : Nonempty g.Shift := by
  obtain ⟨i, _⟩ := hFin_of_lt g.pos
  exact ⟨i⟩

def b : Hy ℝ := g.a + hnatToReal g.n * g.h
def error : Hy ℝ := g.h / hnatToReal g.k
def ht : G.R := res G g.h

theorem mb : G.Mod g.b := mod_add g.ma (mod_mul g.mn g.mh)

theorem ab : g.a ≤ g.b := by
  unfold b; linarith [mul_nonneg (real_nat_nn g.n) g.nn]

theorem k_ge : (1 : Hy ℝ) ≤ hnatToReal g.k := by
  have h := g.pos
  obtain ⟨j, fk, hfk⟩ := hy_single_germ g.k
  rw [← hfk, show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm] at h
  rw [← hfk, show (1 : Hy ℝ) = germ j (fun _ => 1) from (germ_const _ _).symm, hnatToReal, hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h).mono fun _ hk => by exact_mod_cast hk)

theorem k_pos_real : (0 : Hy ℝ) < hnatToReal g.k := lt_of_lt_of_le (by norm_num) g.k_ge

theorem me : G.Mod g.error := by
  unfold error; rw [div_eq_mul_inv]
  refine mod_mul g.mh (mod_iff.mpr ⟨0, ?_⟩)
  rw [pow_zero, abs_inv, abs_of_pos g.k_pos_real]
  exact inv_le_one_of_one_le₀ g.k_ge

def err : G.R := res G g.error

theorem ht_nn : 0 ≤ g.ht := by
  unfold ht; rw [← res_zero]; exact res_mono (mod_zero G) g.mh g.nn

theorem error_nn : 0 ≤ g.error := div_nonneg g.nn g.k_pos_real.le

theorem err_nn : 0 ≤ g.err := by
  unfold err; rw [← res_zero]; exact res_mono (mod_zero G) g.me g.error_nn

/-- Reference center for slice `j`. -/
def center (j : Hy ℕ) : Hy ℝ := g.a + hnatToReal (min j g.n) * g.h

/-- `j`-th threshold, `j = 0, ..., n - 1`. -/
def line (p : g.Shift) (j : Hy ℕ) : Hy ℝ :=
  g.a + hnatToReal j * g.h + hnatToReal (hval p) * g.error

private theorem mul_nat_real_eq_B (m : Hy ℕ) (c : Hy ℝ) :
    hyMap₂ (fun (a : ℕ) (x : ℝ) => (a : ℝ) * x) m c = hnatToReal m * c := by
  obtain ⟨st, fm, fc, hm, hc⟩ := hy_pair_germ m c
  rw [← hm, ← hc, hnatToReal, hyMap_germ, hyMap₂_germ]
  exact (hyMap₂_germ (· * ·) st (fun k => (fm k : ℝ)) fc).symm

theorem center_internal : IsInternal (A := fixed ℕ) (B := fixed ℝ) g.center := by
  obtain ⟨u1, hu1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => min x y)
    (internalId (fixed ℕ)) (internalConst (fixed ℕ) (B := fixed ℕ) g.n)
  obtain ⟨u2, hu2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun (m : ℕ) (x : ℝ) => (m : ℝ) * x)
    ⟨u1, rfl⟩ (internalConst (fixed ℕ) (B := fixed ℝ) g.h)
  obtain ⟨u3, hu3⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y)
    (internalConst (fixed ℕ) (B := fixed ℝ) g.a) ⟨u2, rfl⟩
  refine ⟨u3, funext fun j => ?_⟩
  rw [← congrFun hu3 j, ← congrFun hu2 j, ← congrFun hu1 j]
  unfold center; rw [← mul_nat_real_eq_B]; rfl

theorem line_internal_param {I : Obj.{0}} {fp : I → g.Shift} {fj : I → Hy ℕ}
    (hfp : IsInternal (A := I) (B := g.Shift) fp) (hfj : IsInternal (A := I) (B := fixed ℕ) fj) :
    IsInternal (A := I) (B := fixed ℝ) (fun x => g.line (fp x) (fj x)) := by
  have hp := internalComp (hval_internal g.k) hfp
  obtain ⟨u1, hu1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun (m : ℕ) (x : ℝ) => (m : ℝ) * x) hfj (internalConst I (B := fixed ℝ) g.h)
  obtain ⟨u2, hu2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun (m : ℕ) (x : ℝ) => (m : ℝ) * x) hp (internalConst I (B := fixed ℝ) g.error)
  obtain ⟨u3, hu3⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) (internalConst I (B := fixed ℝ) g.a) ⟨u1, rfl⟩
  obtain ⟨u4, hu4⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨u3, rfl⟩ ⟨u2, rfl⟩
  refine ⟨u4, funext fun x => ?_⟩
  rw [← congrFun hu4 x, ← congrFun hu3 x, ← congrFun hu1 x, ← congrFun hu2 x]
  unfold line; rw [← mul_nat_real_eq_B, ← mul_nat_real_eq_B]; rfl

theorem line_internal (p : g.Shift) : IsInternal (A := fixed ℕ) (B := fixed ℝ) (g.line p) :=
  g.line_internal_param (internalConst (fixed ℕ) p) (internalId (fixed ℕ))

theorem center_mod (j : Hy ℕ) : G.Mod (g.center j) := by
  have hle : hnatToReal (min j g.n) ≤ hnatToReal g.n := by
    obtain ⟨st, fj, fn, hfj, hfn⟩ := hy_pair_germ j g.n
    rw [← hfj, ← hfn]
    change hyPred₂ (· ≤ ·) (hyMap (fun m : ℕ => (m : ℝ)) (hyMap₂ min _ _)) (hyMap (fun m : ℕ => (m : ℝ)) _)
    rw [hyMap₂_germ min, hyMap_germ, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by exact_mod_cast min_le_right _ _)
  have hm : G.Mod (hnatToReal (min j g.n)) :=
    mod_of_abs_le g.mn (by rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _)]; exact hle)
  exact mod_add g.ma (mod_mul hm g.mh)

theorem center_step (j : Hy ℕ) : g.center j ≤ g.center (j + 1) := by
  unfold center
  have hle : hnatToReal (min j g.n) ≤ hnatToReal (min (j + 1) g.n) := by
    obtain ⟨st, fj, fn, hfj, hfn⟩ := hy_pair_germ j g.n
    rw [← hfj, ← hfn, show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm]
    change hyPred₂ (· ≤ ·) (hyMap (fun m : ℕ => (m : ℝ)) (hyMap₂ min _ _))
      (hyMap (fun m : ℕ => (m : ℝ)) (hyMap₂ min (hyMap₂ (· + ·) _ _) _))
    rw [hyMap₂_germ min, hyMap₂_germ (· + ·), hyMap₂_germ min, hyMap_germ, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by exact_mod_cast min_le_min_right _ (Nat.le_succ _))
  linarith [mul_le_mul_of_nonneg_right hle g.nn]

theorem error_range (p : g.Shift) :
    0 ≤ hnatToReal (hval p) * g.error ∧ hnatToReal (hval p) * g.error ≤ g.h := by
  have hu : hnatToReal (hval p) ≤ hnatToReal g.k := by
    have hlt := hFin_val_lt p
    obtain ⟨st, fp, fk, hp, hk⟩ := hy_pair_germ (hval p) g.k
    rw [← hp, ← hk] at hlt ⊢
    unfold hnatToReal; rw [hyMap_germ, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt).mono fun _ h => by exact_mod_cast h.le)
  unfold error
  rw [← mul_div_assoc]
  refine ⟨div_nonneg (mul_nonneg (real_nat_nn _) g.nn) g.k_pos_real.le, ?_⟩
  rw [div_le_iff₀ g.k_pos_real, mul_comm g.h]
  exact mul_le_mul_of_nonneg_right hu g.nn

section WithObj
variable {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

def post (p : g.Shift) (Z : Flag V) (j : Hy ℕ) : V.Sub :=
  if j = 0 then ⊤ else if j ≤ g.n then Z.cut (g.line p (j - 1)) else ⊥

theorem post_succ (p : g.Shift) (Z : Flag V) (j : Hy ℕ) :
    g.post p Z (j + 1) = if j < g.n then Z.cut (g.line p j) else ⊥ := by
  have hne : j + 1 ≠ 0 := by
    intro h0
    obtain ⟨st, fj, rfl⟩ := hy_single_germ j
    rw [show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm,
      show (0 : Hy ℕ) = germ st (fun _ => 0) from (germ_const _ _).symm] at h0
    change hyMap₂ (· + ·) _ _ = _ at h0
    rw [hyMap₂_germ] at h0
    have hbot : ∀ᶠ k in base st, False := (germ_eq.mp h0).mono fun _ h => Nat.succ_ne_zero _ h
    exact (Eventually.exists hbot).choose_spec
  have hiff : j + 1 ≤ g.n ↔ j < g.n := by
    obtain ⟨st, fj, fn, hfj, hfn⟩ := hy_pair_germ j g.n
    rw [← hfj, ← hfn, show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm]
    change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) _ ↔ hyPred₂ (· < ·) _ _
    rw [hyMap₂_germ, hyPred₂_iff, hyPred₂_iff]
    rfl
  have hsub : (j + 1) - 1 = j := by
    obtain ⟨st, fj, rfl⟩ := hy_single_germ j
    rw [show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm]
    change hyMap₂ (fun a b : ℕ => a - b) (hyMap₂ (· + ·) _ _) _ = _
    rw [hyMap₂_germ, hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => Nat.add_sub_cancel _ 1)
  unfold post; rw [ite_eq_right hne, hsub]
  by_cases h : j < g.n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private theorem truth_eq_nat (a b : Hy ℕ) :
    Truth (hyMap₂ (fun x y : ℕ => x = y) a b) ↔ a = b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [hyMap₂_germ]
  have htr : Truth (germ j (fun k => fa k = fb k)) ↔ ∀ᶠ k in base j, fa k = fb k := by
    have h1 : Truth (germ j (fun k => fa k = fb k)) ↔
        germ j (fun k => fa k = fb k) = germ j (fun _ => True) := by
      unfold Truth; rw [germ_const j True]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
        fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr]; exact germ_eq.symm

private theorem truth_le_nat (a b : Hy ℕ) :
    Truth (hyMap₂ (fun x y : ℕ => x ≤ y) a b) ↔ a ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [hyMap₂_germ]
  have htr : Truth (germ j (fun k => fa k ≤ fb k)) ↔ ∀ᶠ k in base j, fa k ≤ fb k := by
    have h1 : Truth (germ j (fun k => fa k ≤ fb k)) ↔
        germ j (fun k => fa k ≤ fb k) = germ j (fun _ => True) := by
      unfold Truth; rw [germ_const j True]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
        fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr]; exact (hyPred₂_iff (· ≤ ·)).symm

private theorem post_legal_param {I : Obj.{0}} {fp : I → g.Shift} {fj : I → Hy ℕ}
    (Z : Flag V) (hfp : IsInternal (A := I) (B := g.Shift) fp) (hfj : IsInternal (A := I) (B := fixed ℕ) fj) :
    LegalFam (fun x : I => (g.post (fp x) Z (fj x)).zone) := by
  have hsub1 := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a - b) hfj (internalConst I (B := fixed ℕ) 1)
  have hline := g.line_internal_param hfp hsub1
  have hZ : LegalFam (fun x : I => (Z.cut (g.line (fp x) (fj x - 1))).zone) := fun P u => by
    obtain ⟨w, hw⟩ := internalComp hline ⟨u, rfl⟩
    have heq : (fun p => Law.code (Z.cut (g.line (fp (ieval u p)) (fj (ieval u p) - 1))).zone) =
        fun p => Law.code (Z.cut (ieval w p)).zone :=
      funext fun p => congrArg Law.code (congrArg Sub.zone (congrArg Z.cut (congrFun hw p)))
    rw [heq]; exact ErXtrClean.legal_iff.mp Z.legal P w
  have hp0 : ∃ q : Arr I (fixed Prop), ∀ x : I, Truth (ieval q x) ↔ fj x = 0 := by
    obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a = b) hfj (internalConst I (B := fixed ℕ) 0)
    exact ⟨q, fun x => by rw [← congrFun hq x]; exact truth_eq_nat (fj x) 0⟩
  have hpn : ∃ q : Arr I (fixed Prop), ∀ x : I, Truth (ieval q x) ↔ fj x ≤ g.n := by
    obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a ≤ b) hfj (internalConst I (B := fixed ℕ) g.n)
    exact ⟨q, fun x => by rw [← congrFun hq x]; exact truth_le_nat (fj x) g.n⟩
  have hite := legalFam_ite_sub hp0 (legalFam_const_sub ⊤) (legalFam_ite_sub hpn hZ (legalFam_const_sub ⊥))
  intro P u
  have heq : (fun p => Law.code (g.post (fp (ieval u p)) Z (fj (ieval u p))).zone) =
      fun p => Law.code (@ite V.Sub (fj (ieval u p) = 0) (Classical.propDecidable _) ⊤
        (@ite V.Sub (fj (ieval u p) ≤ g.n) (Classical.propDecidable _) (Z.cut (g.line (fp (ieval u p)) (fj (ieval u p) - 1))) ⊥)).zone :=
    funext fun p => congrArg Law.code (congrArg Sub.zone (by unfold post; split_ifs <;> rfl))
  rw [heq]; exact hite P u

def slices (p : g.Shift) (Z : Flag V) : Slices V (g.n + 1) where
  U := g.post p Z
  desc j := by
    rw [g.post_succ]
    split
    · rename_i h
      have hle : j ≤ g.n := by
        obtain ⟨st, fj, fn, hfj, hfn⟩ := hy_pair_germ j g.n
        rw [← hfj, ← hfn] at h ⊢
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h).mono fun _ hk => hk.le)
      unfold post; rw [ite_eq_left hle]
      split
      · exact le_top
      · rename_i hne
        apply Z.antitone; unfold line
        have hjm1 : hnatToReal (j - 1) ≤ hnatToReal j := by
          obtain ⟨st, fj, rfl⟩ := hy_single_germ j
          rw [show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm]
          change hyPred₂ (· ≤ ·) (hyMap (fun m : ℕ => (m : ℝ)) (hyMap₂ (fun a b : ℕ => a - b) _ _))
            (hyMap (fun m : ℕ => (m : ℝ)) _)
          rw [hyMap₂_germ, hyMap_germ, hyMap_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by exact_mod_cast Nat.sub_le _ 1)
        linarith [mul_le_mul_of_nonneg_right hjm1 g.nn]
    · exact bot_le
  start := by unfold post; rw [ite_eq_left rfl]
  stop := by
    rw [g.post_succ, ite_eq_right (lt_irrefl _)]
  legal_U := g.post_legal_param Z (internalConst (fixed ℕ) p) (internalId (fixed ℕ))

abbrev part (p : g.Shift) (Z : Flag V) (i : g.Row) : Sector V := (g.slices p Z).slice i

private theorem part_lo_legal (Z : Flag V) :
    LegalFam (fun q : ProdObj g.Shift g.Row => (g.part (left q) Z (right q)).lo.zone) :=
  g.post_legal_param Z in_left
    (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
      (internalComp (hval_internal (g.n + 1)) in_right) (internalConst (ProdObj g.Shift g.Row) (B := fixed ℕ) 1))

abbrev trim (Z : Flag V) : Flag V := flagClamp Z g.a g.b g.ma g.mb

theorem within (p : g.Shift) (Z : Flag V) (i : g.Row) :
    (g.trim (sectorSee (g.part p Z i) Z)).Within (g.center (hval i) - g.h)
      (g.center (hval i) + g.h) := by
  have hle : hval i ≤ g.n := by
    have hlt := hFin_val_lt i
    obtain ⟨st, fi, fn, hfi, hfn⟩ := hy_pair_germ (hval i) g.n
    rw [← hfi, ← hfn, show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm] at hlt
    change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _) at hlt
    rw [hyMap₂_germ] at hlt
    rw [← hfi, ← hfn]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt).mono fun _ hk => Nat.le_of_lt_succ hk)
  have hd := g.error_range p
  unfold trim center; rw [min_eq_left hle]
  constructor
  · intro t he
    have hu : t ≤ g.b := by
      have hmn : hnatToReal (hval i) ≤ hnatToReal g.n := by
        obtain ⟨st, fi, fn, hfi, hfn⟩ := hy_pair_germ (hval i) g.n
        rw [← hfi, ← hfn] at hle ⊢
        unfold hnatToReal; rw [hyMap_germ, hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hle).mono fun _ hk => by exact_mod_cast hk)
      unfold b; linarith [mul_le_mul_of_nonneg_right hmn g.nn, g.nn]
    change ((sectorSee (g.part p Z i) Z).cut t ⊔ (if t ≤ g.a then ⊤ else ⊥)) ⊓ (if t ≤ g.b then ⊤ else ⊥) = ⊤
    rw [ite_eq_left hu, inf_top_eq]
    by_cases hta : t ≤ g.a
    · rw [ite_eq_left hta, sup_top_eq]
    · rw [ite_eq_right hta, sup_bot_eq, sectorSee_cut]
      apply top_unique
      rw [← SectorOps.up_le_up, SectorOps.up_down, show SectorOps.up (g.part p Z i) ⊤ = (g.part p Z i).hi from rfl]
      refine le_trans (le_inf ?_ le_rfl) le_sup_left
      change g.post p Z (hval i) ≤ Z.cut t
      unfold post; rw [ite_eq_left hle]
      split
      · rename_i hf
        exfalso; rw [hf, real_zero_nat_B, zero_mul, add_zero] at he
        linarith [g.nn]
      · rename_i hf
        apply Z.antitone; unfold line
        have hsub_r : hnatToReal (hval i - 1) = hnatToReal (hval i) - 1 := by
          obtain ⟨st, fi, hfi⟩ := hy_single_germ (hval i)
          rw [← hfi] at hf ⊢
          have hne_ev : ∀ᶠ k in base st, fi k ≠ 0 :=
            (eventually_or_base (st := st) (Eventually.of_forall fun k => Classical.em (fi k = 0))).resolve_left
              (fun h0 => hf ((germ_eq.mpr h0).trans (germ_const st (0 : ℕ))))
          rw [show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm,
            show (1 : Hy ℝ) = germ st (fun _ => 1) from (germ_const _ _).symm]
          change hyMap (fun m : ℕ => (m : ℝ)) (hyMap₂ (fun a b : ℕ => a - b) _ _) =
            hyMap₂ (· - ·) (hyMap (fun m : ℕ => (m : ℝ)) _) _
          rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
          exact germ_eq.mpr (hne_ev.mono fun k hk => by dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_one])
        rw [hsub_r]; linarith [g.nn, hd.1]
  · intro t he
    have hu : g.a < t := by
      have hnn := mul_nonneg (real_nat_nn (hval i)) g.nn
      linarith [g.nn]
    change ((sectorSee (g.part p Z i) Z).cut t ⊔ (if t ≤ g.a then ⊤ else ⊥)) ⊓ (if t ≤ g.b then ⊤ else ⊥) = ⊥
    rw [ite_eq_right (not_le_of_gt hu), sup_bot_eq]
    by_cases htb : t ≤ g.b
    · rw [ite_eq_left htb, inf_top_eq]
      have hlt : hval i < g.n := by
        rcases hle.lt_or_eq with hl | heq
        · exact hl
        · exfalso; rw [heq] at he; unfold b at htb; linarith [g.nn]
      rw [sectorSee_cut]
      apply bot_unique
      rw [← SectorOps.up_le_up, SectorOps.up_down, show SectorOps.up (g.part p Z i) ⊥ = (g.part p Z i).lo from rfl]
      refine sup_le (inf_le_left.trans ?_) le_rfl
      change Z.cut t ≤ g.post p Z (hval i + 1)
      rw [g.post_succ, ite_eq_left hlt]
      apply Z.antitone; unfold line; linarith [hd.2]
    · rw [ite_eq_right htb, inf_bot_eq]

/-! ## 2. Discrete Quadrature (`Grade/Tick.lean`) -/

def mark (p j : Hy ℕ) : Hy ℝ :=
  if j < g.n then g.a + hnatToReal j * g.h + hnatToReal p * g.error else g.b

private theorem mark_cast (p : g.Shift) (j : Hy ℕ) :
    g.mark (hval p) j = if j < g.n then g.line p j else g.b := rfl

private theorem mark_step (p j : Hy ℕ) (h : j < g.n) :
    g.mark (p + 1) j = g.mark p j + g.error := by
  unfold mark; rw [ite_eq_left h, ite_eq_left h, real_add_nat, real_one_nat]; ring

private theorem mark_next (j : Hy ℕ) : g.mark g.k j = g.mark 0 (j + 1) := by
  have he : hnatToReal g.k * g.error = g.h := mul_div_cancel₀ _ g.k_pos_real.ne'
  unfold mark
  by_cases h : j < g.n
  · rw [ite_eq_left h, he]
    by_cases h1 : j + 1 < g.n
    · rw [ite_eq_left h1, real_add_nat, real_one_nat, real_zero_nat_B, zero_mul, add_zero]; ring
    · rw [ite_eq_right h1]
      have heq : j + 1 = g.n := by
        obtain ⟨st, fj, fn, hfj, hfn⟩ := hy_pair_germ j g.n
        rw [← hfj, ← hfn] at h h1 ⊢
        rw [show (1 : Hy ℕ) = germ st (fun _ => 1) from (germ_const _ _).symm] at h1 ⊢
        have hlt_ev := (hyPred₂_iff (· < ·)).mp h
        have hge_ev : ∀ᶠ k in base st, ¬ fj k + 1 < fn k := by
          have hor := eventually_or_base (st := st) (Eventually.of_forall fun k => Classical.em (fj k + 1 < fn k))
          exact hor.resolve_left fun hpos => h1 (by
            change hyPred₂ (· < ·) (hyMap₂ (· + ·) _ _) _
            rw [hyMap₂_germ]; exact (hyPred₂_iff (· < ·)).mpr hpos)
        change hyMap₂ (· + ·) _ _ = _
        rw [hyMap₂_germ]
        exact germ_eq.mpr (hlt_ev.and hge_ev |>.mono fun _ ⟨a, b⟩ => by dsimp only; omega)
      unfold b; rw [← heq, real_add_nat, real_one_nat]; ring
  · have hn1 : ¬ j + 1 < g.n := fun h1 => h (lt_trans (nat_lt_succ j) h1)
    rw [ite_eq_right h, ite_eq_right hn1]

omit [EngineHxLaws C] in
theorem telescope {F : Hy ℝ → G.R}
    (hF_app : ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ p j, p ≤ g.k → j ≤ g.n + 1 → G.EqMod (ieval u (zip p j)) (F (g.mark p j)).val) :
    hsum (I := g.Shift) (fun p => hsum (I := g.Row) (fun i =>
      F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i)))) =
      F g.b - F g.a := by
  obtain ⟨u, hu⟩ := hF_app
  have ha : g.mark 0 0 = g.a := by
    unfold mark; by_cases h : (0 : Hy ℕ) < g.n
    · rw [ite_eq_left h, real_zero_nat_B, zero_mul, zero_mul, add_zero, add_zero]
    · rw [ite_eq_right h]
      have hn0 : g.n = 0 := by
        obtain ⟨st, fn, hfn⟩ := hy_single_germ g.n
        rw [← hfn, show (0 : Hy ℕ) = germ st (fun _ => 0) from (germ_const _ _).symm] at h ⊢
        have hor := eventually_or_base (st := st) (Eventually.of_forall fun k => Classical.em (0 < fn k))
        exact germ_eq.mpr ((hor.resolve_left fun hp => h ((hyPred₂_iff (· < ·)).mpr hp)).mono fun _ hk => by dsimp only; omega)
      unfold b; rw [hn0, real_zero_nat_B, zero_mul, add_zero]
  have hb : g.mark 0 (g.n + 1) = g.b := by
    unfold mark; rw [ite_eq_right (not_lt_of_ge (nat_le_succ g.n))]
  rw [← ha, ← hb]
  let f2 : g.Shift → g.Row → G.R := fun p i =>
    F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i))
  have hpair : ∃ v : Arr (ProdObj g.Shift g.Row) (fixed ℝ),
      Approx (I := ProdObj g.Shift g.Row) (fun q => f2 (left q) (right q)) v := by
    obtain ⟨up1, hup1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
      (internalComp (hval_internal g.k) (in_left (I := g.Shift) (J := g.Row))) (internalConst (ProdObj g.Shift g.Row) (B := fixed ℕ) 1)
    have up0 := internalComp (hval_internal g.k) (in_left (I := g.Shift) (J := g.Row))
    have uj := internalComp (hval_internal (g.n + 1)) (in_right (I := g.Shift) (J := g.Row))
    obtain ⟨w1, hw1⟩ := internalComp ⟨u, rfl⟩ (zip_internal ⟨up1, rfl⟩ uj)
    obtain ⟨w0, hw0⟩ := internalComp ⟨u, rfl⟩ (zip_internal up0 uj)
    exact approx_sub ⟨w1, fun q => by
        rw [← congrFun hw1 q, ← congrFun hup1 q]
        exact hu _ _ (nat_succ_le_of_lt (hFin_val_lt (left q))) (hFin_val_lt (right q)).le⟩
      ⟨w0, fun q => by
        rw [← congrFun hw0 q]
        exact hu _ _ (hFin_val_lt (left q)).le (hFin_val_lt (right q)).le⟩
  change hsum (I := g.Shift) (fun p => hsum (I := g.Row) (fun i => f2 p i)) = _
  rw [hsum_comm (f := f2) g.smShift g.smRow hpair]
  have hinner (i : g.Row) :
      hsum (I := g.Shift) (fun p => f2 p i) =
      F (g.mark 0 (hval i + 1)) - F (g.mark 0 (hval i)) := by
    rw [← g.mark_next (hval i)]
    obtain ⟨wi, hwi⟩ := internalComp ⟨u, rfl⟩ (zip_internal (internalId (fixed ℕ)) (internalConst (fixed ℕ) (B := fixed ℕ) (hval i)))
    exact hsum_hFin_step g.mk' (f := fun p => F (g.mark p (hval i))) fun p hp => by
      rw [← congrFun hwi p]; exact hu p (hval i) hp (hFin_val_lt i).le
  rw [show (fun i : g.Row => hsum (I := g.Shift) (fun p => f2 p i)) =
      fun i : g.Row => F (g.mark 0 (hval i + 1)) - F (g.mark 0 (hval i)) from funext hinner]
  obtain ⟨w0, hw0⟩ := internalComp ⟨u, rfl⟩ (zip_internal (internalConst (fixed ℕ) (B := fixed ℕ) 0) (internalId (fixed ℕ)))
  exact hsum_hFin_step g.mn1 (f := fun j => F (g.mark 0 j)) fun j hj => by
    rw [← congrFun hw0 j]; exact hu 0 j (nat_zero_le g.k) hj

theorem fee {f : g.Shift → G.R} (hf : ∃ u, Approx f u) :
    g.ht * ErXtrClean.ravg f = hsum (I := g.Shift) (fun p => g.err * f p) := by
  have hk_ne : res G (hnatToReal g.k) ≠ 0 := by
    have h1 : (1 : G.R) ≤ res G (hnatToReal g.k) := by rw [← res_one]; exact res_mono (mod_one G) g.mk' g.k_ge
    linarith
  have hd : g.ht / res G (hnatToReal (hcard g.Shift)) = g.err := by
    rw [card_fin]; unfold ht err
    rw [div_eq_iff hk_ne, ← res_mul_of_mod g.me g.mk']
    unfold error; rw [div_mul_cancel₀ _ g.k_pos_real.ne']
  have hravg : ErXtrClean.ravg f = hsum (I := g.Shift) f / res G (hnatToReal (hcard g.Shift)) := by
    obtain ⟨u, hu⟩ := hf
    rw [Approx.hsum_eq g.smShift hu, approx_ravg_eq hu, sumInternal_eq_card_mul_mean u,
      res_mul_of_mod g.smShift.2 hu.mean_mod]
    have hcs : res G (hnatToReal (hcard g.Shift)) = res G (hnatToReal g.k) := by
      change res G (hnatToReal (hcard (HFin g.k))) = _; rw [card_fin]
    rw [hcs]
    exact (mul_div_cancel_left₀ _ hk_ne).symm
  rw [hravg, ← mul_div_assoc, mul_div_right_comm, hd, hsum_mul_left g.smShift g.err hf]

theorem quadrature {F P : Hy ℝ → G.R} {r : g.Shift → g.Row → G.R}
    (h : ∀ p i, hval i < g.n → ∀ t, t = g.line p (hval i) → g.a ≤ t → t + g.error ≤ g.b →
      |g.err * r p i - (F (t + g.error) - F t)| ≤ P t - P (t + g.error))
    (stop : ∀ p i, ¬ hval i < g.n → r p i = 0)
    (hF : ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ p j, p ≤ g.k → j ≤ g.n + 1 → G.EqMod (ieval u (zip p j)) (F (g.mark p j)).val)
    (hP : ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ p j, p ≤ g.k → j ≤ g.n + 1 → G.EqMod (ieval u (zip p j)) (P (g.mark p j)).val)
    (hr : ∃ u : Arr (ProdObj g.Shift g.Row) (fixed ℝ), Approx (fun q => r (left q) (right q)) u) :
    |g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (r p)) - (F g.b - F g.a)| ≤ P g.a - P g.b := by
  have hr_sum : ∃ v, Approx (I := g.Shift) (fun p => hsum (I := g.Row) (r p)) v := by
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => r (left q) (right q)) hr
    refine ⟨v, fun p => ?_⟩
    have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i => r (left (zip p i)) (right (zip p i))) = r p :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  rw [g.fee hr_sum, ← g.telescope hF, ← neg_sub (P g.b), ← g.telescope hP]
  have hFpair : ∃ v, Approx (I := ProdObj g.Shift g.Row)
      (fun q => F (g.mark (hval (left q) + 1) (hval (right q))) - F (g.mark (hval (left q)) (hval (right q)))) v := by
    obtain ⟨u, hu⟩ := hF
    obtain ⟨up1, hup1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
      (internalComp (hval_internal g.k) in_left) (internalConst (ProdObj g.Shift g.Row) (B := fixed ℕ) 1)
    obtain ⟨w1, hw1⟩ := internalComp ⟨u, rfl⟩ (zip_internal ⟨up1, rfl⟩ (internalComp (hval_internal (g.n + 1)) in_right))
    obtain ⟨w0, hw0⟩ := internalComp ⟨u, rfl⟩ (zip_internal (internalComp (hval_internal g.k) in_left) (internalComp (hval_internal (g.n + 1)) in_right))
    exact approx_sub ⟨w1, fun q => by rw [← congrFun hw1 q, ← congrFun hup1 q]; exact hu _ _ (nat_succ_le_of_lt (hFin_val_lt (left q))) (hFin_val_lt (right q)).le⟩
      ⟨w0, fun q => by rw [← congrFun hw0 q]; exact hu _ _ (hFin_val_lt (left q)).le (hFin_val_lt (right q)).le⟩
  have hPpair : ∃ v, Approx (I := ProdObj g.Shift g.Row)
      (fun q => P (g.mark (hval (left q) + 1) (hval (right q))) - P (g.mark (hval (left q)) (hval (right q)))) v := by
    obtain ⟨u, hu⟩ := hP
    obtain ⟨up1, hup1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
      (internalComp (hval_internal g.k) in_left) (internalConst (ProdObj g.Shift g.Row) (B := fixed ℕ) 1)
    obtain ⟨w1, hw1⟩ := internalComp ⟨u, rfl⟩ (zip_internal ⟨up1, rfl⟩ (internalComp (hval_internal (g.n + 1)) in_right))
    obtain ⟨w0, hw0⟩ := internalComp ⟨u, rfl⟩ (zip_internal (internalComp (hval_internal g.k) in_left) (internalComp (hval_internal (g.n + 1)) in_right))
    exact approx_sub ⟨w1, fun q => by rw [← congrFun hw1 q, ← congrFun hup1 q]; exact hu _ _ (nat_succ_le_of_lt (hFin_val_lt (left q))) (hFin_val_lt (right q)).le⟩
      ⟨w0, fun q => by rw [← congrFun hw0 q]; exact hu _ _ (hFin_val_lt (left q)).le (hFin_val_lt (right q)).le⟩
  have hF_sum : ∃ v, Approx (I := g.Shift) (fun p => hsum (I := g.Row) (fun i => F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i)))) v := by
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => F (g.mark (hval (left q) + 1) (hval (right q))) - F (g.mark (hval (left q)) (hval (right q)))) hFpair
    refine ⟨v, fun p => ?_⟩; have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i : g.Row => F (g.mark (hval (left (zip p i)) + 1) (hval (right (zip p i)))) - F (g.mark (hval (left (zip p i))) (hval (right (zip p i))))) =
        (fun i : g.Row => F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i))) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  have hP_sum : ∃ v, Approx (I := g.Shift) (fun p => hsum (I := g.Row) (fun i => P (g.mark (hval p + 1) (hval i)) - P (g.mark (hval p) (hval i)))) v := by
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => P (g.mark (hval (left q) + 1) (hval (right q))) - P (g.mark (hval (left q)) (hval (right q)))) hPpair
    refine ⟨v, fun p => ?_⟩; have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i : g.Row => P (g.mark (hval (left (zip p i)) + 1) (hval (right (zip p i)))) - P (g.mark (hval (left (zip p i))) (hval (right (zip p i))))) =
        (fun i : g.Row => P (g.mark (hval p + 1) (hval i)) - P (g.mark (hval p) (hval i))) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  have hpt (p : g.Shift) (i : g.Row) :
      |g.err * r p i - (F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i)))| ≤
        -(P (g.mark (hval p + 1) (hval i)) - P (g.mark (hval p) (hval i))) := by
    by_cases ok : hval i < g.n
    · rw [g.mark_step _ _ ok, neg_sub, g.mark_cast, ite_eq_left ok]
      refine h p i ok _ rfl ?_ ?_
      · unfold line; linarith [mul_nonneg (real_nat_nn (hval i)) g.nn, (g.error_range p).1]
      · have hu : hnatToReal (hval p) + 1 ≤ hnatToReal g.k := by
          have hlt := hFin_val_lt p
          obtain ⟨st, fp, fk, hfp, hfk⟩ := hy_pair_germ (hval p) g.k
          rw [← hfp, ← hfk] at hlt ⊢
          rw [show (1 : Hy ℝ) = germ st (fun _ => 1) from (germ_const _ _).symm, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
          change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) _
          rw [hyMap₂_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt).mono fun _ hk => by exact_mod_cast hk)
        have hv : hnatToReal (hval i) + 1 ≤ hnatToReal g.n := by
          obtain ⟨st, fi, fn, hfi, hfn⟩ := hy_pair_germ (hval i) g.n
          rw [← hfi, ← hfn] at ok ⊢
          rw [show (1 : Hy ℝ) = germ st (fun _ => 1) from (germ_const _ _).symm, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
          change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) _
          rw [hyMap₂_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp ok).mono fun _ hk => by exact_mod_cast hk)
        have hk : hnatToReal g.k * g.error = g.h := mul_div_cancel₀ _ g.k_pos_real.ne'
        unfold line b
        linarith [hk, mul_le_mul_of_nonneg_right hu g.error_nn, mul_le_mul_of_nonneg_right hv g.nn]
    · unfold mark; rw [ite_eq_right ok, ite_eq_right ok, stop p i ok, mul_zero, sub_self, sub_self, sub_self, neg_zero, abs_zero]
  have h1 : ∀ p : g.Shift,
      g.err * hsum (I := g.Row) (r p) - hsum (I := g.Row) (fun i => F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i))) =
      hsum (I := g.Row) (fun i => g.err * r p i - (F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i)))) := fun p => by
    rw [← hsum_mul_left g.smRow g.err (approx_slice_left (f := r) hr p),
      ← hsum_sub g.smRow (approx_mul g.err (approx_slice_left (f := r) hr p))
        (approx_slice_left (f := fun p i => F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i))) hFpair p)]
  rw [← hsum_sub g.smShift (approx_mul g.err hr_sum) hF_sum, ← hsum_neg_B g.smShift hP_sum, abs_le]
  constructor
  · rw [← hsum_neg_B g.smShift (approx_neg hP_sum)]
    refine hsum_le g.smShift (approx_neg (approx_neg hP_sum)) (approx_sub (approx_mul g.err hr_sum) hF_sum) fun p => ?_
    rw [neg_neg, h1 p]
    exact hsum_le g.smRow (approx_slice_left (f := fun p i => P (g.mark (hval p + 1) (hval i)) - P (g.mark (hval p) (hval i))) hPpair p)
      (approx_sub (approx_mul g.err (approx_slice_left (f := r) hr p))
        (approx_slice_left (f := fun p i => F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i))) hFpair p))
      fun i => by have := (abs_le.mp (hpt p i)).1; linarith
  · refine hsum_le g.smShift (approx_sub (approx_mul g.err hr_sum) hF_sum) (approx_neg hP_sum) fun p => ?_
    rw [h1 p, ← hsum_neg_B g.smRow (approx_slice_left (f := fun p i => P (g.mark (hval p + 1) (hval i)) - P (g.mark (hval p) (hval i))) hPpair p)]
    exact hsum_le g.smRow
      (approx_sub (approx_mul g.err (approx_slice_left (f := r) hr p))
        (approx_slice_left (f := fun p i => F (g.mark (hval p + 1) (hval i)) - F (g.mark (hval p) (hval i))) hFpair p))
      (approx_neg (approx_slice_left (f := fun p i => P (g.mark (hval p + 1) (hval i)) - P (g.mark (hval p) (hval i))) hPpair p))
      fun i => (abs_le.mp (hpt p i)).2

/-! ## 3. Moments, Incidence, and Leakage (`Grade/Moment.lean` & `Grade/Incidence.lean`) -/

private theorem mark_internal_grid :
    IsInternal (A := ProdObj (HFin (g.k + 1)) (HFin (g.n + 1 + 1))) (B := fixed ℝ)
      (fun q => g.mark (hval (left q)) (hval (right q))) := by
  let Q0 := ProdObj (HFin (g.k + 1)) (HFin (g.n + 1 + 1))
  have hp : IsInternal (A := Q0) (B := fixed ℕ) (fun q => hval (left q)) := internalComp (hval_internal (g.k + 1)) in_left
  have hj : IsInternal (A := Q0) (B := fixed ℕ) (fun q => hval (right q)) := internalComp (hval_internal (g.n + 1 + 1)) in_right
  have hlt := internal_nat_lt hj (internalConst Q0 (B := fixed ℕ) g.n)
  obtain ⟨u1, hu1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun (m : ℕ) (x : ℝ) => (m : ℝ) * x) hj (internalConst Q0 (B := fixed ℝ) g.h)
  obtain ⟨u2, hu2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun (m : ℕ) (x : ℝ) => (m : ℝ) * x) hp (internalConst Q0 (B := fixed ℝ) g.error)
  obtain ⟨u3, hu3⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) (internalConst Q0 (B := fixed ℝ) g.a) ⟨u1, rfl⟩
  obtain ⟨u4, hu4⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨u3, rfl⟩ ⟨u2, rfl⟩
  obtain ⟨q, hq⟩ := hlt
  obtain ⟨w, hw⟩ := internal_ite_real q ⟨u4, rfl⟩ (internalConst Q0 (B := fixed ℝ) g.b)
  refine ⟨w, funext fun x => ?_⟩
  rw [← congrFun hw x]
  unfold mark
  by_cases h : hval (right x) < g.n
  · rw [ite_eq_left h, ite_eq_left ((hq x).mpr h), ← congrFun hu4 x, ← congrFun hu3 x, ← congrFun hu1 x, ← congrFun hu2 x]
    rw [← mul_nat_real_eq_B, ← mul_nat_real_eq_B]; rfl
  · rw [ite_eq_right h, ite_eq_right (mt (hq x).mp h)]

private theorem lift_grid_to_nat2 {f : Hy ℕ → Hy ℕ → G.R}
    (h : ∃ u : Arr (ProdObj (HFin (g.k + 1)) (HFin (g.n + 1 + 1))) (fixed ℝ),
      Approx (fun q => f (hval (left q)) (hval (right q))) u) :
    ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ p j, p ≤ g.k → j ≤ g.n + 1 → G.EqMod (ieval u (zip p j)) (f p j).val := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩
    (zip_internal (internalComp (hFinOfClamp_internal_B g.k) in_left)
      (internalComp (hFinOfClamp_internal_B (g.n + 1)) in_right))
  refine ⟨w, fun p j hp hj => ?_⟩
  rw [← congrFun hw (zip p j)]
  have h1 := hu (zip (hFinOfClamp g.k (left (zip p j))) (hFinOfClamp (g.n + 1) (right (zip p j))))
  dsimp only at h1 ⊢
  rw [left_zip, right_zip] at h1 ⊢
  rwa [left_zip, right_zip, hFinOfClamp_val, hFinOfClamp_val,
    min_eq_left hp, min_eq_left hj] at h1

theorem moments (X Z : Flag V) :
    |g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i => flagMoment X (g.part p Z i).lo)) -
      (R12EngineLift.Flag.pairCuts X.cut (g.trim Z).cut - res G g.a * flagTr X)| ≤
      g.err * flagD1 X (flagZero V) := by
  have hm_clamp (t : Hy ℝ) : G.Mod (max g.a (min t g.b)) := by
    rcases le_total t g.b with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total g.a t with h2 | h2
      · rw [max_eq_right h2]
        have habs : |t| ≤ max |g.a| |g.b| := abs_le.mpr ⟨by linarith [neg_abs_le g.a, le_max_left |g.a| |g.b|], h1.trans ((le_abs_self _).trans (le_max_right _ _))⟩
        have hmab : G.Mod (max |g.a| |g.b|) := by
          have ma' : G.Mod |g.a| := mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp g.ma)
          have mb' : G.Mod |g.b| := mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp g.mb)
          rcases le_total |g.a| |g.b| with h3 | h3
          · rwa [max_eq_right h3]
          · rwa [max_eq_left h3]
        exact mod_of_abs_le hmab (by rwa [abs_of_nonneg (le_trans (abs_nonneg g.a) (le_max_left _ _))])
      · rw [max_eq_left h2]; exact g.ma
    · rw [min_eq_right h1, max_eq_right g.ab]; exact g.mb
  let F (t : Hy ℝ) : G.R := R12EngineLift.Flag.pairCuts X.cut (flagClamp Z g.a (max g.a (min t g.b)) g.ma (hm_clamp t)).cut
  have hq (t : Hy ℝ) (hl : g.a ≤ t) (hu : t ≤ g.b) (mt : G.Mod t) :
      F t = R12EngineLift.Flag.pairCuts X.cut (flagClamp Z g.a t g.ma mt).cut := by
    unfold F; congr 2; apply R12EngineLift.Flag.ext; intro s
    simp only [min_eq_left hu, max_eq_right hl]
  have hqa : F g.a = res G g.a * flagTr X := by
    rw [hq g.a le_rfl g.ab g.ma]
    have hc : flagClamp Z g.a g.a g.ma g.ma = flagConst V g.a g.ma := by
      apply R12EngineLift.Flag.ext; intro s
      unfold flagClamp flagInf flagSup flagConst; dsimp only
      by_cases h : s ≤ g.a
      · rw [ite_eq_left h, sup_top_eq, inf_top_eq]
      · rw [ite_eq_right h, sup_bot_eq, inf_bot_eq]
    rw [hc]
    obtain ⟨Fr0, xf0, _, _⟩ := flagFrame X X
    let cc0 := Frame.Code.const Fr0 g.a g.ma
    have hmul := hsum_mul_left Fr0.small (res G g.a) (frame_res_mul_mass_approx Fr0 xf0.val xf0.internal xf0.mod)
    change (hsum (I := Fr0.index) fun idx => res G g.a * (xf0.res idx * Fr0.mass idx)) =
      res G g.a * hsum (I := Fr0.index) fun idx => xf0.res idx * Fr0.mass idx at hmul
    rw [xf0.pair cc0, show flagTr X = _ from xf0.tr, ← hmul]
    exact congrArg (hsum (I := Fr0.index)) (funext fun idx => by change xf0.res idx * res G g.a * Fr0.mass idx = _; ring)
  have hqb : F g.b = R12EngineLift.Flag.pairCuts X.cut (g.trim Z).cut := hq g.b g.ab le_rfl g.mb
  rw [← hqa, ← hqb]
  -- Build `Approx` witnesses on the finite grid for `F`, `P`, `r` via `flagFrame X Z`!
  obtain ⟨Fr, xf, zf, _⟩ := flagFrame X Z
  have hF_eval (t : Hy ℝ) : F t = hsum (I := Fr.index) (fun idx =>
      xf.res idx * res G (min (max (zf.val idx) g.a) (max g.a (min t g.b))) * Fr.mass idx) := by
    let hcl := codeClamp zf g.a (max g.a (min t g.b)) g.ma (hm_clamp t)
    exact xf.pair hcl
  have hP_eval (t : Hy ℝ) : g.err * flagWiggle X (Z.cut t) = hsum (I := Fr.index) (fun idx =>
      if t ≤ zf.val idx then g.err * |xf.res idx| * Fr.mass idx else 0) := by
    let z0 := Frame.Code.zero Fr
    let xs := codeSup xf z0; let xi := codeInf xf z0
    have hwig : flagWiggle X (Z.cut t) = hsum (I := Fr.index) (fun idx => if t ≤ zf.val idx then |xf.res idx| * Fr.mass idx else 0) := by
      unfold flagWiggle flagMoment
      rw [xs.moment (zf.marks t), xi.moment (zf.marks t)]
      have hp := internal_real_le (internalConst Fr.index (B := fixed ℝ) t) zf.internal
      have h1 := approx_ite hp (frame_res_mul_mass_approx Fr xs.val xs.internal xs.mod) (approx_const Fr.index 0)
      have h2 := approx_ite hp (frame_res_mul_mass_approx Fr xi.val xi.internal xi.mod) (approx_const Fr.index 0)
      change hsum (I := Fr.index) (fun i => if t ≤ zf.val i then res G (xs.val i) * Fr.mass i else 0) -
        hsum (I := Fr.index) (fun i => if t ≤ zf.val i then res G (xi.val i) * Fr.mass i else 0) = _
      rw [← hsum_sub Fr.small h1 h2]
      refine congrArg (hsum (I := Fr.index)) (funext fun idx => ?_)
      by_cases hti : t ≤ zf.val idx
      · rw [ite_eq_left hti, ite_eq_left hti, ite_eq_left hti, ← sub_mul]; congr 1
        change res G (max (xf.val idx) 0) - res G (min (xf.val idx) 0) = |res G (xf.val idx)|
        rcases le_total (xf.val idx) 0 with h | h
        · rw [max_eq_right h, min_eq_left h, res_zero, abs_of_nonpos (by rw [← res_zero]; exact res_mono (xf.mod idx) (mod_zero G) h)]; ring
        · rw [max_eq_left h, min_eq_right h, res_zero, abs_of_nonneg (by rw [← res_zero]; exact res_mono (mod_zero G) (xf.mod idx) h)]; ring
      · rw [ite_eq_right hti, ite_eq_right hti, ite_eq_right hti, sub_self]
    have had : ∃ u, Approx (I := Fr.index) (fun idx => |xf.res idx| * Fr.mass idx) u := by
      obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx Fr xs.val xs.internal xs.mod)
        (frame_res_mul_mass_approx Fr xi.val xi.internal xi.mod)
      refine ⟨u, fun idx => ?_⟩
      have heq : |xf.res idx| * Fr.mass idx = xs.res idx * Fr.mass idx - xi.res idx * Fr.mass idx := by
        rw [← sub_mul]; congr 1
        change |res G (xf.val idx)| = res G (max (xf.val idx) 0) - res G (min (xf.val idx) 0)
        rcases le_total (xf.val idx) 0 with h | h
        · rw [max_eq_right h, min_eq_left h, res_zero, abs_of_nonpos (by rw [← res_zero]; exact res_mono (xf.mod idx) (mod_zero G) h)]; ring
        · rw [max_eq_left h, min_eq_right h, res_zero, abs_of_nonneg (by rw [← res_zero]; exact res_mono (mod_zero G) (xf.mod idx) h)]; ring
      dsimp only; rw [heq]; exact hu idx
    rw [hwig, ← hsum_mul_left Fr.small g.err (approx_ite (internal_real_le (internalConst Fr.index (B := fixed ℝ) t) zf.internal) had (approx_const Fr.index 0))]
    refine congrArg (hsum (I := Fr.index)) (funext fun idx => ?_)
    split_ifs <;> ring
  have hF_app : ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ p j, p ≤ g.k → j ≤ g.n + 1 → G.EqMod (ieval u (zip p j)) (F (g.mark p j)).val := by
    apply g.lift_grid_to_nat2
    let Q0 := ProdObj (HFin (g.k + 1)) (HFin (g.n + 1 + 1))
    let QI := ProdObj Q0 Fr.index
    obtain ⟨uxm, huxm⟩ := frame_res_mul_mass_approx Fr xf.val xf.internal xf.mod
    have hm_int : IsInternal (A := QI) (B := fixed ℝ) (fun w => g.mark (hval (left (left w))) (hval (right (left w)))) :=
      internalComp g.mark_internal_grid in_left
    have hcl_int : IsInternal (A := QI) (B := fixed ℝ)
        (fun w => min (max (zf.val (right w)) g.a) (max g.a (min (g.mark (hval (left (left w))) (hval (right (left w)))) g.b))) := by
      have hz := internalComp zf.internal (in_right (I := Q0) (J := Fr.index))
      have h1 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => max x y) hz (internalConst QI (B := fixed ℝ) g.a)
      have h2 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => min x y) hm_int (internalConst QI (B := fixed ℝ) g.b)
      have h3 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => max x y) (internalConst QI (B := fixed ℝ) g.a) h2
      exact ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => min x y) h1 h3
    obtain ⟨w1, hw1⟩ := internalComp ⟨uxm, rfl⟩ (in_right (I := Q0) (J := Fr.index))
    obtain ⟨w2, hw2⟩ := hcl_int
    obtain ⟨w3, hw3⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨w1, rfl⟩ ⟨w2, rfl⟩
    have hpair : ∃ v, Approx (I := QI) (fun w => xf.res (right w) *
        res G (min (max (zf.val (right w)) g.a) (max g.a (min (g.mark (hval (left (left w))) (hval (right (left w)))) g.b))) * Fr.mass (right w)) v := by
      refine ⟨w3, fun w => ?_⟩
      rw [← congrFun hw3 w, ← congrFun hw1 w, ← congrFun hw2 w]
      have hmc : G.Mod (min (max (zf.val (right w)) g.a) (max g.a (min (g.mark (hval (left (left w))) (hval (right (left w)))) g.b))) := by
        have hm1 : G.Mod (max (zf.val (right w)) g.a) := by
          rcases le_total (zf.val (right w)) g.a with h | h
          · rw [max_eq_right h]; exact g.ma
          · rw [max_eq_left h]; exact zf.mod (right w)
        have hm2 := hm_clamp (g.mark (hval (left (left w))) (hval (right (left w))))
        rcases le_total (max (zf.val (right w)) g.a) (max g.a (min (g.mark (hval (left (left w))) (hval (right (left w)))) g.b)) with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
      let cl : Hy ℝ := min (max (zf.val (right w)) g.a) (max g.a (min (g.mark (hval (left (left w))) (hval (right (left w)))) g.b))
      have htiny1 := huxm (right w)
      have htiny2 := res_approx hmc
      have hmul : (xf.res (right w) * res G cl * Fr.mass (right w)).val =
          (xf.res (right w) * Fr.mass (right w)).val * (res G cl).val := by
        change ((xf.res (right w)).val * (res G cl).val) * (Fr.mass (right w)).val =
          ((xf.res (right w)).val * (Fr.mass (right w)).val) * (res G cl).val; ring
      change G.Tiny (ieval uxm (right w) * cl - (xf.res (right w) * res G cl * Fr.mass (right w)).val)
      rw [hmul]
      have hmu : G.Mod (ieval uxm (right w)) := by
        have h := mod_add (mod_of_tiny htiny1) (mod_mem (xf.res (right w) * Fr.mass (right w)).property)
        change G.Mod (ieval uxm (right w) - (xf.res (right w) * Fr.mass (right w)).val + (xf.res (right w) * Fr.mass (right w)).val) at h
        rwa [sub_add_cancel] at h
      rw [show ieval uxm (right w) * cl - (xf.res (right w) * Fr.mass (right w)).val * (res G cl).val =
        ieval uxm (right w) * (cl - (res G cl).val) +
        (ieval uxm (right w) - (xf.res (right w) * Fr.mass (right w)).val) * (res G cl).val by ring]
      exact tiny_add (by rw [mul_comm]; exact tiny_mul_mod htiny2 hmu)
        (tiny_mul_mod htiny1 (mod_mem (res G cl).property))
    obtain ⟨v, hv⟩ := approx_hsum Fr.small hpair
    refine ⟨v, fun q => ?_⟩
    dsimp only; rw [hF_eval]; have hq' := hv q; dsimp only at hq'
    have heq : (fun idx => xf.res (right (zip q idx)) *
        res G (min (max (zf.val (right (zip q idx))) g.a) (max g.a (min (g.mark (hval (left (left (zip q idx)))) (hval (right (left (zip q idx))))) g.b))) * Fr.mass (right (zip q idx))) =
        (fun idx => xf.res idx * res G (min (max (zf.val idx) g.a) (max g.a (min (g.mark (hval (left q)) (hval (right q))) g.b))) * Fr.mass idx) :=
      funext fun idx => by rw [left_zip, right_zip]
    rwa [heq] at hq'
  have hP_app : ∃ u : Arr (ProdObj (fixed ℕ) (fixed ℕ)) (fixed ℝ),
      ∀ p j, p ≤ g.k → j ≤ g.n + 1 → G.EqMod (ieval u (zip p j)) (g.err * flagWiggle X (Z.cut (g.mark p j))).val := by
    apply g.lift_grid_to_nat2
    let Q0 := ProdObj (HFin (g.k + 1)) (HFin (g.n + 1 + 1))
    let QI := ProdObj Q0 Fr.index
    let z0 := Frame.Code.zero Fr
    let xs := codeSup xf z0; let xi := codeInf xf z0
    obtain ⟨uabs, huabs⟩ := approx_mul g.err (approx_sub (frame_res_mul_mass_approx Fr xs.val xs.internal xs.mod)
      (frame_res_mul_mass_approx Fr xi.val xi.internal xi.mod))
    have hm_int : IsInternal (A := QI) (B := fixed ℝ) (fun w => g.mark (hval (left (left w))) (hval (right (left w)))) :=
      internalComp g.mark_internal_grid in_left
    have hle_p := internal_real_le hm_int (internalComp zf.internal (in_right (I := Q0) (J := Fr.index)))
    obtain ⟨w1, hw1⟩ := internalComp ⟨uabs, rfl⟩ (in_right (I := Q0) (J := Fr.index))
    have hpair : ∃ v, Approx (I := QI) (fun w => if g.mark (hval (left (left w))) (hval (right (left w))) ≤ zf.val (right w)
        then g.err * |xf.res (right w)| * Fr.mass (right w) else 0) v := by
      refine approx_ite hle_p ⟨w1, fun w => ?_⟩ (approx_const QI 0)
      rw [← congrFun hw1 w]
      have heq : g.err * |xf.res (right w)| * Fr.mass (right w) = g.err * (xs.res (right w) * Fr.mass (right w) - xi.res (right w) * Fr.mass (right w)) := by
        rw [← sub_mul, mul_assoc]; congr 1
        have h_abs : |xf.res (right w)| = xs.res (right w) - xi.res (right w) := by
          change |res G (xf.val (right w))| = res G (max (xf.val (right w)) 0) - res G (min (xf.val (right w)) 0)
          rcases le_total (xf.val (right w)) 0 with h | h
          · rw [max_eq_right h, min_eq_left h, res_zero, abs_of_nonpos (by rw [← res_zero]; exact res_mono (xf.mod (right w)) (mod_zero G) h)]; ring
          · rw [max_eq_left h, min_eq_right h, res_zero, abs_of_nonneg (by rw [← res_zero]; exact res_mono (mod_zero G) (xf.mod (right w)) h)]; ring
        rw [h_abs]
      dsimp only; rw [heq]; exact huabs (right w)
    obtain ⟨v, hv⟩ := approx_hsum Fr.small hpair
    refine ⟨v, fun q => ?_⟩
    dsimp only; rw [hP_eval]; have hq' := hv q; dsimp only at hq'
    have heq : (fun idx => if g.mark (hval (left (left (zip q idx)))) (hval (right (left (zip q idx)))) ≤ zf.val (right (zip q idx))
          then g.err * |xf.res (right (zip q idx))| * Fr.mass (right (zip q idx)) else 0) =
        (fun idx => if g.mark (hval (left q)) (hval (right q)) ≤ zf.val idx then g.err * |xf.res idx| * Fr.mass idx else 0) :=
      funext fun idx => by rw [left_zip, right_zip]
    rwa [heq] at hq'
  have hr_app : ∃ u : Arr (ProdObj g.Shift g.Row) (fixed ℝ),
      Approx (fun q => flagMoment X (g.part (left q) Z (right q)).lo) u := by
    let Q1 := ProdObj g.Shift g.Row
    let QI := ProdObj Q1 Fr.index
    obtain ⟨uxm, huxm⟩ := frame_res_mul_mass_approx Fr xf.val xf.internal xf.mod
    have hline_int : IsInternal (A := QI) (B := fixed ℝ) (fun w => g.line (left (left w)) (hval (right (left w)))) :=
      g.line_internal_param (internalComp (in_left (I := g.Shift) (J := g.Row)) in_left)
        (internalComp (hval_internal (g.n + 1)) (internalComp (in_right (I := g.Shift) (J := g.Row)) in_left))
    have hlt_n := internal_nat_lt (internalComp (hval_internal (g.n + 1)) (internalComp (in_right (I := g.Shift) (J := g.Row)) in_left)) (internalConst QI (B := fixed ℕ) g.n)
    have hle_z := internal_real_le hline_int (internalComp zf.internal in_right)
    obtain ⟨w1, hw1⟩ := internalComp ⟨uxm, rfl⟩ (in_right (I := Q1) (J := Fr.index))
    have hpair1 := approx_ite hle_z ⟨w1, fun w => by rw [← congrFun hw1 w]; exact huxm (right w)⟩ (approx_const QI 0)
    have hpair2 := approx_ite hlt_n hpair1 (approx_const QI 0)
    obtain ⟨v, hv⟩ := approx_hsum Fr.small hpair2
    refine ⟨v, fun q => ?_⟩
    have hq' := hv q; dsimp only at hq' ⊢
    have hmom : flagMoment X (g.part (left q) Z (right q)).lo =
        hsum (I := Fr.index) (fun idx => if hval (right q) < g.n then
          (if g.line (left q) (hval (right q)) ≤ zf.val idx then res G (xf.val idx) * Fr.mass idx else 0) else 0) := by
      change flagMoment X (g.post (left q) Z (hval (right q) + 1)) = _
      rw [g.post_succ]
      by_cases h : hval (right q) < g.n
      · rw [ite_eq_left h]
        unfold flagMoment
        rw [xf.moment (zf.marks (g.line (left q) (hval (right q))))]
        refine congrArg (hsum (I := Fr.index)) (funext fun idx => ?_)
        rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h, flagMoment_bot]
        have h0 : (fun idx : Fr.index => if hval (right q) < g.n then
            (if g.line (left q) (hval (right q)) ≤ zf.val idx then res G (xf.val idx) * Fr.mass idx else 0) else 0) = fun _ => 0 :=
          funext fun _ => ite_eq_right h
        rw [h0, hsum_zero Fr.small]
    rw [hmom]
    have heq' : (hsum (I := Fr.index) fun idx =>
          @ite G.R (hval (right (left (zip q idx))) < g.n) (Classical.propDecidable _)
            (@ite G.R (g.line (left (left (zip q idx))) (hval (right (left (zip q idx)))) ≤ zf.val (right (zip q idx))) (Classical.propDecidable _)
              (res G (xf.val (right (zip q idx))) * Fr.mass (right (zip q idx))) 0) 0) =
        hsum (I := Fr.index) (fun idx => if hval (right q) < g.n then
          (if g.line (left q) (hval (right q)) ≤ zf.val idx then res G (xf.val idx) * Fr.mass idx else 0) else 0) :=
      congrArg (hsum (I := Fr.index)) (funext fun idx => by simp only [left_zip, right_zip])
    rw [← heq']; exact hq'
  refine (g.quadrature (F := F) (P := fun t => g.err * flagWiggle X (Z.cut t))
    (r := fun p i => flagMoment X (g.part p Z i).lo) ?_ ?_ hF_app hP_app hr_app).trans ?_
  · intro p i hi t he hl hu
    have hmt : G.Mod t := by
      have habs : |t| ≤ max |g.a| |g.b| := abs_le.mpr ⟨by linarith [neg_abs_le g.a, le_max_left |g.a| |g.b|],
        (by linarith [g.error_nn] : t ≤ g.b).trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have hmab : G.Mod (max |g.a| |g.b|) := by
        have ma' : G.Mod |g.a| := mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp g.ma)
        have mb' : G.Mod |g.b| := mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp g.mb)
        rcases le_total |g.a| |g.b| with h3 | h3
        · rwa [max_eq_right h3]
        · rwa [max_eq_left h3]
      exact mod_of_abs_le hmab (by rwa [abs_of_nonneg (le_trans (abs_nonneg g.a) (le_max_left _ _))])
    rw [hq t hl (by linarith [g.error_nn]) hmt, hq (t + g.error) (by linarith [g.error_nn]) hu (mod_add hmt g.me),
      show (g.part p Z i).lo = Z.cut t by
        change g.post p Z (hval i + 1) = _; rw [g.post_succ, ite_eq_left hi, he]]
    exact flag_wiggle_cell X Z g.ma hmt g.me hl g.error_nn
  · intro p i h
    change flagMoment X (g.post p Z (hval i + 1)) = 0
    rw [g.post_succ, ite_eq_right h, flagMoment_bot]
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (flag_wiggle_range X Z g.a g.b) g.err_nn

theorem incidence (X : Flag V) (A : V.Sub) :
    |g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i => ((g.part p X i).lo ⊓ A).dim)) -
      (flagMoment (g.trim X) A - res G g.a * A.dim)| ≤ g.err * A.dim := by
  have h := g.moments (subFlag A) X
  simp_rw [subFlag_moment, subFlag_tr, subFlag_pair, subFlag_d1_zero] at h
  exact h

theorem lo_volume (X : Flag V) :
    |g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i => (g.part p X i).lo.dim)) -
      (flagTr (g.trim X) - res G g.a * V.dim)| ≤ g.err * V.dim := by
  have h := g.incidence X ⊤
  simp only [inf_top_eq, flagMoment_top, sub_top_dim] at h
  exact h

private theorem lower_inf (X Y : Flag V) (p : g.Shift) (i : g.Row) :
    (g.part p (flagInf X Y) i).lo = (g.part p X i).lo ⊓ (g.part p Y i).lo := by
  change g.post p (flagInf X Y) (hval i + 1) = g.post p X (hval i + 1) ⊓ g.post p Y (hval i + 1)
  rw [g.post_succ, g.post_succ, g.post_succ]
  split
  · rfl
  · rw [inf_idem]

private theorem approx_part_lo_dim (Z : Flag V) :
    ∃ u : Arr (ProdObj g.Shift g.Row) (fixed ℝ),
      Approx (fun q => (g.part (left q) Z (right q)).lo.dim) u :=
  legalSubVal_dim (testable_prod (small_testable g.smShift) (small_testable g.smRow)) (g.part_lo_legal Z)

theorem lo_leak (X Y : Flag V) :
    g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i =>
      subLeak (g.part p X i).lo (g.part p Y i).lo)) ≤
      GradeOps.flagOver X Y + 2 * g.err * V.dim := by
  let q (Z : Flag V) : G.R := g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i => (g.part p Z i).lo.dim))
  have haX := g.approx_part_lo_dim X
  have haXY := g.approx_part_lo_dim (flagInf X Y)
  have hsX : ∃ v, Approx (I := g.Shift) (fun p => hsum (I := g.Row) (fun i => (g.part p X i).lo.dim)) v := by
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => (g.part (left q) X (right q)).lo.dim) haX
    refine ⟨v, fun p => ?_⟩; have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i => (g.part (left (zip p i)) X (right (zip p i))).lo.dim) = (fun i => (g.part p X i).lo.dim) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  have hsXY : ∃ v, Approx (I := g.Shift) (fun p => hsum (I := g.Row) (fun i => (g.part p (flagInf X Y) i).lo.dim)) v := by
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => (g.part (left q) (flagInf X Y) (right q)).lo.dim) haXY
    refine ⟨v, fun p => ?_⟩; have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i => (g.part (left (zip p i)) (flagInf X Y) (right (zip p i))).lo.dim) = (fun i => (g.part p (flagInf X Y) i).lo.dim) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  have hle_q : g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i =>
      subLeak (g.part p X i).lo (g.part p Y i).lo)) = q X - q (flagInf X Y) := by
    dsimp only [q]
    rw [← mul_sub, ← ravg_sub hsX hsXY]
    congr 1; congr 1; funext p
    rw [← hsum_sub g.smRow (approx_slice_left (f := fun p i => (g.part p X i).lo.dim) haX p)
      (approx_slice_left (f := fun p i => (g.part p (flagInf X Y) i).lo.dim) haXY p)]
    refine congrArg (hsum (I := g.Row)) (funext fun i => ?_)
    rw [g.lower_inf X Y p i]; rfl
  have htrim : flagTr (g.trim X) - flagTr (g.trim (flagInf X Y)) ≤ GradeOps.flagOver X Y := by
    rw [flagOver_eq_sub_inf]
    obtain ⟨Fr, xf, yf, _⟩ := flagFrame X Y
    let cX := codeClamp xf g.a g.b g.ma g.mb
    let cXY := codeClamp (codeInf xf yf) g.a g.b g.ma g.mb
    let iXY := codeInf xf yf
    unfold flagTr trim
    rw [cX.tr, cXY.tr, xf.tr, iXY.tr]
    dsimp only [Frame.Code.res]
    rw [← hsum_sub Fr.small (frame_res_mul_mass_approx Fr cX.val cX.internal cX.mod)
        (frame_res_mul_mass_approx Fr cXY.val cXY.internal cXY.mod),
      ← hsum_sub Fr.small (frame_res_mul_mass_approx Fr xf.val xf.internal xf.mod)
        (frame_res_mul_mass_approx Fr iXY.val iXY.internal iXY.mod)]
    refine hsum_le Fr.small
      (approx_sub (frame_res_mul_mass_approx Fr cX.val cX.internal cX.mod) (frame_res_mul_mass_approx Fr cXY.val cXY.internal cXY.mod))
      (approx_sub (frame_res_mul_mass_approx Fr xf.val xf.internal xf.mod) (frame_res_mul_mass_approx Fr iXY.val iXY.internal iXY.mod))
      fun idx => ?_
    rw [← sub_mul, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Fr.mass_nonneg idx)
    have hcl_lip (u v : Hy ℝ) (mu : G.Mod u) (mv : G.Mod v) (huv : v ≤ u) :
        res G (min (max u g.a) g.b) - res G (min (max v g.a) g.b) ≤ res G u - res G v := by
      have h1 : min (max u g.a) g.b - min (max v g.a) g.b ≤ u - v := by
        rcases le_total v g.a with h1 | h1
        · rw [max_eq_right h1, min_eq_left g.ab]
          rcases le_total u g.a with h2 | h2
          · rw [max_eq_right h2, min_eq_left g.ab]; linarith
          · rw [max_eq_left h2]
            rcases le_total u g.b with h3 | h3
            · rw [min_eq_left h3]; linarith
            · rw [min_eq_right h3]; linarith
        · rw [max_eq_left h1, max_eq_left (h1.trans huv)]
          rcases le_total u g.b with h2 | h2
          · rw [min_eq_left h2, min_eq_left (huv.trans h2)]
          · rw [min_eq_right h2]
            rcases le_total v g.b with h3 | h3
            · rw [min_eq_left h3]; linarith
            · rw [min_eq_right h3]; linarith
      have hm1 : G.Mod (min (max u g.a) g.b) := by
        rcases le_total (max u g.a) g.b with h | h
        · rw [min_eq_left h]
          rcases le_total u g.a with h' | h'
          · rw [max_eq_right h']; exact g.ma
          · rwa [max_eq_left h']
        · rw [min_eq_right h]; exact g.mb
      have hm2 : G.Mod (min (max v g.a) g.b) := by
        rcases le_total (max v g.a) g.b with h | h
        · rw [min_eq_left h]
          rcases le_total v g.a with h' | h'
          · rw [max_eq_right h']; exact g.ma
          · rwa [max_eq_left h']
        · rw [min_eq_right h]; exact g.mb
      have hres := res_mono (mod_sub hm1 hm2) (mod_sub mu mv) h1
      rwa [res_sub_of_mod hm1 hm2, res_sub_of_mod mu mv] at hres
    exact hcl_lip (xf.val idx) (min (xf.val idx) (yf.val idx)) (xf.mod idx) (iXY.mod idx) (min_le_left _ _)
  rw [hle_q]
  linarith only [htrim, (abs_le.mp (g.lo_volume X)).2, (abs_le.mp (g.lo_volume (flagInf X Y))).1]

theorem hi_leak (X Y : Flag V) :
    g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i =>
      subLeak (g.part p X i).hi (g.part p Y i).hi)) ≤
      GradeOps.flagOver X Y + 2 * g.err * V.dim := by
  refine le_trans ?_ (g.lo_leak X Y)
  have hrow_eq (p : g.Shift) :
      hsum (I := g.Row) (fun i => subLeak (g.part p X i).hi (g.part p Y i).hi) =
      hsum (I := g.Row) (fun i => subLeak (g.part p X i).lo (g.part p Y i).lo) := by
    let f : Hy ℕ → G.R := fun j => subLeak ((g.slices p X).U j) ((g.slices p Y).U j)
    have hf_eq : f (g.n + 1) - f 0 = 0 := by
      dsimp only [f]; rw [(g.slices p X).stop, (g.slices p Y).stop, (g.slices p X).start, (g.slices p Y).start,
        subLeak_self, subLeak_self, sub_self]
    have sm2 : G.Small (HFin (g.n + 1 + 1)) := small_hFin (by rw [real_add_nat, real_add_nat, real_one_nat]; exact mod_add (mod_add g.mn (mod_one G)) (mod_one G))
    have hlegX : LegalFam (fun i : HFin (g.n + 1 + 1) => (g.post p X (hval i)).zone) :=
      g.post_legal_param X (internalConst (HFin (g.n + 1 + 1)) p) (hval_internal (g.n + 1 + 1))
    have hlegY : LegalFam (fun i : HFin (g.n + 1 + 1) => (g.post p Y (hval i)).zone) :=
      g.post_legal_param Y (internalConst (HFin (g.n + 1 + 1)) p) (hval_internal (g.n + 1 + 1))
    have hd1 := legalSubVal_dim (small_testable sm2) hlegX
    have hd2 := legalSubVal_dim (small_testable sm2) (legalFam_inf_sub hlegX hlegY)
    obtain ⟨u0, hu0⟩ := approx_sub hd1 hd2
    obtain ⟨w, hw⟩ := internalComp ⟨u0, rfl⟩ (hFinOfClamp_internal_B (g.n + 1))
    have hf_app : ∀ k : Hy ℕ, k ≤ g.n + 1 → G.EqMod (ieval w k) (f k).val := fun k hk => by
      rw [← congrFun hw k]
      have h1 := hu0 (hFinOfClamp (g.n + 1) k)
      dsimp only at h1 ⊢
      rwa [hFinOfClamp_val, min_eq_left hk] at h1
    have htel := hsum_hFin_step g.mn1 (f := f) hf_app
    rw [hf_eq] at htel
    have h1 : ∃ u, Approx (I := g.Row) (fun i => f (hval i + 1)) u := by
      obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal (g.n + 1)) (internalConst g.Row (B := fixed ℕ) 1)
      obtain ⟨u1, hu1⟩ := internalComp ⟨w, rfl⟩ ⟨us, rfl⟩
      exact ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact hf_app _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
    have h2 : ∃ u, Approx (I := g.Row) (fun i => f (hval i)) u := by
      obtain ⟨u2, hu2⟩ := internalComp ⟨w, rfl⟩ (hval_internal (g.n + 1))
      exact ⟨u2, fun i => by rw [← congrFun hu2 i]; exact hf_app _ (hFin_val_lt i).le⟩
    rw [hsum_sub g.smRow h1 h2] at htel
    have heq' : hsum (I := g.Row) (fun i => f (hval i)) = hsum (I := g.Row) (fun i => f (hval i + 1)) := by linarith only [htel]
    exact heq'
  exact le_of_eq (congrArg (g.ht * ·) (congrArg ErXtrClean.ravg (funext hrow_eq)))

/-! ## 4. Expected Loss Bounds (`Grade/Pay.lean`) -/

theorem flag_bend_trim (X Y Z : Flag V) :
    flagBend X Y (g.trim Z) ≤ flagBend X Y Z := by
  unfold flagBend
  rw [flag_pair_comm (flagMid X Y) (g.trim Z), flag_pair_comm X (g.trim Z), flag_pair_comm Y (g.trim Z),
    flag_pair_comm (flagMid X Y) Z, flag_pair_comm X Z, flag_pair_comm Y Z]
  -- Pointwise at each cut `t`, `flagFat X Y ((g.trim Z).cut t) ≤ flagFat X Y (Z.cut t)`!
  obtain ⟨Fr, xf, yf, _⟩ := flagFrame X Y
  let xm := codeMid xf yf
  have hfat_le (t : Hy ℝ) : flagFat X Y ((g.trim Z).cut t) ≤ flagFat X Y (Z.cut t) := by
    change flagFat X Y (((Z.cut t ⊔ (if t ≤ g.a then ⊤ else ⊥)) ⊓ (if t ≤ g.b then ⊤ else ⊥))) ≤ _
    by_cases htb : t ≤ g.b
    · rw [ite_eq_left htb, inf_top_eq]
      by_cases hta : t ≤ g.a
      · rw [ite_eq_left hta, sup_top_eq, flagFat_top]; exact flagFat_nonneg X Y _
      · rw [ite_eq_right hta, sup_bot_eq]
    · rw [ite_eq_right htb, inf_bot_eq, flagFat_bot]; exact flagFat_nonneg X Y _
  have hrep_lift (W : Flag V) :
      flagBend X Y W = Mesh.integral (fun t => flagFat X Y (W.cut t)) ∧
      ∃ (b0 : Hy ℝ) (u0 : Arr (fixed ℝ) (fixed ℝ)),
        Mesh.Supported (fun t => flagFat X Y (W.cut t)) b0 ∧
        Mesh.Represents b0 (fun t => flagFat X Y (W.cut t)) u0 := by
    obtain ⟨s, hs⟩ := W.support
    let b0 := max (max |grainLo s| |grainHi s|) 1
    have mlo : G.Mod |grainLo s| := mod_abs_B (s.mod (grainLo_mem s))
    have mhi : G.Mod |grainHi s| := mod_abs_B (s.mod (grainHi_mem s))
    have mb0 : G.Mod b0 := mod_max_B (mod_max_B mlo mhi) (mod_one G)
    have hnn0 : 0 ≤ b0 := le_trans (by norm_num) (le_max_right _ _)
    have hsupp_f (A : Flag V) : Mesh.Supported (fun t => flagMoment A (W.cut t) - flagMoment A (R12EngineLift.Flag.zeroCut V t)) b0 := by
      refine ⟨mb0, fun t ht => ?_⟩
      dsimp only
      rcases le_or_gt t (-b0) with hlo | hgt
      · have h0 : t ≤ 0 := hlo.trans (by linarith [le_max_right (max |grainLo s| |grainHi s|) (1 : Hy ℝ)])
        have htop : W.cut t = ⊤ := hs.full fun x hx =>
          hlo.trans ((neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))).trans ((neg_abs_le _).trans (grainLo_le hx)))
        rw [htop, R12EngineLift.Flag.zeroCut, ite_eq_left h0, sub_self]
      · have hhi : b0 < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
        have hn0 : ¬ t ≤ 0 := not_le.mpr (lt_of_le_of_lt (by linarith [le_max_right (max |grainLo s| |grainHi s|) (1 : Hy ℝ)]) hhi)
        have hbot : W.cut t = ⊥ := hs.empty fun x hx =>
          (le_grainHi hx).trans_lt ((le_abs_self _).trans_lt (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hhi))
        rw [hbot, R12EngineLift.Flag.zeroCut, ite_eq_right hn0, sub_self]
    obtain ⟨uM, huM⟩ := mesh_represents_of_legalSubVal (fun Q r => ErXtrClean.legal_iff.mp W.legal Q r) (legalSubVal_flagMoment (flagMid X Y)) mb0 hnn0
    obtain ⟨uX, huX⟩ := mesh_represents_of_legalSubVal (fun Q r => ErXtrClean.legal_iff.mp W.legal Q r) (legalSubVal_flagMoment X) mb0 hnn0
    obtain ⟨uY, huY⟩ := mesh_represents_of_legalSubVal (fun Q r => ErXtrClean.legal_iff.mp W.legal Q r) (legalSubVal_flagMoment Y) mb0 hnn0
    have hfat_z (t : Hy ℝ) : flagFat X Y (R12EngineLift.Flag.zeroCut V t) = 0 := by
      unfold R12EngineLift.Flag.zeroCut; split
      · exact flagFat_top X Y
      · exact flagFat_bot X Y
    have hsupp_fat : Mesh.Supported (fun t => flagFat X Y (W.cut t)) b0 := by
      have heq : (fun t => flagFat X Y (W.cut t)) = fun t => flagFat X Y (W.cut t) - flagFat X Y (R12EngineLift.Flag.zeroCut V t) :=
        funext fun t => by rw [hfat_z t, sub_zero]
      rw [heq]; refine ⟨mb0, fun t ht => ?_⟩
      dsimp only; unfold flagFat
      have h1 := (hsupp_f (flagMid X Y)).2 t ht
      have h2 := (hsupp_f X).2 t ht
      have h3 := (hsupp_f Y).2 t ht
      linarith
    obtain ⟨uFat, huFat⟩ := mesh_represents_of_legalSubVal (fun Q r => ErXtrClean.legal_iff.mp W.legal Q r) (Slices.legalSubVal_flagFat X Y) mb0 hnn0
    have huFat' : Mesh.Represents b0 (fun t => flagFat X Y (W.cut t)) uFat := fun i h1 h2 => by
      have h := huFat i h1 h2; dsimp only at h ⊢; rwa [hfat_z, sub_zero] at h
    refine ⟨?_, b0, uFat, hsupp_fat, huFat'⟩
    -- Express `flagBend X Y W` as `Mesh.integral (fun t => flagFat X Y (W.cut t))`:
    have heq_f : (fun t => flagFat X Y (W.cut t)) =
        fun t => (flagMoment (flagMid X Y) (W.cut t) - flagMoment (flagMid X Y) (R12EngineLift.Flag.zeroCut V t)) -
          (2 : G.R)⁻¹ * ((flagMoment X (W.cut t) - flagMoment X (R12EngineLift.Flag.zeroCut V t)) +
            (flagMoment Y (W.cut t) - flagMoment Y (R12EngineLift.Flag.zeroCut V t))) := funext fun t => by
      have hz := hfat_z t; unfold flagFat at hz ⊢; linarith only [hz]
    have hpair_m (A : Flag V) : R12EngineLift.Flag.pairCuts W.cut A.cut =
        Mesh.integral (fun t => flagMoment A (W.cut t) - flagMoment A (R12EngineLift.Flag.zeroCut V t)) := rfl
    rw [flagBend, flag_pair_comm (flagMid X Y) W, flag_pair_comm X W, flag_pair_comm Y W,
      hpair_m (flagMid X Y), hpair_m X, hpair_m Y, heq_f]
    have hadd_s : Mesh.Supported (fun t => (flagMoment X (W.cut t) - flagMoment X (R12EngineLift.Flag.zeroCut V t)) +
        (flagMoment Y (W.cut t) - flagMoment Y (R12EngineLift.Flag.zeroCut V t))) b0 :=
      ⟨mb0, fun t ht => by
        dsimp only
        have h1 : flagMoment X (W.cut t) - flagMoment X (R12EngineLift.Flag.zeroCut V t) = 0 := (hsupp_f X).2 t ht
        have h2 : flagMoment Y (W.cut t) - flagMoment Y (R12EngineLift.Flag.zeroCut V t) = 0 := (hsupp_f Y).2 t ht
        rw [h1, h2, zero_add]⟩
    obtain ⟨uXY, huXY⟩ : ∃ v, Mesh.Represents b0 (fun t => (flagMoment X (W.cut t) - flagMoment X (R12EngineLift.Flag.zeroCut V t)) +
        (flagMoment Y (W.cut t) - flagMoment Y (R12EngineLift.Flag.zeroCut V t))) v := by
      obtain ⟨v, hv⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a + b) ⟨uX, rfl⟩ ⟨uY, rfl⟩
      refine ⟨v, fun i h1 h2 => ?_⟩
      change G.Tiny (ieval v (Mesh.tick i) - _)
      rw [← congrFun hv (Mesh.tick i)]
      change G.Tiny ((ieval uX (Mesh.tick i) : Hy ℝ) + ieval uY (Mesh.tick i) -
        ((flagMoment X (W.cut (Mesh.tick i)) - flagMoment X (R12EngineLift.Flag.zeroCut V (Mesh.tick i))).val +
         (flagMoment Y (W.cut (Mesh.tick i)) - flagMoment Y (R12EngineLift.Flag.zeroCut V (Mesh.tick i))).val))
      rw [show (ieval uX (Mesh.tick i) : Hy ℝ) + ieval uY (Mesh.tick i) -
        ((flagMoment X (W.cut (Mesh.tick i)) - flagMoment X (R12EngineLift.Flag.zeroCut V (Mesh.tick i))).val +
         (flagMoment Y (W.cut (Mesh.tick i)) - flagMoment Y (R12EngineLift.Flag.zeroCut V (Mesh.tick i))).val) =
        (ieval uX (Mesh.tick i) - (flagMoment X (W.cut (Mesh.tick i)) - flagMoment X (R12EngineLift.Flag.zeroCut V (Mesh.tick i))).val) +
        (ieval uY (Mesh.tick i) - (flagMoment Y (W.cut (Mesh.tick i)) - flagMoment Y (R12EngineLift.Flag.zeroCut V (Mesh.tick i))).val) by ring]
      exact tiny_add (huX i h1 h2) (huY i h1 h2)
    have hmul_s : Mesh.Supported (fun t => (2 : G.R)⁻¹ * ((flagMoment X (W.cut t) - flagMoment X (R12EngineLift.Flag.zeroCut V t)) +
        (flagMoment Y (W.cut t) - flagMoment Y (R12EngineLift.Flag.zeroCut V t)))) b0 :=
      ⟨mb0, fun t ht => by
        dsimp only
        have h1 : (flagMoment X (W.cut t) - flagMoment X (R12EngineLift.Flag.zeroCut V t)) +
            (flagMoment Y (W.cut t) - flagMoment Y (R12EngineLift.Flag.zeroCut V t)) = 0 := hadd_s.2 t ht
        rw [h1, mul_zero]⟩
    obtain ⟨uHalf, huHalf⟩ : ∃ v, Mesh.Represents b0 (fun t => (2 : G.R)⁻¹ * ((flagMoment X (W.cut t) - flagMoment X (R12EngineLift.Flag.zeroCut V t)) +
        (flagMoment Y (W.cut t) - flagMoment Y (R12EngineLift.Flag.zeroCut V t)))) v := by
      obtain ⟨v, hv⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) (internalConst (fixed ℝ) (B := fixed ℝ) (2 : G.R)⁻¹.val) ⟨uXY, rfl⟩
      refine ⟨v, fun i h1 h2 => ?_⟩
      change G.Tiny (ieval v (Mesh.tick i) - _)
      rw [← congrFun hv (Mesh.tick i)]
      change G.Tiny ((2 : G.R)⁻¹.val * ieval uXY (Mesh.tick i) - (2 : G.R)⁻¹.val * _)
      rw [← mul_sub, mul_comm]
      exact tiny_mul_mod (huXY i h1 h2) (mod_mem (2 : G.R)⁻¹.property)
    rw [mesh_integral_sub (hsupp_f (flagMid X Y)) hmul_s huM huHalf,
      mesh_integral_mul_left (2 : G.R)⁻¹ hadd_s huXY,
      mesh_integral_add (hsupp_f X) (hsupp_f Y) huX huY]
    ring
  have h1 := hrep_lift (g.trim Z)
  have h2 := hrep_lift Z
  obtain ⟨b1, u1, hs1, hr1⟩ := h1.2
  obtain ⟨b2, u2, hs2, hr2⟩ := h2.2
  let b := max b1 b2
  have mb' : G.Mod b := mod_max_B hs1.1 hs2.1
  obtain ⟨v1, hv1⟩ := mesh_represents_of_supported (b := b) hs1 hr1
  obtain ⟨v2, hv2⟩ := mesh_represents_of_supported (b := b) hs2 hr2
  rw [flag_pair_comm (g.trim Z), flag_pair_comm (g.trim Z), flag_pair_comm (g.trim Z),
    flag_pair_comm Z, flag_pair_comm Z, flag_pair_comm Z]
  change flagBend X Y (g.trim Z) ≤ flagBend X Y Z
  rw [h1.1, h2.1]
  exact mesh_integral_le (mesh_supported_mono hs1 mb' (le_max_left _ _))
    (mesh_supported_mono hs2 mb' (le_max_right _ _)) hv1 hv2 hfat_le

def bill (X Y Z W : Flag V) : G.R :=
  X.quadGap Z Y W / 4 + g.err * (flagD1 X (flagZero V) + flagD1 Y (flagZero V))

theorem sum_fat (X Y Z W : Flag V) :
    g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i => flagFat X Y (g.part p Z i).lo)) ≤
      g.bill X Y Z W := by
  have ha := (abs_le.mp (g.moments (flagMid X Y) Z)).2
  have hb := (abs_le.mp (g.moments X Z)).1
  have hc := (abs_le.mp (g.moments Y Z)).1
  let Q (T : Flag V) : G.R := g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i => flagMoment T (g.part p Z i).lo))
  have hm_app (T : Flag V) : ∃ u : Arr (ProdObj g.Shift g.Row) (fixed ℝ),
      Approx (fun q => flagMoment T (g.part (left q) Z (right q)).lo) u :=
    legalSubVal_flagMoment T (testable_prod (small_testable g.smShift) (small_testable g.smRow)) (g.part_lo_legal Z)
  have hs_app (T : Flag V) : ∃ v, Approx (I := g.Shift) (fun p => hsum (I := g.Row) (fun i => flagMoment T (g.part p Z i).lo)) v := by
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => flagMoment T (g.part (left q) Z (right q)).lo) (hm_app T)
    refine ⟨v, fun p => ?_⟩; have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i => flagMoment T (g.part (left (zip p i)) Z (right (zip p i))).lo) = (fun i => flagMoment T (g.part p Z i).lo) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  have hQeq : g.ht * ErXtrClean.ravg (fun p => hsum (I := g.Row) (fun i => flagFat X Y (g.part p Z i).lo)) =
      Q (flagMid X Y) - (Q X + Q Y) / 2 := by
    dsimp only [Q]
    rw [← mul_add, mul_div_assoc, ← mul_sub,
      ← ravg_add (hs_app X) (hs_app Y), ← ravg_div 2 (approx_add (hs_app X) (hs_app Y)),
      ← ravg_sub (hs_app (flagMid X Y)) (approx_div 2 (approx_add (hs_app X) (hs_app Y)))]
    congr 1; congr 1; funext p
    rw [← hsum_add g.smRow (approx_slice_left (f := fun p i => flagMoment X (g.part p Z i).lo) (hm_app X) p)
        (approx_slice_left (f := fun p i => flagMoment Y (g.part p Z i).lo) (hm_app Y) p),
      ← hsum_div g.smRow 2 (approx_add (approx_slice_left (f := fun p i => flagMoment X (g.part p Z i).lo) (hm_app X) p)
        (approx_slice_left (f := fun p i => flagMoment Y (g.part p Z i).lo) (hm_app Y) p)),
      ← hsum_sub g.smRow (approx_slice_left (f := fun p i => flagMoment (flagMid X Y) (g.part p Z i).lo) (hm_app (flagMid X Y)) p)
        (approx_div 2 (approx_add (approx_slice_left (f := fun p i => flagMoment X (g.part p Z i).lo) (hm_app X) p)
          (approx_slice_left (f := fun p i => flagMoment Y (g.part p Z i).lo) (hm_app Y) p)))]
    rfl
  rw [flagTr_mid] at ha
  have h1 := g.flag_bend_trim X Y Z
  have h2 := flag_bend_le X Y Z W
  unfold flagBend at h1 h2
  rw [hQeq]; unfold bill Q
  linarith only [ha, hb, hc, h1, h2, mul_le_mul_of_nonneg_left (flag_d1_mid_le X Y) g.err_nn]

private theorem charge_close {W : C.Obj} (U T : Flag W) (c : Hy ℝ) (m : G.Mod c)
    (h : T.Within (c - g.h) (c + g.h)) (r : G.R) :
    U.excess (flagConst W c m) (r + g.ht) ≤ U.excess T r := by
  obtain ⟨Fr, xu, xt, _⟩ := flagFrame U T
  let cc := Frame.Code.const Fr c m
  have hbound (idx : Fr.index) (hpos : 0 < Fr.mass idx) : c - g.h ≤ xt.val idx ∧ xt.val idx ≤ c + g.h := by
    constructor
    · by_contra hlt; push Not at hlt
      have htop : T.cut (c - g.h) = ⊤ := h.low le_rfl
      have hle : T.cut (c - g.h) ≤ Fr.high idx := xt.high hlt
      rw [htop] at hle; linarith [Fr.cross_zero (le_top.trans hle)]
    · by_contra hlt; push Not at hlt
      have hbot : T.cut (xt.val idx) = ⊥ := h.high hlt
      have hle : Fr.low idx ≤ T.cut (xt.val idx) := xt.low idx
      rw [hbot] at hle; linarith [Fr.cross_zero (hle.trans bot_le)]
  unfold R12EngineLift.Flag.excess
  rw [flagTail_sq_code xu cc (-(r + g.ht)), flagTail_sq_code cc xu (-(r + g.ht)),
    flagTail_sq_code xu xt (-r), flagTail_sq_code xt xu (-r)]
  have htail_le (a b : Fr.index → G.R) (ha : ∃ u, Approx (I := Fr.index) (fun i => a i * Fr.mass i) u)
      (hb : ∃ u, Approx (I := Fr.index) (fun i => b i * Fr.mass i) u)
      (hle : ∀ i, 0 < Fr.mass i → a i ≤ b i) :
      hsum (I := Fr.index) (fun i => a i * Fr.mass i) ≤ hsum (I := Fr.index) (fun i => b i * Fr.mass i) :=
    hsum_le Fr.small ha hb fun i => by
      rcases (Fr.mass_nonneg i).eq_or_lt with hm0 | hmp
      · rw [← hm0, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hle i hmp) hmp.le
  refine add_le_add ?_ ?_
  · refine htail_le _ _ (by
      let hsh := codeSup (X := flagShift U (-(r + g.ht)).val (mod_mem (-(r + g.ht)).property))
        (Y := flagConst W c m) (xu.shift (-(r + g.ht)).val (mod_mem (-(r + g.ht)).property)) cc
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx hsh hsh) (frame_code_pair_approx cc cc))
        (approx_mul 2 (frame_code_pair_approx hsh cc))
      exact ⟨u, fun i => by
        have h1 : hsh.res i - cc.res i = max (xu.res i + -(r + g.ht) - cc.res i) 0 := by
          change res G (max (xu.val i + (-(r + g.ht)).val) c) - res G c = max (res G (xu.val i) + -(r + g.ht) - res G c) 0
          have ha' : res G (xu.val i + (-(r + g.ht)).val) = res G (xu.val i) + -(r + g.ht) :=
            (res_add_of_mod (xu.mod i) (mod_mem (-(r + g.ht)).property)).trans (congrArg (res G (xu.val i) + ·) (res_val (-(r + g.ht))))
          rcases le_total (xu.val i + (-(r + g.ht)).val) c with hle | hle
          · rw [max_eq_right hle, sub_self, max_eq_right]
            have h2 := res_mono (mod_add (xu.mod i) (mod_mem (-(r + g.ht)).property)) m hle
            change res G (xu.val i + (-(r + g.ht)).val) ≤ res G c at h2; rw [ha'] at h2; linarith
          · rw [max_eq_left hle, ha', max_eq_left]
            have h2 := res_mono m (mod_add (xu.mod i) (mod_mem (-(r + g.ht)).property)) hle
            change res G c ≤ res G (xu.val i + (-(r + g.ht)).val) at h2; rw [ha'] at h2; linarith
        have heq : max (xu.res i + -(r + g.ht) - cc.res i) 0 ^ 2 * Fr.mass i =
            hsh.res i * hsh.res i * Fr.mass i + cc.res i * cc.res i * Fr.mass i - 2 * (hsh.res i * cc.res i * Fr.mass i) := by rw [← h1]; ring
        dsimp only; rw [heq]; exact hu i⟩) (by
      let hsh := codeSup (X := flagShift U (-r).val (mod_mem (-r).property)) (Y := T)
        (xu.shift (-r).val (mod_mem (-r).property)) xt
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx hsh hsh) (frame_code_pair_approx xt xt))
        (approx_mul 2 (frame_code_pair_approx hsh xt))
      exact ⟨u, fun i => by
        have h1 : hsh.res i - xt.res i = max (xu.res i + -r - xt.res i) 0 := by
          change res G (max (xu.val i + (-r).val) (xt.val i)) - res G (xt.val i) = max (res G (xu.val i) + -r - res G (xt.val i)) 0
          have ha' : res G (xu.val i + (-r).val) = res G (xu.val i) + -r :=
            (res_add_of_mod (xu.mod i) (mod_mem (-r).property)).trans (congrArg (res G (xu.val i) + ·) (res_val (-r)))
          rcases le_total (xu.val i + (-r).val) (xt.val i) with hle | hle
          · rw [max_eq_right hle, sub_self, max_eq_right]
            have h2 := res_mono (mod_add (xu.mod i) (mod_mem (-r).property)) (xt.mod i) hle
            change res G (xu.val i + (-r).val) ≤ res G (xt.val i) at h2; rw [ha'] at h2; linarith
          · rw [max_eq_left hle, ha', max_eq_left]
            have h2 := res_mono (xt.mod i) (mod_add (xu.mod i) (mod_mem (-r).property)) hle
            change res G (xt.val i) ≤ res G (xu.val i + (-r).val) at h2; rw [ha'] at h2; linarith
        have heq : max (xu.res i + -r - xt.res i) 0 ^ 2 * Fr.mass i =
            hsh.res i * hsh.res i * Fr.mass i + xt.res i * xt.res i * Fr.mass i - 2 * (hsh.res i * xt.res i * Fr.mass i) := by rw [← h1]; ring
        dsimp only; rw [heq]; exact hu i⟩) fun i hmp => ?_
    have hb := hbound i hmp
    have hhi : xt.res i ≤ cc.res i + g.ht := by
      have := res_mono (xt.mod i) (mod_add m g.mh) hb.2
      rwa [res_add_of_mod m g.mh] at this
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith only [hhi]) le_rfl) 2
  · refine htail_le _ _ (by
      let hsh := codeSup (X := flagShift (flagConst W c m) (-(r + g.ht)).val (mod_mem (-(r + g.ht)).property))
        (Y := U) (cc.shift (-(r + g.ht)).val (mod_mem (-(r + g.ht)).property)) xu
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx hsh hsh) (frame_code_pair_approx xu xu))
        (approx_mul 2 (frame_code_pair_approx hsh xu))
      exact ⟨u, fun i => by
        have h1 : hsh.res i - xu.res i = max (cc.res i + -(r + g.ht) - xu.res i) 0 := by
          change res G (max (c + (-(r + g.ht)).val) (xu.val i)) - res G (xu.val i) = max (res G c + -(r + g.ht) - res G (xu.val i)) 0
          have ha' : res G (c + (-(r + g.ht)).val) = res G c + -(r + g.ht) :=
            (res_add_of_mod m (mod_mem (-(r + g.ht)).property)).trans (congrArg (res G c + ·) (res_val (-(r + g.ht))))
          rcases le_total (c + (-(r + g.ht)).val) (xu.val i) with hle | hle
          · rw [max_eq_right hle, sub_self, max_eq_right]
            have h2 := res_mono (mod_add m (mod_mem (-(r + g.ht)).property)) (xu.mod i) hle
            change res G (c + (-(r + g.ht)).val) ≤ res G (xu.val i) at h2; rw [ha'] at h2; linarith
          · rw [max_eq_left hle, ha', max_eq_left]
            have h2 := res_mono (xu.mod i) (mod_add m (mod_mem (-(r + g.ht)).property)) hle
            change res G (xu.val i) ≤ res G (c + (-(r + g.ht)).val) at h2; rw [ha'] at h2; linarith
        have heq : max (cc.res i + -(r + g.ht) - xu.res i) 0 ^ 2 * Fr.mass i =
            hsh.res i * hsh.res i * Fr.mass i + xu.res i * xu.res i * Fr.mass i - 2 * (hsh.res i * xu.res i * Fr.mass i) := by rw [← h1]; ring
        dsimp only; rw [heq]; exact hu i⟩) (by
      let hsh := codeSup (X := flagShift T (-r).val (mod_mem (-r).property)) (Y := U)
        (xt.shift (-r).val (mod_mem (-r).property)) xu
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx hsh hsh) (frame_code_pair_approx xu xu))
        (approx_mul 2 (frame_code_pair_approx hsh xu))
      exact ⟨u, fun i => by
        have h1 : hsh.res i - xu.res i = max (xt.res i + -r - xu.res i) 0 := by
          change res G (max (xt.val i + (-r).val) (xu.val i)) - res G (xu.val i) = max (res G (xt.val i) + -r - res G (xu.val i)) 0
          have ha' : res G (xt.val i + (-r).val) = res G (xt.val i) + -r :=
            (res_add_of_mod (xt.mod i) (mod_mem (-r).property)).trans (congrArg (res G (xt.val i) + ·) (res_val (-r)))
          rcases le_total (xt.val i + (-r).val) (xu.val i) with hle | hle
          · rw [max_eq_right hle, sub_self, max_eq_right]
            have h2 := res_mono (mod_add (xt.mod i) (mod_mem (-r).property)) (xu.mod i) hle
            change res G (xt.val i + (-r).val) ≤ res G (xu.val i) at h2; rw [ha'] at h2; linarith
          · rw [max_eq_left hle, ha', max_eq_left]
            have h2 := res_mono (xu.mod i) (mod_add (xt.mod i) (mod_mem (-r).property)) hle
            change res G (xu.val i) ≤ res G (xt.val i + (-r).val) at h2; rw [ha'] at h2; linarith
        have heq : max (xt.res i + -r - xu.res i) 0 ^ 2 * Fr.mass i =
            hsh.res i * hsh.res i * Fr.mass i + xu.res i * xu.res i * Fr.mass i - 2 * (hsh.res i * xu.res i * Fr.mass i) := by rw [← h1]; ring
        dsimp only; rw [heq]; exact hu i⟩) fun i hmp => ?_
    have hb := hbound i hmp
    have hlo : cc.res i - g.ht ≤ xt.res i := by
      have := res_mono (mod_sub m g.mh) (xt.mod i) hb.1
      rwa [res_sub_of_mod m g.mh] at this
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith only [hlo]) le_rfl) 2

theorem excess_center_and_approx (X Z : Flag V) (p : g.Shift) (r : G.R) :
    (∃ u, Approx (I := g.Row) (fun i => sectorCharge (g.part p Z i) X (g.center (hval i)) (g.center_mod (hval i)) (r + g.ht)) u) ∧
    hsum (I := g.Row) (fun i => sectorCharge (g.part p Z i) X (g.center (hval i)) (g.center_mod (hval i)) (r + g.ht)) ≤
      X.excess (g.trim Z) r := by
  have hle_i (i : g.Row) :
      sectorCharge (g.part p Z i) X (g.center (hval i)) (g.center_mod (hval i)) (r + g.ht) ≤
        (sectorSee (g.part p Z i) X).excess (sectorSee (g.part p Z i) (g.trim Z)) r := by
    unfold sectorCharge
    refine g.charge_close (sectorSee (g.part p Z i) X) (sectorSee (g.part p Z i) (g.trim Z))
      (g.center (hval i)) (g.center_mod (hval i)) ?_ r
    rw [trim, sectorSee_clamp]; exact g.within p Z i
  -- Approximate `sectorCharge (g.part p Z i) X (g.center (hval i)) ...` via `Slices.approx_slice_excess` + `flag_tail_eq`!
  -- Notice `sectorCharge` has `X.shift (-r-ht)` and `const (center i)` whose cuts are legal over `g.Row × T`!
  have happ : ∃ u, Approx (I := g.Row) (fun i => sectorCharge (g.part p Z i) X (g.center (hval i)) (g.center_mod (hval i)) (r + g.ht)) u := by
    obtain ⟨s, hs⟩ := X.support
    have hb_ex : ∃ b0 : Hy ℝ, G.Mod b0 ∧ 0 ≤ b0 ∧
        |grainLo s| ≤ b0 ∧ |grainHi s| ≤ b0 ∧ |g.a| ≤ b0 ∧ |g.b| ≤ b0 ∧ |r.val| + |g.ht.val| + 1 ≤ b0 := by
      let b0 := max (max (max |grainLo s| |grainHi s|) (max |g.a| |g.b|)) (|r.val| + |g.ht.val| + 1)
      have m1 := mod_max_B (mod_abs_B (s.mod (grainLo_mem s))) (mod_abs_B (s.mod (grainHi_mem s)))
      have m2 := mod_max_B (mod_abs_B g.ma) (mod_abs_B g.mb)
      have m3 : G.Mod (|r.val| + |g.ht.val| + 1) :=
        mod_add (mod_add (mod_abs_B (mod_mem r.property)) (mod_abs_B (mod_mem g.ht.property))) (mod_one G)
      exact ⟨b0, mod_max_B (mod_max_B m1 m2) m3, le_trans (by positivity) (le_max_right _ _),
        (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
        le_max_right _ _⟩
    obtain ⟨b0, mb0, hnn0, hlo_b0, hhi_b0, ha_b0, hb_b0, hr_b0⟩ := hb_ex
    let b := b0 + b0
    have mb : G.Mod b := mod_add mb0 mb0
    have hnn : 0 ≤ b := add_nonneg hnn0 hnn0
    let atick : Hy ℤ := hyMap (fun x : ℝ => ⌊x⌋) (-b / Mesh.mesh)
    let btick : Hy ℤ := hyMap (fun x : ℝ => ⌊x⌋) (b / Mesh.mesh)
    let T : Obj.{0} := ZSeg atick btick
    have tT : Testable T := testable_zseg_ticks mb hnn
    have htick_int : IsInternal (A := T) (B := fixed ℝ) (fun t : T => Mesh.tick (ZSeg.val t)) :=
      GradeOps.zseg_tick_internal_G atick btick
    let J1 := ProdObj g.Row T
    have tJ1 : Testable J1 := testable_prod (small_testable g.smRow) tT
    let J2 := ProdObj J1 T
    have tJ2 : Testable J2 := testable_prod tJ1 tT
    have hc_le (i : g.Row) : |g.center (hval i)| ≤ b0 := by
      unfold center
      have hge : g.a ≤ g.a + hnatToReal (min (hval i) g.n) * g.h := by linarith [mul_nonneg (real_nat_nn (min (hval i) g.n)) g.nn]
      have hle : g.a + hnatToReal (min (hval i) g.n) * g.h ≤ g.b := by
        unfold Bins.b
        have hm : hnatToReal (min (hval i) g.n) ≤ hnatToReal g.n := by
          obtain ⟨st, fi, fn, hfi, hfn⟩ := hy_pair_germ (hval i) g.n
          rw [← hfi, ← hfn]
          change hyPred₂ (· ≤ ·) (hyMap (fun m : ℕ => (m : ℝ)) (hyMap₂ min _ _)) (hyMap (fun m : ℕ => (m : ℝ)) _)
          rw [hyMap₂_germ min, hyMap_germ, hyMap_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by exact_mod_cast min_le_right _ _)
        linarith [mul_le_mul_of_nonneg_right hm g.nn]
      exact abs_le.mpr ⟨by linarith [neg_abs_le g.a, ha_b0], by linarith [le_abs_self g.b, hb_b0]⟩
    let rr : Hy ℝ := (-(r + g.ht)).val
    have hrr_le : |rr| ≤ b0 := by
      have h1 : |rr| ≤ |r.val| + |g.ht.val| := by
        change |-(r.val + g.ht.val)| ≤ _; rw [abs_neg]; exact abs_add_le _ _
      linarith
    have hb0_ge1 : (1 : Hy ℝ) ≤ b0 := by linarith [abs_nonneg r.val, abs_nonneg g.ht.val]
    let Xsh := flagShift X rr (mod_mem (-(r + g.ht)).property)
    have hX_cut (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : X.cut t = R12EngineLift.Flag.zeroCut V t := by
      rcases le_or_gt t (-b) with hlo | hgt
      · have h0 : t ≤ 0 := by linarith
        rw [R12EngineLift.Flag.zeroCut, ite_eq_left h0]
        exact hs.full fun x hx => by linarith [neg_abs_le (grainLo s), grainLo_le hx]
      · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
        have hn0 : ¬ t ≤ 0 := not_le.mpr (by linarith)
        rw [R12EngineLift.Flag.zeroCut, ite_eq_right hn0]
        exact hs.empty fun x hx => by linarith [le_abs_self (grainHi s), le_grainHi hx]
    have hXsh_cut (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : Xsh.cut t = R12EngineLift.Flag.zeroCut V t := by
      change X.cut (t - rr) = _
      rcases le_or_gt t (-b) with hlo | hgt
      · have h0 : t ≤ 0 := by linarith
        rw [R12EngineLift.Flag.zeroCut, ite_eq_left h0]
        exact hs.full fun x hx => by linarith [neg_abs_le (grainLo s), (abs_le.mp hrr_le).1, grainLo_le hx]
      · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
        have hn0 : ¬ t ≤ 0 := not_le.mpr (by linarith)
        rw [R12EngineLift.Flag.zeroCut, ite_eq_right hn0]
        exact hs.empty fun x hx => by linarith [le_abs_self (grainHi s), (abs_le.mp hrr_le).2, le_grainHi hx]
    have hC_cut (c0 : Hy ℝ) (hc0 : |c0| ≤ b0) (m0 : G.Mod c0) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) :
        (flagConst V c0 m0).cut t = R12EngineLift.Flag.zeroCut V t := by
      unfold flagConst R12EngineLift.Flag.zeroCut; dsimp only
      rcases le_or_gt t (-b) with hlo | hgt
      · have h0 : t ≤ 0 := by linarith
        have h1 : t ≤ c0 := by linarith [(abs_le.mp hc0).1]
        rw [ite_eq_left h1, ite_eq_left h0]
      · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
        have hn0 : ¬ t ≤ 0 := not_le.mpr (by linarith)
        have hn1 : ¬ t ≤ c0 := not_le.mpr (by linarith [(abs_le.mp hc0).2])
        rw [ite_eq_right hn1, ite_eq_right hn0]
    have hCsh_cut (i : g.Row) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) :
        (flagConst V (g.center (hval i) + rr) (mod_add (g.center_mod (hval i)) (mod_mem (-(r + g.ht)).property))).cut t = R12EngineLift.Flag.zeroCut V t := by
      unfold flagConst R12EngineLift.Flag.zeroCut; dsimp only
      rcases le_or_gt t (-b) with hlo | hgt
      · have h0 : t ≤ 0 := by linarith
        have h1 : t ≤ g.center (hval i) + rr := by linarith [(abs_le.mp (hc_le i)).1, (abs_le.mp hrr_le).1]
        rw [ite_eq_left h1, ite_eq_left h0]
      · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
        have hn0 : ¬ t ≤ 0 := not_le.mpr (by linarith)
        have hn1 : ¬ t ≤ g.center (hval i) + rr := not_le.mpr (by linarith [(abs_le.mp (hc_le i)).2, (abs_le.mp hrr_le).2])
        rw [ite_eq_right hn1, ite_eq_right hn0]
    -- Use the exact same `hPairApp` pattern as `Slices.excess_and_approx` for `sectorCharge`!
    let Ci (i : g.Row) : Flag (g.part p Z i).obj := flagConst (g.part p Z i).obj (g.center (hval i)) (g.center_mod (hval i))
    let Xi (i : g.Row) : Flag (g.part p Z i).obj := sectorSee (g.part p Z i) X
    let U1 (i : g.Row) : Flag (g.part p Z i).obj := flagSup (sectorSee (g.part p Z i) Xsh) (Ci i)
    let U2 (i : g.Row) : Flag (g.part p Z i).obj := flagSup (flagShift (Ci i) rr (mod_mem (-(r + g.ht)).property)) (Xi i)
    have hidx2 : IsInternal (A := J2) (B := g.Row) (fun q => left (left q)) := internalComp in_left in_left
    have ht2 : IsInternal (A := J2) (B := T) (fun q => right (left q)) := internalComp in_right in_left
    have hu2 : IsInternal (A := J2) (B := T) (fun q => right q) := in_right
    have hFL (Y : Flag V) {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
        LegalFam (fun q : J2 => (Y.cut (Mesh.tick (ZSeg.val (f q)))).zone) := fun Q u => by
      obtain ⟨w, hw⟩ := internalComp htick_int (internalComp hf ⟨u, rfl⟩)
      have heq : (fun q => Law.code (Y.cut (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
          fun q => Law.code (Y.cut (ieval w q)).zone :=
        funext fun q => congrArg Law.code (congrArg Sub.zone (congrArg Y.cut (congrFun hw q)))
      rw [heq]; exact ErXtrClean.legal_iff.mp Y.legal Q w
    have hDown {A : J2 → V.Sub} (hA : LegalFam (fun q => (A q).zone)) :
        LegalFam (fun q => (SectorOps.down (g.part p Z (left (left q))) (A q)).zone) := by
      have hhi := g.post_legal_param Z (internalConst J2 p) (internalComp (hval_internal (g.n + 1)) hidx2)
      have hlo := g.post_legal_param Z (internalConst J2 p)
        (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
          (internalComp (hval_internal (g.n + 1)) hidx2) (internalConst J2 (B := fixed ℕ) 1))
      intro Q u
      have hW : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
      have hp1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hW hW (hA Q u) (hhi Q u)
      have hc1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) hW hp1 ((κ.allArr _ _).legal_all _ Q)
      have hinf := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) hW hc1 ((κ.allArr _ _).legal_all _ Q)
      have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hW hW hinf (hlo Q u)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) hW hp2 ((κ.allArr _ _).legal_all _ Q)
    have hLegC {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) (sh : Hy ℝ) :
        LegalFam (fun q : J2 => (if Mesh.tick (ZSeg.val (f q)) ≤ g.center (hval (left (left q))) + sh then (⊤ : V.Sub) else ⊥).zone) := by
      have ht_int := internalComp htick_int hf
      have hc_int := internalComp g.center_internal (internalComp (hval_internal (g.n + 1)) hidx2)
      have hcs_int := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) hc_int (internalConst J2 (B := fixed ℝ) sh)
      exact legalFam_ite_sub (internal_real_le ht_int hcs_int) (legalFam_const_sub ⊤) (legalFam_const_sub ⊥)
    have hLegCi {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
        LegalFam (fun q : J2 => ((Ci (left (left q))).cut (Mesh.tick (ZSeg.val (f q)))).zone) := by
      have h := hDown (hLegC hf 0)
      intro Q u
      have heq : (fun q => Law.code ((Ci (left (left (ieval u q)))).cut (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
          fun q => Law.code (SectorOps.down (g.part p Z (left (left (ieval u q))))
            (if Mesh.tick (ZSeg.val (f (ieval u q))) ≤ g.center (hval (left (left (ieval u q)))) + 0 then (⊤ : V.Sub) else ⊥)).zone :=
        funext fun q => congrArg Law.code (congrArg Sub.zone (by
          change (if Mesh.tick (ZSeg.val (f (ieval u q))) ≤ g.center (hval (left (left (ieval u q)))) then (⊤ : (g.part p Z _).obj.Sub) else ⊥) = _
          rw [add_zero]
          by_cases hk : Mesh.tick (ZSeg.val (f (ieval u q))) ≤ g.center (hval (left (left (ieval u q))))
          · rw [ite_eq_left hk, ite_eq_left hk]
            apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part p Z _).le]; rfl
          · rw [ite_eq_right hk, ite_eq_right hk]
            apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl))
      rw [heq]; exact h Q u
    have hLegCsh {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
        LegalFam (fun q : J2 => ((flagShift (Ci (left (left q))) rr (mod_mem (-(r + g.ht)).property)).cut (Mesh.tick (ZSeg.val (f q)))).zone) := by
      have h := hDown (hLegC hf rr)
      intro Q u
      have heq : (fun q => Law.code ((flagShift (Ci (left (left (ieval u q)))) rr (mod_mem (-(r + g.ht)).property)).cut (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
          fun q => Law.code (SectorOps.down (g.part p Z (left (left (ieval u q))))
            (if Mesh.tick (ZSeg.val (f (ieval u q))) ≤ g.center (hval (left (left (ieval u q)))) + rr then (⊤ : V.Sub) else ⊥)).zone :=
        funext fun q => congrArg Law.code (congrArg Sub.zone (by
          change (if Mesh.tick (ZSeg.val (f (ieval u q))) - rr ≤ g.center (hval (left (left (ieval u q)))) then (⊤ : (g.part p Z _).obj.Sub) else ⊥) = _
          have hiff : Mesh.tick (ZSeg.val (f (ieval u q))) - rr ≤ g.center (hval (left (left (ieval u q)))) ↔
              Mesh.tick (ZSeg.val (f (ieval u q))) ≤ g.center (hval (left (left (ieval u q)))) + rr := sub_le_iff_le_add
          by_cases hk : Mesh.tick (ZSeg.val (f (ieval u q))) ≤ g.center (hval (left (left (ieval u q)))) + rr
          · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
            apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part p Z _).le]; rfl
          · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk]
            apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl))
      rw [heq]; exact h Q u
    have hLegSup {S1 S2 : (q : J2) → (g.part p Z (left (left q))).obj.Sub}
        (l1 : LegalFam (fun q => (S1 q).zone)) (l2 : LegalFam (fun q => (S2 q).zone)) :
        LegalFam (fun q => (S1 q ⊔ S2 q).zone) := fun Q u => by
      have hW : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hW hW (l1 Q u) (l2 Q u)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) hW hp ((κ.allArr _ _).legal_all _ Q)
    have hLegZ {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
        LegalFam (fun q : J2 => (R12EngineLift.Flag.zeroCut (g.part p Z (left (left q))).obj (Mesh.tick (ZSeg.val (f q)))).zone) := by
      have h := hDown (hFL (flagZero V) hf)
      intro Q u
      have heq : (fun q => Law.code (R12EngineLift.Flag.zeroCut (g.part p Z (left (left (ieval u q)))).obj (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
          fun q => Law.code (SectorOps.down (g.part p Z (left (left (ieval u q)))) ((flagZero V).cut (Mesh.tick (ZSeg.val (f (ieval u q)))))).zone :=
        funext fun q => congrArg Law.code (congrArg Sub.zone (by
          change R12EngineLift.Flag.zeroCut _ _ = SectorOps.down _ (R12EngineLift.Flag.zeroCut V _)
          unfold R12EngineLift.Flag.zeroCut; split
          · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part p Z _).le]; rfl
          · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl))
      rw [heq]; exact h Q u
    have hLo : LegalFam (fun q : J2 => (g.part p Z (left (left q))).lo.zone) :=
      g.post_legal_param Z (internalConst J2 p)
        (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
          (internalComp (hval_internal (g.n + 1)) hidx2) (internalConst J2 (B := fixed ℕ) 1))
    have hInfApp {S1 S2 : (q : J2) → (g.part p Z (left (left q))).obj.Sub}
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
        have heq : (fun q => Law.code (S1 q ⊓ S2 q).zone) = fun q => Law.code (S1 (ieval (iid J2) q) ⊓ S2 (ieval (iid J2) q)).zone :=
          funext fun q => by rw [idEval J2 q]
        rw [heq]; exact hInf P (iid J2)
      have hLo_p : C.zoneSpace.plot (I := P) (fun q => Law.code (g.part p Z (left (left q))).lo.zone) := by
        have h := hLo P (iid J2); convert h using 1; funext q; rw [idEval J2 q]
      exact approx_sub (C.legal_length (P := P) _ _ hW hInf_p) (C.legal_length (P := P) _ _ hW hLo_p)
    have hPairApp (F1 F2 : (i : g.Row) → Flag (g.part p Z i).obj)
        (h1eq : ∀ i t, ¬ (-b < t ∧ t ≤ b) → (F1 i).cut t = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t)
        (h2eq : ∀ i t, ¬ (-b < t ∧ t ≤ b) → (F2 i).cut t = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t)
        (l1 : LegalFam (fun q : J2 => ((F1 (left (left q))).cut (Mesh.tick (ZSeg.val (right (left q))))).zone))
        (l2 : LegalFam (fun q : J2 => ((F2 (left (left q))).cut (Mesh.tick (ZSeg.val (right q)))).zone)) :
        ∃ w, Approx (I := g.Row) (fun i => R12EngineLift.Flag.pairCuts (F1 i).cut (F2 i).cut) w := by
      let G2 (i : g.Row) (t u : Hy ℝ) : G.R :=
        (((F1 i).cut t ⊓ (F2 i).cut u).dim - ((F1 i).cut t ⊓ R12EngineLift.Flag.zeroCut (g.part p Z i).obj u).dim) -
        ((R12EngineLift.Flag.zeroCut (g.part p Z i).obj t ⊓ (F2 i).cut u).dim -
         (R12EngineLift.Flag.zeroCut (g.part p Z i).obj t ⊓ R12EngineLift.Flag.zeroCut (g.part p Z i).obj u).dim)
      have hsu (i : g.Row) (t : Hy ℝ) : Mesh.Supported (fun u => G2 i t u) b :=
        ⟨mb, fun u hu => by dsimp only [G2]; rw [h2eq i u hu, sub_self, sub_self, sub_zero]⟩
      have hst (i : g.Row) : Mesh.Supported (fun t => Mesh.integral (fun u => G2 i t u)) b :=
        ⟨mb, fun t ht => by
          dsimp only
          have h0 : (fun u => G2 i t u) = fun _ => 0 := funext fun u => by dsimp only [G2]; rw [h1eq i t ht, sub_self]
          rw [h0, mesh_integral_zero G]⟩
      have ha := approx_sub (approx_sub (hInfApp l1 l2) (hInfApp l1 (hLegZ hu2)))
        (approx_sub (hInfApp (hLegZ ht2) l2) (hInfApp (hLegZ ht2) (hLegZ hu2)))
      obtain ⟨u_in, hu_in⟩ := GradeOps.mesh_lift_param (f := fun q u => G2 (left q) (Mesh.tick (ZSeg.val (right q))) u) tJ1 mb hnn ha
      obtain ⟨w_in, hw_in⟩ := GradeOps.mesh_param_approx (I := J1) (f := fun q u => G2 (left q) (Mesh.tick (ZSeg.val (right q))) u)
        (fun q => hsu (left q) (Mesh.tick (ZSeg.val (right q)))) u_in hu_in
      obtain ⟨u_out, hu_out⟩ := GradeOps.mesh_lift_param (f := fun i t => Mesh.integral (fun u => G2 i t u)) (small_testable g.smRow) mb hnn ⟨w_in, hw_in⟩
      obtain ⟨w, hw⟩ := GradeOps.mesh_param_approx (I := g.Row) (f := fun i t => Mesh.integral (fun u => G2 i t u)) hst u_out hu_out
      exact ⟨w, fun i => by
        dsimp only
        have heq : R12EngineLift.Flag.pairCuts (F1 i).cut (F2 i).cut = Mesh.integral (fun t => Mesh.integral (fun u => G2 i t u)) := by
          unfold R12EngineLift.Flag.pairCuts R12EngineLift.Flag.liftCuts
          exact congrArg Mesh.integral (funext fun t => GradeOps.Slices.pair_integrand_eq (g.part p Z i).obj (F1 i) (F2 i) t)
        rw [heq]; exact hw i⟩
    have hCi_eq (i : g.Row) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : (Ci i).cut t = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t := by
      have h := hC_cut (g.center (hval i)) (hc_le i) (g.center_mod (hval i)) t ht
      have hs' := congrArg (SectorOps.down (g.part p Z i)) h
      have hsec : SectorOps.down (g.part p Z i) ((flagConst V (g.center (hval i)) (g.center_mod (hval i))).cut t) = (Ci i).cut t := by
        rw [← sectorSee_cut, sectorSee_const]
      have hz' : SectorOps.down (g.part p Z i) (R12EngineLift.Flag.zeroCut V t) = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t := by
        unfold R12EngineLift.Flag.zeroCut; split
        · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part p Z _).le]; rfl
        · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl
      rw [← hsec, ← hz']; exact hs'
    have hXi_eq (i : g.Row) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : (Xi i).cut t = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t := by
      change SectorOps.down (g.part p Z i) (X.cut t) = _
      rw [hX_cut t ht]
      unfold R12EngineLift.Flag.zeroCut; split
      · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part p Z _).le]; rfl
      · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl
    have hU1_eq (i : g.Row) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : (U1 i).cut t = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t := by
      change SectorOps.down (g.part p Z i) (Xsh.cut t) ⊔ (Ci i).cut t = _
      rw [hXsh_cut t ht, hCi_eq i t ht]
      have hz' : SectorOps.down (g.part p Z i) (R12EngineLift.Flag.zeroCut V t) = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t := by
        unfold R12EngineLift.Flag.zeroCut; split
        · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part p Z _).le]; rfl
        · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl
      rw [hz', sup_idem]
    have hU2_eq (i : g.Row) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) : (U2 i).cut t = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t := by
      change (flagShift (Ci i) rr (mod_mem (-(r + g.ht)).property)).cut t ⊔ (Xi i).cut t = _
      have h1 : (flagShift (Ci i) rr (mod_mem (-(r + g.ht)).property)).cut t = R12EngineLift.Flag.zeroCut (g.part p Z i).obj t := by
        have h := hCsh_cut i t ht
        unfold flagShift R12EngineLift.Flag.zeroCut at h ⊢
        dsimp only [Ci, flagConst] at h ⊢
        have hiff : t - rr ≤ g.center (hval i) ↔ t ≤ g.center (hval i) + rr := sub_le_iff_le_add
        by_cases hk : t ≤ g.center (hval i) + rr
        · rw [ite_eq_left (hiff.mpr hk)]; rw [ite_eq_left hk] at h
          by_cases h0 : t ≤ 0
          · rw [ite_eq_left h0]
          · rw [ite_eq_right h0] at h
            -- impossible since `t > 0` and `t ∉ (-b, b]` implies `t > b` contradicting `t ≤ center + rr ≤ b`
            exfalso; rcases le_or_gt t (-b) with hlo | hgt
            · exact h0 (by linarith)
            · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
              linarith [(abs_le.mp (hc_le i)).2, (abs_le.mp hrr_le).2]
        · rw [ite_eq_right (mt hiff.mp hk)]
          by_cases h0 : t ≤ 0
          · exfalso; rcases le_or_gt t (-b) with hlo | hgt
            · exact hk (by linarith [(abs_le.mp (hc_le i)).1, (abs_le.mp hrr_le).1])
            · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
              linarith [le_max_right (max (max |grainLo s| |grainHi s|) (max |g.a| |g.b|)) (|r.val| + |g.ht.val| + 1), abs_nonneg r.val, abs_nonneg g.ht.val]
          · rw [ite_eq_right h0]
      rw [h1, hXi_eq i t ht, sup_idem]
    have hLegU1 {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :=
      hLegSup (hDown (hFL Xsh hf)) (hLegCi hf)
    have hLegU2 {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :=
      hLegSup (hLegCsh hf) (hDown (hFL X hf))
    have ht1_app := approx_sub (approx_add (hPairApp U1 U1 hU1_eq hU1_eq (hLegU1 ht2) (hLegU1 hu2))
        (hPairApp Ci Ci hCi_eq hCi_eq (hLegCi ht2) (hLegCi hu2)))
      (approx_mul 2 (hPairApp U1 Ci hU1_eq hCi_eq (hLegU1 ht2) (hLegCi hu2)))
    have ht2_app := approx_sub (approx_add (hPairApp U2 U2 hU2_eq hU2_eq (hLegU2 ht2) (hLegU2 hu2))
        (hPairApp Xi Xi hXi_eq hXi_eq (hDown (hFL X ht2)) (hDown (hFL X hu2))))
      (approx_mul 2 (hPairApp U2 Xi hU2_eq hXi_eq (hLegU2 ht2) (hDown (hFL X hu2))))
    obtain ⟨w, hw⟩ := approx_add ht1_app ht2_app
    exact ⟨w, fun i => by
      dsimp only
      unfold sectorCharge R12EngineLift.Flag.excess
      rw [flag_tail_eq, flag_tail_eq, ← sectorSee_shift, flag_d_sq_pair, flag_d_sq_pair]
      exact hw i⟩
  refine ⟨happ, (hsum_le g.smRow happ ((g.slices p Z).approx_slice_excess g.mn1 X (g.trim Z) r) hle_i).trans
    ((g.slices p Z).excess g.mn1 X (g.trim Z) r)⟩

/-- Expected distance loss (`Grade/Pay.lean`). -/
def loss (X Y Z : Flag V) : G.R :=
  ErXtrClean.ravg (fun p : g.Shift => (g.slices p Z).loss X Y)

private theorem approx_slices_loss (X Y Z : Flag V) :
    ∃ u : Arr g.Shift (fixed ℝ), Approx (fun p => (g.slices p Z).loss X Y) u := by
  -- Approximate `fun p i => pairCuts ((g.part p Z i).see A) ((g.part p Z i).see B)` on `Shift × Row`,
  -- then sum over `Row` via `approx_hsum`!
  have hpair_sr (A B : Flag V) : ∃ v : Arr g.Shift (fixed ℝ),
      Approx (fun p => hsum (I := g.Row) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (g.part p Z i) A).cut (sectorSee (g.part p Z i) B).cut)) v := by
    obtain ⟨gr, hga, hgb⟩ := flag_common_grain A B
    have hb_ex : ∃ b : Hy ℝ, G.Mod b ∧ 0 ≤ b ∧ |grainLo gr| ≤ b ∧ |grainHi gr| ≤ b ∧ 1 ≤ b := by
      let b := max (max |grainLo gr| |grainHi gr|) 1
      have m1 := mod_max_B (mod_abs_B (gr.mod (grainLo_mem gr))) (mod_abs_B (gr.mod (grainHi_mem gr)))
      exact ⟨b, mod_max_B m1 (mod_one G), le_trans (by norm_num) (le_max_right _ _),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
    obtain ⟨b, mb, hnn, hlo_b, hhi_b, hb1⟩ := hb_ex
    let atick : Hy ℤ := hyMap (fun x : ℝ => ⌊x⌋) (-b / Mesh.mesh)
    let btick : Hy ℤ := hyMap (fun x : ℝ => ⌊x⌋) (b / Mesh.mesh)
    let T : Obj.{0} := ZSeg atick btick
    have tT : Testable T := testable_zseg_ticks mb hnn
    have htick_int : IsInternal (A := T) (B := fixed ℝ) (fun t : T => Mesh.tick (ZSeg.val t)) :=
      GradeOps.zseg_tick_internal_G atick btick
    let SR := ProdObj g.Shift g.Row
    have tSR : Testable SR := testable_prod (small_testable g.smShift) (small_testable g.smRow)
    let J1 := ProdObj SR T
    have tJ1 : Testable J1 := testable_prod tSR tT
    let J2 := ProdObj J1 T
    have tJ2 : Testable J2 := testable_prod tJ1 tT
    have hcut_eq (W : Flag V) (hw : Grained W.cut gr) (t : Hy ℝ) (ht : ¬ (-b < t ∧ t ≤ b)) :
        W.cut t = R12EngineLift.Flag.zeroCut V t := by
      rcases le_or_gt t (-b) with hlo | hgt
      · have h0 : t ≤ 0 := by linarith
        rw [R12EngineLift.Flag.zeroCut, ite_eq_left h0]
        exact hw.full fun x hx => by linarith [neg_abs_le (grainLo gr), grainLo_le hx]
      · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
        have hn0 : ¬ t ≤ 0 := not_le.mpr (by linarith)
        rw [R12EngineLift.Flag.zeroCut, ite_eq_right hn0]
        exact hw.empty fun x hx => by linarith [le_abs_self (grainHi gr), le_grainHi hx]
    let Gf (q : SR) (t u : Hy ℝ) : G.R :=
      ((SectorOps.down (g.part (left q) Z (right q)) (A.cut t) ⊓ SectorOps.down (g.part (left q) Z (right q)) (B.cut u)).dim -
       (SectorOps.down (g.part (left q) Z (right q)) (A.cut t) ⊓ R12EngineLift.Flag.zeroCut (g.part (left q) Z (right q)).obj u).dim) -
      ((R12EngineLift.Flag.zeroCut (g.part (left q) Z (right q)).obj t ⊓ SectorOps.down (g.part (left q) Z (right q)) (B.cut u)).dim -
       (R12EngineLift.Flag.zeroCut (g.part (left q) Z (right q)).obj t ⊓ R12EngineLift.Flag.zeroCut (g.part (left q) Z (right q)).obj u).dim)
    have hsu (q : SR) (t : Hy ℝ) : Mesh.Supported (fun u => Gf q t u) b :=
      ⟨mb, fun u hu => by
        dsimp only [Gf]; rw [hcut_eq B hgb u hu]
        have hz : SectorOps.down (g.part (left q) Z (right q)) (R12EngineLift.Flag.zeroCut V u) =
            R12EngineLift.Flag.zeroCut (g.part (left q) Z (right q)).obj u := by
          unfold R12EngineLift.Flag.zeroCut; split
          · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part _ Z _).le]; rfl
          · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl
        rw [hz, sub_self, sub_self, sub_zero]⟩
    have hst (q : SR) : Mesh.Supported (fun t => Mesh.integral (fun u => Gf q t u)) b :=
      ⟨mb, fun t ht => by
        dsimp only
        have h0 : (fun u => Gf q t u) = fun _ => 0 := funext fun u => by
          dsimp only [Gf]; rw [hcut_eq A hga t ht]
          have hz : SectorOps.down (g.part (left q) Z (right q)) (R12EngineLift.Flag.zeroCut V t) =
              R12EngineLift.Flag.zeroCut (g.part (left q) Z (right q)).obj t := by
            unfold R12EngineLift.Flag.zeroCut; split
            · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part _ Z _).le]; rfl
            · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl
          rw [hz, sub_self]
        rw [h0, mesh_integral_zero G]⟩
    have hfp2 : IsInternal (A := J2) (B := g.Shift) (fun q => left (left (left q))) :=
      internalComp in_left (internalComp in_left in_left)
    have hfj2 : IsInternal (A := J2) (B := fixed ℕ) (fun q => hval (right (left (left q)))) :=
      internalComp (hval_internal (g.n + 1)) (internalComp in_right (internalComp in_left in_left))
    have hfj2s : IsInternal (A := J2) (B := fixed ℕ) (fun q => hval (right (left (left q))) + 1) :=
      ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) hfj2 (internalConst J2 (B := fixed ℕ) 1)
    have hHi := g.post_legal_param Z hfp2 hfj2
    have hLo := g.post_legal_param Z hfp2 hfj2s
    have hFL (W : Flag V) {f : J2 → T} (hf : IsInternal (A := J2) (B := T) f) :
        LegalFam (fun q : J2 => (W.cut (Mesh.tick (ZSeg.val (f q)))).zone) := fun Q u => by
      obtain ⟨w, hw⟩ := internalComp htick_int (internalComp hf ⟨u, rfl⟩)
      have heq : (fun q => Law.code (W.cut (Mesh.tick (ZSeg.val (f (ieval u q))))).zone) =
          fun q => Law.code (W.cut (ieval w q)).zone :=
        funext fun q => congrArg Law.code (congrArg Sub.zone (congrArg W.cut (congrFun hw q)))
      rw [heq]; exact ErXtrClean.legal_iff.mp W.legal Q w
    have hDown {S : J2 → V.Sub} (hS : LegalFam (fun q => (S q).zone)) :
        LegalFam (fun q => (SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S q)).zone) := fun Q u => by
      have hW : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
      have hp1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hW hW (hS Q u) (hHi Q u)
      have hc1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) hW hp1 ((κ.allArr _ _).legal_all _ Q)
      have hinf := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) hW hc1 ((κ.allArr _ _).legal_all _ Q)
      have hp2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hW hW hinf (hLo Q u)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) hW hp2 ((κ.allArr _ _).legal_all _ Q)
    have hDimInf {S1 S2 : J2 → V.Sub} (h1 : LegalFam (fun q => (S1 q).zone)) (h2 : LegalFam (fun q => (S2 q).zone)) :
        ∃ u, Approx (I := J2) (fun q => (SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S1 q) ⊓
          SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S2 q)).dim) u := by
      let P : Probe := ⟨J2, tJ2⟩
      have hW : Plot (I := P) (fun _ => V.wire) := κ.allWire.legal_all V.wire P
      have hInf : LegalFam (fun q => (SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S1 q) ⊓
          SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S2 q)).zone) := fun Q u => by
        have hWq : Plot (I := Q) (fun _ => V.wire) := κ.allWire.legal_all V.wire Q
        have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _ hWq hWq (hDown h1 Q u) (hDown h2 Q u)
        have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) hWq hp ((κ.allArr _ _).legal_all _ Q)
        exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
          (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) hWq hc ((κ.allArr _ _).legal_all _ Q)
      have hInf_p : C.zoneSpace.plot (I := P) (fun q => Law.code (SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S1 q) ⊓
          SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S2 q)).zone) := by
        have heq : (fun q => Law.code (SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S1 q) ⊓
            SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) (S2 q)).zone) =
            fun q => Law.code (SectorOps.down (g.part (left (left (left (ieval (iid J2) q)))) Z (right (left (left (ieval (iid J2) q))))) (S1 (ieval (iid J2) q)) ⊓
            SectorOps.down (g.part (left (left (left (ieval (iid J2) q)))) Z (right (left (left (ieval (iid J2) q))))) (S2 (ieval (iid J2) q))).zone :=
          funext fun q => by rw [idEval J2 q]
        rw [heq]; exact hInf P (iid J2)
      have hLo_p : C.zoneSpace.plot (I := P) (fun q => Law.code (g.part (left (left (left q))) Z (right (left (left q)))).lo.zone) := by
        have heq : (fun q => Law.code (g.part (left (left (left q))) Z (right (left (left q)))).lo.zone) =
            fun q => Law.code (g.part (left (left (left (ieval (iid J2) q)))) Z (right (left (left (ieval (iid J2) q))))).lo.zone :=
          funext fun q => by rw [idEval J2 q]
        rw [heq]; exact hLo P (iid J2)
      exact approx_sub (C.legal_length (P := P) _ _ hW hInf_p) (C.legal_length (P := P) _ _ hW hLo_p)
    have ht2 : IsInternal (A := J2) (B := T) (fun q => right (left q)) := internalComp in_right in_left
    have hu2 : IsInternal (A := J2) (B := T) (fun q => right q) := in_right
    have ha2 : ∃ u0, Approx (I := J2) (fun q => Gf (left (left q)) (Mesh.tick (ZSeg.val (right (left q)))) (Mesh.tick (ZSeg.val (right q)))) u0 := by
      obtain ⟨u0, hu0⟩ := approx_sub (approx_sub (hDimInf (hFL A ht2) (hFL B hu2)) (hDimInf (hFL A ht2) (hFL (flagZero V) hu2)))
        (approx_sub (hDimInf (hFL (flagZero V) ht2) (hFL B hu2)) (hDimInf (hFL (flagZero V) ht2) (hFL (flagZero V) hu2)))
      refine ⟨u0, fun q => ?_⟩
      have hq := hu0 q; dsimp only at hq ⊢; dsimp only [Gf]
      have hzt : SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) ((flagZero V).cut (Mesh.tick (ZSeg.val (right (left q))))) =
          R12EngineLift.Flag.zeroCut (g.part (left (left (left q))) Z (right (left (left q)))).obj (Mesh.tick (ZSeg.val (right (left q)))) := by
        change SectorOps.down _ (R12EngineLift.Flag.zeroCut V _) = _; unfold R12EngineLift.Flag.zeroCut; split
        · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part _ Z _).le]; rfl
        · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl
      have hzu : SectorOps.down (g.part (left (left (left q))) Z (right (left (left q)))) ((flagZero V).cut (Mesh.tick (ZSeg.val (right q)))) =
          R12EngineLift.Flag.zeroCut (g.part (left (left (left q))) Z (right (left (left q)))).obj (Mesh.tick (ZSeg.val (right q))) := by
        change SectorOps.down _ (R12EngineLift.Flag.zeroCut V _) = _; unfold R12EngineLift.Flag.zeroCut; split
        · apply SectorOps.up_injective; rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (g.part _ Z _).le]; rfl
        · apply SectorOps.up_injective; rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl
      rwa [hzt, hzu] at hq
    obtain ⟨u_in, hu_in⟩ := GradeOps.mesh_lift_param (f := fun q u => Gf (left q) (Mesh.tick (ZSeg.val (right q))) u) tJ1 mb hnn ha2
    obtain ⟨w_in, hw_in⟩ := GradeOps.mesh_param_approx (I := J1) (f := fun q u => Gf (left q) (Mesh.tick (ZSeg.val (right q))) u)
      (fun q => hsu (left q) (Mesh.tick (ZSeg.val (right q)))) u_in hu_in
    obtain ⟨u_out, hu_out⟩ := GradeOps.mesh_lift_param (f := fun q t => Mesh.integral (fun u => Gf q t u)) tSR mb hnn ⟨w_in, hw_in⟩
    obtain ⟨w_sr, hw_sr⟩ := GradeOps.mesh_param_approx (I := SR) (f := fun q t => Mesh.integral (fun u => Gf q t u)) hst u_out hu_out
    have hw_sr' : Approx (I := SR) (fun q => R12EngineLift.Flag.pairCuts (sectorSee (g.part (left q) Z (right q)) A).cut (sectorSee (g.part (left q) Z (right q)) B).cut) w_sr := fun q => by
      dsimp only
      have heq : R12EngineLift.Flag.pairCuts (sectorSee (g.part (left q) Z (right q)) A).cut (sectorSee (g.part (left q) Z (right q)) B).cut =
          Mesh.integral (fun t => Mesh.integral (fun u => Gf q t u)) := by
        unfold R12EngineLift.Flag.pairCuts R12EngineLift.Flag.liftCuts
        exact congrArg Mesh.integral (funext fun t => GradeOps.Slices.pair_integrand_eq (g.part (left q) Z (right q)).obj _ _ t)
      rw [heq]; exact hw_sr q
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => R12EngineLift.Flag.pairCuts (sectorSee (g.part (left q) Z (right q)) A).cut (sectorSee (g.part (left q) Z (right q)) B).cut) ⟨w_sr, hw_sr'⟩
    refine ⟨v, fun p => ?_⟩; have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i => R12EngineLift.Flag.pairCuts (sectorSee (g.part (left (zip p i)) Z (right (zip p i))) A).cut
          (sectorSee (g.part (left (zip p i)) Z (right (zip p i))) B).cut) =
        (fun i => R12EngineLift.Flag.pairCuts (sectorSee (g.part p Z i) A).cut (sectorSee (g.part p Z i) B).cut) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  have hd_app : ∃ v : Arr g.Shift (fixed ℝ),
      Approx (fun p => hsum (I := g.Row) (fun i => (sectorSee (g.part p Z i) X).d (sectorSee (g.part p Z i) Y) ^ 2)) v := by
    obtain ⟨v, hv⟩ := approx_sub (approx_add (hpair_sr X X) (hpair_sr Y Y)) (approx_mul 2 (hpair_sr X Y))
    refine ⟨v, fun p => ?_⟩
    dsimp only
    have heq : hsum (I := g.Row) (fun i => (sectorSee (g.part p Z i) X).d (sectorSee (g.part p Z i) Y) ^ 2) =
        hsum (I := g.Row) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (g.part p Z i) X).cut (sectorSee (g.part p Z i) X).cut) +
        hsum (I := g.Row) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (g.part p Z i) Y).cut (sectorSee (g.part p Z i) Y).cut) -
        2 * hsum (I := g.Row) (fun i => R12EngineLift.Flag.pairCuts (sectorSee (g.part p Z i) X).cut (sectorSee (g.part p Z i) Y).cut) := by
      have h1 := (g.slices p Z).approx_slice_pair g.mn1 X X
      have h2 := (g.slices p Z).approx_slice_pair g.mn1 Y Y
      have h3 := (g.slices p Z).approx_slice_pair g.mn1 X Y
      rw [← hsum_add g.smRow h1 h2, ← hsum_mul_left g.smRow 2 h3, ← hsum_sub g.smRow (approx_add h1 h2) (approx_mul 2 h3)]
      exact congrArg (hsum (I := g.Row)) (funext fun i => flag_d_sq_pair _ _)
    rw [heq]; exact hv p
  exact approx_sub (approx_const g.Shift (X.d Y ^ 2)) hd_app

theorem loss_nonneg (X Y Z : Flag V) : 0 ≤ g.loss X Y Z :=
  ravg_nonneg (g.approx_slices_loss X Y Z) fun p => (g.slices p Z).loss_nonneg g.mn1 X Y

private theorem amortize (X Y Z W : Flag V) (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) (x y : G.R)
    (h : ∀ p : g.Shift, (g.slices p Z).loss X Y ≤ 16 * r *
      hsum (I := g.Row) (fun i => flagFat X Y (g.part p Z i).lo) + 2 * x + 2 * y) :
    g.loss X Y Z ≤ 16 * r * (g.bill X Y Z W / g.ht) + 2 * x + 2 * y := by
  have hfat_app : ∃ v, Approx (I := g.Shift) (fun p => hsum (I := g.Row) (fun i => flagFat X Y (g.part p Z i).lo)) v := by
    have tQ1 : Testable (ProdObj g.Shift g.Row) := testable_prod (small_testable g.smShift) (small_testable g.smRow)
    obtain ⟨v, hv⟩ := approx_hsum g.smRow (f := fun q : ProdObj g.Shift g.Row => flagFat X Y (g.part (left q) Z (right q)).lo)
      (Slices.legalSubVal_flagFat X Y tQ1 (g.part_lo_legal Z))
    refine ⟨v, fun p => ?_⟩; have hp := hv p; dsimp only at hp ⊢
    have heq : (fun i => flagFat X Y (g.part (left (zip p i)) Z (right (zip p i))).lo) = (fun i => flagFat X Y (g.part p Z i).lo) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hp
  have h1 := ravg_mono (g.approx_slices_loss X Y Z)
    (approx_add (approx_add (approx_mul (16 * r) hfat_app) (approx_const g.Shift (2 * x))) (approx_const g.Shift (2 * y))) h
  rw [ravg_add (approx_add (approx_mul (16 * r) hfat_app) (approx_const g.Shift (2 * x))) (approx_const g.Shift (2 * y)),
    ravg_add (approx_mul (16 * r) hfat_app) (approx_const g.Shift (2 * x)),
    ravg_mul (16 * r) hfat_app, ravg_const, ravg_const] at h1
  have h2 := (le_div_iff₀' hh).mpr (g.sum_fat X Y Z W)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16 * r by linarith)
  unfold loss; linarith only [h1, h3]

theorem loss_zero_bound (X Y Z W : Flag V) (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) :
    g.loss X Y Z ≤
      16 * r * (g.bill X Y Z W / g.ht) +
      2 * X.excess (flagZero V) r + 2 * Y.excess (flagZero V) r :=
  g.amortize X Y Z W hh hr _ _ fun p => (g.slices p Z).loss_bound_zero g.mn1 X Y hr

theorem loss_center_bound (X Y Z W : Flag V) (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) :
    g.loss X Y Z ≤
      16 * (r + g.ht) * (g.bill X Y Z W / g.ht) +
      2 * X.excess (g.trim Z) r + 2 * Y.excess (g.trim Z) r := by
  refine g.amortize X Y Z W hh (add_nonneg hr hh.le) _ _ fun p => ?_
  have hX := g.excess_center_and_approx X Z p r
  have hY := g.excess_center_and_approx Y Z p r
  have h1 := (g.slices p Z).loss_bound g.mn1 X Y g.center g.center_mod g.center_step
    (add_nonneg hr hh.le) g.center_internal hX.1 hY.1
  linarith only [h1, hX.2, hY.2]

theorem loss_edge (X Y Z W T : Flag V) :
    g.loss X Y T ≤ X.quadGap Y Z W + g.loss X Z T + g.loss Y W T := by
  have h1 := ravg_mono (g.approx_slices_loss X Y T)
    (approx_add (approx_add (approx_const g.Shift (X.quadGap Y Z W)) (g.approx_slices_loss X Z T)) (g.approx_slices_loss Y W T))
    fun p => (g.slices p T).loss_edge g.mn1 X Y Z W
  rw [ravg_add (approx_add (approx_const g.Shift (X.quadGap Y Z W)) (g.approx_slices_loss X Z T)) (g.approx_slices_loss Y W T),
    ravg_add (approx_const g.Shift (X.quadGap Y Z W)) (g.approx_slices_loss X Z T), ravg_const] at h1
  exact h1

end WithObj

end Bins

end GradeBins

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
