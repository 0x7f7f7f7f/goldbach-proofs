import Conjectures.Bsd.S1P751XtrLiveScores.M08b3Compat

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Launch/Rocking, Launch/Step, and Launch/Wind for S1P751XtrLiveScores. -/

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
open W1.ScaleSeq (Q QN)
open W2.HX (Obs Knobs Sig)
open W3.XTR (Packet Tape Menu Preserves Pure hpermApply Bit accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials GradeOps GradeBins PlayDeck PlayBand LaunchCore
open scoped Classical

namespace LaunchWind

/-! ## 1. `Launch/Rocking`: `point`, `jog`, `offset`, legality helpers -/

section LaunchRocking

def point (G : Scale) [PlayerDials.Deep G] (j : Level) : Hy ℝ := (bins G).center (hval j)

theorem internal_point (G : Scale) [PlayerDials.Deep G] : IsInternal (A := Level) (B := fixed ℝ) (point G) := by
  unfold point
  exact internalComp (bins G).center_internal (hval_internal (courses + 1))

theorem point_m (G : Scale) [PlayerDials.Deep G] (j : Level) : G.Mod (point G j) := (bins G).center_mod (hval j)

abbrev level {T : Obj.{0}} (w : Samples T) : Level := ifst (isnd (isnd w))
abbrev notch {T : Obj.{0}} (w : Samples T) : Hy ℕ := hval (isnd (isnd (isnd w)))

theorem internal_level (T : Obj.{0}) : IsInternal (A := Samples T) (B := Level) level := by
  unfold level
  exact internalComp (StackOps.internal_ifst Level Jog)
    (internalComp (StackOps.internal_isnd Throw (ProdObj Level Jog)) (StackOps.internal_isnd T Rain))

theorem internal_notch (T : Obj.{0}) : IsInternal (A := Samples T) (B := fixed ℕ) notch := by
  unfold notch
  exact internalComp (hval_internal skips)
    (internalComp (StackOps.internal_isnd Level Jog)
      (internalComp (StackOps.internal_isnd Throw (ProdObj Level Jog)) (StackOps.internal_isnd T Rain)))

def jog (k : Hy ℕ) : Hy ℝ := min (hnatToReal k / hnatToReal skips) 1 / K

theorem internal_jog : IsInternal (A := fixed ℕ) (B := fixed ℝ) jog := by
  have h1 := ErXtrClean.XTR.Scan.binaryInternal (fun (n : ℕ) (c : ℝ) => (n : ℝ) / c)
    (internalId (fixed ℕ)) (internalConst (fixed ℕ) (B := fixed ℝ) (hnatToReal skips))
  have h2 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => min x y)
    h1 (internalConst (fixed ℕ) (B := fixed ℝ) 1)
  have h3 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x / y)
    h2 (internalConst (fixed ℕ) (B := fixed ℝ) K)
  obtain ⟨u, hu⟩ := h3
  refine ⟨u, funext fun k => ?_⟩
  rw [← congrFun hu k]
  unfold jog
  have hdiv : hyMap₂ (fun (n : ℕ) (c : ℝ) => (n : ℝ) / c) k (hnatToReal skips) = hnatToReal k / hnatToReal skips := by
    obtain ⟨st, fk, fs, hfk, hfs⟩ := hy_pair_germ k (hnatToReal skips)
    rw [← hfk, ← hfs, hnatToReal, hyMap_germ, hyMap₂_germ]
    exact (hyMap₂_germ (· / ·) st (fun a => (fk a : ℝ)) fs).symm
  rw [← hdiv]; rfl

theorem K_pos : (0 : Hy ℝ) < K := lt_of_lt_of_le (by norm_num) (q_ge_two 507000000)
theorem skips_pos_real : (0 : Hy ℝ) < hnatToReal skips := lt_of_lt_of_le (by norm_num) (q_ge_two 509050000)

theorem jog_range (k : Hy ℕ) : 0 ≤ jog k ∧ jog k ≤ K⁻¹ := by
  unfold jog
  have h1 : 0 ≤ min (hnatToReal k / hnatToReal skips) 1 :=
    le_min (div_nonneg (real_nat_nn k) skips_pos_real.le) zero_le_one
  have hmin : min (hnatToReal k / hnatToReal skips) (1 : Hy ℝ) ≤ 1 :=
    min_le_right (hnatToReal k / hnatToReal skips) (1 : Hy ℝ)
  constructor
  · exact div_nonneg h1 K_pos.le
  · calc min (hnatToReal k / hnatToReal skips) 1 / K
        = min (hnatToReal k / hnatToReal skips) 1 * K⁻¹ := div_eq_mul_inv _ _
      _ ≤ 1 * K⁻¹ := mul_le_mul_of_nonneg_right hmin (inv_nonneg.mpr K_pos.le)
      _ = K⁻¹ := one_mul _

theorem jog_step (k : Jog) :
    K * jog (hval k + 1) = K * jog (hval k) + (hnatToReal skips)⁻¹ := by
  have hlt : hval k < skips := hFin_val_lt k
  have hle1 : hnatToReal (hval k + 1) ≤ hnatToReal skips := by
    rw [real_le_iff]; exact nat_succ_le_of_lt hlt
  have hle0 : hnatToReal (hval k) ≤ hnatToReal skips := real_le_iff.mpr hlt.le
  unfold jog
  rw [mul_div_cancel₀ _ K_pos.ne', mul_div_cancel₀ _ K_pos.ne',
    min_eq_left ((div_le_one skips_pos_real).mpr hle1),
    min_eq_left ((div_le_one skips_pos_real).mpr hle0),
    real_add_nat, real_one_nat, add_div, one_div]

def offset (G : Scale) [PlayerDials.Deep G] (s : Bit) (j : Level) (k : Hy ℕ) : Hy ℝ :=
  if s = plus then jog k else -(point G j + jog k)

theorem offset_m (G : Scale) [PlayerDials.Deep G] (s : Bit) (j : Level) (k : Hy ℕ) :
    G.Mod (offset G s j k) := by
  have hjm : G.Mod (jog k) := mod_of_abs_le (mod_one G) (by
    rw [abs_of_nonneg (jog_range k).1, abs_one]
    exact (jog_range k).2.trans (inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))))
  unfold offset
  split
  · exact hjm
  · exact mod_neg (mod_add (point_m G j) hjm)

theorem internal_offset (G : Scale) [PlayerDials.Deep G] {Q : Obj.{0}} {s : Q → Bit} {j : Q → Level} {k : Q → Hy ℕ}
    (hs : IsInternal s) (hj : IsInternal j) (hk : IsInternal (A := Q) (B := fixed ℕ) k) :
    IsInternal (A := Q) (B := fixed ℝ) (fun q => offset G (s q) (j q) (k q)) := by
  have hpred := internal_pred_eq hs (internalConst Q plus)
  have h1 := internalComp internal_jog hk
  have h2 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => -(x + y))
    (internalComp (internal_point G) hj) h1
  obtain ⟨u, hu⟩ := internal_ite_real_pred hpred h1 h2
  refine ⟨u, funext fun q => ?_⟩
  rw [← congrFun hu q]
  unfold offset
  split_ifs
  · rfl
  · obtain ⟨st, fa, fb, hfa, hfb⟩ := hy_pair_germ (point G (j q)) (jog (k q))
    rw [← hfa, ← hfb, hyMap₂_germ]
    change hyMap Neg.neg (hyMap₂ (· + ·) _ _) = _
    rw [hyMap₂_germ, hyMap_germ]

theorem flag_add_shift {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {W : C.Obj} (X : Flag W) (a : Hy ℝ) (ma : G.Mod a) :
    flagAdd X (flagShift (flagZero W) a ma) = flagShift X a ma := by
  apply R12EngineLift.Flag.ext; intro t
  apply le_antisymm
  · refine (flagAdd_adds X (flagShift (flagZero W) a ma) t (X.cut (t - a))).mpr fun x y hxy => ?_
    change X.cut x ⊓ (if y - a ≤ 0 then (⊤ : W.Sub) else ⊥) ≤ X.cut (t - a)
    split_ifs with hy
    · rw [inf_top_eq]; exact X.antitone (by linarith)
    · rw [inf_bot_eq]; exact bot_le
  · have hle := (flagAdd_adds X (flagShift (flagZero W) a ma) t ((flagAdd X (flagShift (flagZero W) a ma)).cut t)).mp
      le_rfl (t - a) a (by linarith)
    have hcut : (flagShift (flagZero W) a ma).cut a = ⊤ := by
      change (if a - a ≤ 0 then (⊤ : W.Sub) else ⊥) = ⊤; rw [sub_self, ite_eq_left le_rfl]
    rw [hcut, inf_top_eq] at hle
    exact hle

private theorem reindexGerm_W {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

theorem legalRayFam_shiftZero {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {E : Lab C} {I : Obj.{0}} {f : I → E.Ω → Hy ℝ} (mf : ∀ i w, G.Mod (f i w))
    (hf : IsInternal (A := ProdObj I E.Ω) (B := fixed ℝ) (fun p => f (left p) (right p))) :
    ∀ (Q : Probe) (v : Q → I) (l : Q → E.Ω),
      IsInternal (A := Q.obj) v → IsInternal (A := Q.obj) l →
      Plot (I := Q) (fun q => fun t : fixed ℝ => (flagShift (flagZero (E.V (l q))) (f (v q) (l q)) (mf (v q) (l q))).cut t) ∧
      ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
        (fun q => (s q).points) ∧ ∀ q, Grained (flagShift (flagZero (E.V (l q))) (f (v q) (l q)) (mf (v q) (l q))).cut (s q) := by
  intro Q v l hv hl
  have ha : IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => f (v q) (l q)) := by
    have h := internalComp hf (zip_internal hv hl)
    have heq : (fun q => f (left (zip (v q) (l q))) (right (zip (v q) (l q)))) = fun q => f (v q) (l q) :=
      funext fun q => by rw [left_zip, right_zip]
    rwa [heq] at h
  refine ⟨fun P u t ht => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := internalComp hl ⟨u, rfl⟩
    have haP : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => f (v (ieval u p)) (l (ieval u p))) :=
      internalComp ha ⟨u, rfl⟩
    obtain ⟨qle, hqle⟩ := LabCore.Lab.internal_real_le ht haP
    refine C.zoneSpace.patch qle (E.legal_num P w) (E.legal_den P w) ?_ ?_
    · intro p hp
      have ht' : t p - f (v (ieval u p)) (l (ieval u p)) ≤ 0 := sub_nonpos.mpr ((hqle p).mp hp)
      change Law.code ((if t p - f (v (ieval u p)) (l (ieval u p)) ≤ 0 then (⊤ : (E.V (l (ieval u p))).Sub) else ⊥).zone) =
        Law.code (E.V (ieval w p)).num
      rw [ite_eq_left ht']
      have hsub : ∀ x y : E.Ω, x = y → Law.code (⊤ : (E.V x).Sub).zone = Law.code (E.V y).num :=
        fun x y h => by subst h; rfl
      exact hsub _ _ (congrFun hw p)
    · intro p hp
      have ht' : ¬ t p - f (v (ieval u p)) (l (ieval u p)) ≤ 0 := fun h => hp ((hqle p).mpr (sub_nonpos.mp h))
      change Law.code ((if t p - f (v (ieval u p)) (l (ieval u p)) ≤ 0 then (⊤ : (E.V (l (ieval u p))).Sub) else ⊥).zone) =
        Law.code (E.V (ieval w p)).den
      rw [ite_eq_right ht']
      have hsub : ∀ x y : E.Ω, x = y → Law.code (⊥ : (E.V x).Sub).zone = Law.code (E.V y).den :=
        fun x y h => by subst h; rfl
      exact hsub _ _ (congrFun hw p)
  · obtain ⟨ua, hua⟩ := ha
    obtain ⟨j0, α, hQ⟩ := obj_single_tok Q.obj
    obtain ⟨r, as, has⟩ := exists_pay ((tok_payload ua).trans (arrTok hQ (fixedTok ℝ j0)))
    let hQ' := atStage hQ r
    let us : Arr Q.obj (HFinset (fixed ℝ)) :=
      pack (arrTok hQ' (finsetTok (fixedTok ℝ r.stage))) (fun k q => {as k q})
    have hus_pay : payload us = pay r.stage (fun k q => {as k q}) := payPack _ _
    have hmem (q : Q) (x : Hy ℝ) : HFinset.mem x (ieval us q) ↔ x = f (v q) (l q) := by
      obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
      obtain ⟨t2, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ t1.stage))
      have heS := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt hus_pay t1) t2) (payAt hqs.symm t2)
      have heA := evalPay (fixedTok ℝ t2.stage) (payAt (payAt has.symm t1) t2) (payAt hqs.symm t2)
      have hx_eq : x = germ t2.stage xs := fixedPay (x := (x : fixed ℝ)) hxs.symm
      have ha_eq : f (v q) (l q) = germ t2.stage (fun k => as (t1 (t2 k)) (qs (t2 k))) := by
        rw [congrFun hua q]; exact fixedPay (x := (ieval ua q : fixed ℝ)) heA
      rw [memPay (x := (x : fixed ℝ)) hxs.symm heS, hx_eq, ha_eq, germ_eq]
      exact ⟨fun h => h.mono fun _ hk => Finset.mem_singleton.mp hk,
        fun h => h.mono fun _ hk => Finset.mem_singleton.mpr hk⟩
    have hcard (q : Q) : HFinset.card (ieval us q) = 1 := by
      obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
      have heS := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt hus_pay t1) hqs.symm
      rw [cardPay (fixedTok ℝ t1.stage) heS, show (1 : Hy ℕ) = germ t1.stage (fun _ => 1) from (germ_const _ _).symm]
      exact germ_eq.mpr (Eventually.of_forall fun _ => Finset.card_singleton _)
    let s : Q → W3.Grain G := fun q =>
      ⟨ieval us q, ⟨by rw [hcard q, real_one_nat]; exact mod_one G⟩,
        ⟨f (v q) (l q), (hmem q _).mpr rfl⟩,
        fun {x} hx => by rw [(hmem q x).mp hx]; exact mf (v q) (l q)⟩
    refine ⟨s, ⟨us, rfl⟩, fun q => ?_⟩
    have hm0 : HFinset.mem (f (v q) (l q)) (s q).points := (hmem q _).mpr rfl
    refine ⟨fun {t u'} h => ?_, fun {t} h => ?_, fun {t} h => ?_⟩
    · change (if t - f (v q) (l q) ≤ 0 then (⊤ : (E.V (l q)).Sub) else ⊥) ≤
        if u' - f (v q) (l q) ≤ 0 then ⊤ else ⊥
      by_cases ht : t - f (v q) (l q) ≤ 0
      · rw [ite_eq_left ht, ite_eq_left (sub_nonpos.mpr (h _ hm0 (sub_nonpos.mp ht)))]
      · rw [ite_eq_right ht]; exact bot_le
    · change (if t - f (v q) (l q) ≤ 0 then (⊤ : (E.V (l q)).Sub) else ⊥) = ⊤
      exact ite_eq_left (sub_nonpos.mpr (h _ hm0))
    · change (if t - f (v q) (l q) ≤ 0 then (⊤ : (E.V (l q)).Sub) else ⊥) = ⊥
      exact ite_eq_right (not_le.mpr (sub_pos.mpr (h _ hm0)))

def shiftZeroRay {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    (E : Lab C) (f : E.Ω → Hy ℝ) (mf : ∀ w, G.Mod (f w))
    (hf : IsInternal (A := E.Ω) (B := fixed ℝ) f) : E.Ray where
  val w := flagShift (flagZero (E.V w)) (f w) (mf w)
  legal Q u :=
    legalRayFam_shiftZero (E := E) (I := fixed Unit) (f := fun _ w => f w) (fun _ w => mf w)
      (internalComp hf in_right) Q (fun _ => std ()) (fun q => ieval u q)
      (internalConst Q.obj (std ())) ⟨u, rfl⟩

theorem legalRayFam_add_shift {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {E : Lab C} {I : Obj.{0}} {F : I → E.Ray} (hF : LegalRayFam F)
    {a : I → E.Ω → Hy ℝ} (ma : ∀ i w, G.Mod (a i w))
    (ha : IsInternal (A := ProdObj I E.Ω) (B := fixed ℝ) (fun p => a (left p) (right p)))
    {S : I → E.Ray} (hS : ∀ i w, S i w = flagShift (flagZero (E.V w)) (a i w) (ma i w)) :
    LegalRayFam (E := E) (I := I) (fun i => F i + S i) := by
  intro Q v l hv hl
  obtain ⟨hplot, s, hs_int, hs_gr⟩ := hF Q v l hv hl
  have haQ : IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => a (v q) (l q)) := by
    have h := internalComp ha (zip_internal hv hl)
    have heq : (fun q => a (left (zip (v q) (l q))) (right (zip (v q) (l q)))) = fun q => a (v q) (l q) :=
      funext fun q => by rw [left_zip, right_zip]
    rwa [heq] at h
  have hcut_eq (q : Q) (t : Hy ℝ) : ((F (v q) + S (v q)) (l q)).cut t = (F (v q) (l q)).cut (t - a (v q) (l q)) := by
    change (flagAdd (F (v q) (l q)) (S (v q) (l q))).cut t = _
    rw [hS (v q) (l q), flag_add_shift]; rfl
  refine ⟨fun P u t ht => ?_, ?_⟩
  · have ht' : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => t p - a (v (ieval u p)) (l (ieval u p))) :=
      internal_real_sub ht (internalComp haQ ⟨u, rfl⟩)
    have hp := hplot P u (fun p => t p - a (v (ieval u p)) (l (ieval u p))) ht'
    have hfe : (fun p : P => Law.code (((F (v (ieval u p)) + S (v (ieval u p))) (l (ieval u p))).cut (t p)).zone) =
        fun p : P => Law.code ((F (v (ieval u p)) (l (ieval u p))).cut (t p - a (v (ieval u p)) (l (ieval u p)))).zone :=
      funext fun p => congrArg (fun Z : (E.V (l (ieval u p))).Sub => Law.code Z.zone) (hcut_eq (ieval u p) (t p))
    change C.zoneSpace.plot (I := P) (fun p : P => Law.code (((F (v (ieval u p)) + S (v (ieval u p))) (l (ieval u p))).cut (t p)).zone)
    rw [hfe]; exact hp
  · obtain ⟨us, hus⟩ := hs_int
    obtain ⟨ua, hua⟩ := haQ
    obtain ⟨j0, α, hQ⟩ := obj_single_tok Q.obj
    obtain ⟨r1, ss, hss⟩ := exists_pay ((tok_payload us).trans (arrTok hQ (finsetTok (fixedTok ℝ j0))))
    obtain ⟨r2, as, has⟩ := exists_pay ((tok_payload ua).trans (arrTok (atStage hQ r1) (fixedTok ℝ r1.stage)))
    let hQ' := atStage (atStage hQ r1) r2
    let us' : Arr Q.obj (HFinset (fixed ℝ)) :=
      pack (arrTok hQ' (finsetTok (fixedTok ℝ r2.stage))) (fun k q => (ss (r2 k) q).image (fun x => x + as k q))
    have hus'_pay : payload us' = pay r2.stage (fun k q => (ss (r2 k) q).image (fun x => x + as k q)) := payPack _ _
    have hs'_grain (q : Q) : ∃ g : W3.Grain G, g.points = ieval us' q ∧ Grained ((F (v q) + S (v q)) (l q)).cut g := by
      have hmem : ∀ y : Hy ℝ, HFinset.mem y (ieval us' q) ↔ HFinset.mem (y - a (v q) (l q)) (s q).points := fun y => by
        obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
        obtain ⟨t2, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ t1.stage))
        have hy_eq : y = germ t2.stage ys := fixedPay (x := (y : fixed ℝ)) hys.symm
        have heA := evalPay (fixedTok ℝ t2.stage) (payAt (payAt has.symm t1) t2) (payAt hqs.symm t2)
        have ha_eq : a (v q) (l q) = germ t2.stage (fun k => as (t1 (t2 k)) (qs (t2 k))) := by
          rw [congrFun hua q]; exact fixedPay (x := (ieval ua q : fixed ℝ)) heA
        have hsub : y - a (v q) (l q) = germ t2.stage (fun k => ys k - as (t1 (t2 k)) (qs (t2 k))) := by
          rw [hy_eq, ha_eq]
          change hyMap₂ (fun x1 x2 : ℝ => x1 - x2) _ _ = _
          rw [hyMap₂_germ]
        have he1 := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt hus'_pay t1) t2) (payAt hqs.symm t2)
        have he2 := evalPay (finsetTok (fixedTok ℝ t2.stage)) (payAt (payAt (payAt hss.symm r2) t1) t2) (payAt hqs.symm t2)
        rw [memPay (x := (y : fixed ℝ)) hys.symm he1,
          congrFun hus q, memPay (x := (show fixed ℝ from (y : Hy ℝ) - a (v q) (l q))) (payFixed ((y : Hy ℝ) - a (v q) (l q)) hsub) he2]
        constructor
        · intro h; refine h.mono fun k hk => ?_
          obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hk
          have : ys k - as (t1 (t2 k)) (qs (t2 k)) = z := by linarith
          rwa [this]
        · intro h; refine h.mono fun k hk => Finset.mem_image.mpr ⟨ys k - as (t1 (t2 k)) (qs (t2 k)), hk, by ring⟩
      have hne : ∃ x, HFinset.mem x (ieval us' q) := by
        obtain ⟨x0, hx0⟩ := (s q).nonempty
        exact ⟨x0 + a (v q) (l q), (hmem _).mpr (by simpa only [add_sub_cancel_right] using hx0)⟩
      have hmod : ∀ {y}, HFinset.mem y (ieval us' q) → G.Mod y := fun {y} hy => by
        have hm := (s q).mod ((hmem y).mp hy)
        have hadd := mod_add hm (ma (v q) (l q)); rwa [sub_add_cancel] at hadd
      have hlight : Light G (ieval us' q) := by
        refine ⟨?_⟩
        have hle : hnatToReal (HFinset.card (ieval us' q)) ≤ hnatToReal (HFinset.card (s q).points) := by
          obtain ⟨t1, qs, hqs⟩ := exists_pay ((tok_payload q).trans hQ')
          have he1 := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt hus'_pay t1) hqs.symm
          have he2 := evalPay (finsetTok (fixedTok ℝ t1.stage)) (payAt (payAt hss.symm r2) t1) hqs.symm
          rw [cardPay (fixedTok ℝ t1.stage) he1, congrFun hus q, cardPay (fixedTok ℝ t1.stage) he2,
            hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by exact_mod_cast Finset.card_image_le)
        exact mod_of_abs_le (s q).light.1 (by
          rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _)]; exact hle)
      let g : W3.Grain G := ⟨ieval us' q, hlight, hne, hmod⟩
      refine ⟨g, rfl, fun {t1 t2} h => ?_, fun {t1} h => ?_, fun {t1} h => ?_⟩
      · rw [hcut_eq, hcut_eq]
        refine (hs_gr q).le fun x hx => ?_
        have h1 := h (x + a (v q) (l q)) ((hmem _).mpr (by simpa only [add_sub_cancel_right] using hx))
        intro ht1; linarith [h1 (by linarith)]
      · rw [hcut_eq]
        refine (hs_gr q).full fun x hx => ?_
        have h1 := h (x + a (v q) (l q)) ((hmem _).mpr (by simpa only [add_sub_cancel_right] using hx))
        linarith
      · rw [hcut_eq]
        refine (hs_gr q).empty fun x hx => ?_
        have h1 := h (x + a (v q) (l q)) ((hmem _).mpr (by simpa only [add_sub_cancel_right] using hx))
        linarith
    exact ⟨fun q => (hs'_grain q).choose, ⟨us', funext fun q => (hs'_grain q).choose_spec.1⟩,
      fun q => (hs'_grain q).choose_spec.2⟩

end LaunchRocking

/-! ## 2. `Launch/Step`: `Notch.{chop, run, soft, hard, pose, wind, dial, gentle, dial_cell}` -/

namespace Notch

def chop (x : Hy ℝ) : Hy ℝ := min (hintToReal rawRad) (max x (-hintToReal rawRad))

theorem internal_chop : IsInternal (A := fixed ℝ) (B := fixed ℝ) chop := by
  have h1 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => max x y)
    (internalId (fixed ℝ)) (internalConst (fixed ℝ) (-hintToReal rawRad))
  exact ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => min x y)
    (internalConst (fixed ℝ) (hintToReal rawRad)) h1

theorem rawRad_nn : (0 : Hy ℝ) ≤ hintToReal rawRad := by
  change (0 : Hy ℝ) ≤ hintToReal (hnatToInt (QN 507100000))
  rw [nat_z_real]; exact real_nat_nn _

theorem rawRad_mod (G : Scale) [PlayerDials.Deep G] : G.Mod (hintToReal rawRad) := by
  change G.Mod (hintToReal (hnatToInt (QN 507100000)))
  rw [nat_z_real]; exact q_mod_deep (by omega)

theorem chop_bound (x : Hy ℝ) : |chop x| ≤ hintToReal rawRad := by
  unfold chop
  have hr := rawRad_nn
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_right _ _), min_le_left _ _⟩

theorem chop_short {x y : Hy ℝ} (h : x ≤ y) : chop x ≤ chop y ∧ chop y - chop x ≤ y - x := by
  unfold chop
  set r := hintToReal rawRad
  constructor
  · exact min_le_min le_rfl (max_le_max h le_rfl)
  · have hx_le : max x (-r) ≤ max y (-r) := max_le_max h le_rfl
    have hmax_sub : max y (-r) - max x (-r) ≤ y - x := by
      rcases le_total x (-r) with hx1 | hx1
      · rw [max_eq_right hx1]
        rcases le_total y (-r) with hy1 | hy1
        · rw [max_eq_right hy1]; linarith
        · rw [max_eq_left hy1]; linarith
      · rw [max_eq_left hx1, max_eq_left (hx1.trans h)]
    have hmin_sub : min r (max y (-r)) - min r (max x (-r)) ≤ max y (-r) - max x (-r) := by
      rcases le_total r (max x (-r)) with hx2 | hx2
      · rw [min_eq_left hx2, min_eq_left (hx2.trans hx_le)]; linarith
      · rw [min_eq_right hx2]; linarith [min_le_right r (max y (-r))]
    linarith

def hfloor (x : Hy ℝ) : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) x

theorem internal_hfloor : IsInternal (A := fixed ℝ) (B := fixed ℤ) hfloor := by
  let u : Arr (fixed ℝ) (fixed ℤ) := pack (arrTok (fixedTok ℝ Stage.first) (fixedTok ℤ Stage.first)) (fun _ r => ⌊r⌋)
  have hu : payload u = pay Stage.first (fun _ r => ⌊r⌋) := payPack _ _
  refine ⟨u, funext fun x => ?_⟩
  obtain ⟨q, fx, hfx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ Stage.first))
  have hx : x = germ q.stage fx := fixedPay (x := (x : fixed ℝ)) hfx.symm
  have hev := evalPay (fixedTok ℤ q.stage) (payAt hu q) hfx.symm
  have hfl : hfloor x = germ q.stage (fun k => ⌊fx k⌋) := by rw [hx, hfloor, hyMap_germ]
  exact payload_inj (hev.trans (payFixed (hfloor x) hfl).symm).symm

theorem pos (x : Hy ℝ) : hintToReal (hfloor x) ≤ x ∧ x < hintToReal (hfloor x) + 1 := by
  obtain ⟨st, fx, rfl⟩ := hy_single_germ x
  rw [hfloor, hyMap_germ, hintToReal, hyMap_germ, show (1 : Hy ℝ) = germ st (fun _ => 1) from (germ_const _ _).symm]
  change hyPred₂ (· ≤ ·) _ _ ∧ hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _)
  rw [hyMap₂_germ, hyPred₂_iff, hyPred₂_iff]
  exact ⟨Eventually.of_forall fun k => Int.floor_le (fx k), Eventually.of_forall fun k => Int.lt_floor_add_one (fx k)⟩

def run (x : Hy ℝ) : Hy ℝ :=
  max (hintToReal (hfloor x)) ((hintToReal (hfloor x) + 1) + hnatToReal skips * (x - (hintToReal (hfloor x) + 1)))

theorem internal_run : IsInternal (A := fixed ℝ) (B := fixed ℝ) run := by
  have hfl := internalComp (internal_hintToReal (internalId (fixed ℤ))) internal_hfloor
  have h1 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) hfl (internalConst (fixed ℝ) 1)
  have h2 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) (internalId (fixed ℝ)) h1
  have h3 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y) (internalConst (fixed ℝ) (hnatToReal skips)) h2
  have h4 := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) h1 h3
  exact ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => max x y) hfl h4

theorem range (x : Hy ℝ) : hintToReal (hfloor x) ≤ run x ∧ run x ≤ x := by
  unfold run
  refine ⟨le_max_left _ _, max_le (pos x).1 ?_⟩
  have hs1 : (1 : Hy ℝ) ≤ hnatToReal skips := le_trans (by norm_num) (q_ge_two 509050000)
  have h0 : 0 ≤ (hnatToReal skips - 1) * ((hintToReal (hfloor x) + 1) - x) :=
    mul_nonneg (by linarith) (by linarith [(pos x).2])
  linarith only [h0]

theorem slide {x y : Hy ℝ} (h : x ≤ y) : run x ≤ run y ∧ run y - run x ≤ hnatToReal skips * (y - x) := by
  have hs1 : (1 : Hy ℝ) ≤ hnatToReal skips := le_trans (by norm_num) (q_ge_two 509050000)
  by_cases e : hfloor x = hfloor y
  · unfold run; rw [e]
    have m : 0 ≤ hnatToReal skips * (y - x) := mul_nonneg skips_pos_real.le (sub_nonneg.mpr h)
    constructor
    · exact max_le_max le_rfl (by linarith only [m])
    · rw [sub_le_iff_le_add, add_max]
      exact max_le_max (by linarith only [m]) (by linarith only)
  · have hlt_int : hfloor x < hfloor y := by
      have hle_int : hfloor x ≤ hfloor y := by
        obtain ⟨st, fx, fy, rfl, rfl⟩ := hy_pair_germ x y
        rw [hfloor, hfloor, hyMap_germ, hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun k hk => Int.floor_mono hk)
      exact lt_of_le_of_ne hle_int e
    have hg : hintToReal (hfloor x) + 1 ≤ hintToReal (hfloor y) := by
      have h1 : hfloor x + 1 ≤ hfloor y := by
        obtain ⟨st, fa, fb, hfa, hfb⟩ := hy_pair_germ (hfloor x) (hfloor y)
        rw [← hfa, ← hfb] at hlt_int ⊢
        rw [show (1 : Hy ℤ) = germ st (fun _ => 1) from (germ_const _ _).symm]
        change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) _
        rw [hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt_int).mono fun k hk => Int.add_one_le_iff.mpr hk)
      have h2 := hintToReal_mono h1
      rwa [hintToReal_add, show hintToReal 1 = 1 from by change hyMap (fun z : ℤ => (z : ℝ)) (std 1) = std 1; rw [hyMap_std, Int.cast_one]] at h2
    constructor
    · linarith only [(range x).2, (pos x).2, hg, (range y).1]
    · apply le_trans (sub_le_sub_right (range y).2 _)
      have t : (hintToReal (hfloor x) + 1) + hnatToReal skips * (x - (hintToReal (hfloor x) + 1)) ≤ run x :=
        le_max_right _ _
      have m : 0 ≤ (hnatToReal skips - 1) * (y - (hintToReal (hfloor x) + 1)) :=
        mul_nonneg (by linarith) (by linarith [(pos y).1, hg])
      linarith only [t, m]

theorem step {x y : Hy ℝ} (h : y = x + (hnatToReal skips)⁻¹) : run x ≤ hintToReal (hfloor y) := by
  by_cases e : hfloor x = hfloor y
  · subst y; rw [← e, run, max_le_iff]
    refine ⟨le_rfl, ?_⟩
    have t := (pos (x + (hnatToReal skips)⁻¹)).2
    rw [← e] at t
    have hmul := mul_le_mul_of_nonneg_left (show x - (hintToReal (hfloor x) + 1) ≤ -(hnatToReal skips)⁻¹ by linarith) skips_pos_real.le
    rw [mul_neg, mul_inv_cancel₀ skips_pos_real.ne'] at hmul
    linarith
  · have hle_int : hfloor x ≤ hfloor y := by
      have hxy : x ≤ y := by rw [h]; linarith [inv_nonneg.mpr skips_pos_real.le]
      obtain ⟨st, fx, fy, rfl, rfl⟩ := hy_pair_germ x y
      rw [hfloor, hfloor, hyMap_germ, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hxy).mono fun k hk => Int.floor_mono hk)
    have hlt_int : hfloor x < hfloor y := lt_of_le_of_ne hle_int e
    have hg : hintToReal (hfloor x) + 1 ≤ hintToReal (hfloor y) := by
      have h1 : hfloor x + 1 ≤ hfloor y := by
        obtain ⟨st, fa, fb, hfa, hfb⟩ := hy_pair_germ (hfloor x) (hfloor y)
        rw [← hfa, ← hfb] at hlt_int ⊢
        rw [show (1 : Hy ℤ) = germ st (fun _ => 1) from (germ_const _ _).symm]
        change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) _
        rw [hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt_int).mono fun k hk => Int.add_one_le_iff.mpr hk)
      have h2 := hintToReal_mono h1
      rwa [hintToReal_add, show hintToReal 1 = 1 from by change hyMap (fun z : ℤ => (z : ℝ)) (std 1) = std 1; rw [hyMap_std, Int.cast_one]] at h2
    linarith [(range x).2, (pos x).2, hg]

theorem pay {x y : Hy ℝ} (h : K * y = K * x + (hnatToReal skips)⁻¹) :
    (chop (hintToReal (hfloor (K * x))) - chop (run (K * x))) ^ 2 ≤
      chop (hintToReal (hfloor (K * y))) - chop (hintToReal (hfloor (K * x))) := by
  obtain ⟨l, b⟩ := chop_short (range (K * x)).1
  have h1 : chop (run (K * x)) - chop (hintToReal (hfloor (K * x))) ≤ 1 := by
    linarith [b, (range (K * x)).2, (pos (K * x)).2]
  have h2 : (chop (hintToReal (hfloor (K * x))) - chop (run (K * x))) ^ 2 =
      (chop (run (K * x)) - chop (hintToReal (hfloor (K * x)))) ^ 2 := by ring
  rw [h2, sq]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr l) h1).trans
    (sub_le_sub_right (chop_short (step h)).1 _)

def soft (G : Scale) [PlayerDials.Deep G] : Curve G where
  run x := chop (run (K * x))
  mono := fun _ _ h => (chop_short (slide (mul_le_mul_of_nonneg_left h K_pos.le)).1).1
  mod := fun _ _ => mod_of_abs_le (rawRad_mod G) (by rw [abs_of_nonneg rawRad_nn]; exact chop_bound _)
  internal := fun P u hu =>
    internalComp internal_chop (internalComp internal_run (internal_real_mul (internalConst P.obj (B := fixed ℝ) K) hu))

def hard (G : Scale) [PlayerDials.Deep G] : Curve G where
  run x := chop (hintToReal (hfloor (K * x)))
  mono := fun x y h => by
    have a : K * x ≤ K * y := mul_le_mul_of_nonneg_left h K_pos.le
    have b : hintToReal (hfloor (K * x)) ≤ hintToReal (hfloor (K * y)) := by
      apply hintToReal_mono
      obtain ⟨st, fx, fy, hfx, hfy⟩ := hy_pair_germ (K * x) (K * y)
      rw [← hfx, ← hfy] at a ⊢
      rw [hfloor, hfloor, hyMap_germ, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp a).mono fun k hk => Int.floor_mono hk)
    exact (chop_short b).1
  mod := fun _ _ => mod_of_abs_le (rawRad_mod G) (by rw [abs_of_nonneg rawRad_nn]; exact chop_bound _)
  internal := fun P u hu =>
    internalComp internal_chop (internalComp (internal_hintToReal (internalId (fixed ℤ)))
      (internalComp internal_hfloor (internal_real_mul (internalConst P.obj (B := fixed ℝ) K) hu)))

theorem internal_soft_fn (G : Scale) [PlayerDials.Deep G] :
    IsInternal (A := fixed ℝ) (B := fixed ℝ) (soft G).run := by
  change IsInternal (A := fixed ℝ) (B := fixed ℝ) (fun x => chop (run (K * x)))
  exact internalComp internal_chop (internalComp internal_run
    (internal_real_mul (internalConst (fixed ℝ) (B := fixed ℝ) K) (internalId (fixed ℝ))))

theorem internal_hard_fn (G : Scale) [PlayerDials.Deep G] :
    IsInternal (A := fixed ℝ) (B := fixed ℝ) (hard G).run := by
  change IsInternal (A := fixed ℝ) (B := fixed ℝ) (fun x => chop (hintToReal (hfloor (K * x))))
  exact internalComp internal_chop (internalComp (internal_hintToReal (internalId (fixed ℤ)))
    (internalComp internal_hfloor (internal_real_mul (internalConst (fixed ℝ) (B := fixed ℝ) K) (internalId (fixed ℝ)))))

def pose (G : Scale) (s : Bit) (f : Curve G) : Curve G :=
  if s = plus then f else f.flip

abbrev wind (G : Scale) [PlayerDials.Deep G] (s : Bit) : Curve G := pose G s (soft G)
abbrev dial (G : Scale) [PlayerDials.Deep G] (s : Bit) : Curve G := pose G s (hard G)

private theorem internal_neg_real {I : Obj.{0}} {f : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => -f i) := by
  have h := internal_real_sub (internalConst I (B := fixed ℝ) 0) hf
  have heq : (fun i => (0 : Hy ℝ) - f i) = fun i => -f i := funext fun i => zero_sub _
  rwa [heq] at h

theorem internal_wind_fn (G : Scale) [PlayerDials.Deep G] (s : Bit) :
    IsInternal (A := fixed ℝ) (B := fixed ℝ) (wind G s).run := by
  unfold wind pose; split_ifs
  · exact internal_soft_fn G
  · exact internal_neg_real (internalComp (internal_soft_fn G) (internal_neg_real (internalId (fixed ℝ))))

theorem internal_dial_fn (G : Scale) [PlayerDials.Deep G] (s : Bit) :
    IsInternal (A := fixed ℝ) (B := fixed ℝ) (dial G s).run := by
  unfold dial pose; split_ifs
  · exact internal_hard_fn G
  · exact internal_neg_real (internalComp (internal_hard_fn G) (internal_neg_real (internalId (fixed ℝ))))

private theorem curve_ext {G : Scale} {f g : Curve G} (h : f.run = g.run) : f = g := by
  cases f; cases g; simp only [Curve.mk.injEq]; exact h

theorem wind_flip (G : Scale) [PlayerDials.Deep G] (s : Bit) : (wind G s).flip = wind G (rev s) := by
  rcases signs s with rfl | rfl
  · unfold wind pose; rw [ite_eq_left rfl, rev_plus, ite_eq_right minus_ne]
  · unfold wind pose; rw [ite_eq_right minus_ne, rev_minus, ite_eq_left rfl]
    apply curve_ext; funext x; change -(-(soft G).run (-(-x))) = (soft G).run x; rw [neg_neg, neg_neg]

theorem gentle (G : Scale) [PlayerDials.Deep G] : (soft G).Gentle (pearl G) (hnatToReal skips * K) where
  lip := fun {x y} h => by
    have d := slide (mul_le_mul_of_nonneg_left h K_pos.le)
    have h1 := (chop_short d.1).2.trans d.2
    change chop (run (K * y)) - chop (run (K * x)) ≤ hnatToReal skips * K * (y - x)
    linarith only [h1]
  small := grow_mul_one_L (q_grow_res_L (i := 509050000) (j := 509100000) (by omega) (by omega))
    (q_grow_res_L (i := 507000000) (j := 509100000) (by omega) (by omega))
  zero := grow_of_abs_le_L (by
      change W1.Grow (pearl G).val (hintToReal (hnatToInt (QN 507100000))) 1
      rw [nat_z_real]; exact q_grow_res_L (i := 507100000) (j := 509100000) (by omega) (by omega))
    (by rw [abs_of_nonneg rawRad_nn]; exact chop_bound _)

theorem wind_gentle (G : Scale) [PlayerDials.Deep G] (s : Bit) :
    (wind G s).Gentle (pearl G) (hnatToReal skips * K) := by
  unfold wind pose; split_ifs
  · exact gentle G
  · exact (gentle G).flip

theorem dial_cell (G : Scale) [PlayerDials.Deep G] (s : Bit) (x : Hy ℝ) :
    hintToReal (hfloor ((dial G s).run x)) = (dial G s).run x ∧ |(dial G s).run x| ≤ hintToReal rawRad := by
  have ht (n : Hy ℤ) :
      hintToReal (hfloor (chop (hintToReal n))) = chop (hintToReal n) ∧
      hintToReal (hfloor (-chop (hintToReal n))) = -chop (hintToReal n) := by
    unfold chop
    obtain ⟨st, fn, rfl⟩ := hy_single_germ n
    obtain ⟨st2, fr, hfr⟩ := hy_single_germ rawRad
    let q1 := Reidx.grow (Stage.le_joint_left st st2)
    let q2 := Reidx.grow (Stage.le_joint_right st st2)
    have hfn' : germ st fn = germ q1.stage (fun k => fn (q1 k)) := congrArg (germEquiv ℤ).symm (g_reidx q1 fn).symm
    have hfr' : rawRad = germ q1.stage (fun k => fr (q2 k)) := hfr.symm.trans (congrArg (germEquiv ℤ).symm (g_reidx q2 fr).symm)
    rw [hfn', hfr']
    simp only [hintToReal, hfloor, hyMap_germ]
    have hneg : -(germ q1.stage (fun k => (fr (q2 k) : ℝ))) = germ q1.stage (fun k => -(fr (q2 k) : ℝ)) :=
      hyMap_germ (fun r : ℝ => -r) q1.stage _
    rw [hneg]
    have hmax : max (germ q1.stage (fun k => (fn (q1 k) : ℝ))) (germ q1.stage (fun k => -(fr (q2 k) : ℝ))) =
        germ q1.stage (fun k => ((max (fn (q1 k)) (-(fr (q2 k))) : ℤ) : ℝ)) := by
      change hyMap₂ max _ _ = _
      rw [hyMap₂_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => by simp only [Int.cast_max, Int.cast_neg])
    rw [hmax]
    have hmin : min (germ q1.stage (fun k => (fr (q2 k) : ℝ))) (germ q1.stage (fun k => ((max (fn (q1 k)) (-(fr (q2 k))) : ℤ) : ℝ))) =
        germ q1.stage (fun k => ((min (fr (q2 k)) (max (fn (q1 k)) (-(fr (q2 k)))) : ℤ) : ℝ)) := by
      change hyMap₂ min _ _ = _
      rw [hyMap₂_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => by simp only [Int.cast_min])
    rw [hmin]
    constructor
    · rw [hyMap_germ, hyMap_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => by dsimp only; rw [Int.floor_intCast])
    · have hneg2 : -(germ q1.stage (fun k => ((min (fr (q2 k)) (max (fn (q1 k)) (-(fr (q2 k)))) : ℤ) : ℝ))) =
          germ q1.stage (fun k => ((-(min (fr (q2 k)) (max (fn (q1 k)) (-(fr (q2 k))))) : ℤ) : ℝ)) := by
        change hyMap (fun r : ℝ => -r) _ = _
        rw [hyMap_germ]; exact germ_eq.mpr (Eventually.of_forall fun k => by simp only [Int.cast_neg])
      rw [hneg2, hyMap_germ, hyMap_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => by dsimp only; rw [Int.floor_intCast])
  unfold dial pose
  split_ifs
  · exact ⟨(ht _).1, chop_bound _⟩
  · change hintToReal (hfloor (-(hard G).run (-x))) = -(hard G).run (-x) ∧ |-(hard G).run (-x)| ≤ hintToReal rawRad
    rw [abs_neg]
    exact ⟨(ht _).2, chop_bound _⟩

end Notch
end LaunchWind

/-! ## 3. `LaunchCore.Stock`: `pole`, `stepRay`, `launch`, `launchBay`, `dress`, `tune`, `horn`, `hornBay` -/

namespace LaunchCore
namespace Stock
open LaunchWind LaunchWind.Notch

variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T] {V : C.Obj} {pos : 0 < V.dim}
variable (z : Stock T pos)

/-- Scalar per layer, at nominal bin center (`Launch/Rocking.lean`). -/
def pole : z.tray.lab.Ray :=
  shiftZeroRay z.tray.lab (fun w => point G (level w)) (fun w => point_m G (level w))
    (internalComp (internal_point G) (internal_level T))

theorem pole_near : Ray.Near (pearl G) (z.cast full) z.pole := by
  refine (z.bounce_near (z.trim_near.mono (res_grow_of_le_L (i := 509100000) (j := 509300000) (by omega) (by omega)))).trans ?_
  have h : (z.bounce z.trim).d2 z.pole ≤ (bins G).ht * (bins G).ht := by
    unfold Ray.d2
    change ErXtrClean.ravg (fun w : z.tray.lab.Ω => ((z.bounce z.trim) w).d (z.pole w) ^ 2) / z.tray.lab.mass ≤ _
    have hmp : (0 : G.R) < z.tray.lab.mass := z.tray.lab.pos
    rw [div_le_iff₀ hmp]
    have hpt (w : z.tray.lab.Ω) : ((z.bounce z.trim) w).d (z.pole w) ^ 2 ≤ ((bins G).ht * (bins G).ht) * (z.tray.lab.V w).dim := by
      let X : Flag (z.tray.lab.V w) := sectorSee (z.piece w) ((bins G).trim (z.X full (ifst w)))
      have hw : X.Within (point G (level w) - tread) (point G (level w) + tread) := by
        have h1 := (bins G).within (ifst (isnd w)) (z.X full (ifst w)) (level w)
        have hEq : X = (bins G).trim (sectorSee (z.piece w) (z.X full (ifst w))) :=
          GradeOps.sectorSee_clamp (z.piece w) (z.X full (ifst w)) (bins G).a (bins G).b (bins G).ma (bins G).mb
        rw [hEq]; exact h1
      obtain ⟨Fr, cX⟩ := FrameMetric.frame_one X
      let c0 : Fr.Code (flagZero (z.tray.lab.V w)) := FrameMetric.codeZero Fr
      let cP : Fr.Code (z.pole w) := FrameMetric.codeShift c0 (point G (level w)) (point_m G (level w))
      change X.d (z.pole w) ^ 2 ≤ ((bins G).ht * (bins G).ht) * (z.tray.lab.V w).dim
      rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code cX cP, ← Fr.sum_mass, ← hsum_mul_left Fr.small _ (frame_mass_approx Fr)]
      refine hsum_le Fr.small (FrameMetric.frame_sq_sub_mul_mass_approx Fr cX cP) (approx_mul _ (frame_mass_approx Fr)) fun i => ?_
      rcases eq_or_lt_of_le (Fr.mass_nonneg i) with hm0 | hmpos
      · rw [← hm0, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ hmpos.le
        have hcP : cP.res i = res G (point G (level w)) := by
          change res G (c0.val i + point G (level w)) = _
          have h0 : c0.res i = 0 := FrameMetric.code_zero_val_canonical i
          rw [res_add_of_mod (c0.mod i) (point_m G (level w)), show res G (c0.val i) = 0 from h0, zero_add]
        have hbd := PlayBand.code_val_within_PB hw cX hmpos
        have hmt : G.Mod tread := q_inv_mod_deep G 509200000
        have hbd1 : res G (point G (level w)) - res G tread ≤ cX.res i := by
          rw [← res_sub_of_mod (point_m G (level w)) hmt]
          exact res_mono (mod_sub (point_m G (level w)) hmt) (cX.mod i) hbd.1
        have hbd2 : cX.res i ≤ res G (point G (level w)) + res G tread := by
          rw [← res_add_of_mod (point_m G (level w)) hmt]
          exact res_mono (cX.mod i) (mod_add (point_m G (level w)) hmt) hbd.2
        rw [hcP, bins_ht]
        have habs : |cX.res i - res G (point G (level w))| ≤ res G tread :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← sq_abs, ← sq]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have havg := ravg_mono (z.tray.lab.ray_d2_approx (z.bounce z.trim) z.pole)
      (approx_mul ((bins G).ht * (bins G).ht) z.tray.lab.dim_approx) hpt
    rwa [ravg_mul ((bins G).ht * (bins G).ht) z.tray.lab.dim_approx] at havg
  have hht_m : W1.Much (pearl G).val ((bins G).ht * (bins G).ht).val 1 := by
    have hm1 : W1.Much (pearl G).val ((Q 509200000)⁻¹ * (Q 509200000)⁻¹) 1 := by
      have hq := q_inv_much_res_L (G := G) (i := 509100000) (j := 509200000) (by omega) (by omega)
      have hpos : (0 : Hy ℝ) < Q 509200000 := lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)
      have hle1 : (Q 509200000 : Hy ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 509200000))
      have hle : (Q 509200000 : Hy ℝ)⁻¹ * (Q 509200000)⁻¹ ≤ (Q 509200000)⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.mpr hpos.le) hle1
      exact much_of_le_nonneg_L (mul_nonneg (inv_nonneg.mpr hpos.le) (inv_nonneg.mpr hpos.le)) hle hq
    have heq : (bins G).ht * (bins G).ht = res G ((Q 509200000)⁻¹ * (Q 509200000)⁻¹) := by
      change res G (Q 509200000)⁻¹ * res G (Q 509200000)⁻¹ = _
      exact (res_mul_of_mod (q_inv_mod_deep G 509200000) (q_inv_mod_deep G 509200000)).symm
    rw [heq]
    exact much_res_val_L (mod_mul (q_inv_mod_deep G 509200000) (q_inv_mod_deep G 509200000)) hm1
  exact much_of_res_le_L (Ray.d2_nonneg _ _) h hht_m

theorem cast_opp (r : Reads) : Ray.Near (pearl G) (z.cast r + z.cast (oppSet r)) z.pole := by
  let _ : HFinite Pairing := finite_prod
  have h : Rect r full (oppSet r) (emptySet Pairing) := by
    have h1 := rect_oppSet r full
    have h2 : oppSet full = emptySet Pairing := by
      apply hfinset_ext (ipair live (Classical.choice nonempty_bank)); intro u; rw [mem_oppSet_iff]
      exact ⟨fun h => (h (mem_full u)).elim, fun h => (mem_emptySet u h).elim⟩
    rwa [h2] at h1
  have k := (z.cast_thin h).near
  have hz0 : z.cast full + z.cast (emptySet Pairing) = z.cast full := by
    rw [z.cast_empty]; apply Ray.ext; intro w; exact flagAdd_zero_right _
  rw [hz0] at k
  exact k.trans z.pole_near

def stepRay (s : Bit) : z.tray.lab.Ray :=
  shiftZeroRay z.tray.lab (fun w => offset G s (level w) (notch w)) (fun w => offset_m G s (level w) (notch w))
    (internal_offset G (internalConst (Samples T) s) (internal_level T) (internal_notch T))

theorem legal_stepRay : LegalRayFam z.stepRay :=
  legalRayFam_shiftZero (E := z.tray.lab) (I := Bit)
    (f := fun s w => offset G s (level w) (notch w))
    (fun s w => offset_m G s (level w) (notch w))
    (internal_offset G (in_left (I := Bit) (J := Samples T))
      (internalComp (internal_level T) (in_right (I := Bit) (J := Samples T)))
      (internalComp (internal_notch T) (in_right (I := Bit) (J := Samples T))))

theorem step_mild (s : Bit) : (z.stepRay s).Mild (pearl G) := by
  have ha : (z.cast full).Mild (pearl G) :=
    grow_changeBase (res_grow_of_le_L (i := 506000000) (j := 509100000) (by omega) (by omega)) (z.cast_mild full)
  have hpole_m : z.pole.Mild (pearl G) := ha.near z.pole_near
  have h : (z.stepRay s).energy ≤ 2 * (z.pole.energy + 1) := by
    unfold Ray.energy Ray.pair
    have hpt (w : z.tray.lab.Ω) : Flag.pairCuts (z.stepRay s w).cut (z.stepRay s w).cut ≤
        2 * (Flag.pairCuts (z.pole w).cut (z.pole w).cut + (z.tray.lab.V w).dim) := by
      let Fr := (FrameMetric.frame_one (flagZero (z.tray.lab.V w))).1
      let c0 : Fr.Code (flagZero (z.tray.lab.V w)) := FrameMetric.codeZero Fr
      let cS : Fr.Code (z.stepRay s w) := FrameMetric.codeShift c0 (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))
      let cP : Fr.Code (z.pole w) := FrameMetric.codeShift c0 (point G (level w)) (point_m G (level w))
      rw [FrameMetric.flag_pair_code cS cS, FrameMetric.flag_pair_code cP cP, ← Fr.sum_mass]
      have h1 := FrameMetric.frame_mul_res_mul_mass_approx Fr cS cS
      have h2 := FrameMetric.frame_mul_res_mul_mass_approx Fr cP cP
      rw [← hsum_add Fr.small h2 (frame_mass_approx Fr), ← hsum_mul_left Fr.small 2 (approx_add h2 (frame_mass_approx Fr))]
      refine hsum_le Fr.small h1 (approx_mul 2 (approx_add h2 (frame_mass_approx Fr))) fun i => ?_
      have h0 : c0.res i = 0 := FrameMetric.code_zero_val_canonical i
      have hcS : cS.res i = res G (offset G s (level w) (notch w)) := by
        change res G (c0.val i + offset G s (level w) (notch w)) = _
        rw [res_add_of_mod (c0.mod i) (offset_m G s (level w) (notch w)), show res G (c0.val i) = 0 from h0, zero_add]
      have hcP : cP.res i = res G (point G (level w)) := by
        change res G (c0.val i + point G (level w)) = _
        rw [res_add_of_mod (c0.mod i) (point_m G (level w)), show res G (c0.val i) = 0 from h0, zero_add]
      rw [hcS, hcP]
      have hjm : G.Mod (jog (notch w)) := mod_of_abs_le (mod_one G) (by
        rw [abs_of_nonneg (jog_range _).1, abs_one]
        exact (jog_range _).2.trans (inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))))
      have hj_le1 : 0 ≤ res G (jog (notch w)) ∧ res G (jog (notch w)) ≤ 1 :=
        ⟨by rw [← res_zero]; exact res_mono (mod_zero G) hjm (jog_range _).1,
          by rw [← res_one]; exact res_mono hjm (mod_one G) ((jog_range _).2.trans (inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))))⟩
      have hsq : res G (offset G s (level w) (notch w)) * res G (offset G s (level w) (notch w)) ≤
          2 * (res G (point G (level w)) * res G (point G (level w)) + 1) := by
        unfold offset; split_ifs
        · nlinarith [hj_le1.1, hj_le1.2, sq_nonneg (res G (point G (level w)))]
        · rw [res_neg_of_mod (mod_add (point_m G (level w)) hjm), res_add_of_mod (point_m G (level w)) hjm]
          nlinarith [sq_nonneg (res G (point G (level w)) - res G (jog (notch w))), hj_le1.1, hj_le1.2]
      calc res G (offset G s (level w) (notch w)) * res G (offset G s (level w) (notch w)) * Fr.mass i
          ≤ 2 * (res G (point G (level w)) * res G (point G (level w)) + 1) * Fr.mass i :=
            mul_le_mul_of_nonneg_right hsq (Fr.mass_nonneg i)
        _ = 2 * (res G (point G (level w)) * res G (point G (level w)) * Fr.mass i + Fr.mass i) := by ring
    have havg := ravg_mono (z.tray.lab.ray_pair_approx (z.stepRay s) (z.stepRay s))
      (approx_mul 2 (approx_add (z.tray.lab.ray_pair_approx z.pole z.pole) z.tray.lab.dim_approx)) hpt
    rw [ravg_mul 2 (approx_add (z.tray.lab.ray_pair_approx z.pole z.pole) z.tray.lab.dim_approx),
      ravg_add (z.tray.lab.ray_pair_approx z.pole z.pole) z.tray.lab.dim_approx] at havg
    have hdiv := div_le_div_of_nonneg_right havg z.tray.lab.pos.le
    have hmass_ne : z.tray.lab.mass ≠ 0 := z.tray.lab.pos.ne'
    have heq : 2 * (ErXtrClean.ravg (fun w : z.tray.lab.Ω => Flag.pairCuts (z.pole w).cut (z.pole w).cut) + z.tray.lab.mass) / z.tray.lab.mass =
        2 * (ErXtrClean.ravg (fun w : z.tray.lab.Ω => Flag.pairCuts (z.pole w).cut (z.pole w).cut) / z.tray.lab.mass + 1) := by
      field_simp [hmass_ne]
    change ErXtrClean.ravg (fun w : z.tray.lab.Ω => Flag.pairCuts (z.stepRay s w).cut (z.stepRay s w).cut) / z.tray.lab.mass ≤
      2 * (ErXtrClean.ravg (fun w : z.tray.lab.Ω => Flag.pairCuts (z.pole w).cut (z.pole w).cut) + z.tray.lab.mass) / z.tray.lab.mass at hdiv
    change ErXtrClean.ravg (fun w : z.tray.lab.Ω => Flag.pairCuts (z.stepRay s w).cut (z.stepRay s w).cut) / z.tray.lab.mass ≤
      2 * (ErXtrClean.ravg (fun w : z.tray.lab.Ω => Flag.pairCuts (z.pole w).cut (z.pole w).cut) / z.tray.lab.mass + 1)
    rwa [heq] at hdiv
  have hnn : 0 ≤ (z.stepRay s).energy := Ray.energy_nonneg _
  have hrhs_gr : W1.Grow (pearl G).val (2 * (z.pole.energy + 1)).val 1 := by
    have h2 : (2 : G.R) = res G 2 := by
      rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
    have heq : 2 * (z.pole.energy + 1) = res G (2 * (z.pole.energy.val + 1)) := by
      calc 2 * (z.pole.energy + 1)
          = res G 2 * (res G z.pole.energy.val + res G 1) := by
            rw [h2, res_one]; exact congrArg (res G 2 * ·) (congrArg (· + 1) (res_val z.pole.energy).symm)
        _ = res G 2 * res G (z.pole.energy.val + 1) :=
            congrArg (res G 2 * ·) (res_add_of_mod (mod_mem z.pole.energy.property) (mod_one G)).symm
        _ = res G (2 * (z.pole.energy.val + 1)) :=
            (res_mul_of_mod (mod_two G) (mod_add (mod_mem z.pole.energy.property) (mod_one G))).symm
    rw [heq]
    have hg2 : W1.Grow (pearl G).val 2 1 := by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)
    exact grow_res_of_mod_L (mod_mul (mod_two G) (mod_add (mod_mem z.pole.energy.property) (mod_one G))) (grow_mul_one_L hg2 (grow_add hpole_m (grow_one _)))
  have hnn' : (0 : Hy ℝ) ≤ (z.stepRay s).energy.val := hnn
  have h' : (z.stepRay s).energy.val ≤ (2 * (z.pole.energy + 1)).val := h
  exact grow_of_abs_le_L hrhs_gr (by rw [abs_of_nonneg hnn', abs_of_nonneg (hnn'.trans h')]; exact h')

theorem step_pair (U W : z.tray.lab.Ray) (s : Bit) :
    U.pair (W + z.stepRay s) = U.pair W + U.pair (z.stepRay s) := by
  unfold Ray.pair Lab.mean
  rw [← add_div, ← ravg_add (z.tray.lab.ray_pair_approx U W) (z.tray.lab.ray_pair_approx U (z.stepRay s))]
  refine congrArg (· / z.tray.lab.mass) (congrArg ErXtrClean.ravg (funext fun w => ?_))
  change Flag.pairCuts (U w).cut (flagAdd (W w) (flagShift (flagZero (z.tray.lab.V w)) (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w)))).cut = _
  rw [flag_add_shift]
  obtain ⟨Fr, cU, cW⟩ := FrameMetric.frame_two (U w) (W w)
  let c0 : Fr.Code (flagZero (z.tray.lab.V w)) := FrameMetric.codeZero Fr
  let cWS : Fr.Code (flagShift (W w) (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))) :=
    FrameMetric.codeShift cW (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))
  let cS : Fr.Code (z.stepRay s w) :=
    FrameMetric.codeShift c0 (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))
  rw [FrameMetric.flag_pair_code cU cWS, FrameMetric.flag_pair_code cU cW, FrameMetric.flag_pair_code cU cS,
    ← hsum_add Fr.small (FrameMetric.frame_mul_res_mul_mass_approx Fr cU cW) (FrameMetric.frame_mul_res_mul_mass_approx Fr cU cS)]
  refine congrArg (hsum (I := Fr.index)) (funext fun i => ?_)
  have h0 : c0.res i = 0 := FrameMetric.code_zero_val_canonical i
  have hcWS : cWS.res i = cW.res i + res G (offset G s (level w) (notch w)) := by
    change res G (cW.val i + offset G s (level w) (notch w)) = _; exact res_add_of_mod (cW.mod i) (offset_m G s (level w) (notch w))
  have hcS : cS.res i = res G (offset G s (level w) (notch w)) := by
    change res G (c0.val i + offset G s (level w) (notch w)) = _
    rw [res_add_of_mod (c0.mod i) (offset_m G s (level w) (notch w)), show res G (c0.val i) = 0 from h0, zero_add]
  rw [hcWS, hcS]; ring

theorem step_pair' (U W : z.tray.lab.Ray) (s : Bit) :
    (W + z.stepRay s).pair U = W.pair U + (z.stepRay s).pair U := by
  rw [Ray.pair_comm, Ray.pair_comm W, Ray.pair_comm (z.stepRay s)]
  exact z.step_pair U W s

theorem step_add (U W : z.tray.lab.Ray) (s : Bit) :
    (z.stepRay s).pair (U + W) = (z.stepRay s).pair U + (z.stepRay s).pair W := by
  unfold Ray.pair Lab.mean
  rw [← add_div, ← ravg_add (z.tray.lab.ray_pair_approx (z.stepRay s) U) (z.tray.lab.ray_pair_approx (z.stepRay s) W)]
  refine congrArg (· / z.tray.lab.mass) (congrArg ErXtrClean.ravg (funext fun w => ?_))
  have hconst_pair (X : Flag (z.tray.lab.V w)) :
      Flag.pairCuts (z.stepRay s w).cut X.cut = res G (offset G s (level w) (notch w)) * flagTr X := by
    obtain ⟨Fr, cX⟩ := FrameMetric.frame_one X
    let c0 : Fr.Code (flagZero (z.tray.lab.V w)) := FrameMetric.codeZero Fr
    let cS : Fr.Code (z.stepRay s w) := FrameMetric.codeShift c0 (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))
    rw [FrameMetric.flag_pair_code cS cX, flagTr_code cX]
    dsimp only [Frame.Code.res]
    rw [← hsum_mul_left Fr.small _ (frame_res_mul_mass_approx Fr cX.val cX.internal cX.mod)]
    refine congrArg (hsum (I := Fr.index)) (funext fun i => ?_)
    have h0 : c0.res i = 0 := FrameMetric.code_zero_val_canonical i
    have hcS : res G (cS.val i) = res G (offset G s (level w) (notch w)) := by
      change res G (c0.val i + offset G s (level w) (notch w)) = _
      rw [res_add_of_mod (c0.mod i) (offset_m G s (level w) (notch w)), show res G (c0.val i) = 0 from h0, zero_add]
    rw [hcS, mul_assoc]
  change Flag.pairCuts (z.stepRay s w).cut (flagAdd (U w) (W w)).cut = _
  rw [hconst_pair (flagAdd (U w) (W w)), hconst_pair (U w), hconst_pair (W w), flagTr_add, mul_add]

theorem step_cancel (U : z.tray.lab.Ray) (s : Bit) :
    U.pair (z.stepRay s) + U.pair (z.stepRay (rev s)) = -U.pair z.pole := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  unfold Ray.pair Lab.mean
  rw [← add_div, ← add_div,
    ← ravg_add (z.tray.lab.ray_pair_approx U (z.stepRay s)) (z.tray.lab.ray_pair_approx U (z.stepRay (rev s))),
    ← ravg_add (approx_add (z.tray.lab.ray_pair_approx U (z.stepRay s)) (z.tray.lab.ray_pair_approx U (z.stepRay (rev s)))) (z.tray.lab.ray_pair_approx U z.pole)]
  have hpt (w : z.tray.lab.Ω) : Flag.pairCuts (U w).cut (z.stepRay s w).cut +
      Flag.pairCuts (U w).cut (z.stepRay (rev s) w).cut + Flag.pairCuts (U w).cut (z.pole w).cut = 0 := by
    have hcp (c : Hy ℝ) (mc : G.Mod c) :
        Flag.pairCuts (U w).cut (flagShift (flagZero (z.tray.lab.V w)) c mc).cut = res G c * flagTr (U w) := by
      obtain ⟨Fr, cU⟩ := FrameMetric.frame_one (U w)
      let c0 : Fr.Code (flagZero (z.tray.lab.V w)) := FrameMetric.codeZero Fr
      let cC : Fr.Code (flagShift (flagZero (z.tray.lab.V w)) c mc) := FrameMetric.codeShift c0 c mc
      rw [FrameMetric.flag_pair_code cU cC, flagTr_code cU]
      dsimp only [Frame.Code.res]
      rw [← hsum_mul_left Fr.small _ (frame_res_mul_mass_approx Fr cU.val cU.internal cU.mod)]
      refine congrArg (hsum (I := Fr.index)) (funext fun i => ?_)
      have h0 : c0.res i = 0 := FrameMetric.code_zero_val_canonical i
      have hcC : res G (cC.val i) = res G c := by
        change res G (c0.val i + c) = _
        rw [res_add_of_mod (c0.mod i) mc, show res G (c0.val i) = 0 from h0, zero_add]
      rw [hcC]; ring
    have h1 := hcp (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))
    have h2 := hcp (offset G (rev s) (level w) (notch w)) (offset_m G (rev s) (level w) (notch w))
    have h3 := hcp (point G (level w)) (point_m G (level w))
    change Flag.pairCuts (U w).cut (flagShift (flagZero (z.tray.lab.V w)) (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))).cut +
      Flag.pairCuts (U w).cut (flagShift (flagZero (z.tray.lab.V w)) (offset G (rev s) (level w) (notch w)) (offset_m G (rev s) (level w) (notch w))).cut +
      Flag.pairCuts (U w).cut (flagShift (flagZero (z.tray.lab.V w)) (point G (level w)) (point_m G (level w))).cut = 0
    rw [h1, h2, h3]
    have hsum0 : res G (offset G s (level w) (notch w)) + res G (offset G (rev s) (level w) (notch w)) + res G (point G (level w)) = 0 := by
      have hjm : G.Mod (jog (notch w)) := mod_of_abs_le (mod_one G) (by
        rw [abs_of_nonneg (jog_range _).1, abs_one]
        exact (jog_range _).2.trans (inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))))
      rcases signs s with rfl | rfl
      · unfold offset; rw [ite_eq_left rfl, rev_plus, ite_eq_right minus_ne,
          res_neg_of_mod (mod_add (point_m G _) hjm), res_add_of_mod (point_m G _) hjm]; ring
      · unfold offset; rw [ite_eq_right minus_ne, rev_minus, ite_eq_left rfl,
          res_neg_of_mod (mod_add (point_m G _) hjm), res_add_of_mod (point_m G _) hjm]; ring
    calc res G (offset G s (level w) (notch w)) * flagTr (U w) +
          res G (offset G (rev s) (level w) (notch w)) * flagTr (U w) +
          res G (point G (level w)) * flagTr (U w)
        = (res G (offset G s (level w) (notch w)) + res G (offset G (rev s) (level w) (notch w)) + res G (point G (level w))) * flagTr (U w) := by ring
      _ = 0 := by rw [hsum0, zero_mul]
  have hzero : (fun w : z.tray.lab.Ω => Flag.pairCuts (U w).cut (z.stepRay s w).cut +
      Flag.pairCuts (U w).cut (z.stepRay (rev s) w).cut + Flag.pairCuts (U w).cut (z.pole w).cut) = fun _ => 0 :=
    funext hpt
  rw [hzero, ErXtrClean.ravg_const, zero_div]

def launch (r : Reads) (s : Bit) : z.tray.lab.Ray := z.cast r + z.stepRay s

theorem legal_launch : LegalRayFam (I := ProdObj Reads Bit) (fun p => z.launch (ifst p) (isnd p)) :=
  legalRayFam_add_shift (z.legal_cast.comp (StackOps.internal_ifst Reads Bit))
    (a := fun p w => offset G (isnd p) (level w) (notch w))
    (fun p w => offset_m G (isnd p) (level w) (notch w))
    (internal_offset G (internalComp (StackOps.internal_isnd Reads Bit) (in_left (I := ProdObj Reads Bit) (J := Samples T)))
      (internalComp (internal_level T) (in_right (I := ProdObj Reads Bit) (J := Samples T)))
      (internalComp (internal_notch T) (in_right (I := ProdObj Reads Bit) (J := Samples T))))
    (S := fun p => z.stepRay (isnd p)) (fun _ _ => rfl)

theorem launch_mild (r : Reads) (s : Bit) : (z.launch r s).Mild (pearl G) :=
  Ray.Mild.add (grow_changeBase (res_grow_of_le_L (i := 506000000) (j := 509100000) (by omega) (by omega)) (z.cast_mild r)) (z.step_mild s)

theorem launch_pair (t : Reads) (u : Bit) (r : Reads) :
    W1.AlmostEq (pearl G).val ((z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.cast (oppSet r))).val
      ((z.launch t u).pair z.pole).val := by
  let _ : HFinite Pairing := finite_prod
  have p := (z.cast_thin (rect_oppSet r t)).pair
  have h := (z.cast_opp r).pair_r (z.launch_mild t u)
  have hrew : (z.launch t u).pair (z.cast r + z.cast (oppSet r)) =
      (z.cast t).pair (z.cast r + z.cast (oppSet r)) + (z.stepRay u).pair (z.cast r) + (z.stepRay u).pair (z.cast (oppSet r)) := by
    unfold launch; rw [z.step_pair', z.step_add]; ring
  have hrew2 : (z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.cast (oppSet r)) =
      ((z.cast t).pair (z.cast r) + (z.cast t).pair (z.cast (oppSet r))) +
      (z.stepRay u).pair (z.cast r) + (z.stepRay u).pair (z.cast (oppSet r)) := by
    unfold launch; rw [z.step_pair', z.step_pair']; ring
  have hsub : (z.launch t u).pair (z.cast r + z.cast (oppSet r)) -
      ((z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.cast (oppSet r))) =
      (z.cast t).pair (z.cast r + z.cast (oppSet r)) - ((z.cast t).pair (z.cast r) + (z.cast t).pair (z.cast (oppSet r))) := by
    rw [hrew, hrew2]; ring
  have h1 : W1.AlmostEq (pearl G).val ((z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.cast (oppSet r))).val
      ((z.launch t u).pair (z.cast r + z.cast (oppSet r))).val :=
    almostEq_symm_L (almostEq_of_res_sub_L (by rw [hsub]; exact res_sub_of_almostEq_L p))
  exact almostEq_trans_L h1 h

theorem launch_split (t : Reads) (u : Bit) (r : Reads) (s : Bit) :
    Ray.Splits (pearl G) (z.launch t u) (z.launch r s) (z.launch (oppSet r) (rev s)) := by
  change W1.AlmostEq (pearl G).val ((z.launch t u).pair (z.cast r + z.stepRay s) +
      (z.launch t u).pair (z.cast (oppSet r) + z.stepRay (rev s))).val 0
  rw [z.step_pair, z.step_pair]
  have hrew : (z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.stepRay s) +
      ((z.launch t u).pair (z.cast (oppSet r)) + (z.launch t u).pair (z.stepRay (rev s))) =
      ((z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.cast (oppSet r))) - (z.launch t u).pair z.pole := by
    have hc := z.step_cancel (z.launch t u) s
    linarith only [hc]
  rw [hrew]
  have hm := res_sub_of_almostEq_L (z.launch_pair t u r)
  change W1.Much (pearl G).val (_ - 0) 1
  rwa [sub_zero]

private theorem oppSet_oppSet_reads (r : Reads) : oppSet (oppSet r) = r := by
  let _ : HFinite Pairing := finite_prod
  apply hfinset_ext (ipair live (Classical.choice nonempty_bank)); intro u
  rw [mem_oppSet_iff, mem_oppSet_iff, not_not]

def launchBay : Bay z.tray.lab (pearl G) where
  seed x y := ∃ r s, z.launch r s = x ∧ z.launch (oppSet r) (rev s) = y
  symm := by
    let _ : HFinite Pairing := finite_prod
    rintro _ _ ⟨r, s, rfl, rfl⟩
    exact ⟨oppSet r, rev s, rfl, by rw [oppSet_oppSet_reads, rev_rev]⟩
  mild := by
    rintro _ _ ⟨r, s, rfl, rfl⟩
    exact z.launch_mild r s
  splits := by
    rintro _ _ _ _ ⟨t, u, rfl, rfl⟩ ⟨r, s, rfl, rfl⟩
    exact z.launch_split t u r s

theorem launch_beam (r : Reads) (s : Bit) :
    z.launchBay.Beam (z.launch r s) (z.launch (oppSet r) (rev s)) :=
  z.launchBay.beam ⟨r, s, rfl, rfl⟩

/-! ## 4. `Launch/Wind`: `dress`, `tune`, `horn`, `hornBay` -/

abbrev dress {W : C.Obj} (f : Curve G) (s : Bit) (j : Level) (k : Hy ℕ) (X : Flag W) : Flag W :=
  flagRescore (flagShift X (offset G s j k) (offset_m G s j k)) f.run f.mono (fun hm => f.mod hm) f.internal

private theorem eqMod_mul_W {G : Scale} {a b : Hy ℝ} {x y : G.R}
    (ha : G.EqMod a x.val) (hb : G.EqMod b y.val) : G.EqMod (a * b) (x * y).val := by
  have ma : G.Mod a := by
    have h1 := mod_add (mod_of_tiny ha) (mod_mem x.property)
    change G.Mod ((a - x.val) + x.val) at h1; rwa [sub_add_cancel] at h1
  have h1 : G.Tiny (a * b - x.val * y.val) := by
    rw [show a * b - x.val * y.val = (a - x.val) * b + x.val * (b - y.val) by ring]
    have mb : G.Mod b := by
      have h2 := mod_add (mod_of_tiny hb) (mod_mem y.property)
      change G.Mod ((b - y.val) + y.val) at h2; rwa [sub_add_cancel] at h2
    exact tiny_add (tiny_mul_mod ha mb) (by rw [mul_comm]; exact tiny_mul_mod hb (mod_mem x.property))
  have h2 : G.Tiny (x.val * y.val - (x * y).val) := by
    have h : G.Tiny (x.val * y.val - (res G (x.val * y.val)).val) :=
      res_approx (mod_mul (mod_mem x.property) (mod_mem y.property))
    have heq : res G (x.val * y.val) = x * y :=
      (res_mul_of_mod (mod_mem x.property) (mod_mem y.property)).trans (congrArg₂ (· * ·) (res_val x) (res_val y))
    rwa [heq] at h
  have htot := tiny_add h1 h2
  rwa [sub_add_sub_cancel] at htot

private theorem res_sq_sub_le_sub_W {G : Scale} {a b c : Hy ℝ}
    (ma : G.Mod a) (mb : G.Mod b) (mc : G.Mod c)
    (h : (a - b) ^ 2 ≤ c - a) : (res G a - res G b) ^ 2 ≤ res G c - res G a := by
  rw [← res_sub_of_mod ma mb, ← res_pow2_of_mod (mod_sub ma mb), ← res_sub_of_mod mc ma]
  exact res_mono (mod_pow2 (mod_sub ma mb)) (mod_sub mc ma) h

private theorem overhead {W : C.Obj} (s : Bit) (j : Level) (X : Flag W) :
    ErXtrClean.ravg (fun k : Jog =>
      (dress (dial G s) s j (hval k) X).d (dress (wind G s) s j (hval k) X) ^ 2) ≤
      (2 * res G (hintToReal rawRad) / res G (hnatToReal skips)) * W.dim := by
  let d (k : Hy ℕ) : G.R := flagTr (dress (dial G s) s j k X)
  let t (k : Hy ℕ) : G.R := if s = plus then d k else -d k
  obtain ⟨Fr, cX⟩ := FrameMetric.frame_one X
  let hcode_d (k : Hy ℕ) : Fr.Code (dress (dial G s) s j k X) :=
    FrameMetric.codeRescore (FrameMetric.codeShift cX (offset G s j k) (offset_m G s j k))
      (dial G s).run (dial G s).mono (fun hm => (dial G s).mod hm) (dial G s).internal
  let hcode_w (k : Hy ℕ) : Fr.Code (dress (wind G s) s j k X) :=
    FrameMetric.codeRescore (FrameMetric.codeShift cX (offset G s j k) (offset_m G s j k))
      (wind G s).run (wind G s).mono (fun hm => (wind G s).mod hm) (wind G s).internal
  have hval_d_int : IsInternal (A := ProdObj (fixed ℕ) Fr.index) (B := fixed ℝ)
      (fun p => (dial G s).run (cX.val (right p) + offset G s j (left p))) :=
    internalComp (internal_dial_fn G s)
      (internal_real_add (internalComp cX.internal in_right)
        (internal_offset G (internalConst _ s) (internalConst _ j) in_left))
  have hval_w_int : IsInternal (A := ProdObj (fixed ℕ) Fr.index) (B := fixed ℝ)
      (fun p => (wind G s).run (cX.val (right p) + offset G s j (left p))) :=
    internalComp (internal_wind_fn G s)
      (internal_real_add (internalComp cX.internal in_right)
        (internal_offset G (internalConst _ s) (internalConst _ j) in_left))
  have hprod_d : ∃ u, Approx (I := ProdObj (fixed ℕ) Fr.index)
      (fun p => res G ((dial G s).run (cX.val (right p) + offset G s j (left p))) * Fr.mass (right p)) u := by
    obtain ⟨u1, hu1⟩ := hval_d_int
    obtain ⟨u2, hu2⟩ := frame_mass_approx Fr
    obtain ⟨u2', hu2'⟩ := internalComp ⟨u2, rfl⟩ (in_right (I := fixed ℕ) (J := Fr.index))
    obtain ⟨u3, hu3⟩ := internal_real_mul ⟨u1, rfl⟩ ⟨u2', rfl⟩
    refine ⟨u3, fun p => ?_⟩
    have hm1 := (dial G s).mod (mod_add (cX.mod (right p)) (offset_m G s j (left p)))
    have h1 : G.EqMod (ieval u1 p) (res G ((dial G s).run (cX.val (right p) + offset G s j (left p)))).val := by
      rw [← congrFun hu1 p]; exact res_approx hm1
    have h2 : G.EqMod (ieval u2' p) (Fr.mass (right p)).val := by rw [← congrFun hu2' p]; exact hu2 (right p)
    have hmul := eqMod_mul_W h1 h2
    change G.EqMod (ieval u3 p) (res G ((dial G s).run (cX.val (right p) + offset G s j (left p))) * Fr.mass (right p)).val
    rw [← congrFun hu3 p]
    exact hmul
  obtain ⟨ud, hud⟩ := approx_hsum Fr.small hprod_d
  have hd_app : ∀ k : Hy ℕ, G.EqMod (ieval ud k) (d k).val := fun k => by
    have hk := hud k; dsimp only at hk ⊢
    have heq : d k = hsum (I := Fr.index) (fun i => res G ((dial G s).run (cX.val (right (zip k i)) + offset G s j (left (zip k i)))) * Fr.mass (right (zip k i))) := by
      unfold d; rw [flagTr_code (hcode_d k)]
      exact congrArg (hsum (I := Fr.index)) (funext fun i => by simp only [left_zip, right_zip]; rfl)
    rwa [heq]
  have ht_app : ∃ ut : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, G.EqMod (ieval ut k) (t k).val := by
    by_cases hs : s = plus
    · refine ⟨ud, fun k => ?_⟩; unfold t; rw [ite_eq_left hs]; exact hd_app k
    · obtain ⟨un, hun⟩ := internal_real_sub (internalConst (fixed ℕ) (0 : Hy ℝ)) ⟨ud, rfl⟩
      refine ⟨un, fun k => ?_⟩
      unfold t; rw [ite_eq_right hs]
      have h1 : ieval un k = -(ieval ud k) := by rw [← congrFun hun k]; ring
      change G.Tiny (ieval un k - (-d k).val)
      rw [h1]
      have hneg := tiny_neg (hd_app k)
      change G.Tiny (-(ieval ud k - (d k).val)) at hneg
      have heq : -(ieval ud k) - (-d k).val = -(ieval ud k - (d k).val) := by
        change -(ieval ud k) - -(d k).val = _; ring
      rwa [heq]
  obtain ⟨ut, hut⟩ := ht_app
  have hsq_prod : ∃ u, Approx (I := ProdObj Jog Fr.index)
      (fun p => ((hcode_d (hval (left p))).res (right p) - (hcode_w (hval (left p))).res (right p)) ^ 2 * Fr.mass (right p)) u := by
    obtain ⟨u1, hu1⟩ := internalComp hval_d_int (zip_internal (internalComp (hval_internal skips) (in_left (I := Jog) (J := Fr.index))) (in_right (I := Jog) (J := Fr.index)))
    obtain ⟨u2, hu2⟩ := internalComp hval_w_int (zip_internal (internalComp (hval_internal skips) (in_left (I := Jog) (J := Fr.index))) (in_right (I := Jog) (J := Fr.index)))
    obtain ⟨um, hum⟩ := frame_mass_approx Fr
    obtain ⟨um', hum'⟩ := internalComp ⟨um, rfl⟩ (in_right (I := Jog) (J := Fr.index))
    obtain ⟨udiff, hudiff⟩ := internal_real_sub ⟨u1, rfl⟩ ⟨u2, rfl⟩
    obtain ⟨usq, husq⟩ := internal_real_mul ⟨udiff, rfl⟩ ⟨udiff, rfl⟩
    obtain ⟨uf, huf⟩ := internal_real_mul ⟨usq, rfl⟩ ⟨um', rfl⟩
    refine ⟨uf, fun p => ?_⟩
    let dk : G.R := (hcode_d (hval (left p))).res (right p)
    let wk : G.R := (hcode_w (hval (left p))).res (right p)
    have hm1 := (dial G s).mod (mod_add (cX.mod (right p)) (offset_m G s j (hval (left p))))
    have hm2 := (wind G s).mod (mod_add (cX.mod (right p)) (offset_m G s j (hval (left p))))
    have h1 : G.EqMod (ieval u1 p) dk.val := by
      rw [← congrFun hu1 p, left_zip, right_zip]; exact res_approx hm1
    have h2 : G.EqMod (ieval u2 p) wk.val := by
      rw [← congrFun hu2 p, left_zip, right_zip]; exact res_approx hm2
    have hsub : G.EqMod (ieval udiff p) (dk - wk).val := by
      have hdiff_eq : (ieval udiff p : Hy ℝ) = ieval u1 p - ieval u2 p := (congrFun hudiff p).symm
      change G.Tiny (ieval udiff p - (dk - wk).val)
      rw [hdiff_eq]
      have hsub_t : G.Tiny (dk.val - wk.val - (dk - wk).val) := by
        have h : G.Tiny (dk.val - wk.val - (res G (dk.val - wk.val)).val) :=
          res_approx (mod_sub (mod_mem dk.property) (mod_mem wk.property))
        have heq : res G (dk.val - wk.val) = dk - wk :=
          (res_sub_of_mod (mod_mem dk.property) (mod_mem wk.property)).trans (congrArg₂ (· - ·) (res_val dk) (res_val wk))
        rwa [heq] at h
      have h12 : G.Tiny ((ieval u1 p - ieval u2 p) - (dk.val - wk.val)) := by
        rw [show (ieval u1 p - ieval u2 p) - (dk.val - wk.val) = (ieval u1 p - dk.val) + -(ieval u2 p - wk.val) by ring]
        exact tiny_add h1 (tiny_neg h2)
      have htot := tiny_add h12 hsub_t
      rwa [sub_add_sub_cancel] at htot
    have hsq_e : G.EqMod (ieval usq p) ((dk - wk) ^ 2).val := by
      have hsq_eq : (ieval usq p : Hy ℝ) = ieval udiff p * ieval udiff p := (congrFun husq p).symm
      change G.EqMod (ieval usq p) ((dk - wk) ^ 2).val
      rw [hsq_eq, sq]
      exact eqMod_mul_W hsub hsub
    have hmass_e : G.EqMod (ieval um' p) (Fr.mass (right p)).val := by rw [← congrFun hum' p]; exact hum (right p)
    have hf_eq : (ieval uf p : Hy ℝ) = ieval usq p * ieval um' p := (congrFun huf p).symm
    change G.EqMod (ieval uf p) (((dk - wk) ^ 2) * Fr.mass (right p)).val
    rw [hf_eq]
    exact eqMod_mul_W hsq_e hmass_e
  obtain ⟨uJ, huJ⟩ := approx_hsum Fr.small hsq_prod
  have hJ_app : ∃ u, Approx (I := Jog) (fun k => (dress (dial G s) s j (hval k) X).d (dress (wind G s) s j (hval k) X) ^ 2) u :=
    ⟨uJ, fun k => by
      have hk := huJ k; dsimp only at hk ⊢
      rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code (hcode_d (hval k)) (hcode_w (hval k))]
      have heq : hsum (I := Fr.index) (fun i => ((hcode_d (hval k)).res i - (hcode_w (hval k)).res i) ^ 2 * Fr.mass i) =
          hsum (I := Fr.index) (fun i => ((hcode_d (hval (left (zip k i)))).res (right (zip k i)) - (hcode_w (hval (left (zip k i)))).res (right (zip k i))) ^ 2 * Fr.mass (right (zip k i))) :=
        congrArg (hsum (I := Fr.index)) (funext fun i => by rw [left_zip, right_zip])
      rwa [heq]⟩
  have hstep_app : ∃ u, Approx (I := Jog) (fun k => t (hval k + 1) - t (hval k)) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal skips) (internalConst Jog (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨ut, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u2, hu2⟩ := internalComp ⟨ut, rfl⟩ (hval_internal skips)
    exact approx_sub ⟨u1, fun k => by rw [← congrFun hu1 k, ← congrFun hus k]; exact hut _⟩
      ⟨u2, fun k => by rw [← congrFun hu2 k]; exact hut _⟩
  rw [ravg_eq_hsum_div (small_jog G) hJ_app, card_fin, div_mul_eq_mul_div]
  have hsk_pos : (0 : G.R) < res G (hnatToReal skips) := by
    have h2 : (2 : G.R) ≤ res G (hnatToReal skips) := by
      rw [show (2 : G.R) = res G 2 from by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring]
      exact res_mono (mod_two G) (q_mod_deep (by omega)) (q_ge_two 509050000)
    linarith
  refine div_le_div_of_nonneg_right ?_ hsk_pos.le
  have htel := hsum_hFin_step (q_mod_deep (G := G) (i := 509050000) (by omega)) (f := t) (fun k _ => hut k)
  refine le_trans (b := t skips - t 0) ?_ ?_
  · rw [← htel]
    refine hsum_le (small_jog G) hJ_app hstep_app fun k => ?_
    rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code (hcode_d (hval k)) (hcode_w (hval k))]
    have ha1 := frame_res_mul_mass_approx Fr (hcode_d (hval k + 1)).val (hcode_d (hval k + 1)).internal (hcode_d (hval k + 1)).mod
    have ha0 := frame_res_mul_mass_approx Fr (hcode_d (hval k)).val (hcode_d (hval k)).internal (hcode_d (hval k)).mod
    have hsub_tr : t (hval k + 1) - t (hval k) =
        hsum (I := Fr.index) (fun i =>
          (if s = plus then (hcode_d (hval k + 1)).res i - (hcode_d (hval k)).res i
           else (hcode_d (hval k)).res i - (hcode_d (hval k + 1)).res i) * Fr.mass i) := by
      unfold t d
      rw [flagTr_code (hcode_d (hval k + 1)), flagTr_code (hcode_d (hval k))]
      split_ifs
      · dsimp only [Frame.Code.res]; rw [← hsum_sub Fr.small ha1 ha0]; exact congrArg (hsum (I := Fr.index)) (funext fun i => by ring)
      · dsimp only [Frame.Code.res]; rw [neg_sub_neg, ← hsum_sub Fr.small ha0 ha1]; exact congrArg (hsum (I := Fr.index)) (funext fun i => by ring)
    rw [hsub_tr]
    have hR_app : ∃ u, Approx (I := Fr.index) (fun i =>
        (if s = plus then (hcode_d (hval k + 1)).res i - (hcode_d (hval k)).res i
         else (hcode_d (hval k)).res i - (hcode_d (hval k + 1)).res i) * Fr.mass i) u := by
      split_ifs
      · obtain ⟨u, hu⟩ := approx_sub ha1 ha0; exact ⟨u, fun i => by have hi := hu i; dsimp only [Frame.Code.res] at hi ⊢; rwa [sub_mul]⟩
      · obtain ⟨u, hu⟩ := approx_sub ha0 ha1; exact ⟨u, fun i => by have hi := hu i; dsimp only [Frame.Code.res] at hi ⊢; rwa [sub_mul]⟩
    refine hsum_le Fr.small (FrameMetric.frame_sq_sub_mul_mass_approx Fr (hcode_d (hval k)) (hcode_w (hval k))) hR_app fun i => ?_
    refine mul_le_mul_of_nonneg_right ?_ (Fr.mass_nonneg i)
    have hjm (n : Hy ℕ) : G.Mod (jog n) := mod_of_abs_le (mod_one G) (by
      rw [abs_of_nonneg (jog_range n).1, abs_one]
      exact (jog_range n).2.trans (inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))))
    by_cases hs : s = plus
    · rw [ite_eq_left hs]
      set x0 : Hy ℝ := cX.val i + jog (hval k)
      set x1 : Hy ℝ := cX.val i + jog (hval k + 1)
      have hpay : (chop (hintToReal (hfloor (K * x0))) - chop (run (K * x0))) ^ 2 ≤
          chop (hintToReal (hfloor (K * x1))) - chop (hintToReal (hfloor (K * x0))) :=
        pay (by rw [mul_add, mul_add, jog_step]; ring)
      have hd0 : (hcode_d (hval k)).res i = res G (chop (hintToReal (hfloor (K * x0)))) := by
        change res G ((Notch.dial G s).run (cX.val i + offset G s j (hval k))) = _
        unfold Notch.dial pose offset; rw [ite_eq_left hs, ite_eq_left hs]; rfl
      have hw0 : (hcode_w (hval k)).res i = res G (chop (run (K * x0))) := by
        change res G ((wind G s).run (cX.val i + offset G s j (hval k))) = _
        unfold wind pose offset; rw [ite_eq_left hs, ite_eq_left hs]; rfl
      have hd1 : (hcode_d (hval k + 1)).res i = res G (chop (hintToReal (hfloor (K * x1)))) := by
        change res G ((Notch.dial G s).run (cX.val i + offset G s j (hval k + 1))) = _
        unfold Notch.dial pose offset; rw [ite_eq_left hs, ite_eq_left hs]; rfl
      rw [hd0, hw0, hd1]
      have hm1 : G.Mod (chop (hintToReal (hfloor (K * x0)))) := (hard G).mod (mod_add (cX.mod i) (hjm (hval k)))
      have hm2 : G.Mod (chop (run (K * x0))) := (soft G).mod (mod_add (cX.mod i) (hjm (hval k)))
      have hm3 : G.Mod (chop (hintToReal (hfloor (K * x1)))) := (hard G).mod (mod_add (cX.mod i) (hjm (hval k + 1)))
      exact res_sq_sub_le_sub_W hm1 hm2 hm3 hpay
    · rw [ite_eq_right hs]
      set x0 : Hy ℝ := -(cX.val i + -(point G j + jog (hval k)))
      set x1 : Hy ℝ := -(cX.val i + -(point G j + jog (hval k + 1)))
      have hpay : (chop (hintToReal (hfloor (K * x0))) - chop (run (K * x0))) ^ 2 ≤
          chop (hintToReal (hfloor (K * x1))) - chop (hintToReal (hfloor (K * x0))) :=
        pay (by have hjs := jog_step k; linarith)
      have hm1 : G.Mod (chop (hintToReal (hfloor (K * x0)))) := (hard G).mod (mod_neg (mod_add (cX.mod i) (mod_neg (mod_add (point_m G j) (hjm (hval k))))))
      have hm2 : G.Mod (chop (run (K * x0))) := (soft G).mod (mod_neg (mod_add (cX.mod i) (mod_neg (mod_add (point_m G j) (hjm (hval k))))))
      have hm3 : G.Mod (chop (hintToReal (hfloor (K * x1)))) := (hard G).mod (mod_neg (mod_add (cX.mod i) (mod_neg (mod_add (point_m G j) (hjm (hval k + 1))))))
      have hd0 : (hcode_d (hval k)).res i = -res G (chop (hintToReal (hfloor (K * x0)))) := by
        change res G ((Notch.dial G s).run (cX.val i + offset G s j (hval k))) = _
        unfold Notch.dial pose offset; rw [ite_eq_right hs, ite_eq_right hs]
        exact res_neg_of_mod hm1
      have hw0 : (hcode_w (hval k)).res i = -res G (chop (run (K * x0))) := by
        change res G ((wind G s).run (cX.val i + offset G s j (hval k))) = _
        unfold wind pose offset; rw [ite_eq_right hs, ite_eq_right hs]
        exact res_neg_of_mod hm2
      have hd1 : (hcode_d (hval k + 1)).res i = -res G (chop (hintToReal (hfloor (K * x1)))) := by
        change res G ((Notch.dial G s).run (cX.val i + offset G s j (hval k + 1))) = _
        unfold Notch.dial pose offset; rw [ite_eq_right hs, ite_eq_right hs]
        exact res_neg_of_mod hm3
      rw [hd0, hw0, hd1]
      have hsq_eq : (-res G (chop (hintToReal (hfloor (K * x0)))) - -res G (chop (run (K * x0)))) ^ 2 =
          (res G (chop (hintToReal (hfloor (K * x0)))) - res G (chop (run (K * x0)))) ^ 2 := by ring
      have hsub_eq : -res G (chop (hintToReal (hfloor (K * x0)))) - -res G (chop (hintToReal (hfloor (K * x1)))) =
          res G (chop (hintToReal (hfloor (K * x1)))) - res G (chop (hintToReal (hfloor (K * x0)))) := by ring
      rw [hsq_eq, hsub_eq]
      exact res_sq_sub_le_sub_W hm1 hm2 hm3 hpay
  · have hb (k : Hy ℕ) : |d k| ≤ res G (hintToReal rawRad) * W.dim := by
      unfold d; rw [flagTr_code (hcode_d k), ← Fr.sum_mass]
      have ha := frame_res_mul_mass_approx Fr (hcode_d k).val (hcode_d k).internal (hcode_d k).mod
      have hneg_app := approx_mul (-res G (hintToReal rawRad)) (frame_mass_approx Fr)
      have hpos_app := approx_mul (res G (hintToReal rawRad)) (frame_mass_approx Fr)
      rw [abs_le]
      constructor
      · rw [← neg_mul, ← hsum_mul_left Fr.small (-res G (hintToReal rawRad)) (frame_mass_approx Fr)]
        dsimp only [Frame.Code.res]
        refine hsum_le Fr.small hneg_app ha fun i => mul_le_mul_of_nonneg_right ?_ (Fr.mass_nonneg i)
        have hbd := (dial_cell G s (cX.val i + offset G s j k)).2
        have hmr : G.Mod (hintToReal rawRad) := rawRad_mod G
        rw [← res_neg_of_mod hmr]
        exact res_mono (mod_neg hmr) ((hcode_d k).mod i) (abs_le.mp hbd).1
      · rw [← hsum_mul_left Fr.small (res G (hintToReal rawRad)) (frame_mass_approx Fr)]
        dsimp only [Frame.Code.res]
        refine hsum_le Fr.small ha hpos_app fun i => mul_le_mul_of_nonneg_right ?_ (Fr.mass_nonneg i)
        have hbd := (dial_cell G s (cX.val i + offset G s j k)).2
        have hmr : G.Mod (hintToReal rawRad) := rawRad_mod G
        exact res_mono ((hcode_d k).mod i) hmr (abs_le.mp hbd).2
    have h0 := abs_le.mp (hb 0)
    have hs' := abs_le.mp (hb skips)
    unfold t; split_ifs <;> linarith

/-- Grade then quantize with shift (`Launch/Wind.lean`). -/
def tune (U : (room T pos).Ray) (s : Bit) : z.tray.lab.Ray :=
  (z.bounce U + z.stepRay s).bend (dial G s)

theorem legal_tune {I : Obj.{0}} {F : I → (room T pos).Ray} (hF : LegalRayFam F) :
    LegalRayFam (E := z.tray.lab) (I := ProdObj I Bit) (fun p => z.tune (F (ifst p)) (isnd p)) := by
  have h1 : LegalRayFam (E := z.tray.lab) (I := ProdObj I Bit)
      (fun p => z.bounce (F (ifst p)) + z.stepRay (isnd p)) :=
    legalRayFam_add_shift ((z.legal_bounce hF).comp (StackOps.internal_ifst I Bit))
      (a := fun p w => offset G (isnd p) (level w) (notch w))
      (fun p w => offset_m G (isnd p) (level w) (notch w))
      (internal_offset G (internalComp (StackOps.internal_isnd I Bit) (in_left (I := ProdObj I Bit) (J := Samples T)))
        (internalComp (internal_level T) (in_right (I := ProdObj I Bit) (J := Samples T)))
        (internalComp (internal_notch T) (in_right (I := ProdObj I Bit) (J := Samples T))))
      (S := fun p => z.stepRay (isnd p)) (fun _ _ => rfl)
  refine h1.bend_param (fun p => Notch.dial G (isnd p)) fun I0 v x hv hx => ?_
  have hpred := internal_pred_eq (internalComp (StackOps.internal_isnd I Bit) hv) (internalConst I0 plus)
  have hpos := internalComp (internal_hard_fn G) hx
  have hneg := internalComp (internal_dial_fn G minus) hx
  obtain ⟨u, hu⟩ := internal_ite_real_pred hpred hpos hneg
  refine ⟨u, funext fun p => ?_⟩
  rw [← congrFun hu p]
  unfold Notch.dial pose
  by_cases h : isnd (v p) = plus
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right minus_ne]

theorem tune_box (U : (room T pos).Ray) (s : Bit) : (z.tune U s).ZBox rawRad := by
  intro w
  let L := (z.bounce U + z.stepRay s) w
  refine ⟨fun t => ?_, ?_⟩
  · apply le_antisymm ((z.tune U s w).antitone (le_ceilR t))
    change (flagRescore L (Notch.dial G s).run (Notch.dial G s).mono (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal).cut t ≤
      (flagRescore L (Notch.dial G s).run (Notch.dial G s).mono (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal).cut (ceilR t)
    refine cut_flagRescore_le.mpr fun a ha => le_cut_flagRescore (a := a) ?_
    have hint := (dial_cell G s a).1
    rw [← hint] at ha ⊢
    obtain ⟨st, ft, fn, hft, hfn⟩ := hy_pair_germ t (hfloor ((Notch.dial G s).run a))
    rw [← hft, ← hfn] at ha ⊢
    simp only [ceilR, hintToReal, hyMap_germ] at ha ⊢
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp ha).mono fun _ hk => by
      exact_mod_cast Int.ceil_le.mpr hk)
  · exact flagRescore_within L (Notch.dial G s).mono (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal
      (fun x => by
        have hbd := (abs_le.mp (dial_cell G s x).2).1
        rwa [hintToReal_neg])
      (fun x => (abs_le.mp (dial_cell G s x).2).2)

theorem tune_whole (U : (room T pos).Ray) (s : Bit) : (z.tune U s).Whole (peak G) :=
  ⟨rawRad, nat_z_nn _, by
    change W1.Grow (peak G).val (hintToReal (hnatToInt (QN 507100000))) 1
    rw [nat_z_real]; exact q_grow_peak (by omega),
    z.tune_box U s⟩

theorem peak_grow_res {G : Scale} [PlayerDials.Deep G] {i : ℕ} (h : 509000000 ≤ i) (hi : i ≤ 510000000) :
    W1.Grow (res G (Q i)).val (peak G).val 1 := by
  have hp_mod : G.Mod polish.v := polish_mod_deep G
  have h1 : W1.Grow (Q 509000000) polish.v 1 :=
    (scaleOf_mod (W3.XTR.qBelow 509000000 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate _)
  have h2 : W1.Grow (Q i) polish.v 1 := grow_changeBase (q_grow_of_le_PB h) h1
  have h3 : W1.Grow (res G (Q i)).val polish.v 1 :=
    grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) hi)) h2
  exact grow_res_of_mod_L hp_mod h3

theorem much_peak_of_q {G : Scale} [PlayerDials.Deep G] {i : ℕ} (h : 509000000 ≤ i) (hi : i ≤ 510000000)
    {x y : Hy ℝ} (hm : W1.Much (res G (Q i)).val x y) : W1.Much (peak G).val x y :=
  fun hk => hm (ErXtrClean.XTR.Lab.change_growth (peak_grow_res h hi) hk)

theorem much_peak_of_rich {G : Scale} [PlayerDials.Deep G] {x y : Hy ℝ}
    (hm : W1.Much (rich G).val x y) : W1.Much (peak G).val x y :=
  much_peak_of_q (i := 509100000) (by omega) (by omega) (much_of_rich_L (i := 509100000) (by omega) hm)

/-- Soft variant close at peak (`Launch/Wind.lean`). -/
theorem tune_soft (U : (room T pos).Ray) (s : Bit) :
    Ray.Near (peak G) (z.tune U s) ((z.bounce U + z.stepRay s).bend (wind G s)) := by
  let c : G.R := 2 * res G (hintToReal rawRad) / res G (hnatToReal skips)
  have hle : (z.tune U s).d2 ((z.bounce U + z.stepRay s).bend (wind G s)) ≤ c := by
    have heq_f (w : Samples T) :
        (z.tune U s w).d (((z.bounce U + z.stepRay s).bend (wind G s)) w) ^ 2 =
        (dress (Notch.dial G s) s (level w) (notch w) (sectorSee (z.piece w) (U (ifst w)))).d
          (dress (wind G s) s (level w) (notch w) (sectorSee (z.piece w) (U (ifst w)))) ^ 2 := by
      have hadd : (z.bounce U + z.stepRay s) w =
          flagShift (sectorSee (z.piece w) (U (ifst w))) (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w)) :=
        flag_add_shift (sectorSee (z.piece w) (U (ifst w))) (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w))
      change (flagRescore ((z.bounce U + z.stepRay s) w) (Notch.dial G s).run (Notch.dial G s).mono (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal).d
        (flagRescore ((z.bounce U + z.stepRay s) w) (wind G s).run (wind G s).mono (fun hm => (wind G s).mod hm) (wind G s).internal) ^ 2 = _
      rw [hadd]; rfl
    let g4 (t : T) (i : Throw) (j : Level) (k : Jog) : G.R :=
      (dress (Notch.dial G s) s j (hval k) (sectorSee (z.part t i j) (U t))).d
        (dress (wind G s) s j (hval k) (sectorSee (z.part t i j) (U t))) ^ 2
    have happ := z.tray.lab.ray_d2_approx (z.tune U s) ((z.bounce U + z.stepRay s).bend (wind G s))
    obtain ⟨u0, hu0⟩ := happ
    have hu0' : Approx (I := Samples T) (At g4) u0 := fun w => by
      have hw := hu0 w; dsimp only at hw; rw [heq_f w] at hw; exact hw
    have hpay : (z.tune U s).d2 ((z.bounce U + z.stepRay s).bend (wind G s)) =
        (room T pos).mean (fun t => ErXtrClean.ravg (fun i : Throw => hsum (I := Level) (fun j : Level =>
          ErXtrClean.ravg (g4 t i j)))) := by
      have h1 := z.pay_tray g4 ⟨u0, hu0'⟩
      rw [← h1]
      unfold Ray.d2 Lab.mean
      exact congrArg (· / z.tray.lab.mass) (congrArg ErXtrClean.ravg (funext heq_f))
    rw [hpay]
    unfold Lab.mean; rw [room_mass pos, div_le_iff₀ pos]
    have hL_app : ∃ u, Approx (I := T) (fun t => ErXtrClean.ravg (fun i : Throw => hsum (I := Level) (fun j : Level =>
        ErXtrClean.ravg (g4 t i j)))) u := by
      have h1 : ∃ u, Approx (I := ProdObj (ProdObj (ProdObj T Throw) Level) Jog)
          (fun p => g4 (left (left (left p))) (right (left (left p))) (right (left p)) (right p)) u := by
        obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
          (StackOps.internal_ipair (internalComp (in_left (I := T) (J := Throw)) (internalComp (in_left (I := ProdObj T Throw) (J := Level)) (in_left (I := ProdObj (ProdObj T Throw) Level) (J := Jog))))
            (StackOps.internal_ipair (internalComp (in_right (I := T) (J := Throw)) (internalComp (in_left (I := ProdObj T Throw) (J := Level)) (in_left (I := ProdObj (ProdObj T Throw) Level) (J := Jog))))
              (StackOps.internal_ipair (internalComp (in_right (I := ProdObj T Throw) (J := Level)) (in_left (I := ProdObj (ProdObj T Throw) Level) (J := Jog)))
                (in_right (I := ProdObj (ProdObj T Throw) Level) (J := Jog)))))
        exact ⟨v, fun p => by
          rw [← congrFun hv p]
          have hw := hu0' (ipair (left (left (left p))) (ipair (right (left (left p))) (ipair (right (left p)) (right p))))
          unfold At at hw
          rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair] at hw
          exact hw⟩
      have h2 : ∃ u, Approx (I := ProdObj (ProdObj T Throw) Level)
          (fun p => ErXtrClean.ravg (g4 (left (left p)) (right (left p)) (right p))) u :=
        approx_ravg_of_pair (I := ProdObj (ProdObj T Throw) Level) (Ω := Jog)
          (f := fun p k => g4 (left (left p)) (right (left p)) (right p) k) h1
      obtain ⟨u3, hu3⟩ := approx_hsum (small_level G) h2
      have h3 : ∃ u, Approx (I := ProdObj T Throw) (fun p => hsum (I := Level) (fun j => ErXtrClean.ravg (g4 (left p) (right p) j))) u :=
        ⟨u3, fun p => by
          have hp := hu3 p; dsimp only at hp ⊢
          have hq : (fun j : Level => ErXtrClean.ravg (g4 (left (left (zip p j))) (right (left (zip p j))) (right (zip p j)))) =
            fun j : Level => ErXtrClean.ravg (g4 (left p) (right p) j) :=
            funext fun j => by rw [left_zip, right_zip]
          rwa [hq] at hp⟩
      exact approx_ravg_of_pair (I := T) (Ω := Throw) (f := fun t i => hsum (I := Level) (fun j => ErXtrClean.ravg (g4 t i j))) h3
    refine (ravg_mono hL_app (approx_const T (c * V.dim)) fun t => ?_).trans (by rw [ErXtrClean.ravg_const])
    have ht_i : ∃ u, Approx (I := Throw) (fun i => hsum (I := Level) (fun j => ErXtrClean.ravg (g4 t i j))) u := by
      have h1 : ∃ u, Approx (I := ProdObj (ProdObj Throw Level) Jog)
          (fun p => g4 t (left (left p)) (right (left p)) (right p)) u := by
        obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
          (StackOps.internal_ipair (internalConst (ProdObj (ProdObj Throw Level) Jog) t)
            (StackOps.internal_ipair (internalComp (in_left (I := Throw) (J := Level)) (in_left (I := ProdObj Throw Level) (J := Jog)))
              (StackOps.internal_ipair (internalComp (in_right (I := Throw) (J := Level)) (in_left (I := ProdObj Throw Level) (J := Jog)))
                (in_right (I := ProdObj Throw Level) (J := Jog)))))
        exact ⟨v, fun p => by
          rw [← congrFun hv p]
          have hw := hu0' (ipair t (ipair (left (left p)) (ipair (right (left p)) (right p))))
          unfold At at hw
          rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair] at hw
          exact hw⟩
      have h2 : ∃ u, Approx (I := ProdObj Throw Level) (fun p => ErXtrClean.ravg (g4 t (left p) (right p))) u :=
        approx_ravg_of_pair (I := ProdObj Throw Level) (Ω := Jog) (f := fun p k => g4 t (left p) (right p) k) h1
      obtain ⟨u3, hu3⟩ := approx_hsum (small_level G) h2
      exact ⟨u3, fun i => by
        have hi := hu3 i; dsimp only at hi ⊢
        have hq : (fun j : Level => ErXtrClean.ravg (g4 t (left (zip i j)) (right (zip i j)))) =
          fun j : Level => ErXtrClean.ravg (g4 t i j) :=
          funext fun j => by rw [left_zip, right_zip]
        rwa [hq] at hi⟩
    refine (ravg_mono ht_i (approx_const Throw (c * V.dim)) fun i => ?_).trans (by rw [ErXtrClean.ravg_const])
    have he : V.dim = hsum (I := Level) (fun j => (z.part t i j).obj.dim) := ((bins G).slices i (z.X full t)).dim (bins G).mn1 |>.symm
    have hdim_app : ∃ u, Approx (I := Level) (fun j => (z.part t i j).obj.dim) u := by
      let k0 : Jog := Classical.choice instNonemptyJog
      obtain ⟨udim, hudim⟩ := z.tray.lab.dim_approx
      obtain ⟨v, hv⟩ := internalComp ⟨udim, rfl⟩
        (StackOps.internal_ipair (internalConst Level t)
          (StackOps.internal_ipair (internalConst Level i) (StackOps.internal_ipair (internalId Level) (internalConst Level k0))))
      exact ⟨v, fun j => by
        rw [← congrFun hv j]
        have hw := hudim (ipair t (ipair i (ipair j k0)))
        dsimp only at hw
        change G.EqMod (ieval udim (ipair t (ipair i (ipair j k0)))) (z.piece (ipair t (ipair i (ipair j k0)))).obj.dim.val at hw
        unfold piece at hw
        rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair] at hw
        exact hw⟩
    have hj_app : ∃ u, Approx (I := Level) (fun j => ErXtrClean.ravg (g4 t i j)) u := by
      obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
        (StackOps.internal_ipair (internalConst (ProdObj Level Jog) t)
          (StackOps.internal_ipair (internalConst (ProdObj Level Jog) i)
            (StackOps.internal_ipair (in_left (I := Level) (J := Jog)) (in_right (I := Level) (J := Jog)))))
      exact approx_ravg_of_pair (I := Level) (Ω := Jog) (f := g4 t i) ⟨v, fun p => by
        rw [← congrFun hv p]
        have hw := hu0' (ipair t (ipair i (ipair (left p) (right p))))
        unfold At at hw
        rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair] at hw
        exact hw⟩
    rw [he, ← hsum_mul_left (small_level G) c hdim_app]
    exact hsum_le (small_level G) hj_app (approx_mul c hdim_app) fun j => overhead s j (sectorSee (z.part t i j) (U t))
  have hc_m : W1.Much (peak G).val c.val 1 := by
    have hsk_inv : (res G (hnatToReal skips))⁻¹ = res G (Q 509050000)⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      change res G (Q 509050000) * res G (Q 509050000)⁻¹ = 1
      rw [← res_mul_of_mod (q_mod_deep (by omega)) (q_inv_mod_deep G 509050000),
        mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509050000)).ne', res_one]
    have hc_eq : c = res G ((2 * hintToReal rawRad) * (Q 509050000)⁻¹) := by
      unfold c
      have h2 : (2 : G.R) = res G 2 := by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
      have mr : G.Mod (hintToReal rawRad) := rawRad_mod G
      rw [div_eq_mul_inv, hsk_inv, h2, ← res_mul_of_mod (mod_two G) mr, ← res_mul_of_mod (mod_mul (mod_two G) mr) (q_inv_mod_deep G 509050000)]
    rw [hc_eq]
    have hgr : W1.Grow (peak G).val (2 * hintToReal rawRad) 1 := by
      change W1.Grow (peak G).val (2 * hintToReal (hnatToInt (QN 507100000))) 1
      rw [nat_z_real, show (2 : Hy ℝ) = 1 + 1 by norm_num]
      exact grow_mul_one_L (grow_add (grow_one _) (grow_one _)) (q_grow_peak (by omega))
    have hm := much_mul_grow (much_peak_of_lt (G := G) (j := 509050000) (by omega)) hgr
    rw [mul_comm] at hm
    exact much_res_val_L (mod_mul (mod_mul (mod_two G) (rawRad_mod G)) (q_inv_mod_deep G 509050000)) hm
  exact much_of_res_le_L (Ray.d2_nonneg _ _) hle hc_m

theorem tune_near {U W : (room T pos).Ray} (s : Bit) (e : Ray.Near (pearl G) U W) :
    Ray.Near (peak G) (z.tune U s) (z.tune W s) :=
  (z.tune_soft U s).trans
    (((((z.bounce_near e).add (Ray.Near.refl _)).bend (wind_gentle G s)).mono
      (peak_grow_res (i := 509100000) (by omega) (by omega))).trans (z.tune_soft W s).symm)

abbrev horn (r : Reads) (s : Bit) : z.tray.lab.Ray := z.tune (z.X r) s

theorem legal_horn : LegalRayFam (E := z.tray.lab) (I := ProdObj Reads Bit) (fun p => z.horn (ifst p) (isnd p)) :=
  z.legal_tune z.legal_X

theorem horn_mild (r : Reads) (s : Bit) : (z.horn r s).Mild (peak G) :=
  ray_whole_mild (z.tune_whole (z.X r) s)

theorem horn_split (r : Reads) (s : Bit) (t : Reads) (u : Bit) :
    Ray.Splits (peak G) (z.horn t u) (z.horn r s) (z.horn (oppSet r) (rev s)) := by
  let f (a : Reads) (b : Bit) := (z.launch a b).bend (wind G b)
  have hf (a : Reads) (b : Bit) : z.launchBay.Beam (f a b) (f (oppSet a) (rev b)) := by
    unfold f; rw [← wind_flip G b]
    exact (z.launch_beam a b).bend (wind_gentle G b)
  have he (a : Reads) (b : Bit) : Ray.Near (peak G) (z.horn a b) (f a b) := z.tune_soft (z.X a) b
  have hk (a : Reads) (b : Bit) : W1.AlmostEq (peak G).val ((z.horn t u).pair (z.horn a b)).val ((f t u).pair (f a b)).val :=
    (he t u).pair (he a b) (z.horn_mild t u) (z.horn_mild a b)
  have hsp := (hf r s).splits (hf t u).fst
  have hsp_p : W1.AlmostEq (peak G).val ((f t u).pair (f r s) + (f t u).pair (f (oppSet r) (rev s))).val 0 :=
    much_peak_of_q (i := 509100000) (by omega) (by omega) hsp
  have hsum_eq : W1.AlmostEq (peak G).val
      ((z.horn t u).pair (z.horn r s) + (z.horn t u).pair (z.horn (oppSet r) (rev s))).val
      ((f t u).pair (f r s) + (f t u).pair (f (oppSet r) (rev s))).val := by
    have h1 := res_sub_of_almostEq_L (hk r s)
    have h2 := res_sub_of_almostEq_L (hk (oppSet r) (rev s))
    have hring : ((z.horn t u).pair (z.horn r s) - (f t u).pair (f r s)) +
        ((z.horn t u).pair (z.horn (oppSet r) (rev s)) - (f t u).pair (f (oppSet r) (rev s))) =
        ((z.horn t u).pair (z.horn r s) + (z.horn t u).pair (z.horn (oppSet r) (rev s))) -
        ((f t u).pair (f r s) + (f t u).pair (f (oppSet r) (rev s))) := by ring
    have hm := much_add_res_L h1 h2
    rw [hring] at hm
    exact almostEq_of_res_sub_L hm
  exact almostEq_trans_L hsum_eq hsp_p

def hornBay : Bay z.tray.lab (peak G) where
  seed x y := ∃ r s, z.horn r s = x ∧ z.horn (oppSet r) (rev s) = y
  symm := by
    let _ : HFinite Pairing := finite_prod
    rintro _ _ ⟨r, s, rfl, rfl⟩
    exact ⟨oppSet r, rev s, rfl, by rw [oppSet_oppSet_reads, rev_rev]⟩
  mild := by rintro _ _ ⟨r, s, rfl, rfl⟩; exact z.horn_mild r s
  splits := by rintro _ _ _ _ ⟨t, u, rfl, rfl⟩ ⟨r, s, rfl, rfl⟩; exact z.horn_split r s t u

theorem horn_beam (r : Reads) (s : Bit) :
    z.hornBay.Beam (z.horn r s) (z.horn (oppSet r) (rev s)) :=
  z.hornBay.beam ⟨r, s, rfl, rfl⟩

end Stock
end LaunchCore
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
