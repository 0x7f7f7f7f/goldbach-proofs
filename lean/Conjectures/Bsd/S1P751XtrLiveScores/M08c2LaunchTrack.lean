import Conjectures.Bsd.S1P751XtrLiveScores.M08cLaunchWind

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Launch/Track for S1P751XtrLiveScores. -/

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
open PlayerDials GradeOps GradeBins PlayDeck PlayBand LaunchCore LaunchWind
open scoped Classical

namespace LaunchCore
namespace Stock
open LaunchWind.Notch

variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T] {V : C.Obj} {pos : 0 < V.dim}
variable (z : Stock T pos)

/-! ## 4. `Launch/Track`: `repeatOn`, `corner`, `edges`, `follows` -/

def repeatOn (p : HPerm T) : HPerm (Samples T) := by
  let aT := obj_single_tok T
  let aR := obj_single_tok Rain
  let hT := aT.choose_spec.choose_spec
  let hR := aR.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left aT.choose aR.choose)
  let q2 := Reidx.grow (Stage.le_joint_right aT.choose aR.choose)
  let hT1 := atStage hT q1
  let hR1 := atStage hR q2
  let t := exists_pay ((tok_payload p).trans (permTok hT1))
  exact pack (permTok (prodTok (atStage hT1 t.choose) (atStage hR1 t.choose)))
    (fun k => Equiv.prodCongr (t.choose_spec.choose k) (Equiv.refl _))

theorem repeatOn_fst (p : HPerm T) (w : Samples T) :
    ifst (hpermApply (repeatOn p) w) = hpermApply p (ifst w) := by
  unfold repeatOn; dsimp only
  let aT := obj_single_tok T
  let aR := obj_single_tok Rain
  let hT := aT.choose_spec.choose_spec
  let hR := aR.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left aT.choose aR.choose)
  let q2 := Reidx.grow (Stage.le_joint_right aT.choose aR.choose)
  let hT1 := atStage hT q1
  let hR1 := atStage hR q2
  let t := exists_pay ((tok_payload p).trans (permTok hT1))
  obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans (prodTok (atStage hT1 t.choose) (atStage hR1 t.choose)))
  have h1 := PlayBand.permPay (payAt (payPack (permTok (prodTok (atStage hT1 t.choose) (atStage hR1 t.choose)))
    (fun k => Equiv.prodCongr (t.choose_spec.choose k) (Equiv.refl _))) q) hws.symm
  have h2 := fstPay (atStage (atStage hT1 t.choose) q) (atStage (atStage hR1 t.choose) q) h1
  have h3 := fstPay (atStage (atStage hT1 t.choose) q) (atStage (atStage hR1 t.choose) q) hws.symm
  have h4 := PlayBand.permPay (payAt t.choose_spec.choose_spec.symm q) h3
  exact payload_inj (h2.trans h4.symm)

theorem repeatOn_snd (p : HPerm T) (w : Samples T) :
    isnd (hpermApply (repeatOn p) w) = isnd w := by
  unfold repeatOn; dsimp only
  let aT := obj_single_tok T
  let aR := obj_single_tok Rain
  let hT := aT.choose_spec.choose_spec
  let hR := aR.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left aT.choose aR.choose)
  let q2 := Reidx.grow (Stage.le_joint_right aT.choose aR.choose)
  let hT1 := atStage hT q1
  let hR1 := atStage hR q2
  let t := exists_pay ((tok_payload p).trans (permTok hT1))
  obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans (prodTok (atStage hT1 t.choose) (atStage hR1 t.choose)))
  have h1 := PlayBand.permPay (payAt (payPack (permTok (prodTok (atStage hT1 t.choose) (atStage hR1 t.choose)))
    (fun k => Equiv.prodCongr (t.choose_spec.choose k) (Equiv.refl _))) q) hws.symm
  have h2 := sndPay (atStage (atStage hT1 t.choose) q) (atStage (atStage hR1 t.choose) q) h1
  have h3 := sndPay (atStage (atStage hT1 t.choose) q) (atStage (atStage hR1 t.choose) q) hws.symm
  exact payload_inj (h2.trans h3.symm)

private theorem ray_over_sq (U W : (room T pos).Ray) :
    ((room T pos).mean (fun t => GradeOps.flagOver (U t) (W t))) ^ 2 ≤ U.d2 W := by
  have h_app : ∃ u, Approx (I := (room T pos).Ω) (fun t => GradeOps.flagOver (U t) (W t)) u := by
    let hsup_ray : (room T pos).Ray := ⟨fun t => flagSup (U t) (W t), (room T pos).legal_ray_sup U W⟩
    have h1 := (room T pos).ray_tr_approx hsup_ray
    have h2 := (room T pos).ray_tr_approx W
    exact approx_sub h1 h2
  rw [← mul_one (U.d2 W)]
  apply Ray.cs_of_quad
  intro r
  have hquad : (0 : G.R) ≤ r ^ 2 * U.d2 W - 2 * r * (room T pos).mean (fun t => GradeOps.flagOver (U t) (W t)) + 1 := by
    unfold Ray.d2 Lab.mean
    rw [room_mass pos]
    have hnum_nn : (0 : G.R) ≤ r ^ 2 * ErXtrClean.ravg (fun t : (room T pos).Ω => (U t).d (W t) ^ 2) -
        2 * r * ErXtrClean.ravg (fun t : (room T pos).Ω => GradeOps.flagOver (U t) (W t)) + V.dim := by
      have hcomb : r ^ 2 * ErXtrClean.ravg (fun t : (room T pos).Ω => (U t).d (W t) ^ 2) -
          2 * r * ErXtrClean.ravg (fun t : (room T pos).Ω => GradeOps.flagOver (U t) (W t)) + V.dim =
          ErXtrClean.ravg (fun t : (room T pos).Ω => r ^ 2 * (U t).d (W t) ^ 2 - 2 * r * GradeOps.flagOver (U t) (W t) + V.dim) := by
        rw [ravg_add (approx_sub (approx_mul (r ^ 2) ((room T pos).ray_d2_approx U W)) (approx_mul (2 * r) h_app)) (approx_const (room T pos).Ω V.dim),
          ravg_sub (approx_mul (r ^ 2) ((room T pos).ray_d2_approx U W)) (approx_mul (2 * r) h_app),
          ravg_mul (r ^ 2) ((room T pos).ray_d2_approx U W), ravg_mul (2 * r) h_app, ErXtrClean.ravg_const]
      rw [hcomb]
      refine ravg_nonneg (approx_add (approx_sub (approx_mul (r ^ 2) ((room T pos).ray_d2_approx U W)) (approx_mul (2 * r) h_app)) (approx_const (room T pos).Ω V.dim)) fun t => ?_
      obtain ⟨Fr, cU, cW⟩ := FrameMetric.frame_two (U t) (W t)
      change 0 ≤ r ^ 2 * (U t).d (W t) ^ 2 - 2 * r * GradeOps.flagOver (U t) (W t) + ((room T pos).V t).dim
      rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code cU cW, GradeOps.flagOver_code cU cW, ← Fr.sum_mass]
      have ha1 := FrameMetric.frame_sq_sub_mul_mass_approx Fr cU cW
      have ha2 : ∃ u, Approx (I := Fr.index) (fun i => max (cU.res i - cW.res i) 0 * Fr.mass i) u :=
        frame_max_sub_mass_approx cU cW
      rw [← hsum_mul_left Fr.small (r ^ 2) ha1, ← hsum_mul_left Fr.small (2 * r) ha2,
        ← hsum_sub Fr.small (approx_mul (r ^ 2) ha1) (approx_mul (2 * r) ha2),
        ← hsum_add Fr.small (approx_sub (approx_mul (r ^ 2) ha1) (approx_mul (2 * r) ha2)) (frame_mass_approx Fr)]
      calc (0 : G.R) = hsum (fun _ : Fr.index => (0 : G.R)) := (hsum_zero Fr.small).symm
        _ ≤ hsum (fun i : Fr.index => r ^ 2 * ((cU.res i - cW.res i) ^ 2 * Fr.mass i) -
              2 * r * (max (cU.res i - cW.res i) 0 * Fr.mass i) + Fr.mass i) := by
          refine hsum_le Fr.small (approx_const Fr.index 0)
            (approx_add (approx_sub (approx_mul (r ^ 2) ha1) (approx_mul (2 * r) ha2)) (frame_mass_approx Fr)) fun i => ?_
          have hpt : 0 ≤ r ^ 2 * (cU.res i - cW.res i) ^ 2 - 2 * r * max (cU.res i - cW.res i) 0 + 1 := by
            rcases le_total (cU.res i - cW.res i) 0 with h | h
            · rw [max_eq_right h]; nlinarith [sq_nonneg (r * (cU.res i - cW.res i))]
            · rw [max_eq_left h]; nlinarith [sq_nonneg (r * (cU.res i - cW.res i) - 1)]
          calc 0 ≤ (r ^ 2 * (cU.res i - cW.res i) ^ 2 - 2 * r * max (cU.res i - cW.res i) 0 + 1) * Fr.mass i :=
                mul_nonneg hpt (Fr.mass_nonneg i)
            _ = r ^ 2 * ((cU.res i - cW.res i) ^ 2 * Fr.mass i) - 2 * r * (max (cU.res i - cW.res i) 0 * Fr.mass i) + Fr.mass i := by ring
    have hdiv := div_nonneg hnum_nn pos.le
    have hrew : (r ^ 2 * ErXtrClean.ravg (fun t : (room T pos).Ω => (U t).d (W t) ^ 2) -
          2 * r * ErXtrClean.ravg (fun t : (room T pos).Ω => GradeOps.flagOver (U t) (W t)) + V.dim) / V.dim =
        r ^ 2 * (ErXtrClean.ravg (fun t : (room T pos).Ω => (U t).d (W t) ^ 2) / V.dim) -
          2 * r * (ErXtrClean.ravg (fun t : (room T pos).Ω => GradeOps.flagOver (U t) (W t)) / V.dim) + 1 := by
      field_simp [pos.ne']
    rwa [hrew] at hdiv
  have hsq : r * r = r ^ 2 := (sq r).symm
  linarith only [hquad, hsq]

private theorem internal_nat_eq_T {I : Obj.{0}} {a b : I → Hy ℕ}
    (ha : IsInternal (A := I) (B := fixed ℕ) a) (hb : IsInternal (A := I) (B := fixed ℕ) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ a i = b i := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x = y) ha hb
  refine ⟨u, fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (a i) (b i)
  rw [← h1, ← h2, hyMap₂_germ]
  have htr : Truth (germ j (fun k => fa k = fb k)) ↔ ∀ᶠ k in base j, fa k = fb k := by
    have h1' : Truth (germ j (fun k => fa k = fb k)) ↔
        germ j (fun k => fa k = fb k) = germ j (fun _ => True) := by
      unfold Truth; rw [germ_const j True]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
        fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
    rw [h1', germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr]; exact germ_eq.symm

private theorem legal_bins_post_ray (U : (room T pos).Ray) {Q : Probe} {t : Q → T} {i : Q → Throw} {k : Q → Hy ℕ}
    (ht : IsInternal (A := Q.obj) t) (hi : IsInternal (A := Q.obj) i)
    (hk : IsInternal (A := Q.obj) (B := fixed ℕ) k) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code ((bins G).post (i q) (U (t q)) (k q)).zone) := by
  have hle := DpConstruct.internal_nat_le hk (internalConst Q.obj (B := fixed ℕ) courses)
  have h0 := internal_nat_eq_T hk (internalConst Q.obj (B := fixed ℕ) 0)
  have hkm1 : IsInternal (A := Q.obj) (B := fixed ℕ) (fun q => k q - 1) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a - b) hk (internalConst Q.obj (B := fixed ℕ) 1)
  have hline_int : IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => (bins G).line (i q) (k q - 1)) :=
    (bins G).line_internal_param hi hkm1
  obtain ⟨ut, hut⟩ := ht
  let ut' : Arr Q.obj (room T pos).Ω := ut
  let t' : Q → (room T pos).Ω := t
  have hut' : ∀ q, t' q = ieval ut' q := fun q => congrFun hut q
  have hcut_fam : LegalFam (I := Q.obj) (fun q => ((U (t' q)).cut ((bins G).line (i q) (k q - 1))).zone) := by
    intro P v
    have hline_v : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => (bins G).line (i (ieval v p)) (k (ieval v p) - 1)) :=
      internalComp hline_int ⟨v, rfl⟩
    have hcut := (U.legal Q ut').1 P v (fun p => (bins G).line (i (ieval v p)) (k (ieval v p) - 1)) hline_v
    have heq : (fun p => Law.code ((U.val (t' (ieval v p))).cut ((bins G).line (i (ieval v p)) (k (ieval v p) - 1))).zone) =
        fun p => Law.code ((U.val (ieval ut' (ieval v p))).cut ((bins G).line (i (ieval v p)) (k (ieval v p) - 1))).zone :=
      funext fun p => by rw [hut' (ieval v p)]
    rw [heq]; exact hcut
  have hite := legalFam_ite_sub h0 (legalFam_const_sub (⊤ : V.Sub))
    (legalFam_ite_sub hle hcut_fam (legalFam_const_sub (⊥ : V.Sub)))
  have hres := hite Q (iid Q.obj)
  convert hres using 1; funext q; dsimp only
  rw [idEval Q.obj q]; unfold Bins.post
  by_cases h1 : k q = 0
  · simp only [h1, ↓reduceIte]; rfl
  · by_cases h2 : k q ≤ courses
    · simp only [h1, h2, ↓reduceIte, bins, t']; rfl
    · simp only [h1, h2, ↓reduceIte, bins]; rfl

private def binsPartCut (hi : Bool) (U : (room T pos).Ray) : (room (Samples T) pos).Cut where
  val w := if hi then ((bins G).part (ifst (isnd w)) (U (ifst w)) (level w)).hi
           else ((bins G).part (ifst (isnd w)) (U (ifst w)) (level w)).lo
  legal Q u := by
    have ht : IsInternal (A := Q.obj) (fun q => ifst (A := T) (B := Rain) (ieval u q)) :=
      internalComp (StackOps.internal_ifst T Rain) ⟨u, rfl⟩
    have hi' : IsInternal (A := Q.obj) (fun q => ifst (A := Throw) (B := ProdObj Level Jog) (isnd (A := T) (B := Rain) (ieval u q))) :=
      internalComp (StackOps.internal_ifst Throw (ProdObj Level Jog)) (internalComp (StackOps.internal_isnd T Rain) ⟨u, rfl⟩)
    have hlv : IsInternal (A := Q.obj) (B := fixed ℕ) (fun q => hval (level (ieval u q))) :=
      internalComp (hval_internal (courses + 1)) (internalComp (internal_level T) ⟨u, rfl⟩)
    cases hi
    · exact legal_bins_post_ray (pos := pos) U ht hi'
        (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) hlv (internalConst Q.obj (B := fixed ℕ) 1))
    · exact legal_bins_post_ray (pos := pos) U ht hi' hlv

private theorem much_add_gen {p a b s : Hy ℝ} (ha : W1.Much p a s) (hb : W1.Much p b s) :
    W1.Much p (a + b) s := by
  intro ⟨k, hk⟩
  have h2 : (2 : Hy ℝ) ≤ max 2 |p| := le_max_left _ _
  have hp_nn : (0 : Hy ℝ) ≤ max 2 |p| ^ k := pow_nonneg (le_trans (by norm_num) h2) k
  have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
  rcases le_total |a| |b| with h | h
  · apply hb; refine ⟨k + 1, ?_⟩
    rw [pow_succ', mul_assoc]
    calc |s| ≤ max 2 |p| ^ k * |a + b| := hk
      _ ≤ max 2 |p| ^ k * (2 * |b|) := mul_le_mul_of_nonneg_left (by linarith) hp_nn
      _ = 2 * (max 2 |p| ^ k * |b|) := by ring
      _ ≤ max 2 |p| * (max 2 |p| ^ k * |b|) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hp_nn (abs_nonneg _))
  · apply ha; refine ⟨k + 1, ?_⟩
    rw [pow_succ', mul_assoc]
    calc |s| ≤ max 2 |p| ^ k * |a + b| := hk
      _ ≤ max 2 |p| ^ k * (2 * |a|) := mul_le_mul_of_nonneg_left (by linarith) hp_nn
      _ = 2 * (max 2 |p| ^ k * |a|) := by ring
      _ ≤ max 2 |p| * (max 2 |p| ^ k * |a|) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hp_nn (abs_nonneg _))

private theorem much_share_le {a b : G.R} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : W1.Much (peak G).val b.val z.tray.share.val) :
    W1.Much (peak G).val a.val z.tray.share.val := by
  have ha' : (0 : Hy ℝ) ≤ a.val := ha
  have hab' : a.val ≤ b.val := hab
  intro ⟨k, hk⟩
  apply hb
  refine ⟨k, hk.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) k))⟩
  rw [abs_of_nonneg ha', abs_of_nonneg (ha'.trans hab')]
  exact hab'

private theorem much_share_of_mul_count {x : G.R}
    (hx : W1.Much (peak G).val (countR G * x).val 1) :
    W1.Much (peak G).val x.val z.tray.share.val := by
  rw [z.share]
  have hc_pos : (0 : Hy ℝ) < (countR G).val := countR_pos G
  have hinv_pos : (0 : Hy ℝ) < (countR G)⁻¹.val := inv_pos.mpr (countR_pos G)
  have hprod_one : (countR G).val * (countR G)⁻¹.val = 1 := mul_inv_cancel₀ hc_pos.ne'
  intro ⟨k, hk⟩
  apply hx; refine ⟨k, ?_⟩
  rw [abs_one]
  change 1 ≤ max 2 |(peak G).val| ^ k * |(countR G).val * x.val|
  rw [abs_mul, abs_of_pos hc_pos]
  rw [abs_of_pos hinv_pos] at hk
  have hmul := mul_le_mul_of_nonneg_left hk hc_pos.le
  rw [hprod_one] at hmul
  calc (1 : Hy ℝ) ≤ (countR G).val * (max 2 |(peak G).val| ^ k * |x.val|) := hmul
    _ = max 2 |(peak G).val| ^ k * ((countR G).val * |x.val|) := by ring

private theorem corner_leak (hi : Bool) (U W : (room T pos).Ray) (e : Ray.Near (rich G) U W) :
    W1.Much (peak G).val ((binsPartCut (pos := pos) hi U).leak (binsPartCut (pos := pos) hi W)).val z.tray.share.val := by
  let cU := binsPartCut (pos := pos) hi U
  let cW := binsPartCut (pos := pos) hi W
  let g4 (t : T) (i : Throw) (j : Level) (_ : Jog) : G.R :=
    subLeak (if hi then ((bins G).part i (U t) j).hi else ((bins G).part i (U t) j).lo)
            (if hi then ((bins G).part i (W t) j).hi else ((bins G).part i (W t) j).lo)
  have hleak_app : ∃ u, Approx (I := Samples T) (At g4) u :=
    approx_sub ((room (Samples T) pos).cut_dim_approx cU) ((room (Samples T) pos).cut_dim_approx (cU ⊓ cW))
  have hpay : countR G * cU.leak cW = (room T pos).mean (fun t => ErXtrClean.ravg (fun i : Throw =>
      hsum (I := Level) (fun j : Level =>
        subLeak (if hi then ((bins G).part i (U t) j).hi else ((bins G).part i (U t) j).lo)
                (if hi then ((bins G).part i (W t) j).hi else ((bins G).part i (W t) j).lo)))) := by
    have h1 := pay_room (pos := pos) g4 hleak_app
    simp only [g4, ErXtrClean.ravg_const] at h1
    exact h1
  have hbound : (bins G).ht * (countR G * cU.leak cW) ≤
      (room T pos).mean (fun t => GradeOps.flagOver (U t) (W t)) + 2 * (bins G).err := by
    rw [hpay]
    unfold Lab.mean; rw [room_mass pos]
    have hov_app : ∃ u, Approx (I := T) (fun t => GradeOps.flagOver (U t) (W t)) u := by
      let hsup_ray : (room T pos).Ray := ⟨fun t => flagSup (U t) (W t), (room T pos).legal_ray_sup U W⟩
      exact approx_sub ((room T pos).ray_tr_approx hsup_ray) ((room T pos).ray_tr_approx W)
    let k0 : Jog := Classical.choice instNonemptyJog
    have hL_app : ∃ u, Approx (I := T) (fun t => ErXtrClean.ravg (fun i : Throw => hsum (I := Level) (fun j : Level => g4 t i j k0))) u := by
      obtain ⟨u0, hu0⟩ := hleak_app
      obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
        (StackOps.internal_ipair (internalComp (in_left (I := T) (J := Throw)) (in_left (I := ProdObj T Throw) (J := Level)))
          (StackOps.internal_ipair (internalComp (in_right (I := T) (J := Throw)) (in_left (I := ProdObj T Throw) (J := Level)))
            (StackOps.internal_ipair (in_right (I := ProdObj T Throw) (J := Level)) (internalConst _ k0))))
      obtain ⟨u4, hu4⟩ := approx_hsum (small_level G) (f := fun p : ProdObj (ProdObj T Throw) Level =>
          g4 (left (left p)) (right (left p)) (right p) k0)
        ⟨v, fun p => by
          rw [← congrFun hv p]
          have hw := hu0 (ipair (left (left p)) (ipair (right (left p)) (ipair (right p) k0)))
          unfold At at hw
          rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair] at hw
          exact hw⟩
      exact approx_ravg_of_pair (I := T) (Ω := Throw) (f := fun t i => hsum (I := Level) (fun j => g4 t i j k0))
        ⟨u4, fun p => by
          have hp := hu4 p; dsimp only at hp ⊢
          have hq : (fun j : Level => g4 (left (left (zip p j))) (right (left (zip p j))) (right (zip p j)) k0) =
              fun j : Level => g4 (left p) (right p) j k0 :=
            funext fun j => by rw [left_zip, right_zip]
          rwa [hq] at hp⟩
    change (bins G).ht * (ErXtrClean.ravg (fun t : T => ErXtrClean.ravg (fun i : Throw => hsum (I := Level) (fun j : Level => g4 t i j k0))) / V.dim) ≤
      ErXtrClean.ravg (fun t : T => GradeOps.flagOver (U t) (W t)) / V.dim + 2 * (bins G).err
    rw [mul_div_assoc', ← ravg_mul (bins G).ht hL_app,
      show ErXtrClean.ravg (fun t : T => GradeOps.flagOver (U t) (W t)) / V.dim + 2 * (bins G).err =
        ErXtrClean.ravg (fun t : T => GradeOps.flagOver (U t) (W t) + 2 * (bins G).err * V.dim) / V.dim by
          rw [ravg_add hov_app (approx_const T _), ErXtrClean.ravg_const, add_div, mul_div_cancel_right₀ _ pos.ne']]
    refine div_le_div_of_nonneg_right (ravg_mono (approx_mul (bins G).ht hL_app) (approx_add hov_app (approx_const T _)) fun t => ?_) pos.le
    cases hi
    · exact (bins G).lo_leak (U t) (W t)
    · exact (bins G).hi_leak (U t) (W t)
  have hht_inv : (bins G).ht⁻¹ = res G (Q 509200000) := by
    apply inv_eq_of_mul_eq_one_right
    change res G (Q 509200000)⁻¹ * res G (Q 509200000) = 1
    rw [← res_mul_of_mod (q_inv_mod_deep G 509200000) (q_mod_deep (by omega)),
      inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne', res_one]
  have hht_pos : (0 : G.R) < (bins G).ht := by
    have hne : (bins G).ht ≠ 0 := fun h0 => by
      have h1 : (0 : G.R) = 1 := by
        have := congrArg (· * res G (Q 509200000)) h0
        rw [zero_mul, ← hht_inv] at this
        have h2 : (bins G).ht * (bins G).ht⁻¹ = 1 := by
          rw [hht_inv]; change res G (Q 509200000)⁻¹ * res G (Q 509200000) = 1
          rw [← res_mul_of_mod (q_inv_mod_deep G 509200000) (q_mod_deep (by omega)),
            inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne', res_one]
        linarith
      exact zero_ne_one h1
    exact lt_of_le_of_ne (bins G).ht_nn hne.symm
  have hdiv : countR G * cU.leak cW ≤ ((room T pos).mean (fun t => GradeOps.flagOver (U t) (W t)) + 2 * (bins G).err) / (bins G).ht :=
    (le_div_iff₀' hht_pos).mpr hbound
  have hm_ov : W1.Much (peak G).val (((room T pos).mean (fun t => GradeOps.flagOver (U t) (W t))) / (bins G).ht).val 1 := by
    apply much_of_sq_much_L
    have hsq_le : (((room T pos).mean (fun t => GradeOps.flagOver (U t) (W t))) / (bins G).ht) ^ 2 ≤ U.d2 W * res G (Q 509200000) ^ 2 := by
      rw [div_pow, div_eq_mul_inv, ← inv_pow, hht_inv]
      exact mul_le_mul_of_nonneg_right (ray_over_sq U W) (sq_nonneg _)
    have hgr_sq : W1.Grow (rich G).val (res G (Q 509200000) ^ 2).val 1 := by
      have h1 := res_grow_rich (G := G) (i := 509200000) (by omega)
      have hsq_eq : (res G (Q 509200000) ^ 2).val = (res G (Q 509200000)).val * (res G (Q 509200000)).val := by
        rw [sq]; rfl
      rw [hsq_eq]; exact grow_mul_one_L h1 h1
    have hprod_m : W1.Much (rich G).val (U.d2 W * res G (Q 509200000) ^ 2).val 1 :=
      much_mul_res_grow_L e hgr_sq
    have hm_sq : W1.Much (peak G).val ((((room T pos).mean (fun t => GradeOps.flagOver (U t) (W t))) / (bins G).ht) ^ 2).val 1 :=
      much_of_res_le_L (sq_nonneg _) hsq_le (much_peak_of_rich hprod_m)
    have hval_sq : ((((room T pos).mean (fun t => GradeOps.flagOver (U t) (W t))) / (bins G).ht) ^ 2).val =
        (((room T pos).mean (fun t => GradeOps.flagOver (U t) (W t))) / (bins G).ht).val ^ 2 := by
      rw [sq, sq]; rfl
    rwa [hval_sq] at hm_sq
  have hm_err : W1.Much (peak G).val (2 * (bins G).err / (bins G).ht).val 1 := by
    have herr_eq : 2 * (bins G).err / (bins G).ht = res G (2 * (Q 509600000)⁻¹) := by
      have h2 : (2 : G.R) = res G 2 := by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
      have mq : G.Mod (Q 509600000)⁻¹ := q_inv_mod_deep G 509600000
      have mht : G.Mod (Q 509200000)⁻¹ := q_inv_mod_deep G 509200000
      have hne2 : (Q 509200000 : Hy ℝ) ≠ 0 := (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne'
      calc 2 * (bins G).err / (bins G).ht
          = res G 2 * (res G ((Q 509200000)⁻¹ * (Q 509600000)⁻¹) * res G (Q 509200000)) := by
            rw [mul_div_assoc, div_eq_mul_inv, hht_inv, bins_err, tread, div_eq_mul_inv, h2]
        _ = res G 2 * res G (((Q 509200000)⁻¹ * (Q 509600000)⁻¹) * Q 509200000) := by
            rw [← res_mul_of_mod (mod_mul mht mq) (q_mod_deep (by omega))]
        _ = res G (2 * (((Q 509200000)⁻¹ * (Q 509600000)⁻¹) * Q 509200000)) := by
            rw [← res_mul_of_mod (mod_two G) (mod_mul (mod_mul mht mq) (q_mod_deep (by omega)))]
        _ = res G (2 * (Q 509600000)⁻¹) := by
            congr 1; rw [mul_comm (Q 509200000)⁻¹, mul_assoc, inv_mul_cancel₀ hne2, mul_one]
    rw [herr_eq]
    have hg2 : W1.Grow (peak G).val 2 1 := by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)
    have hm := much_mul_grow (much_peak_of_lt (G := G) (j := 509600000) (by omega)) hg2
    rw [mul_comm] at hm
    exact much_res_val_L (mod_mul (mod_two G) (q_inv_mod_deep G 509600000)) hm
  have hsum_m : W1.Much (peak G).val (countR G * cU.leak cW).val 1 := by
    rw [add_div] at hdiv
    exact much_of_res_le_L (mul_nonneg (countR_pos G).le (Cut.leak_nonneg _ _)) hdiv (much_add_res_L hm_ov hm_err)
  exact z.much_share_of_mul_count hsum_m

theorem edges (p : HPerm T) (fix : Ray.Near (rich G) ((z.X full).pull p) (z.X full)) :
    W1.Much (peak G).val ((z.tray.lo.pull (repeatOn p)).gap z.tray.lo).val z.tray.share.val ∧
    W1.Much (peak G).val ((z.tray.hi.pull (repeatOn p)).gap z.tray.hi).val z.tray.share.val := by
  have hlo1 := z.corner_leak false ((z.X full).pull p) (z.X full) fix
  have hlo2 := z.corner_leak false (z.X full) ((z.X full).pull p) fix.symm
  have hhi1 := z.corner_leak true ((z.X full).pull p) (z.X full) fix
  have hhi2 := z.corner_leak true (z.X full) ((z.X full).pull p) fix.symm
  have heq_lo_pull : z.tray.lo.pull (repeatOn p) = binsPartCut (pos := pos) false ((z.X full).pull p) := by
    apply Cut.ext; intro w
    let w0 : Samples T := w
    let w' : Samples T := hpermApply (repeatOn p) w0
    let fX : T → Flag V := (z.X full).val
    have h1 : ifst (A := T) (B := Rain) w' = hpermApply p (ifst (A := T) (B := Rain) w0) := repeatOn_fst p w0
    have h2 : isnd (A := T) (B := Rain) w' = isnd (A := T) (B := Rain) w0 := repeatOn_snd p w0
    change ((bins G).part (ifst (isnd (A := T) (B := Rain) w')) (fX (ifst (A := T) (B := Rain) w'))
        (ifst (isnd (isnd (A := T) (B := Rain) w')))).lo =
      ((bins G).part (ifst (isnd (A := T) (B := Rain) w0)) (fX (hpermApply p (ifst (A := T) (B := Rain) w0)))
        (ifst (isnd (isnd (A := T) (B := Rain) w0)))).lo
    rw [h1, h2]
  have heq_lo : z.tray.lo = binsPartCut (pos := pos) false (z.X full) := by
    apply Cut.ext; intro w; rfl
  have heq_hi_pull : z.tray.hi.pull (repeatOn p) = binsPartCut (pos := pos) true ((z.X full).pull p) := by
    apply Cut.ext; intro w
    let w0 : Samples T := w
    let w' : Samples T := hpermApply (repeatOn p) w0
    let fX : T → Flag V := (z.X full).val
    have h1 : ifst (A := T) (B := Rain) w' = hpermApply p (ifst (A := T) (B := Rain) w0) := repeatOn_fst p w0
    have h2 : isnd (A := T) (B := Rain) w' = isnd (A := T) (B := Rain) w0 := repeatOn_snd p w0
    change ((bins G).part (ifst (isnd (A := T) (B := Rain) w')) (fX (ifst (A := T) (B := Rain) w'))
        (ifst (isnd (isnd (A := T) (B := Rain) w')))).hi =
      ((bins G).part (ifst (isnd (A := T) (B := Rain) w0)) (fX (hpermApply p (ifst (A := T) (B := Rain) w0)))
        (ifst (isnd (isnd (A := T) (B := Rain) w0)))).hi
    rw [h1, h2]
  have heq_hi : z.tray.hi = binsPartCut (pos := pos) true (z.X full) := by
    apply Cut.ext; intro w; rfl
  constructor
  · rw [heq_lo_pull, heq_lo]; unfold Cut.gap
    exact much_add_gen hlo1 hlo2
  · rw [heq_hi_pull, heq_hi]; unfold Cut.gap
    exact much_add_gen hhi1 hhi2

omit [PlayerDials.Deep G] [EngineHxLaws C] in
private theorem sec_down_bot_T {W : C.Obj} (P : Sector W) : SectorOps.down P ⊥ = ⊥ := by
  apply SectorOps.up_injective P
  rw [SectorOps.up_down, show SectorOps.up P ⊥ = P.lo from rfl, bot_inf_eq, bot_sup_eq]

private theorem sectorSee_rescore {W : C.Obj} (P : Sector W) (X : Flag W) (f : Curve G)
    (hf_int : IsInternal (A := fixed ℝ) (B := fixed ℝ) f.run) :
    sectorSee P (flagRescore X f.run f.mono (fun hm => f.mod hm) f.internal) =
      flagRescore (sectorSee P X) f.run f.mono (fun hm => f.mod hm) f.internal := by
  apply R12EngineLift.Flag.ext; intro t
  obtain ⟨g, hg⟩ := X.support
  obtain ⟨j0, gs, hgs⟩ := exists_pay ((tok_payload g.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  obtain ⟨r, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j0.stage))
  have ht_eq : t = germ r.stage ts := fixedPay (x := (t : fixed ℝ)) hts.symm
  by_cases hne : ∃ x : Hy ℝ, HFinset.mem x g.points ∧ t ≤ f.run x
  · obtain ⟨uf, huf⟩ := hf_int
    obtain ⟨r2, fs, hfs⟩ := exists_pay ((tok_payload uf).trans (arrTok (fixedTok ℝ r.stage) (fixedTok ℝ r.stage)))
    let filt (k : Sample) : Finset ℝ := (gs (r (r2 k))).filter (fun x => ts (r2 k) ≤ fs k x)
    have hfilt_ne : ∀ᶠ k in base r2.stage, (filt k).Nonempty := by
      obtain ⟨x0, hx0_mem, hx0_le⟩ := hne
      obtain ⟨r3, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x0).trans (fixedTok ℝ r2.stage))
      have hmem := (memPay (x := (x0 : fixed ℝ)) hxs.symm (payAt (payAt hgs.symm r) (r2.comp r3))).mp hx0_mem
      have hev_f := evalPay (fixedTok ℝ r3.stage) (payAt hfs.symm r3) hxs.symm
      have hfx0 : f.run x0 = germ r3.stage (fun k => fs (r3 k) (xs k)) := by
        rw [congrFun huf x0]; exact fixedPay (x := (ieval uf x0 : fixed ℝ)) hev_f
      have hle_ev : ∀ᶠ k in base r3.stage, ts (r2 (r3 k)) ≤ fs (r3 k) (xs k) := by
        rw [ht_eq, hfx0] at hx0_le
        have ht_r3 : germ r.stage ts = germ r3.stage (fun k => ts (r2 (r3 k))) :=
          congrArg (germEquiv ℝ).symm (g_reidx (r2.comp r3) ts).symm
        rw [ht_r3] at hx0_le
        exact (hyPred₂_iff (· ≤ ·)).mp hx0_le
      have hne_r3 : ∀ᶠ k in base r3.stage, (filt (r3 k)).Nonempty := by
        filter_upwards [hmem, hle_ev] with k hmk hlk
        exact ⟨xs k, Finset.mem_filter.mpr ⟨hmk, hlk⟩⟩
      exact (reidx_ev r3).mp hne_r3
    let mFn (k : Sample) : ℝ := if h : (filt k).Nonempty then (filt k).min' h else 0
    let x0 : Hy ℝ := germ r2.stage mFn
    have hx0_mem : HFinset.mem x0 g.points := by
      rw [memPay (x := (x0 : fixed ℝ)) (payFixed x0 rfl) (payAt (payAt hgs.symm r) r2)]
      filter_upwards [hfilt_ne] with k hk
      dsimp only [mFn]; rw [dite_eq_left hk]
      exact (Finset.mem_filter.mp (Finset.min'_mem (filt k) hk)).1
    have hx0_le : t ≤ f.run x0 := by
      have hev_f := evalPay (fixedTok ℝ r2.stage) hfs.symm (payFixed x0 rfl)
      have hfx0 : f.run x0 = germ r2.stage (fun k => fs k (mFn k)) := by
        rw [congrFun huf x0]; exact fixedPay (x := (ieval uf x0 : fixed ℝ)) hev_f
      have ht_r2 : t = germ r2.stage (fun k => ts (r2 k)) :=
        ht_eq.trans (congrArg (germEquiv ℝ).symm (g_reidx r2 ts).symm)
      rw [ht_r2, hfx0]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [hfilt_ne] with k hk
      dsimp only [mFn]; rw [dite_eq_left hk]
      exact (Finset.mem_filter.mp (Finset.min'_mem (filt k) hk)).2
    have hx0_min : ∀ y : Hy ℝ, HFinset.mem y g.points → t ≤ f.run y → x0 ≤ y := by
      intro y hy_mem hy_le
      obtain ⟨r3, ys, hys⟩ := exists_pay ((tok_payload (I := fixed ℝ) y).trans (fixedTok ℝ r2.stage))
      have hmem := (memPay (x := (y : fixed ℝ)) hys.symm (payAt (payAt hgs.symm r) (r2.comp r3))).mp hy_mem
      have hev_f := evalPay (fixedTok ℝ r3.stage) (payAt hfs.symm r3) hys.symm
      have hfy : f.run y = germ r3.stage (fun k => fs (r3 k) (ys k)) := by
        rw [congrFun huf y]; exact fixedPay (x := (ieval uf y : fixed ℝ)) hev_f
      have ht_r3 : t = germ r3.stage (fun k => ts (r2 (r3 k))) :=
        ht_eq.trans (congrArg (germEquiv ℝ).symm (g_reidx (r2.comp r3) ts).symm)
      have hle_ev : ∀ᶠ k in base r3.stage, ts (r2 (r3 k)) ≤ fs (r3 k) (ys k) := by
        rw [ht_r3, hfy] at hy_le; exact (hyPred₂_iff (· ≤ ·)).mp hy_le
      have hx0_r3 : x0 = germ r3.stage (fun k => mFn (r3 k)) :=
        congrArg (germEquiv ℝ).symm (g_reidx r3 mFn).symm
      have hy_eq : y = germ r3.stage ys := fixedPay (x := (y : fixed ℝ)) hys.symm
      rw [hx0_r3, hy_eq]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [(reidx_ev r3).mpr hfilt_ne, hmem, hle_ev] with k hne_k hmk hlk
      dsimp only [mFn]; rw [dite_eq_left hne_k]
      exact Finset.min'_le (filt (r3 k)) (ys k) (Finset.mem_filter.mpr ⟨hmk, hlk⟩)
    have hL : (flagRescore X f.run f.mono (fun hm => f.mod hm) f.internal).cut t = X.cut x0 := by
      apply le_antisymm
      · refine cut_flagRescore_le.mpr fun a ha => hg.le fun y hy hay => hx0_min y hy (ha.trans (f.mono hay))
      · exact le_cut_flagRescore hx0_le
    have hR : (flagRescore (sectorSee P X) f.run f.mono (fun hm => f.mod hm) f.internal).cut t = SectorOps.down P (X.cut x0) := by
      apply le_antisymm
      · refine cut_flagRescore_le.mpr fun a ha => SectorOps.down_mono P (hg.le fun y hy hay => hx0_min y hy (ha.trans (f.mono hay)))
      · exact le_cut_flagRescore (X := sectorSee P X) hx0_le
    rw [sectorSee_cut, hL, hR]
  · have hbot : ∀ a : Hy ℝ, t ≤ f.run a → X.cut a = ⊥ := fun a ha =>
      hg.empty fun y hy => lt_of_not_ge fun hya => hne ⟨y, hy, ha.trans (f.mono hya)⟩
    have hL : (flagRescore X f.run f.mono (fun hm => f.mod hm) f.internal).cut t = ⊥ :=
      le_antisymm (cut_flagRescore_le.mpr fun a ha => (hbot a ha).le) bot_le
    have hR : (flagRescore (sectorSee P X) f.run f.mono (fun hm => f.mod hm) f.internal).cut t = ⊥ :=
      le_antisymm (cut_flagRescore_le.mpr fun a ha => by
        rw [sectorSee_cut, hbot a ha, sec_down_bot_T]) bot_le
    rw [sectorSee_cut, hL, hR, sec_down_bot_T]

private theorem dress_see (P : Sector V) (f : Curve G) (hf_int : IsInternal (A := fixed ℝ) (B := fixed ℝ) f.run)
    (s : Bit) (j : Level) (k : Hy ℕ) (X : Flag V) :
    sectorSee P (dress f s j k X) = dress f s j k (sectorSee P X) := by
  unfold dress
  rw [sectorSee_rescore P _ f hf_int, GradeOps.sectorSee_shift]

private def liftRoom (U : (room T pos).Ray) : (room (Samples T) pos).Ray :=
  ⟨fun w => U (ifst (A := (room T pos).Ω) (B := Rain) w), fun Q u => by
    let u' : Arr Q.obj (ProdObj (room T pos).Ω Rain) := u
    obtain ⟨uf, huf⟩ := internalComp (StackOps.internal_ifst (room T pos).Ω Rain) ⟨u', rfl⟩
    obtain ⟨hp, sg, hsg_int, hsg_gr⟩ := U.legal Q uf
    have heq (q : Q) : ifst (A := (room T pos).Ω) (B := Rain) (ieval u' q) = ieval uf q := congrFun huf q
    refine ⟨fun P v t ht => ?_, sg, hsg_int, fun q => by
      change R12EngineLift.Grained (U (ifst (A := (room T pos).Ω) (B := Rain) (ieval u' q))).cut (sg q)
      rw [heq q]; exact hsg_gr q⟩
    have h1 := hp P v t ht
    have hfe : (fun p => Law.code ((U (ifst (A := (room T pos).Ω) (B := Rain) (ieval u' (ieval v p)))).cut (t p)).zone) =
        fun p => Law.code ((U (ieval uf (ieval v p))).cut (t p)).zone :=
      funext fun p => by rw [heq (ieval v p)]
    change C.zoneSpace.plot (fun p => Law.code ((U (ifst (A := (room T pos).Ω) (B := Rain) (ieval u' (ieval v p)))).cut (t p)).zone)
    rw [hfe]; exact h1⟩

private def stepRayRoom (s : Bit) : (room (Samples T) pos).Ray :=
  shiftZeroRay (room (Samples T) pos) (fun w => offset G s (level w) (notch w))
    (fun w => offset_m G s (level w) (notch w))
    (internal_offset G (internalConst (Samples T) s) (internal_level T) (internal_notch T))

def raw (U : (room T pos).Ray) (s : Bit) : (room (Samples T) pos).Ray :=
  (liftRoom (pos := pos) U + stepRayRoom (pos := pos) s).bend (Notch.dial G s)

theorem wrap (U : (room T pos).Ray) (s : Bit) : z.tune U s = z.tray.see (raw (pos := pos) U s) := by
  apply Ray.ext; intro w
  let R0 : (room (Samples T) pos).Ray := liftRoom (pos := pos) U + stepRayRoom (pos := pos) s
  have h1 : (z.bounce U + z.stepRay s) w =
      flagShift (sectorSee (z.piece w) (U (ifst w))) (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w)) :=
    flag_add_shift _ _ _
  have h2 : R0 w =
      flagShift (U (ifst w)) (offset G s (level w) (notch w)) (offset_m G s (level w) (notch w)) :=
    flag_add_shift _ _ _
  change flagRescore ((z.bounce U + z.stepRay s) w) (Notch.dial G s).run (Notch.dial G s).mono
      (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal =
    sectorSee (z.piece w) (flagRescore (R0 w)
      (Notch.dial G s).run (Notch.dial G s).mono (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal)
  rw [h1, h2]
  exact (dress_see (z.piece w) (Notch.dial G s) (internal_dial_fn G s) s (level w) (notch w) (U (ifst w))).symm

theorem raw_pull (U : (room T pos).Ray) (s : Bit) (p : HPerm T) :
    (raw (pos := pos) U s).pull (repeatOn p) = raw (pos := pos) (U.pull p) s := by
  apply Ray.ext; intro w
  let w0 : Samples T := w
  let w' : Samples T := hpermApply (repeatOn p) w0
  let fU : T → Flag V := U.val
  have h1 : ifst w' = hpermApply p (ifst w0) := repeatOn_fst p w0
  have h2 : isnd w' = isnd w0 := repeatOn_snd p w0
  have hlv : level w' = level w0 := congrArg (fun r => ifst (isnd r)) h2
  have hnt : notch w' = notch w0 := congrArg (fun r => hval (isnd (isnd r))) h2
  have harg : flagAdd (fU (ifst w')) (flagShift (flagZero V) (offset G s (level w') (notch w')) (offset_m G s (level w') (notch w'))) =
      flagAdd (fU (hpermApply p (ifst w0))) (flagShift (flagZero V) (offset G s (level w0) (notch w0)) (offset_m G s (level w0) (notch w0))) := by
    rw [h1, hlv, hnt]
  change flagRescore (flagAdd (fU (ifst w')) (flagShift (flagZero V) (offset G s (level w') (notch w')) (offset_m G s (level w') (notch w'))))
      (Notch.dial G s).run (Notch.dial G s).mono (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal =
    flagRescore (flagAdd (fU (hpermApply p (ifst w0))) (flagShift (flagZero V) (offset G s (level w0) (notch w0)) (offset_m G s (level w0) (notch w0))))
      (Notch.dial G s).run (Notch.dial G s).mono (fun hm => (Notch.dial G s).mod hm) (Notch.dial G s).internal
  rw [harg]

omit [PlayerDials.Deep G] in
private theorem cut_slide {E : Lab C} (A B C' D F : E.Cut) :
    (A ⊓ B ⊔ C').gap (A ⊓ D ⊔ F) ≤ B.gap D + C'.gap F := by
  have he : A.gap A = 0 := by
    unfold Cut.gap Cut.leak
    have h0 : (fun w : E.Ω => subLeak (A w) (A w)) = fun _ => 0 :=
      funext fun w => by unfold subLeak; rw [inf_idem, sub_self]
    rw [h0, E.mean_zero, add_zero]
  have h1 := Cut.gap_sup (A ⊓ B) C' (A ⊓ D) F
  have h2 := Cut.gap_inf A B A D
  linarith only [h1, h2, he]

theorem follow_pull (U : (room T pos).Ray) (s : Bit) (p : HPerm T)
    (fix : Ray.Near (rich G) ((z.X full).pull p) (z.X full)) :
    trayFollows z.tray (peak G) (repeatOn p) (z.tune U s) (z.tune (U.pull p) s) := by
  intro i
  let A : (room (Samples T) pos).Cut := ((raw (pos := pos) U s).cut (hintToReal i)).pull (repeatOn p)
  have hL : (z.tray.up ((z.tune U s).cut (hintToReal i))).pull (repeatOn p) =
      A ⊓ z.tray.hi.pull (repeatOn p) ⊔ z.tray.lo.pull (repeatOn p) := by
    rw [z.wrap U s, tray_see_cut, tray_up_down]
    apply Cut.ext; intro w; rfl
  have hR : z.tray.up ((z.tune (U.pull p) s).cut (hintToReal i)) =
      A ⊓ z.tray.hi ⊔ z.tray.lo := by
    rw [z.wrap (U.pull p) s, tray_see_cut, tray_up_down, ← raw_pull (pos := pos) U s p]
    apply Cut.ext; intro w; rfl
  rw [hL, hR]
  have hle : (A ⊓ z.tray.hi.pull (repeatOn p) ⊔ z.tray.lo.pull (repeatOn p)).gap (A ⊓ z.tray.hi ⊔ z.tray.lo) ≤
      (z.tray.hi.pull (repeatOn p)).gap z.tray.hi + (z.tray.lo.pull (repeatOn p)).gap z.tray.lo :=
    cut_slide A _ _ _ _
  obtain ⟨hlo, hhi⟩ := z.edges p fix
  have hnn : 0 ≤ (A ⊓ z.tray.hi.pull (repeatOn p) ⊔ z.tray.lo.pull (repeatOn p)).gap (A ⊓ z.tray.hi ⊔ z.tray.lo) := by
    exact add_nonneg (Cut.leak_nonneg _ _) (Cut.leak_nonneg _ _)
  exact z.much_share_le hnn hle (much_add_gen hhi hlo)

theorem follows (U W : (room T pos).Ray) (s : Bit) (p : HPerm T)
    (fix : Ray.Near (rich G) ((z.X full).pull p) (z.X full))
    (e : Ray.Near (rich G) (U.pull p) W) :
    trayFollows z.tray (peak G) (repeatOn p) (z.tune U s) (z.tune W s) := by
  intro i
  let a := (z.tray.up ((z.tune U s).cut (hintToReal i))).pull (repeatOn p)
  let b := (z.tune (U.pull p) s).cut (hintToReal i)
  let c := (z.tune W s).cut (hintToReal i)
  have h : W1.Much (peak G).val (a.gap (z.tray.up b)).val z.tray.share.val := z.follow_pull U s p fix i
  have hg : W1.Much (peak G).val (b.gap c).val 1 :=
    gap_wall.mpr ((z.tune_near s (e.mono (res_grow_rich (i := 509100000) (by omega)))).high
      (z.tune_whole (U.pull p) s).integral (z.tune_whole W s).integral i)
  have hu : (z.tray.up b).gap (z.tray.up c) = z.tray.share * b.gap c := by
    unfold Cut.gap; rw [tray_leak_up, tray_leak_up, ← mul_add]
  have htri : a.gap (z.tray.up c) ≤ a.gap (z.tray.up b) + (z.tray.up b).gap (z.tray.up c) := by
    unfold Cut.gap; linarith [a.triangle (z.tray.up b) (z.tray.up c), (z.tray.up c).triangle (z.tray.up b) a]
  rw [hu] at htri
  have hsh_pos : (0 : Hy ℝ) < z.tray.share.val := z.tray.share_pos
  have hmul_m : W1.Much (peak G).val (z.tray.share * b.gap c).val z.tray.share.val := by
    intro ⟨k, hk⟩
    apply hg; refine ⟨k, ?_⟩
    rw [abs_one]
    change |z.tray.share.val| ≤ max 2 |(peak G).val| ^ k * |z.tray.share.val * (b.gap c).val| at hk
    rw [abs_of_pos hsh_pos, abs_mul, abs_of_pos hsh_pos] at hk
    rw [← mul_le_mul_iff_left₀ hsh_pos]; linarith only [hk]
  have hnn : 0 ≤ a.gap (z.tray.up c) := add_nonneg (Cut.leak_nonneg _ _) (Cut.leak_nonneg _ _)
  exact z.much_share_le hnn htri (much_add_gen h hmul_m)

end Stock
end LaunchCore
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
