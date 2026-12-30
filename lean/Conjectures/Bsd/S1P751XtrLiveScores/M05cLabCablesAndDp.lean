import Conjectures.Bsd.S1P751XtrLiveScores.M05bLabChannels
import Conjectures.Bsd.S1P751XtrLiveScores.M04hDpStepAdd

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Lab cables, Ladder-to-Cable transfer (reval_cross & reval_imp), Tray, Glass,
   and the G_poly -> Fold bridge (dpRayPath_fold) eliminating Writes O at any scale p. -/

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
open DpCore SubtotalOps DpGraph DpConstruct DpBounds DpKerAndLift DpLift DpMain DpStepAdd
open LabCore LabCore.Lab LabChannels
open scoped Classical

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem unaryInternal {I : Obj.{0}} {α β : Type} (f : α → β) {g : I → Hy α}
    (hg : IsInternal (A := I) (B := fixed α) g) :
    IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ => f x) hg hg
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fi, hfi⟩ := hy_single_germ (g i)
  rw [← hfi, hyMap₂_germ, hyMap_germ]

private theorem much_of_tiny {G : Scale} {p x : Hy ℝ} (mp : G.Mod p) (hx : G.Tiny x) :
    W1.Much p x 1 := much_change mp hx

private theorem much_of_grow {p q x : Hy ℝ} (h : W1.Grow q p 1) (hx : W1.Much q x 1) :
    W1.Much p x 1 := much_change h hx

private theorem hintToReal_mul (a b : Hy ℤ) : hintToReal (a * b) = hintToReal a * hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  unfold hintToReal
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· * ·) _ _) = hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_mul _ _)

private theorem hintToReal_hnatToInt (n : Hy ℕ) : hintToReal (hnatToInt n) = hnatToReal n := by
  obtain ⟨j, fn, rfl⟩ := hy_single_germ n
  unfold hintToReal hnatToInt hnatToReal
  rw [hyMap_germ, hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_natCast _)

namespace LabCablesAndDp

/-! ## 1. `Green`, `Cable`, `ravg_almostLE_cross`, `ravg_much_imp`, and `Cable.ofLadder` -/

section Cables
variable {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} {C' : HXSysGlobal H μ}
variable [EngineHxLaws C] [EngineHxLaws C'] {E : Lab C} {D : Lab C'}
variable {p : G.R} {q : H.R}

/-- Green 5-tuple in a bounded lattice. -/
structure Green {L : Type*} [Lattice L] [BoundedOrder L] (a a' b b' c : L) : Prop where
  left : IsCompl a a'
  right : IsCompl b b'
  ports : Ports a b b'
  horn : a ⊓ b ≤ c

theorem green {L : Type*} [Lattice L] [BoundedOrder L] {a a' c : L}
    (h : IsCompl a a') (k : a ≤ c) : Green a a' a a' c :=
  ⟨h, h, by simp [Ports], by simpa⟩

abbrev Go (p : G.R) (a a' b b' c : E.Cut) : Prop :=
  Green (wall p a) (wall p a') (wall p b) (wall p b') (wall p c)

/-- Through-tier logic transfer `Cable E p D q L`. -/
structure Cable (E : Lab C) (p : G.R) (D : Lab C') (q : H.R) (L : Hy ℝ) where
  aligned : W1.Grow q.val p.val 1 ∧ W1.Grow p.val q.val 1
  link : E.Cut → D.Cut → Prop
  top : link ⊤ ⊤
  bot : link ⊥ ⊥
  budget : 0 ≤ L ∧ W1.Grow p.val L 1
  len {a u} : link a u → W1.AlmostLE p.val u.dim.val (L * a.dim.val)
  go : ∀ {a a' b b' c u u' v v' w}, link a u → link a' u' → link b v → link b' v' →
    link c w → Go p a a' b b' c → Go q u u' v v' w

/-- Pointwise `AlmostLE` averages to `AlmostLE` on `ravg` via internal maximum attainment. -/
theorem ravg_almostLE_cross {Ω : Obj.{0}} [HFinite Ω] [Nonempty Ω]
    {f : Ω → G.R} {g : Ω → H.R} {L : Hy ℝ}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v)
    (hal : W1.Grow q.val p.val 1 ∧ W1.Grow p.val q.val 1)
    (hLnn : 0 ≤ L) (hLgr : W1.Grow p.val L 1)
    (hpt : ∀ w : Ω, W1.AlmostLE p.val (g w).val (L * (f w).val)) :
    W1.AlmostLE p.val (ravg g).val (L * (ravg f).val) := by
  obtain ⟨uf, huf⟩ := hf; obtain ⟨ug, hug⟩ := hg
  obtain ⟨uL, huL⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y)
    (internalConst Ω (B := fixed ℝ) L) ⟨uf, rfl⟩
  obtain ⟨udiff, hudiff⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y)
    ⟨ug, rfl⟩ ⟨uL, rfl⟩
  have hudiff_eq (w : Ω) : (ieval udiff w : Hy ℝ) = (ieval ug w : Hy ℝ) - L * ieval uf w := by
    rw [← congrFun hudiff w, ← congrFun huL w]; rfl
  obtain ⟨w0, hw0⟩ := internal_max_attained udiff
  have hmean_le : meanInternal ug - L * meanInternal uf ≤ ieval udiff w0 := by
    obtain ⟨wL, hwLe, hwLm⟩ := meanInternal_mul L uf
    obtain ⟨wd, hwde, hwdm⟩ := meanInternal_sub ug wL
    obtain ⟨_, i1, _, hhi⟩ := meanInternal_bounds wd
    have hwd_eq (w : Ω) : (ieval wd w : Hy ℝ) = ieval udiff w := by
      rw [hwde w, hwLe w, hudiff_eq w]
    rw [← hwLm, ← hwdm]; exact hhi.trans (by rw [hwd_eq i1]; exact hw0 i1)
  have ht_g : W1.Much p.val (meanInternal ug - (ravg g).val) 1 := by
    rw [approx_ravg_eq hug]
    exact much_of_grow hal.1 (much_of_tiny (mod_mem q.property) (res_approx hug.mean_mod))
  have ht_f : W1.Much p.val (meanInternal uf - (ravg f).val) 1 := by
    rw [approx_ravg_eq huf]; exact much_of_tiny (mod_mem p.property) (res_approx huf.mean_mod)
  have ht_g0 : W1.Much p.val (ieval ug w0 - (g w0).val) 1 :=
    much_of_grow hal.1 (much_of_tiny (mod_mem q.property) (hug w0))
  have ht_f0 : W1.Much p.val (ieval uf w0 - (f w0).val) 1 :=
    much_of_tiny (mod_mem p.property) (huf w0)
  have hmuch_err : W1.Much p.val (((ravg g).val - L * (ravg f).val) - ((g w0).val - L * (f w0).val) -
      ((meanInternal ug - L * meanInternal uf) - ieval udiff w0)) 1 := by
    rw [hudiff_eq w0]
    have heq : ((ravg g).val - L * (ravg f).val) - ((g w0).val - L * (f w0).val) -
        ((meanInternal ug - L * meanInternal uf) - ((ieval ug w0 : Hy ℝ) - L * ieval uf w0)) =
        -(meanInternal ug - (ravg g).val) + L * (meanInternal uf - (ravg f).val) +
        (ieval ug w0 - (g w0).val) + -(L * (ieval uf w0 - (f w0).val)) := by ring
    rw [heq]
    exact much_add (much_add (much_add (much_neg ht_g) (by rw [mul_comm]; exact much_mul_grow ht_f hLgr)) ht_g0)
      (much_neg (by rw [mul_comm]; exact much_mul_grow ht_f0 hLgr))
  have hle_max : max ((ravg g).val - L * (ravg f).val) 0 ≤
      max ((g w0).val - L * (f w0).val) 0 +
      |((ravg g).val - L * (ravg f).val) - ((g w0).val - L * (f w0).val) -
        ((meanInternal ug - L * meanInternal uf) - ieval udiff w0)| := by
    apply max_le
    · linarith [le_max_left ((g w0).val - L * (f w0).val) 0, hmean_le,
        le_abs_self (((ravg g).val - L * (ravg f).val) - ((g w0).val - L * (f w0).val) -
          ((meanInternal ug - L * meanInternal uf) - ieval udiff w0))]
    · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
  change W1.Much p.val (max ((ravg g).val - L * (ravg f).val) 0) 1
  exact much_of_abs_le (much_add (hpt w0) (much_of_abs_le hmuch_err (by rw [abs_abs])))
    (by rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg (le_max_right _ _) (abs_nonneg _))]; exact hle_max)

/-- Pointwise `Much -> Much` lifts to `ravg` via Markov inequality and clamped internal arrays. -/
theorem ravg_much_imp {Ω : Obj.{0}} [fin : HFinite Ω] [ne : Nonempty Ω]
    {f : Ω → G.R} {g : Ω → H.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v)
    (hal : W1.Grow q.val p.val 1 ∧ W1.Grow p.val q.val 1)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w) (hg_bd : ∀ w, g w ≤ 3)
    (himp : ∀ w, W1.Much p.val (f w).val 1 → W1.Much p.val (g w).val 1)
    (havg : W1.Much p.val (ravg f).val 1) :
    W1.Much p.val (ravg g).val 1 := by
  obtain ⟨uf0, huf0⟩ := hf; obtain ⟨ug0, hug0⟩ := hg
  -- Clamp `uf := max uf0 0` and `ug := min (max ug0 0) 3` so stagewise values satisfy `0 ≤ fs`, `0 ≤ gs ≤ 3`!
  obtain ⟨uf, huf_eq⟩ := unaryInternal (fun x : ℝ => max x 0) ⟨uf0, rfl⟩
  obtain ⟨ug, hug_eq⟩ := unaryInternal (fun x : ℝ => min (max x 0) 3) ⟨ug0, rfl⟩
  have hmax0_eq (x : Hy ℝ) : hyMap (fun t : ℝ => max t 0) x = max x 0 := by
    obtain ⟨j, fx, rfl⟩ := hy_single_germ x
    rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    change hyMap (fun t : ℝ => max t 0) (germ j fx) = hyMap₂ max (germ j fx) (germ j fun _ => (0 : ℝ))
    rw [hyMap_germ, hyMap₂_germ]
  have hclamp3_eq (x : Hy ℝ) : hyMap (fun t : ℝ => min (max t 0) 3) x = min (max x 0) 3 := by
    obtain ⟨j, fx, rfl⟩ := hy_single_germ x
    rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm,
      show (3 : Hy ℝ) = germ j (fun _ => (3 : ℝ)) from (germ_const _ _).symm]
    change hyMap (fun t : ℝ => min (max t 0) 3) (germ j fx) =
      hyMap₂ min (hyMap₂ max (germ j fx) (germ j fun _ => (0 : ℝ))) (germ j fun _ => (3 : ℝ))
    rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ]
  have huf : Approx f uf := fun w => by
    rw [← congrFun huf_eq w, hmax0_eq]
    have hnn : (0 : Hy ℝ) ≤ (f w).val := hf_nn w
    have hlip : |max (ieval uf0 w : Hy ℝ) 0 - (f w).val| ≤ |ieval uf0 w - (f w).val| := by
      rcases le_total (ieval uf0 w : Hy ℝ) 0 with h1 | h1
      · rw [max_eq_right h1, zero_sub, abs_neg, abs_of_nonneg hnn]
        exact (by linarith : (f w).val ≤ -(ieval uf0 w - (f w).val)).trans (neg_le_abs _)
      · rw [max_eq_left h1]
    exact tiny_of_abs_le (huf0 w) hlip
  have hug : Approx g ug := fun w => by
    rw [← congrFun hug_eq w, hclamp3_eq]
    have hlo : (0 : Hy ℝ) ≤ (g w).val := hg_nn w
    have hhi : (g w).val ≤ 3 := hg_bd w
    have hlip : |min (max (ieval ug0 w : Hy ℝ) 0) 3 - (g w).val| ≤ |ieval ug0 w - (g w).val| := by
      rcases le_total (ieval ug0 w : Hy ℝ) 0 with h1 | h1
      · rw [max_eq_right h1, min_eq_left (by norm_num), zero_sub, abs_neg, abs_of_nonneg hlo]
        exact (by linarith : (g w).val ≤ -(ieval ug0 w - (g w).val)).trans (neg_le_abs _)
      · rw [max_eq_left h1]
        rcases le_total (ieval ug0 w : Hy ℝ) 3 with h2 | h2
        · rw [min_eq_left h2]
        · rw [min_eq_right h2, abs_of_nonneg (by linarith)]
          exact (by linarith : 3 - (g w).val ≤ ieval ug0 w - (g w).val).trans (le_abs_self _)
    exact tiny_of_abs_le (hug0 w) hlip
  intro ⟨n, hn⟩
  rw [abs_one] at hn
  let M : Hy ℝ := max 2 |p.val| ^ n
  have hM_pos : 0 < M := pow_pos (lt_of_lt_of_le (by norm_num) (le_max_left 2 |p.val|)) n
  have hM_ge1 : (1 : Hy ℝ) ≤ M := one_le_pow₀ (le_trans (by norm_num) (le_max_left 2 |p.val|))
  let eps : Hy ℝ := (2 * M)⁻¹
  have heps_pos : 0 < eps := inv_pos.mpr (by linarith)
  have hrg_nn : 0 ≤ ravg g := ravg_nonneg ⟨ug, hug⟩ hg_nn
  have hrg_nn' : (0 : Hy ℝ) ≤ (ravg g).val := hrg_nn
  have hrg_ge : M⁻¹ ≤ (ravg g).val := by
    rw [abs_of_nonneg hrg_nn'] at hn
    exact (inv_le_iff_one_le_mul₀' hM_pos).mpr hn
  -- `meanInternal ug` is within `tiny_H` (hence `Much p`) of `(ravg g).val`, so `meanInternal ug ≥ 3/2 * eps`!
  have hmg_err : W1.Much p.val (meanInternal ug - (ravg g).val) 1 := by
    rw [approx_ravg_eq hug]
    exact much_of_grow hal.1 (much_of_tiny (mod_mem q.property) (res_approx hug.mean_mod))
  have hmg_ge : (3 / 2 : Hy ℝ) * eps ≤ meanInternal ug := by
    have hbd : |meanInternal ug - (ravg g).val| ≤ (1 / 2 : Hy ℝ) * eps := by
      by_contra hgt
      apply hmg_err; refine ⟨n + 2, ?_⟩
      rw [abs_one, pow_add]
      have h2 : (4 : Hy ℝ) ≤ max 2 |p.val| ^ 2 := by
        have hle := le_max_left (2 : Hy ℝ) |p.val|
        nlinarith only [hle]
      have hgt' := lt_of_not_ge hgt
      have hmul : 1 < (4 * M) * |meanInternal ug - (ravg g).val| := by
        have h := mul_lt_mul_of_pos_left hgt' (by positivity : (0 : Hy ℝ) < 4 * M)
        have heq : (4 * M) * ((1 / 2 : Hy ℝ) * eps) = 1 := by
          dsimp only [eps]
          rw [show (4 * M) * ((1 / 2 : Hy ℝ) * (2 * M)⁻¹) = (2 * M) * (2 * M)⁻¹ by ring,
            mul_inv_cancel₀ (by positivity)]
        rwa [heq] at h
      have hnn := abs_nonneg (meanInternal ug - (ravg g).val)
      nlinarith only [h2, hmul, hnn, hM_pos]
    have h1 := (abs_le.mp hbd).1
    have h2 : (2 : Hy ℝ) * eps = M⁻¹ := by
      dsimp only [eps]
      rw [mul_inv_rev, mul_comm M⁻¹, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    linarith only [h1, h2, hrg_ge]
  obtain ⟨j0, α, hΩ⟩ := obj_single_tok Ω
  obtain ⟨r1, fs0, hfs0⟩ := exists_pay ((tok_payload uf0).trans (arrTok hΩ (fixedTok ℝ j0)))
  obtain ⟨r2, gs0, hgs0⟩ := exists_pay ((tok_payload ug0).trans (arrTok (atStage hΩ r1) (fixedTok ℝ r1.stage)))
  obtain ⟨r3, es0, hes0⟩ := exists_pay ((tok_payload (I := fixed ℝ) eps).trans (fixedTok ℝ r2.stage))
  have ⟨w_init⟩ := ne
  obtain ⟨t0, ws0, _⟩ := exists_pay ((tok_payload w_init).trans (atStage (atStage (atStage hΩ r1) r2) r3))
  let hΩ' := atStage (atStage (atStage (atStage hΩ r1) r2) r3) t0
  let fs' := fun k w => max (fs0 (r2 (r3 (t0 k))) w) 0
  let gs' := fun k w => min (max (gs0 (r3 (t0 k)) w) 0) 3
  let es := fun k => es0 (t0 k)
  have hes : payload (I := fixed ℝ) eps = pay t0.stage es := payAt hes0.symm t0
  have huf_pay : payload uf = pay t0.stage fs' := by
    let uf_pack := pack (arrTok hΩ' (fixedTok ℝ t0.stage)) fs'
    have hf_pack : payload uf_pack = pay t0.stage fs' := payPack _ _
    rw [← hf_pack]; congr 1; apply arr_ext; intro w
    obtain ⟨t, ws, hws⟩ := exists_pay ((tok_payload w).trans hΩ')
    have h1 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt (payAt (payAt (payAt hfs0.symm r2) r3) t0) t) hws.symm)
    have h2 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt hf_pack t) hws.symm)
    rw [← congrFun huf_eq w, h1, h2]; exact hyMap_germ (fun x : ℝ => max x 0) _ _
  have hug_pay : payload ug = pay t0.stage gs' := by
    let ug_pack := pack (arrTok hΩ' (fixedTok ℝ t0.stage)) gs'
    have hg_pack : payload ug_pack = pay t0.stage gs' := payPack _ _
    rw [← hg_pack]; congr 1; apply arr_ext; intro w
    obtain ⟨t, ws, hws⟩ := exists_pay ((tok_payload w).trans hΩ')
    have h1 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt (payAt (payAt hgs0.symm r3) t0) t) hws.symm)
    have h2 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt hg_pack t) hws.symm)
    rw [← congrFun hug_eq w, h1, h2]; exact hyMap_germ (fun x : ℝ => min (max x 0) 3) _ _
  have hfin_ev : ∀ᶠ k in base t0.stage, Finite (α (r1 (r2 (r3 (t0 k))))) := (finiteAt hΩ').mp fin.out
  have hne_ev : ∀ᶠ k in base t0.stage, Nonempty (α (r1 (r2 (r3 (t0 k))))) :=
    Eventually.of_forall fun k => ⟨ws0 k⟩
  -- `S` MUST be eventually nonempty (otherwise `meanInternal ug ≤ eps < 3/2 * eps`)!
  have hS : ∀ᶠ k in base t0.stage, ∃ w : α (r1 (r2 (r3 (t0 k)))), es k ≤ gs' k w := by
    by_contra hnot
    have hbad : ∀ᶠ k in base t0.stage, ∀ w : α (r1 (r2 (r3 (t0 k)))), gs' k w < es k := by
      have hor := (Ultrafilter.eventually_or (f := ShelfModel.uf.map (trim t0.stage))).mp
        (Eventually.of_forall fun k => Classical.em (∃ w : α (r1 (r2 (r3 (t0 k)))), es k ≤ gs' k w))
      exact (hor.resolve_left hnot).mono fun k hk w => lt_of_not_ge (fun h => hk ⟨w, h⟩)
    have hle_eps : meanInternal ug ≤ eps := by
      rw [meanAt hΩ' hug_pay, fixedPay (x := (eps : fixed ℝ)) hes]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [hfin_ev, hne_ev, hbad] with k hfk hnk hbk
      let _ : Fintype (α (r1 (r2 (r3 (t0 k))))) := Fintype.ofFinite _
      have hcard_pos : (0 : ℝ) < Nat.card (α (r1 (r2 (r3 (t0 k))))) := by
        rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos_iff.mpr hnk
      rw [tsum_fintype, div_le_iff₀ hcard_pos]
      have hsum : ∑ w : α (r1 (r2 (r3 (t0 k)))), gs' k w ≤ ∑ _w : α (r1 (r2 (r3 (t0 k)))), es k :=
        Finset.sum_le_sum fun w _ => (hbk w).le
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm] using hsum
    linarith only [hle_eps, hmg_ge, heps_pos]
  have hes_pos : ∀ᶠ k in base t0.stage, 0 < es k := by
    have h0 : (0 : Hy ℝ) < eps := heps_pos
    rw [show (0 : Hy ℝ) = germ t0.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm,
      fixedPay (x := (eps : fixed ℝ)) hes] at h0
    exact (hyPred₂_iff (· < ·)).mp h0
  obtain ⟨t, _, ht⟩ := reindex_of_eventually (hfin_ev.and (hne_ev.and (hS.and hes_pos)))
  let pick : ∀ k, α (r1 (r2 (r3 (t0 (t k))))) := fun k => by
    haveI : Finite (α (r1 (r2 (r3 (t0 (t k)))))) := (ht k).1
    letI : Fintype (α (r1 (r2 (r3 (t0 (t k)))))) := Fintype.ofFinite _
    let Sk : Finset _ := Finset.univ.filter (fun w => es (t k) ≤ gs' (t k) w)
    have hSk : Sk.Nonempty := by
      obtain ⟨w, hw⟩ := (ht k).2.2.1; exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
    exact (Finset.exists_min_image Sk (fs' (t k)) hSk).choose
  let w0 : Ω := pack (atStage hΩ' t) pick
  have hw0_pay : payload w0 = pay t.stage pick := payPack _ _
  have hgw0 : eps ≤ ieval ug w0 := by
    have hev := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt hug_pay t) hw0_pay)
    rw [hev, reindexGerm (fixedPay (x := (eps : fixed ℝ)) hes) t]
    refine (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => ?_)
    have : Finite (α (r1 (r2 (r3 (t0 (t k)))))) := (ht k).1
    let _ : Fintype (α (r1 (r2 (r3 (t0 (t k)))))) := Fintype.ofFinite _
    let Sk : Finset _ := Finset.univ.filter (fun w => es (t k) ≤ gs' (t k) w)
    have hSk : Sk.Nonempty := by
      obtain ⟨w, hw⟩ := (ht k).2.2.1; exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
    exact (Finset.mem_filter.mp (Finset.exists_min_image Sk (fs' (t k)) hSk).choose_spec.1).2
  have hnot_g : ¬ W1.Much p.val (g w0).val 1 := by
    intro hmg
    have h1 : W1.Much p.val (ieval ug w0) 1 := by
      rw [show (ieval ug w0 : Hy ℝ) = (ieval ug w0 - (g w0).val) + (g w0).val by ring]
      exact much_add (much_of_grow hal.1 (much_of_tiny (mod_mem q.property) (hug w0))) hmg
    apply h1; refine ⟨n + 1, ?_⟩
    rw [abs_one, pow_succ, abs_of_pos (lt_of_lt_of_le heps_pos hgw0)]
    have h2 : (2 : Hy ℝ) ≤ max 2 |p.val| := le_max_left _ _
    have hmul : 1 ≤ (2 * M) * ieval ug w0 := by
      have := mul_le_mul_of_nonneg_left hgw0 (by linarith only [hM_pos] : (0 : Hy ℝ) ≤ 2 * M)
      rwa [mul_inv_cancel₀ (by linarith only [hM_pos] : (2 * M : Hy ℝ) ≠ 0)] at this
    have hgw0_nn : (0 : Hy ℝ) ≤ ieval ug w0 := heps_pos.le.trans hgw0
    nlinarith only [h2, hmul, hgw0_nn, hM_pos]
  have hnot_f : ¬ W1.Much p.val (f w0).val 1 := fun hmf => hnot_g (himp w0 hmf)
  have hex_m : ∃ m : ℕ, 1 ≤ max 2 |p.val| ^ m * |(f w0).val| := by
    by_contra hno; push Not at hno
    apply hnot_f; rintro ⟨m, hm⟩; rw [abs_one] at hm; linarith only [hm, hno m]
  obtain ⟨m, hm⟩ := hex_m
  let Km : Hy ℝ := max 2 |p.val| ^ m
  have hKm_pos : 0 < Km := pow_pos (lt_of_lt_of_le (by norm_num) (le_max_left 2 |p.val|)) m
  have hfw0_ge : Km⁻¹ ≤ (f w0).val := by
    have hf_nn0 : (0 : Hy ℝ) ≤ (f w0).val := hf_nn w0
    rw [abs_of_nonneg hf_nn0] at hm
    exact (inv_le_iff_one_le_mul₀' hKm_pos).mpr hm
  have hufw0_ge : (2 * Km)⁻¹ ≤ ieval uf w0 := by
    have ht0 := much_of_tiny (mod_mem p.property) (huf w0)
    have hbd : |ieval uf w0 - (f w0).val| ≤ (2 * Km)⁻¹ := by
      by_contra hgt
      apply ht0; refine ⟨m + 1, ?_⟩
      rw [abs_one, pow_succ]
      have h2 : (2 : Hy ℝ) ≤ max 2 |p.val| := le_max_left _ _
      have hmul := mul_lt_mul_of_pos_left (lt_of_not_ge hgt) (by positivity : (0 : Hy ℝ) < 2 * Km)
      rw [mul_inv_cancel₀ (by positivity)] at hmul
      have hnn := abs_nonneg (ieval uf w0 - (f w0).val)
      change 1 ≤ Km * max 2 |p.val| * |ieval uf w0 - (f w0).val|
      nlinarith only [h2, hmul, hnn, hKm_pos]
    have hlow : -(2 * Km)⁻¹ ≤ (ieval uf w0 : Hy ℝ) - (f w0).val := (abs_le.mp hbd).1
    have hhalf : (2 * Km)⁻¹ + (2 * Km)⁻¹ = Km⁻¹ := by
      rw [← two_mul, mul_inv_rev, mul_comm Km⁻¹, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    change (2 * Km)⁻¹ ≤ (ieval uf w0 : Hy ℝ)
    linarith only [hlow, hhalf, hfw0_ge]
  have hufw0_pos : 0 < ieval uf w0 := lt_of_lt_of_le (inv_pos.mpr (by linarith only [hKm_pos])) hufw0_ge
  -- Stagewise Markov bound: `ieval uf w0 * (meanInternal ug - eps) ≤ 3 * meanInternal uf`!
  have hmarkov : ieval uf w0 * (meanInternal ug - eps) ≤ 3 * meanInternal uf := by
    have hev_f0 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt huf_pay t) hw0_pay)
    rw [hev_f0, meanAt (atStage hΩ' t) (payAt hug_pay t), meanAt (atStage hΩ' t) (payAt huf_pay t),
      reindexGerm (fixedPay (x := (eps : fixed ℝ)) hes) t,
      show (3 : Hy ℝ) = germ t.stage (fun _ => (3 : ℝ)) from (germ_const _ _).symm]
    change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) _ (hyMap₂ (· - ·) _ _)) (hyMap₂ (· * ·) _ _)
    rw [hyMap₂_germ, hyMap₂_germ, hyMap₂_germ]
    refine (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => ?_)
    have : Finite (α (r1 (r2 (r3 (t0 (t k)))))) := (ht k).1
    let _ : Fintype (α (r1 (r2 (r3 (t0 (t k)))))) := Fintype.ofFinite _
    have hcard_pos : (0 : ℝ) < Nat.card (α (r1 (r2 (r3 (t0 (t k)))))) := by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos_iff.mpr (ht k).2.1
    let Sk : Finset _ := Finset.univ.filter (fun w => es (t k) ≤ gs' (t k) w)
    have hSk : Sk.Nonempty := by
      obtain ⟨w, hw⟩ := (ht k).2.2.1; exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
    have hmin_f : ∀ w ∈ Sk, fs' (t k) (pick k) ≤ fs' (t k) w :=
      (Finset.exists_min_image Sk (fs' (t k)) hSk).choose_spec.2
    have hfp_nn : 0 ≤ fs' (t k) (pick k) := le_max_right _ _
    have hes_nn : 0 ≤ es (t k) := (ht k).2.2.2.le
    rw [tsum_fintype, tsum_fintype]
    have hsum_g : ∑ w : α (r1 (r2 (r3 (t0 (t k))))), gs' (t k) w ≤
        3 * (Sk.card : ℝ) + es (t k) * (Nat.card (α (r1 (r2 (r3 (t0 (t k)))))) : ℝ) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun w => es (t k) ≤ gs' (t k) w) (f := gs' (t k))).symm
      rw [hsplit]
      have h1 : ∑ w ∈ Sk, gs' (t k) w ≤ 3 * (Sk.card : ℝ) := by
        calc ∑ w ∈ Sk, gs' (t k) w ≤ ∑ _w ∈ Sk, (3 : ℝ) := Finset.sum_le_sum fun w _ => min_le_right _ _
          _ = 3 * (Sk.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 : ∑ w ∈ Finset.univ.filter (fun w => ¬ es (t k) ≤ gs' (t k) w), gs' (t k) w ≤
          es (t k) * (Nat.card (α (r1 (r2 (r3 (t0 (t k)))))) : ℝ) := by
        have h2a : ∑ w ∈ Finset.univ.filter (fun w => ¬ es (t k) ≤ gs' (t k) w), gs' (t k) w ≤
            ∑ _w ∈ Finset.univ.filter (fun w => ¬ es (t k) ≤ gs' (t k) w), es (t k) :=
          Finset.sum_le_sum fun w hw => (lt_of_not_ge (Finset.mem_filter.mp hw).2).le
        have h2b : ((Finset.univ.filter (fun w => ¬ es (t k) ≤ gs' (t k) w)).card : ℝ) ≤
            (Nat.card (α (r1 (r2 (r3 (t0 (t k)))))) : ℝ) := by
          rw [Nat.card_eq_fintype_card]; exact_mod_cast Finset.card_le_univ _
        rw [Finset.sum_const, nsmul_eq_mul] at h2a
        exact h2a.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2b hes_nn)
      linarith
    have hsum_f : fs' (t k) (pick k) * (Sk.card : ℝ) ≤ ∑ w : α (r1 (r2 (r3 (t0 (t k))))), fs' (t k) w := by
      have h1 : fs' (t k) (pick k) * (Sk.card : ℝ) ≤ ∑ w ∈ Sk, fs' (t k) w := by
        calc fs' (t k) (pick k) * (Sk.card : ℝ) = ∑ _w ∈ Sk, fs' (t k) (pick k) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ w ∈ Sk, fs' (t k) w := Finset.sum_le_sum hmin_f
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => le_max_right _ _)
    have hdiv_g : (∑ w : α (r1 (r2 (r3 (t0 (t k))))), gs' (t k) w) / Nat.card (α (r1 (r2 (r3 (t0 (t k)))))) - es (t k) ≤
        3 * (Sk.card : ℝ) / Nat.card (α (r1 (r2 (r3 (t0 (t k)))))) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hcard_pos, add_mul, div_mul_cancel₀ _ hcard_pos.ne']
      linarith only [hsum_g]
    have hmul := mul_le_mul_of_nonneg_left hdiv_g hfp_nn
    refine hmul.trans ?_
    rw [show fs' (t k) (pick k) * (3 * (Sk.card : ℝ) / Nat.card (α (r1 (r2 (r3 (t0 (t k))))))) =
      3 * (fs' (t k) (pick k) * (Sk.card : ℝ) / Nat.card (α (r1 (r2 (r3 (t0 (t k))))))) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_f hcard_pos.le) (by norm_num)
  -- Contradiction: `meanInternal uf = (ravg f).val + tiny ≺ₐ[p] 1`, while LHS `≥ (2*Km)⁻¹ * (eps / 2) = (8 * M * Km)⁻¹`!
  have hmf_much : W1.Much p.val (meanInternal uf) 1 := by
    rw [show meanInternal uf = (meanInternal uf - (ravg f).val) + (ravg f).val by ring]
    exact much_add (by rw [approx_ravg_eq huf]; exact much_of_tiny (mod_mem p.property) (res_approx huf.mean_mod)) havg
  apply hmf_much
  refine ⟨n + m + 5, ?_⟩
  rw [abs_one, pow_add, pow_add]
  have h2_5 : (32 : Hy ℝ) ≤ max 2 |p.val| ^ 5 := by
    have h2 := le_max_left (2 : Hy ℝ) |p.val|
    calc (32 : Hy ℝ) = 2 ^ 5 := by norm_num
      _ ≤ max 2 |p.val| ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
  have hlhs_ge : (8 * M * Km)⁻¹ ≤ 3 * meanInternal uf := by
    have h1 : (2 * Km)⁻¹ * ((1 / 2 : Hy ℝ) * eps) ≤ ieval uf w0 * (meanInternal ug - eps) :=
      mul_le_mul hufw0_ge (by linarith only [hmg_ge]) (by positivity) hufw0_pos.le
    have h2 : (2 * Km)⁻¹ * ((1 / 2 : Hy ℝ) * eps) = (8 * M * Km)⁻¹ := by
      dsimp only [eps]
      rw [one_div, ← mul_inv, ← mul_inv]; congr 1; ring
    exact (h2.symm.trans_le h1).trans hmarkov
  have hmf_nn : 0 ≤ meanInternal uf := by
    have hpos : (0 : Hy ℝ) < (8 * M * Km)⁻¹ := by positivity
    linarith only [hpos, hlhs_ge]
  rw [abs_of_nonneg hmf_nn]
  have hmul := mul_le_mul_of_nonneg_left hlhs_ge (by positivity : (0 : Hy ℝ) ≤ 8 * M * Km)
  rw [mul_inv_cancel₀ (by positivity)] at hmul
  have hMKm_pos : (0 : Hy ℝ) < M * Km := mul_pos hM_pos hKm_pos
  nlinarith only [h2_5, hmul, hmf_nn, hMKm_pos]

theorem apart_nonneg {V : C.Obj} (a a' : V.Sub) : 0 ≤ R12EngineLift.XTR.apart a a' := by
  exact add_nonneg (sub_dim_nonneg _) (sub_nonneg.mpr (sub_dim_le _))

theorem apart_le_dim {V : C.Obj} (a a' : V.Sub) : R12EngineLift.XTR.apart a a' ≤ V.dim := by
  unfold R12EngineLift.XTR.apart
  have h1 : (a ⊓ a').dim ≤ (a ⊔ a').dim := sub_dim_mono (inf_le_left.trans le_sup_left)
  linarith

theorem bad_nonneg {V : C.Obj} (a a' b b' c : V.Sub) : 0 ≤ R12EngineLift.XTR.bad a a' b b' c := by
  exact add_nonneg (add_nonneg (apart_nonneg a a') (apart_nonneg b b')) (sub_nonneg.mpr (sub_dim_le _))

theorem bad_div_le_three {V : C.Obj} (pos : 0 < V.dim) (a a' b b' c : V.Sub) :
    R12EngineLift.XTR.bad a a' b b' c / V.dim ≤ 3 := by
  rw [div_le_iff₀ pos]
  unfold R12EngineLift.XTR.bad
  have h1 := apart_le_dim a a'; have h2 := apart_le_dim b b'
  have h3 := sub_dim_nonneg (a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c))
  linarith

theorem bad_div_approx {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    {V : C.Obj} (pos : 0 < V.dim) (a a' b b' c : (room Ω pos).Cut) :
    ∃ u, Approx (fun i : Ω => R12EngineLift.XTR.bad (a i) (a' i) (b i) (b' i) (c i) / V.dim) u := by
  let E := room Ω pos
  have ha := approx_add (E.cut_dim_approx (a ⊓ a')) (approx_sub (approx_const Ω V.dim) (E.cut_dim_approx (a ⊔ a')))
  have hb := approx_add (E.cut_dim_approx (b ⊓ b')) (approx_sub (approx_const Ω V.dim) (E.cut_dim_approx (b ⊔ b')))
  have hc := approx_sub (approx_const Ω V.dim) (E.cut_dim_approx (a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c)))
  exact approx_div V.dim (approx_add (approx_add ha hb) hc)

theorem go_iff_sum {E : Lab C} {p : G.R} (x x' y y' z : E.Cut) :
    Go p x x' y y' z ↔
      W1.Much p.val (((x ⊓ x').dim + (1 - (x ⊔ x').dim)) + ((y ⊓ y').dim + (1 - (y ⊔ y').dim)) +
        (1 - (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)).dim)).val 1 := by
  have hnn_x1 : (0 : Hy ℝ) ≤ (x ⊓ x').dim.val := Cut.dim_nonneg _
  have hnn_x2 : (0 : Hy ℝ) ≤ 1 - (x ⊔ x').dim.val := sub_nonneg.mpr (Cut.unit _)
  have hnn_y1 : (0 : Hy ℝ) ≤ (y ⊓ y').dim.val := Cut.dim_nonneg _
  have hnn_y2 : (0 : Hy ℝ) ≤ 1 - (y ⊔ y').dim.val := sub_nonneg.mpr (Cut.unit _)
  have hnn_z : (0 : Hy ℝ) ≤ 1 - (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)).dim.val := sub_nonneg.mpr (Cut.unit _)
  constructor
  · intro hgo
    have hx_bot := (wall_eq_bot (E := E)).mp (by rw [wall_inf]; exact hgo.left.inf_eq_bot)
    have hx_top := (wall_eq_top (E := E)).mp (by rw [wall_sup]; exact hgo.left.sup_eq_top)
    have hy_bot := (wall_eq_bot (E := E)).mp (by rw [wall_inf]; exact hgo.right.inf_eq_bot)
    have hy_top := (wall_eq_top (E := E)).mp (by rw [wall_sup]; exact hgo.right.sup_eq_top)
    have htop_z : wall p (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)) = ⊤ := by
      apply top_unique
      rw [← hgo.left.sup_eq_top, wall_sup, wall_sup, wall_inf, wall_inf, wall_inf]
      have hxy : wall p x ⊓ wall p y ≤ wall p x ⊓ wall p y ⊓ wall p z := le_inf le_rfl hgo.horn
      have hxa : wall p x ≤ (wall p x ⊓ wall p y') ⊔ (wall p x ⊓ wall p y ⊓ wall p z) :=
        hgo.ports.trans (by rw [sup_comm]; exact sup_le_sup le_rfl hxy)
      exact sup_le (hxa.trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
        (le_sup_left.trans le_sup_left)
    have hz_top := (wall_eq_top (E := E)).mp htop_z
    change W1.Much p.val ((x ⊓ x').dim.val - 0) 1 at hx_bot
    change W1.Much p.val ((x ⊔ x').dim.val - 1) 1 at hx_top
    change W1.Much p.val ((y ⊓ y').dim.val - 0) 1 at hy_bot
    change W1.Much p.val ((y ⊔ y').dim.val - 1) 1 at hy_top
    change W1.Much p.val ((x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)).dim.val - 1) 1 at hz_top
    rw [sub_zero] at hx_bot hy_bot
    change W1.Much p.val (((x ⊓ x').dim.val + (1 - (x ⊔ x').dim.val)) +
      ((y ⊓ y').dim.val + (1 - (y ⊔ y').dim.val)) + (1 - (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)).dim.val)) 1
    exact much_add (much_add (much_add hx_bot (much_of_abs_le hx_top (by rw [abs_sub_comm])))
      (much_add hy_bot (much_of_abs_le hy_top (by rw [abs_sub_comm]))))
      (much_of_abs_le hz_top (by rw [abs_sub_comm]))
  · intro hm
    change W1.Much p.val (((x ⊓ x').dim.val + (1 - (x ⊔ x').dim.val)) +
      ((y ⊓ y').dim.val + (1 - (y ⊔ y').dim.val)) + (1 - (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)).dim.val)) 1 at hm
    have hsplit {a1 a2 b1 b2 c1 : Hy ℝ}
        (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ b1) (h4 : 0 ≤ b2) (h5 : 0 ≤ c1)
        (hs : W1.Much p.val ((a1 + a2) + (b1 + b2) + c1) 1) :
        W1.Much p.val a1 1 ∧ W1.Much p.val a2 1 ∧ W1.Much p.val b1 1 ∧ W1.Much p.val b2 1 ∧ W1.Much p.val c1 1 :=
      ⟨much_of_abs_le hs (by rw [abs_of_nonneg h1, abs_of_nonneg (by linarith only [h1, h2, h3, h4, h5])]; linarith only [h1, h2, h3, h4, h5]),
       much_of_abs_le hs (by rw [abs_of_nonneg h2, abs_of_nonneg (by linarith only [h1, h2, h3, h4, h5])]; linarith only [h1, h2, h3, h4, h5]),
       much_of_abs_le hs (by rw [abs_of_nonneg h3, abs_of_nonneg (by linarith only [h1, h2, h3, h4, h5])]; linarith only [h1, h2, h3, h4, h5]),
       much_of_abs_le hs (by rw [abs_of_nonneg h4, abs_of_nonneg (by linarith only [h1, h2, h3, h4, h5])]; linarith only [h1, h2, h3, h4, h5]),
       much_of_abs_le hs (by rw [abs_of_nonneg h5, abs_of_nonneg (by linarith only [h1, h2, h3, h4, h5])]; linarith only [h1, h2, h3, h4, h5])⟩
    obtain ⟨m1, m2, m3, m4, m5⟩ := hsplit hnn_x1 hnn_x2 hnn_y1 hnn_y2 hnn_z hm
    have hx_bot : wall p (x ⊓ x') = ⊥ := (wall_eq_bot (E := E)).mpr (by
      change W1.Much p.val ((x ⊓ x').dim.val - 0) 1; rw [sub_zero]; exact m1)
    have hx_top : wall p (x ⊔ x') = ⊤ := (wall_eq_top (E := E)).mpr (by
      change W1.Much p.val ((x ⊔ x').dim.val - 1) 1; exact much_of_abs_le m2 (by rw [abs_sub_comm]))
    have hy_bot : wall p (y ⊓ y') = ⊥ := (wall_eq_bot (E := E)).mpr (by
      change W1.Much p.val ((y ⊓ y').dim.val - 0) 1; rw [sub_zero]; exact m3)
    have hy_top : wall p (y ⊔ y') = ⊤ := (wall_eq_top (E := E)).mpr (by
      change W1.Much p.val ((y ⊔ y').dim.val - 1) 1; exact much_of_abs_le m4 (by rw [abs_sub_comm]))
    have hz_top : wall p (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)) = ⊤ := (wall_eq_top (E := E)).mpr (by
      change W1.Much p.val ((x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)).dim.val - 1) 1; exact much_of_abs_le m5 (by rw [abs_sub_comm]))
    have hc_x : IsCompl (wall p x) (wall p x') := isCompl_iff.mpr ⟨disjoint_iff.mpr hx_bot, codisjoint_iff.mpr hx_top⟩
    have hc_y : IsCompl (wall p y) (wall p y') := isCompl_iff.mpr ⟨disjoint_iff.mpr hy_bot, codisjoint_iff.mpr hy_top⟩
    rw [wall_sup, wall_sup, wall_inf, wall_inf, wall_inf, sup_assoc] at hz_top
    have hmod_x : wall p x ≤ (wall p x ⊓ wall p y') ⊔ (wall p x ⊓ wall p y ⊓ wall p z) := by
      have hle : (wall p x ⊓ wall p y') ⊔ (wall p x ⊓ wall p y ⊓ wall p z) ≤ wall p x :=
        sup_le inf_le_left (inf_le_left.trans inf_le_left)
      have h1 : wall p x = (wall p x' ⊔ ((wall p x ⊓ wall p y') ⊔ (wall p x ⊓ wall p y ⊓ wall p z))) ⊓ wall p x := by
        rw [hz_top, top_inf_eq]
      have h2 : (wall p x' ⊔ ((wall p x ⊓ wall p y') ⊔ (wall p x ⊓ wall p y ⊓ wall p z))) ⊓ wall p x =
          (wall p x ⊓ wall p y') ⊔ (wall p x ⊓ wall p y ⊓ wall p z) := by
        rw [sup_comm, sup_inf_assoc_of_le _ hle, hc_x.symm.inf_eq_bot, sup_bot_eq]
      exact (h1.trans h2).le
    have hports : Ports (wall p x) (wall p y) (wall p y') :=
      hmod_x.trans (by rw [sup_comm]; exact sup_le_sup (inf_le_left) le_rfl)
    have hhorn : wall p x ⊓ wall p y ≤ wall p z := by
      have hle : wall p x ⊓ wall p y ⊓ wall p z ≤ wall p y := inf_le_left.trans inf_le_right
      have hdisj : (wall p x ⊓ wall p y') ⊓ wall p y = ⊥ :=
        bot_unique ((inf_le_inf inf_le_right le_rfl).trans_eq hc_y.symm.inf_eq_bot)
      have h1 : wall p x ⊓ wall p y ≤ ((wall p x ⊓ wall p y') ⊔ (wall p x ⊓ wall p y ⊓ wall p z)) ⊓ wall p y :=
        inf_le_inf hmod_x le_rfl
      rw [sup_comm, sup_inf_assoc_of_le _ hle, hdisj, sup_bot_eq] at h1
      exact h1.trans inf_le_right
    exact ⟨hc_x, hc_y, hports, hhorn⟩

theorem go_iff_ravg_bad {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    {V : C.Obj} {pos : 0 < V.dim} {p : G.R}
    (x x' y y' z : (room Ω pos).Cut) :
    Go p x x' y y' z ↔
      W1.Much p.val (ErXtrClean.ravg (fun i => R12EngineLift.XTR.bad (x i) (x' i) (y i) (y' i) (z i) / V.dim)).val 1 := by
  let E := room Ω pos
  have heq : ErXtrClean.ravg (fun i : E.Ω => R12EngineLift.XTR.bad (x i) (x' i) (y i) (y' i) (z i) / V.dim) =
      ((x ⊓ x').dim + (1 - (x ⊔ x').dim)) + ((y ⊓ y').dim + (1 - (y ⊔ y').dim)) +
      (1 - (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z)).dim) := by
    have hmean_eq : ∀ u : E.Cut, u.dim = ErXtrClean.ravg (fun i : E.Ω => (u i).dim / V.dim) := fun u => by
      unfold Cut.dim Lab.mean; rw [room_mass pos, ravg_div V.dim (E.cut_dim_approx u)]
    have h1_eq : (1 : G.R) = ErXtrClean.ravg (fun _ : E.Ω => V.dim / V.dim) := by
      rw [div_self pos.ne', ravg_const]
    have hsub (u : E.Cut) : 1 - u.dim = ErXtrClean.ravg (fun i : E.Ω => (V.dim - (u i).dim) / V.dim) := by
      have h1 : ErXtrClean.ravg (fun i : E.Ω => V.dim / V.dim - (u i).dim / V.dim) =
          ErXtrClean.ravg (fun _ : E.Ω => V.dim / V.dim) - ErXtrClean.ravg (fun i : E.Ω => (u i).dim / V.dim) :=
        ravg_sub (approx_const E.Ω (V.dim / V.dim)) (approx_div V.dim (E.cut_dim_approx u))
      rw [h1_eq, hmean_eq u, ← h1]
      congr 1; funext i; rw [sub_div]
    rw [hmean_eq (x ⊓ x'), hsub (x ⊔ x'), hmean_eq (y ⊓ y'), hsub (y ⊔ y'), hsub (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z))]
    have ha1 := approx_div V.dim (E.cut_dim_approx (x ⊓ x'))
    have ha2 := approx_div V.dim (approx_sub (approx_const E.Ω V.dim) (E.cut_dim_approx (x ⊔ x')))
    have hb1 := approx_div V.dim (E.cut_dim_approx (y ⊓ y'))
    have hb2 := approx_div V.dim (approx_sub (approx_const E.Ω V.dim) (E.cut_dim_approx (y ⊔ y')))
    have hc := approx_div V.dim (approx_sub (approx_const E.Ω V.dim) (E.cut_dim_approx (x' ⊔ (x ⊓ y') ⊔ (x ⊓ y ⊓ z))))
    have hrA := (ravg_add ha1 ha2).symm
    have hrB := (ravg_add hb1 hb2).symm
    have hrAB := (ravg_add (approx_add ha1 ha2) (approx_add hb1 hb2)).symm
    have hrABC := (ravg_add (approx_add (approx_add ha1 ha2) (approx_add hb1 hb2)) hc).symm
    rw [hrA, hrB, hrAB, hrABC]
    exact congrArg (ErXtrClean.ravg (I := E.Ω)) (funext fun i => by
      change R12EngineLift.XTR.bad (x i) (x' i) (y i) (y' i) (z i) / V.dim =
        ((x i ⊓ x' i).dim / V.dim + (V.dim - (x i ⊔ x' i).dim) / V.dim) +
        ((y i ⊓ y' i).dim / V.dim + (V.dim - (y i ⊔ y' i).dim) / V.dim) +
        (V.dim - (x' i ⊔ (x i ⊓ y' i) ⊔ (x i ⊓ y i ⊓ z i)).dim) / V.dim
      simp only [R12EngineLift.XTR.bad, R12EngineLift.XTR.apart, add_div]; rfl)
  change Go p x x' y y' z ↔
    W1.Much p.val (ErXtrClean.ravg (fun i : E.Ω => R12EngineLift.XTR.bad (x i) (x' i) (y i) (y' i) (z i) / V.dim)).val 1
  rw [heq]
  exact go_iff_sum x x' y y' z

/-- Direct bridge from `R12EngineLift.XTR.Lab.Ladder` to `Cable` on `room Ω`. -/
def Cable.ofLadder {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    {W : C.Obj} {posW : 0 < W.dim} {V : C'.Obj} {posV : 0 < V.dim}
    {L : Hy ℝ} (k : R12EngineLift.XTR.Lab.Ladder W p V q L) :
    Cable (room Ω posW) p (room Ω posV) q L where
  aligned := k.aligned
  link a u := ∀ w : Ω, k.step (a w) (u w)
  top _ := k.top
  bot _ := k.bot
  budget := k.budget
  len {a u} h := by
    unfold Cut.dim Lab.mean
    rw [room_mass posW, room_mass posV,
      ← ravg_div W.dim ((room Ω posW).cut_dim_approx a),
      ← ravg_div V.dim ((room Ω posV).cut_dim_approx u)]
    exact ravg_almostLE_cross
      (approx_div W.dim ((room Ω posW).cut_dim_approx a))
      (approx_div V.dim ((room Ω posV).cut_dim_approx u))
      k.aligned k.budget.1 k.budget.2 (fun w => k.len (h w))
  go {a a' b b' c u u' v v' w} ha ha' hb hb' hc hgo := by
    rw [go_iff_ravg_bad] at hgo ⊢
    have hmuch_p := ravg_much_imp
      (bad_div_approx posW a a' b b' c) (bad_div_approx posV u u' v v' w)
      k.aligned (fun i => div_nonneg (bad_nonneg _ _ _ _ _) posW.le)
      (fun i => div_nonneg (bad_nonneg _ _ _ _ _) posV.le)
      (fun i => bad_div_le_three posV _ _ _ _ _)
      (fun i => k.imp (ha i) (ha' i) (hb i) (hb' i) (hc i)) hgo
    exact much_of_grow k.aligned.2 hmuch_p

/-- `Tray` of sectors over `E : Lab C`. -/
structure Tray (E : Lab C) where
  box : ∀ w, Sector (E.V w)
  legal_lo : LegalFam (fun w => (box w).lo.zone)
  legal_hi : LegalFam (fun w => (box w).hi.zone)
  pos : 0 < ErXtrClean.ravg (fun w => (box w).obj.dim)

namespace Tray
variable (s : Tray E)

def lab : Lab C where
  Ω := E.Ω
  V w := (s.box w).obj
  legal_wire := E.legal_wire
  legal_num := s.legal_hi
  legal_den := s.legal_lo
  pos := s.pos

def lo : E.Cut := ⟨fun w => (s.box w).lo, s.legal_lo⟩
def hi : E.Cut := ⟨fun w => (s.box w).hi, s.legal_hi⟩

def up (a : s.lab.Cut) : E.Cut := ⟨fun w => SectorOps.up (s.box w) (a w), a.legal⟩
def down (x : E.Cut) : s.lab.Cut :=
  ⟨fun w => SectorOps.down (s.box w) (x w),
    E.legalFam_sup_var (I := E.Ω) (f := fun w => w) ⟨iid E.Ω, funext fun x => (idEval E.Ω x).symm⟩
      (E.legalFam_inf_var (I := E.Ω) (f := fun w => w) ⟨iid E.Ω, funext fun x => (idEval E.Ω x).symm⟩ x.legal s.legal_hi)
      s.legal_lo⟩

def see (X : E.Ray) : s.lab.Ray where
  val w := sectorSee (s.box w) (X w)
  legal Q u := by
    let u' : Arr Q.obj E.Ω := u
    obtain ⟨hplot, sg, hsg_int, hsg_gr⟩ := X.legal Q u'
    refine ⟨fun P v t ht => ?_, sg, hsg_int, fun q => ?_⟩
    · obtain ⟨wArr, hwArr⟩ := internalComp ⟨u', rfl⟩ ⟨v, rfl⟩
      have hwire : Plot (I := P) (fun p => (E.V (ieval u' (ieval v p))).wire) := by
        have h1 := E.legal_wire P wArr; convert h1 using 1; funext p; rw [congrFun hwArr p]
      have hX := hplot P v t ht
      have hhi : C.zoneSpace.plot (I := P) (fun p => Law.code (s.box (ieval u' (ieval v p))).hi.zone) := by
        have h1 := s.legal_hi P wArr; convert h1 using 1; funext p; rw [congrFun hwArr p]
      have hlo : C.zoneSpace.plot (I := P) (fun p => Law.code (s.box (ieval u' (ieval v p))).lo.zone) := by
        have h1 := s.legal_lo P wArr; convert h1 using 1; funext p; rw [congrFun hwArr p]
      have hprod := EnginePlot.Coherent.legal_prod hwire hwire
      have hfst := EnginePlot.Coherent.legal_fst hwire hwire
      have hsnd := EnginePlot.Coherent.legal_snd hwire hwire
      have hsub := EnginePlot.Coherent.legal_hsub hprod hwire hfst hsnd
      have hadd := EnginePlot.Coherent.legal_hadd hprod hwire hfst hsnd
      have hp1 := C.legal_prodZone _ _ _ _ hwire hwire hX hhi
      have hc1 := C.legal_cutZone _ _ _ _ hprod hwire hp1 hsub
      have hinf := C.legal_imageZone _ _ _ _ hprod hwire hc1 hfst
      have hp2 := C.legal_prodZone _ _ _ _ hwire hwire hinf hlo
      exact C.legal_imageZone _ _ _ _ hprod hwire hp2 hadd
    · exact ⟨fun h => SectorOps.down_mono (s.box (ieval u' q)) ((hsg_gr q).le h),
        fun h => by
          change SectorOps.down (s.box (ieval u' q)) ((X (ieval u' q)).cut _) = ⊤
          rw [(hsg_gr q).full h]
          apply SectorOps.up_injective (s.box (ieval u' q))
          rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr (s.box (ieval u' q)).le]; rfl,
        fun h => by
          change SectorOps.down (s.box (ieval u' q)) ((X (ieval u' q)).cut _) = ⊥
          rw [(hsg_gr q).empty h]
          apply SectorOps.up_injective (s.box (ieval u' q))
          rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl⟩

def share : G.R := s.lab.mass / E.mass

theorem share_pos : 0 < s.share := div_pos s.lab.mass_pos E.mass_pos

theorem rebase (f : E.Ω → G.R) : s.share * s.lab.mean f = E.mean f := by
  unfold share mean
  rw [div_mul_div_comm, mul_comm s.lab.mass, mul_div_mul_right _ _ s.lab.mass_pos.ne']
  rfl

theorem share_eq : s.share = s.hi.dim - s.lo.dim := by
  unfold share Cut.dim mean; rw [← sub_div, ← ravg_sub (E.cut_dim_approx s.hi) (E.cut_dim_approx s.lo)]
  exact congrArg (· / E.mass) (congrArg (ErXtrClean.ravg (I := E.Ω)) (funext fun w => SectorOps.dim_obj (s.box w)))

def Wide (p : G.R) : Prop := W1.Grow p.val s.share⁻¹.val 1

end Tray

/-- Monotone leak isometry `Glass E D p`. -/
structure Glass (E D : Lab C) (p : G.R) where
  showCut : E.Cut → D.Cut
  mono : Monotone showCut
  leak (a b) : W1.AlmostEq p.val ((showCut a).leak (showCut b)).val (a.leak b).val

end Cables

/-! ## 2. Original `G_poly` -> `Fold` Bridge (Zero `Writes O`, Zero Scale Loss!) -/

section GPolyBridge
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}

/-- Clamp `j : Hy ℕ` into `HFin (N + 1)` (`min j N`). -/
def hFinOfClamp (N j : Hy ℕ) : HFin (N + 1) :=
  (hFin_of_lt (lt_of_le_of_lt (min_le_right j N) (nat_lt_succ N))).choose

theorem hFinOfClamp_val (N j : Hy ℕ) : hval (hFinOfClamp N j) = min j N :=
  (hFin_of_lt (lt_of_le_of_lt (min_le_right j N) (nat_lt_succ N))).choose_spec

private theorem hint_mul_nonneg {a b : Hy ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at ha hb ⊢
  change hyPred₂ (· ≤ ·) _ (hyMap₂ (· * ·) _ _)
  rw [hyMap₂_germ, hyPred₂_iff]
  exact (((hyPred₂_iff (· ≤ ·)).mp ha).and ((hyPred₂_iff (· ≤ ·)).mp hb)).mono fun _ ⟨h1, h2⟩ => Int.mul_nonneg h1 h2

private theorem hint_neg_nonpos {a : Hy ℤ} (ha : 0 ≤ a) : -a ≤ 0 := by
  simpa only [neg_zero] using hint_neg_le_neg ha

private theorem small_prod {G : Scale} {A B : Obj.{0}} (sa : G.Small A) (sb : G.Small B) :
    G.Small (ProdObj A B) := by
  have : HFinite A := ⟨sa.1⟩; have : HFinite B := ⟨sb.1⟩
  refine ⟨(finite_prod (I := A) (J := B)).out, ?_⟩
  change G.Mod (hnatToReal (hcard (ProdObj A B)))
  rw [card_prod, real_mul_nat]; exact mod_mul sa.2 sb.2

private theorem mean_hsum_eq {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {E : Lab C} {I : Obj.{0}} (smI : G.Small I) {f : I → E.Ω → G.R}
    (hf : ∃ u, Approx (I := ProdObj I E.Ω) (fun p => f (left p) (right p)) u) :
    hsum (I := I) (fun i => E.mean (fun w => f i w)) = E.mean (fun w => hsum (I := I) (fun i => f i w)) := by
  unfold Lab.mean
  rw [hsum_div smI E.mass (approx_ravg_of_pair (f := f) hf), ravg_hsum_comm (f := f) smI hf]

theorem dpFlag_zero_cut_eq {N : Hy ℕ} {R : Hy ℤ} (S : CutSeq V N R) (t : Hy ℝ) :
    (dpFlag S (hFinZero N)).cut t = (flagZero V).cut t := by
  have hz : (dpFlag S (hFinZero N)).ZOn (-S.M) S.M := dpFlag_zOn S (hFinZero N)
  rw [← hz.integral t, dpFlag_cut_int]
  let zt : Hy ℤ := hyMap (fun r : ℝ => ⌈r⌉) t
  have hiff : zt ≤ 0 ↔ t ≤ 0 := by
    obtain ⟨j, ts, rfl⟩ := hy_single_germ t
    unfold zt
    rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm,
      show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm, hyMap_germ]
    change hyPred₂ (· ≤ ·) _ _ ↔ hyPred₂ (· ≤ ·) _ _
    rw [hyPred₂_iff, hyPred₂_iff]
    exact ⟨fun h => h.mono fun k hk => Int.ceil_le.mp hk, fun h => h.mono fun k hk => Int.ceil_le.mpr hk⟩
  change dpCut S (hFinZero N) zt = if t ≤ 0 then ⊤ else ⊥
  by_cases hle0 : zt ≤ 0
  · rw [ite_eq_left (hiff.mp hle0)]
    by_cases hlo : zt ≤ -S.M
    · exact dpCut_low S (hFinZero N) hlo
    · unfold dpCut; rw [ite_eq_right hlo]
      apply top_unique
      have hm0 : ZSeg.val (mZero S) = 0 := mZero_val S
      have h1 := le_subJoin S.smM _ (legal_Ucut_term S (hFinZero N) zt) (mZero S)
      rw [ite_eq_left (hm0.symm ▸ hle0), Rtr_zero_eq S (mZero S), ite_eq_left rfl] at h1
      exact h1
  · rw [ite_eq_right (fun h => hle0 (hiff.mpr h))]
    have hnotlo : ¬ zt ≤ -S.M := fun h => hle0 (h.trans (hint_neg_nonpos S.nnM))
    unfold dpCut; rw [ite_eq_right hnotlo]
    apply bot_unique; apply subJoin_le S.smM; intro m
    split_ifs with hm
    · rw [Rtr_zero_eq S m]
      split_ifs with h0
      · exact (hle0 (by rw [h0, mZero_val S] at hm; exact hm)).elim
      · exact le_rfl
    · exact le_rfl

/-- Every `Whole` ray is `Mild`: its energy is bounded by `r ^ 2 ≼ₐ[p] 1`. -/
theorem ray_whole_mild {E : Lab C} {p : G.R} {X : E.Ray} (h : X.Whole p) : X.Mild p := by
  obtain ⟨r, nnr, hgr, hbox⟩ := h
  have mr : G.Mod (hintToReal r) := mod_of_grow hgr (mod_mem p.property)
  let R2 : G.R := res G (hintToReal r) ^ 2
  have he_le : X.energy ≤ R2 := by
    unfold Ray.energy Ray.pair
    rw [← E.mean_const_dim R2]
    refine E.mean_mono (E.ray_pair_approx X X) (approx_mul R2 E.dim_approx) fun w => ?_
    obtain ⟨F, x, _, _⟩ := flagFrame (X w) (X w)
    rw [x.pair x, ← F.sum_mass, ← hsum_mul_left F.small R2 (frame_mass_approx F)]
    refine hsum_le F.small (frame_code_pair_approx x x) (approx_mul R2 (frame_mass_approx F)) fun i => ?_
    by_cases hlo : -hintToReal r ≤ x.val i
    · by_cases hhi : x.val i ≤ hintToReal r
      · have habs : |x.val i| ≤ hintToReal r := abs_le.mpr ⟨hlo, hhi⟩
        have hsq : x.val i ^ 2 ≤ hintToReal r ^ 2 := by
          rw [← sq_abs (x.val i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hres : x.res i ^ 2 ≤ R2 := by
          have h1 := res_mono (mod_pow2 (x.mod i)) (mod_pow2 mr) hsq
          rwa [res_pow2_of_mod (x.mod i), res_pow2_of_mod mr] at h1
        have hmul := mul_le_mul_of_nonneg_right hres (F.mass_nonneg i)
        simpa only [sq, mul_comm (F.mass i)] using hmul
      · have hgt : hintToReal r < x.val i := lt_of_not_ge hhi
        have hbot : (X w).cut (x.val i) = ⊥ := (hbox w).within.high hgt
        have hle : F.low i ≤ F.high i := by
          have h1 := (x.marks (x.val i)).yes le_rfl
          rw [hbot] at h1; exact h1.trans bot_le
        rw [F.cross_zero hle, mul_zero, mul_zero]
    · have htop : (X w).cut (-hintToReal r) = ⊤ := (hbox w).within.low (by rw [hintToReal_neg])
      have hle : F.low i ≤ F.high i := by
        have h1 := (x.marks (-hintToReal r)).no hlo
        rw [htop] at h1; exact le_top.trans h1
      rw [F.cross_zero hle, mul_zero, mul_zero]
  have hR2_gr : W1.Grow p.val R2.val 1 := by
    have h1 := grow_of_mod_grow mr hgr
    have hsq : R2.val = (res G (hintToReal r)).val * (res G (hintToReal r)).val := by dsimp only [R2]; rw [sq]; rfl
    rw [hsq]; exact grow_mul h1 h1
  exact grow_of_le (Ray.energy_nonneg X) he_le hR2_gr

set_option maxHeartbeats 800000 in
/-- Given ANY `Bay` at scale `p : G.R` and an `N`-step sequence of waves `(a_k, a'_k)`
    bounded in `[-R, R]` (with `N, R ≼ₐ[p] 1`), the Depth-1 DP Spectral-Sum Graph `dpFlag`
    constructs `path : Hy ℕ → (room Ω pos).Ray` satisfying:
    1. `path 0 = 0` literally;
    2. `(path j).ZBox (N * R)` for every `j`;
    3. `Fold p a path` at the EXACT SAME scale `p` — ZERO `Writes O` used! -/
theorem dpRayPath_fold {p : G.R} {N : Hy ℕ} {R : Hy ℤ}
    (hN_le : W1.Grow p.val (hnatToReal N) 1)
    (hR_le : W1.Grow p.val (hintToReal R) 1)
    (nnR : 0 ≤ R)
    (F : Bay (room Ω pos) p)
    (a a' : HFin N → (room Ω pos).Ray)
    (hwave : ∀ k : HFin N, F.Wave (a k) (a' k))
    (hbox : ∀ k : HFin N, (a k).ZBox R ∧ (a' k).ZBox R)
    (hlegA : ∀ w : Ω, CutSeq V N R)
    (hA_eq : ∀ w k t, (hlegA w).A k t = (a k w).cut (hintToReal t))
    (hA'_eq : ∀ w k t, (hlegA w).A' k t = (a' k w).cut (hintToReal t))
    (hdp_legal : ∀ j : Hy ℕ,
      ∀ (Q : Probe) (u : Arr Q.obj Ω),
        Plot (I := Q) (fun q => fun t : fixed ℝ => (dpFlag (hlegA (ieval u q)) (hFinOfClamp N j)).cut t) ∧
        ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
          (fun q => (s q).points) ∧ ∀ q, Grained (dpFlag (hlegA (ieval u q)) (hFinOfClamp N j)).cut (s q))
    (hpair_app : ∀ Z : (room Ω pos).Ray,
      (∃ u, Approx (fun k : HFin N => (a k).pair Z) u) ∧
      (∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ j : Hy ℕ, j ≤ N →
        G.EqMod (ieval u j) ((⟨fun w => dpFlag (hlegA w) (hFinOfClamp N j), hdp_legal j⟩ : (room Ω pos).Ray).pair Z).val))
    (hcomp_pair_app : ∀ (k : HFin N), ∃ u, Approx (I := ProdObj (ZSeg (-R) R) Ω)
      (fun q => compErr ((hlegA (right q)).A k (ZSeg.val (left q) + 1)) ((hlegA (right q)).A' k (-ZSeg.val (left q)))) u)
    (hstep_comp_pair_app : ∃ u, Approx (I := ProdObj (HFin N) Ω)
      (fun q => (hlegA (right q)).stepCompErr (left q)) u)
    (hports_E_pair_app : ∀ (r : HFin N), ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-R) R) (ProdObj (HFin N) (ZSeg (-R) R))) Ω)
      (fun q => portsLeak ((hlegA (right q)).E r (left (left q)))
        ((hlegA (right q)).A (left (right (left q))) (ZSeg.val (right (right (left q))) + 1))
        ((hlegA (right q)).A' (left (right (left q))) (-ZSeg.val (right (right (left q)))))) u)
    (hports_A'_pair_app : ∀ (r : HFin N), ∃ u, Approx (I := ProdObj (ProdObj (ZSeg (-R) R) (ProdObj (HFin N) (ZSeg (-R) R))) Ω)
      (fun q => portsLeak ((hlegA (right q)).A' r (1 - ZSeg.val (left (left q))))
        ((hlegA (right q)).A (left (right (left q))) (ZSeg.val (right (right (left q))) + 1))
        ((hlegA (right q)).A' (left (right (left q))) (-ZSeg.val (right (right (left q)))))) u)
    (herr_app : ∀ (r : HFin N),
      (∃ u, Approx (I := Ω) (fun w => cardM (hlegA w) * stepLiftErr (hlegA w) r) u) ∧
      (∃ u, Approx (I := Ω) (fun w => stepFwdErr (hlegA w) r) u)) :
    ∃ (path : Hy ℕ → (room Ω pos).Ray),
      (path 0 = 0) ∧
      (∀ j, (path j).ZBox (hnatToInt N * R)) ∧
      Fold p a path := by
  let E := room Ω pos
  let path : Hy ℕ → E.Ray := fun j => ⟨fun w => dpFlag (hlegA w) (hFinOfClamp N j), hdp_legal j⟩
  have hzero_eq : path 0 = 0 := by
    apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
    have h0 : hFinOfClamp N 0 = hFinZero N := hFin_val_inj (by rw [hFinOfClamp_val, hFinZero_val, min_eq_left (nat_zero_le N)])
    change (dpFlag (hlegA w) (hFinOfClamp N 0)).cut t = (flagZero V).cut t
    rw [h0]; exact dpFlag_zero_cut_eq (hlegA w) t
  have hzbox : ∀ j, (path j).ZBox (hnatToInt N * R) := fun j w =>
    dpFlag_zOn (hlegA w) (hFinOfClamp N j)
  have hNR_nn : 0 ≤ hnatToInt N * R := hint_mul_nonneg (nat_z_nn N) nnR
  have hNR_gr : W1.Grow p.val (hintToReal (hnatToInt N * R)) 1 := by
    rw [hintToReal_mul, hintToReal_hnatToInt]; exact grow_mul hN_le hR_le
  have hwhole : ∀ j, (path j).Whole p := fun j => ⟨hnatToInt N * R, hNR_nn, hNR_gr, hzbox j⟩
  -- Shared scale bounds on `HFin N`, `ZSeg (-R) R`, `ZSeg (-M) M`:
  have mN : G.Mod (hnatToReal N) := mod_of_grow hN_le (mod_mem p.property)
  have mR : G.Mod (hintToReal R) := mod_of_grow hR_le (mod_mem p.property)
  have smN : G.Small (HFin N) := ⟨(finite_fin N).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mN⟩
  have smV : G.Small (ZSeg (-R) R) := zseg_small (by rw [hintToReal_neg]; exact mod_neg mR) mR
  have hcN : W1.Grow p.val (res G (hnatToReal (hcard (HFin N)))).val 1 := by
    rw [card_fin]; exact grow_of_mod_grow mN hN_le
  have hcV : W1.Grow p.val (res G (hnatToReal (hcard (ZSeg (-R) R)))).val 1 := by
    rw [zseg_card_eq (hint_neg_le_self nnR), hintToReal_neg,
      show hintToReal R - -hintToReal R + 1 = 2 * hintToReal R + 1 by ring]
    exact grow_of_mod_grow (mod_add (mod_mul (mod_two G) mR) (mod_one G)) (grow_add (grow_mul_nat 2 hR_le) (grow_one p.val))
  have hcM : ∀ w : Ω, W1.Grow p.val (cardM (hlegA w)).val 1 := fun w => by
    unfold cardM; rw [zseg_card_eq (hint_neg_le_self (hlegA w).nnM), hintToReal_neg]
    have hM_eq : hintToReal (hlegA w).M = hnatToReal N * hintToReal R := by
      change hintToReal (hnatToInt N * R) = _; rw [hintToReal_mul, hintToReal_hnatToInt]
    rw [hM_eq, show hnatToReal N * hintToReal R - -(hnatToReal N * hintToReal R) + 1 =
      2 * (hnatToReal N * hintToReal R) + 1 by ring]
    exact grow_of_mod_grow (mod_add (mod_mul (mod_two G) (mod_mul mN mR)) (mod_one G))
      (grow_add (grow_mul_nat 2 (grow_mul hN_le hR_le)) (grow_one p.val))
  have hcardM_eq (w1 w2 : Ω) : cardM (hlegA w1) = cardM (hlegA w2) := rfl
  -- Local Approx helpers for `cumCompErr` and `∑_v cumPortsErr`:
  have approx_cumCompErr_w (j : HFin (N + 1)) :
      ∃ u, Approx (I := Ω) (fun w => cumCompErr (hlegA w) j) u := by
    unfold cumCompErr
    have hp := LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (in_left (I := HFin N) (J := Ω)))
      (internalConst (ProdObj (HFin N) Ω) (B := fixed ℕ) (hval j))
    obtain ⟨u0, hu0⟩ := approx_ite hp hstep_comp_pair_app (approx_const (ProdObj (HFin N) Ω) 0)
    have hite : ∃ u, Approx (I := ProdObj (HFin N) Ω)
        (fun p => if hval (left p) < hval j then (hlegA (right p)).stepCompErr (left p) else 0) u :=
      ⟨u0, fun p => by have h := hu0 p; dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h⟩
    exact approx_hsum_right (f := fun k w => if hval k < hval j then (hlegA w).stepCompErr k else 0) smN hite
  let I3 : Obj.{0} := ProdObj (ZSeg (-R) R) (ProdObj (HFin N) (ZSeg (-R) R))
  have smI3 : G.Small I3 := small_prod smV (small_prod smN smV)
  have hcI3 : W1.Grow p.val (res G (hnatToReal (hcard I3))).val 1 := by
    rw [card_prod, card_prod, real_mul_nat, real_mul_nat,
      res_mul_of_mod smV.2 (mod_mul smN.2 smV.2),
      res_mul_of_mod smN.2 smV.2]
    exact grow_mul hcV (grow_mul hcN hcV)
  have triple_sum_eq {Zfam : Ω → ZSeg (-R) R → V.Sub}
      (hpair3 : ∃ u, Approx (I := ProdObj I3 Ω) (fun q => portsLeak (Zfam (right q) (left (left q)))
        ((hlegA (right q)).A (left (right (left q))) (ZSeg.val (right (right (left q))) + 1))
        ((hlegA (right q)).A' (left (right (left q))) (-ZSeg.val (right (right (left q)))))) u)
      (r : HFin N) :
      (∀ w : Ω, hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) =
        hsum (I := I3) (fun q => if hval (left (right q)) < hval (hFinCast r) then
          portsLeak (Zfam w (left q)) ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
            ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q)))) else 0)) ∧
      (∀ w : Ω, hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) ≤
        hsum (I := I3) (fun q => portsLeak (Zfam w (left q))
          ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
          ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q)))))) ∧
      (∃ u, Approx (I := Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r))) u) ∧
      (∀ w : Ω, ∃ u, Approx (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) u) := by
    have hp_kw : ∃ u : IPred (ProdObj I3 Ω), ∀ q : ProdObj I3 Ω,
        Truth (ieval u q) ↔ hval (left (right (left q))) < hval (hFinCast r) :=
      LabCore.Lab.internal_nat_lt (internalComp (hval_internal N) (internalComp in_left (internalComp in_right in_left)))
        (internalConst (ProdObj I3 Ω) (B := fixed ℕ) (hval (hFinCast r)))
    obtain ⟨um, hum⟩ := approx_ite hp_kw hpair3 (approx_const (ProdObj I3 Ω) 0)
    let fMasked : I3 → Ω → G.R := fun q w =>
      if hval (left (right q)) < hval (hFinCast r) then
        portsLeak (Zfam w (left q)) ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
          ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q)))) else 0
    let fRaw : I3 → Ω → G.R := fun q w =>
      portsLeak (Zfam w (left q)) ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
        ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q))))
    have hmasked_pair : ∃ u, Approx (I := ProdObj I3 Ω) (fun q => fMasked (left q) (right q)) u :=
      ⟨um, fun q => by have h := hum q; dsimp only [fMasked] at h ⊢; split_ifs at h ⊢ <;> exact h⟩
    have heq_w (w : Ω) :
        hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) =
        hsum (I := I3) (fun q => fMasked q w) := by
      let fm1 : ZSeg (-R) R → ProdObj (HFin N) (ZSeg (-R) R) → G.R := fun v ku =>
        if hval (left ku) < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A (left ku) (ZSeg.val (right ku) + 1))
            ((hlegA w).A' (left ku) (-ZSeg.val (right ku))) else 0
      have hslice_m : ∃ u, Approx (I := I3) (fun q => fm1 (left q) (right q)) u :=
        approx_slice_right (f := fMasked) hmasked_pair w
      have h1 := hsum_prod smV (small_prod smN smV) hslice_m
      rw [← h1]
      congr 1; funext v
      let fm2 : HFin N → ZSeg (-R) R → G.R := fun k u =>
        if hval k < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A k (ZSeg.val u + 1))
            ((hlegA w).A' k (-ZSeg.val u)) else 0
      have hslice_v : ∃ u, Approx (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm2 (left ku) (right ku)) u :=
        approx_slice_left (f := fm1) hslice_m v
      have h2 := hsum_prod smN smV hslice_v
      simp only [left_zip, right_zip] at h2 ⊢
      rw [← h2]
      unfold cumPortsErr
      congr 1; funext k
      dsimp only [fm1, fm2]
      split_ifs
      · rfl
      · exact (hsum_zero smV).symm
    have hle_w (w : Ω) :
        hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) ≤
        hsum (I := I3) (fun q => fRaw q w) := by
      rw [heq_w w]
      exact hsum_le smI3 (approx_slice_right (f := fMasked) hmasked_pair w)
        (approx_slice_right (f := fRaw) hpair3 w) fun q => by
          dsimp only [fMasked, fRaw]; split_ifs
          · exact le_rfl
          · unfold portsLeak; exact subLeak_nonneg _ _
    have happ_w : ∃ u, Approx (I := Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r))) u := by
      obtain ⟨u, hu⟩ := approx_hsum_right (f := fMasked) smI3 hmasked_pair
      exact ⟨u, fun w => by dsimp only; rw [heq_w w]; exact hu w⟩
    have happ_v (w : Ω) : ∃ u, Approx (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) (Zfam w v) (hFinCast r)) u := by
      let fm1 : ZSeg (-R) R → ProdObj (HFin N) (ZSeg (-R) R) → G.R := fun v ku =>
        if hval (left ku) < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A (left ku) (ZSeg.val (right ku) + 1))
            ((hlegA w).A' (left ku) (-ZSeg.val (right ku))) else 0
      have hslice_m : ∃ u, Approx (I := I3) (fun q => fm1 (left q) (right q)) u :=
        approx_slice_right (f := fMasked) hmasked_pair w
      obtain ⟨u, hu⟩ := approx_hsum (small_prod smN smV) hslice_m
      refine ⟨u, fun v => ?_⟩
      let fm2 : HFin N → ZSeg (-R) R → G.R := fun k u =>
        if hval k < hval (hFinCast r) then
          portsLeak (Zfam w v) ((hlegA w).A k (ZSeg.val u + 1))
            ((hlegA w).A' k (-ZSeg.val u)) else 0
      have hslice_v : ∃ u, Approx (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm2 (left ku) (right ku)) u :=
        approx_slice_left (f := fm1) hslice_m v
      have h2 := hsum_prod smN smV hslice_v
      simp only [left_zip, right_zip] at h2
      have hveq : cumPortsErr (hlegA w) (Zfam w v) (hFinCast r) =
          hsum (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm1 (left (zip v ku)) (right (zip v ku))) := by
        simp only [left_zip, right_zip]
        change cumPortsErr (hlegA w) (Zfam w v) (hFinCast r) =
          hsum (I := ProdObj (HFin N) (ZSeg (-R) R)) (fun ku => fm2 (left ku) (right ku))
        rw [← h2]; unfold cumPortsErr; congr 1; funext k; dsimp only [fm2]
        split_ifs
        · rfl
        · exact (hsum_zero smV).symm
      dsimp only; rw [hveq]; exact hu v
    exact ⟨heq_w, hle_w, happ_w, happ_v⟩
  -- Step A: `E.mean (fun w => compErr (A k (v+1)) (A' k (-v))) ≺ₐ[p] 1` for all `k, v`!
  have hcomp_pt (k : HFin N) (v : ZSeg (-R) R) :
      W1.Much p.val (E.mean (fun w => compErr ((hlegA w).A k (ZSeg.val v + 1)) ((hlegA w).A' k (-ZSeg.val v)))).val 1 := by
    have hc := (hwave k).compl (ZSeg.val v + 1)
    have h1 : 1 - (ZSeg.val v + 1) = -ZSeg.val v := by ring
    rw [h1] at hc
    have hbot := (wall_eq_bot (E := E)).mp (by rw [wall_inf]; exact hc.inf_eq_bot)
    have htop := (wall_eq_top (E := E)).mp (by rw [wall_sup]; exact hc.sup_eq_top)
    have heq : E.mean (fun w => compErr ((hlegA w).A k (ZSeg.val v + 1)) ((hlegA w).A' k (-ZSeg.val v))) =
        ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v))).dim +
        (1 - ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v))).dim) := by
      unfold compErr Cut.dim
      have h1a := E.cut_dim_approx ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v)))
      have h2a := E.cut_dim_approx ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v)))
      rw [← E.mean_dim, ← E.mean_sub E.dim_approx h2a, ← E.mean_add h1a (approx_sub E.dim_approx h2a)]
      exact congrArg E.mean (funext fun (w : Ω) => by
        change ((hlegA w).A k (ZSeg.val v + 1) ⊓ (hlegA w).A' k (-ZSeg.val v)).dim +
          (V.dim - ((hlegA w).A k (ZSeg.val v + 1) ⊔ (hlegA w).A' k (-ZSeg.val v)).dim) =
          (((a k w).cut (hintToReal (ZSeg.val v + 1))) ⊓ ((a' k w).cut (hintToReal (-ZSeg.val v)))).dim +
          (V.dim - (((a k w).cut (hintToReal (ZSeg.val v + 1))) ⊔ ((a' k w).cut (hintToReal (-ZSeg.val v)))).dim)
        rw [hA_eq w, hA'_eq w]; rfl)
    rw [heq]
    change W1.Much p.val (((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val - 0) 1 at hbot
    change W1.Much p.val (((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val - 1) 1 at htop
    rw [sub_zero] at hbot
    change W1.Much p.val (((a k).cut (hintToReal (ZSeg.val v + 1)) ⊓ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val +
      (1 - ((a k).cut (hintToReal (ZSeg.val v + 1)) ⊔ (a' k).cut (hintToReal (-ZSeg.val v))).dim.val)) 1
    exact much_add hbot (much_of_abs_le htop (by rw [abs_sub_comm]))
  -- Step B: `E.mean (fun w => (hlegA w).stepCompErr k) ≺ₐ[p] 1` for all `k`!
  have hstepComp_much (k : HFin N) :
      W1.Much p.val (E.mean (fun w => (hlegA w).stepCompErr k)).val 1 := by
    let fComp : ZSeg (-R) R → E.Ω → G.R := fun v w =>
      compErr ((hlegA w).A k (ZSeg.val v + 1)) ((hlegA w).A' k (-ZSeg.val v))
    have hswap : E.mean (fun w : E.Ω => (hlegA w).stepCompErr k) =
        hsum (I := ZSeg (-R) R) (fun v => E.mean (fun w => fComp v w)) := by
      unfold CutSeq.stepCompErr
      exact (mean_hsum_eq (f := fComp) smV (hcomp_pair_app k)).symm
    rw [hswap]
    exact hsum_much_of_pointwise smV hcV (approx_div E.mass (approx_ravg_of_pair (f := fComp) (hcomp_pair_app k))) (hcomp_pt k)
  -- Step C: `E.mean (fun w => cumCompErr (hlegA w) j) ≺ₐ[p] 1` for every `j : HFin (N + 1)`!
  have hcumComp_much (j : HFin (N + 1)) :
      W1.Much p.val (E.mean (fun w => cumCompErr (hlegA w) j)).val 1 := by
    let fSC : HFin N → E.Ω → G.R := fun k w => (hlegA w).stepCompErr k
    have hle : E.mean (fun w : E.Ω => cumCompErr (hlegA w) j) ≤
        hsum (I := HFin N) (fun k => E.mean (fun w => fSC k w)) := by
      rw [mean_hsum_eq (f := fSC) smN hstep_comp_pair_app]
      refine E.mean_mono (approx_cumCompErr_w j)
        (approx_hsum_right (f := fSC) smN hstep_comp_pair_app) fun w => ?_
      unfold cumCompErr
      obtain ⟨uw, huw⟩ := approx_ite (LabCore.Lab.internal_nat_lt (hval_internal N) (internalConst (HFin N) (B := fixed ℕ) (hval j)))
          (hlegA w).stepCompErr_approx (approx_const (HFin N) 0)
      have hite_w : ∃ u, Approx (I := HFin N) (fun k => if hval k < hval j then (hlegA w).stepCompErr k else 0) u :=
        ⟨uw, fun k => by have h := huw k; dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h⟩
      exact hsum_le smN hite_w (hlegA w).stepCompErr_approx fun k => by
        split_ifs
        · exact le_rfl
        · exact (hlegA w).stepCompErr_nonneg k
    have hnn : 0 ≤ E.mean (fun w : E.Ω => cumCompErr (hlegA w) j) := by
      rw [← E.mean_zero]
      exact E.mean_mono (approx_const E.Ω 0) (approx_cumCompErr_w j) fun w => (hlegA w).cumCompErr_nonneg j
    exact much_of_le hnn hle (hsum_much_of_pointwise smN hcN (approx_div E.mass (approx_ravg_of_pair (f := fSC) hstep_comp_pair_app)) hstepComp_much)
  -- Step D: Pointwise `portsLeak` averaged over `Ω` is `Much p · 1` for both `E r v` and `A' r (1 - v)`!
  have hports_E_pt (r k : HFin N) (v u : ZSeg (-R) R) :
      W1.Much p.val (E.mean (fun w => portsLeak ((hlegA w).E r v)
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u)))).val 1 := by
    have hc := (hwave k).compl (ZSeg.val u + 1)
    have h1 : 1 - (ZSeg.val u + 1) = -ZSeg.val u := by ring
    rw [h1] at hc
    have hp1 := (hwave r).split (hwave k) (ZSeg.val v) (ZSeg.val u + 1)
    have hp2 := (hwave r).symm.split (hwave k) (-ZSeg.val v) (ZSeg.val u + 1)
    rw [h1] at hp1 hp2
    have hp_inf : Ports ((a r).high p (ZSeg.val v) ⊓ (a' r).high p (-ZSeg.val v))
        ((a k).high p (ZSeg.val u + 1)) ((a' k).high p (-ZSeg.val u)) :=
      Ports.inf hc hp1 hp2
    rw [Ray.high, Ray.high, Ray.high, Ray.high, ← wall_inf, Ports, ← wall_inf, ← wall_inf, ← wall_sup, wall_le] at hp_inf
    have heq_m : E.mean (fun w => portsLeak ((hlegA w).E r v)
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u))) =
        (((a r).cut (hintToReal (ZSeg.val v)) ⊓ (a' r).cut (hintToReal (-ZSeg.val v))).leak
          ((((a r).cut (hintToReal (ZSeg.val v)) ⊓ (a' r).cut (hintToReal (-ZSeg.val v))) ⊓
              (a k).cut (hintToReal (ZSeg.val u + 1))) ⊔
            (((a r).cut (hintToReal (ZSeg.val v)) ⊓ (a' r).cut (hintToReal (-ZSeg.val v))) ⊓
              (a' k).cut (hintToReal (-ZSeg.val u))))) :=
      congrArg E.mean (funext fun (w : Ω) => by unfold portsLeak CutSeq.E; rw [hA_eq w, hA'_eq w, hA_eq w, hA'_eq w]; rfl)
    rw [heq_m]; exact hp_inf
  have hports_A'_pt (r k : HFin N) (v u : ZSeg (-R) R) :
      W1.Much p.val (E.mean (fun w => portsLeak ((hlegA w).A' r (1 - ZSeg.val v))
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u)))).val 1 := by
    have hp := (hwave r).symm.split (hwave k) (1 - ZSeg.val v) (ZSeg.val u + 1)
    have h1 : 1 - (ZSeg.val u + 1) = -ZSeg.val u := by ring
    rw [h1] at hp
    rw [Ray.high, Ray.high, Ray.high, Ports, ← wall_inf, ← wall_inf, ← wall_sup, wall_le] at hp
    have heq_m : E.mean (fun w => portsLeak ((hlegA w).A' r (1 - ZSeg.val v))
        ((hlegA w).A k (ZSeg.val u + 1)) ((hlegA w).A' k (-ZSeg.val u))) =
        (((a' r).cut (hintToReal (1 - ZSeg.val v))).leak
          (((a' r).cut (hintToReal (1 - ZSeg.val v)) ⊓ (a k).cut (hintToReal (ZSeg.val u + 1))) ⊔
            ((a' r).cut (hintToReal (1 - ZSeg.val v)) ⊓ (a' k).cut (hintToReal (-ZSeg.val u))))) :=
      congrArg E.mean (funext fun (w : Ω) => by unfold portsLeak; rw [hA'_eq w, hA_eq w, hA'_eq w]; rfl)
    rw [heq_m]; exact hp
  have hsum_ports_E_much (r : HFin N) :
      W1.Much p.val (E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r)))).val 1 := by
    let fPE : I3 → E.Ω → G.R := fun q w => portsLeak ((hlegA w).E r (left q))
      ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
      ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q))))
    have hT := triple_sum_eq (Zfam := fun w v => (hlegA w).E r v) (hports_E_pair_app r) r
    have hle : E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) ≤
        hsum (I := I3) (fun q => E.mean (fun w => fPE q w)) := by
      rw [mean_hsum_eq (f := fPE) smI3 (hports_E_pair_app r)]
      refine E.mean_mono hT.2.2.1 (approx_hsum_right (f := fPE) smI3 (hports_E_pair_app r)) fun w => hT.2.1 w
    have hnn : 0 ≤ E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) := by
      rw [← E.mean_zero]
      exact E.mean_mono (approx_const E.Ω 0) hT.2.2.1 fun w => (hlegA w).cumPortsErr_E_sum_nonneg r
    exact much_of_le hnn hle
      (hsum_much_of_pointwise smI3 hcI3 (approx_div E.mass (approx_ravg_of_pair (f := fPE) (hports_E_pair_app r)))
        fun q => hports_E_pt r (left (right q)) (left q) (right (right q)))
  have hsum_ports_A'_much (r : HFin N) :
      W1.Much p.val (E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r)))).val 1 := by
    let fPA' : I3 → E.Ω → G.R := fun q w => portsLeak ((hlegA w).A' r (1 - ZSeg.val (left q)))
      ((hlegA w).A (left (right q)) (ZSeg.val (right (right q)) + 1))
      ((hlegA w).A' (left (right q)) (-ZSeg.val (right (right q))))
    have hT := triple_sum_eq (Zfam := fun w v => (hlegA w).A' r (1 - ZSeg.val v)) (hports_A'_pair_app r) r
    have hle : E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) ≤
        hsum (I := I3) (fun q => E.mean (fun w => fPA' q w)) := by
      rw [mean_hsum_eq (f := fPA') smI3 (hports_A'_pair_app r)]
      refine E.mean_mono hT.2.2.1 (approx_hsum_right (f := fPA') smI3 (hports_A'_pair_app r)) fun w => hT.2.1 w
    have hnn : 0 ≤ E.mean (fun w : E.Ω => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) := by
      rw [← E.mean_zero]
      exact E.mean_mono (approx_const E.Ω 0) hT.2.2.1 fun w => by
        rw [← hsum_zero smV]; exact hsum_le smV (approx_const _ 0) (hT.2.2.2 w) fun v => (hlegA w).cumPortsErr_nonneg _ _
    exact much_of_le hnn hle
      (hsum_much_of_pointwise smI3 hcI3 (approx_div E.mass (approx_ravg_of_pair (f := fPA') (hports_A'_pair_app r)))
        fun q => hports_A'_pt r (left (right q)) (left q) (right (right q)))
  -- Assemble `dpRayPath_fold`!
  refine ⟨path, hzero_eq, hzbox, ?_⟩
  refine ⟨by rw [hzero_eq]; exact Ray.Near.refl 0, fun j _ => ray_whole_mild (hwhole j), fun r => ?_, hpair_app⟩
  apply Ray.near_of_high (hwhole (hval r + 1)) ((hwhole (hval r)).add (hwave r).fst)
  intro t
  have hr_cast : hFinOfClamp N (hval r) = hFinCast r :=
    hFin_val_inj (by rw [hFinOfClamp_val, hFinCast_val, min_eq_left (hFin_val_lt r).le])
  have hr_succ : hFinOfClamp N (hval r + 1) = hFinSucc r :=
    hFin_val_inj (by rw [hFinOfClamp_val, hFinSucc_val, min_eq_left (nat_succ_le_of_lt (hFin_val_lt r))])
  have hstep_eq (w : Ω) : stepFlag (hlegA w) r = a r w := by
    apply R12EngineLift.Flag.ext; intro x
    rw [← (stepFlag_zOn (hlegA w) r).integral x, ← ((hbox r).1 w).integral x, stepFlag_cut_int, hA_eq]
  obtain ⟨w0⟩ := ‹Nonempty Ω›
  let cM : G.R := cardM (hlegA w0)
  let cV : G.R := res G (hnatToReal (hcard (ZSeg (-R) R)))
  have hcM_gr : W1.Grow p.val cM.val 1 := hcM w0
  have hTE := triple_sum_eq (Zfam := fun w v => (hlegA w).E r v) (hports_E_pair_app r) r
  have hTA' := triple_sum_eq (Zfam := fun w v => (hlegA w).A' r (1 - ZSeg.val v)) (hports_A'_pair_app r) r
  have hbwd_le : ((path (hval r + 1)).cut (hintToReal t)).leak ((path (hval r) + a r).cut (hintToReal t)) ≤
      cM * (E.mean (fun w => (hlegA w).stepCompErr r) +
        (2 * cM) * E.mean (fun w => cumCompErr (hlegA w) (hFinSucc r)) +
        cM * E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r)))) := by
    have h1 : ((path (hval r + 1)).cut (hintToReal t)).leak ((path (hval r) + a r).cut (hintToReal t)) ≤
        E.mean (fun w => cardM (hlegA w) * stepLiftErr (hlegA w) r) := by
      refine E.mean_mono (E.cut_leak_approx _ _) (herr_app r).1 fun (w : Ω) => ?_
      change subLeak ((dpFlag (hlegA w) (hFinOfClamp N (hval r + 1))).cut (hintToReal t))
        ((flagAdd (dpFlag (hlegA w) (hFinOfClamp N (hval r))) (a r w)).cut (hintToReal t)) ≤ _
      rw [hr_succ, hr_cast, ← hstep_eq w, flagAdd_comm, dpFlag_cut_int]
      exact dpFlag_step_add_le_bwd (hlegA w) r t
    refine h1.trans_eq ?_
    have ha1 : ∃ u, Approx (I := E.Ω) (fun w => (hlegA w).stepCompErr r) u :=
      approx_slice_left (f := fun k w => (hlegA w).stepCompErr k) hstep_comp_pair_app r
    have ha2 : ∃ u, Approx (I := E.Ω) (fun w => cumCompErr (hlegA w) (hFinSucc r)) u :=
      approx_cumCompErr_w (hFinSucc r)
    have ha3 : ∃ u, Approx (I := E.Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) u :=
      hTE.2.2.1
    rw [← E.mean_mul (2 * cM) ha2, ← E.mean_mul cM ha3,
      ← E.mean_add ha1 (approx_mul _ ha2), ← E.mean_add (approx_add ha1 (approx_mul _ ha2)) (approx_mul _ ha3),
      ← E.mean_mul cM (approx_add (approx_add ha1 (approx_mul _ ha2)) (approx_mul _ ha3))]
    exact congrArg E.mean (funext fun (w : Ω) => by
      unfold stepLiftErr; rw [hcardM_eq w w0])
  have hfwd_le : ((path (hval r) + a r).cut (hintToReal t)).leak ((path (hval r + 1)).cut (hintToReal t)) ≤
      cV * ((1 + 2 * cM) * E.mean (fun w => (hlegA w).stepCompErr r) +
        (cM + 2 * cM ^ 2) * E.mean (fun w => cumCompErr (hlegA w) (hFinCast r)) +
        cM ^ 2 * E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r)))) +
      cM ^ 2 * E.mean (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) := by
    have h1 : ((path (hval r) + a r).cut (hintToReal t)).leak ((path (hval r + 1)).cut (hintToReal t)) ≤
        E.mean (fun w => stepFwdErr (hlegA w) r) := by
      refine E.mean_mono (E.cut_leak_approx _ _) (herr_app r).2 fun (w : Ω) => ?_
      change subLeak ((flagAdd (dpFlag (hlegA w) (hFinOfClamp N (hval r))) (a r w)).cut (hintToReal t))
        ((dpFlag (hlegA w) (hFinOfClamp N (hval r + 1))).cut (hintToReal t)) ≤ _
      rw [hr_succ, hr_cast, ← hstep_eq w, flagAdd_comm, dpFlag_cut_int]
      exact dpFlag_step_add_le_fwd (hlegA w) r t
    refine h1.trans_eq ?_
    have ha1 : ∃ u, Approx (I := E.Ω) (fun w => (hlegA w).stepCompErr r) u :=
      approx_slice_left (f := fun k w => (hlegA w).stepCompErr k) hstep_comp_pair_app r
    have ha2 : ∃ u, Approx (I := E.Ω) (fun w => cumCompErr (hlegA w) (hFinCast r)) u :=
      approx_cumCompErr_w (hFinCast r)
    have ha3 : ∃ u, Approx (I := E.Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).E r v) (hFinCast r))) u :=
      hTE.2.2.1
    have ha4 : ∃ u, Approx (I := E.Ω) (fun w => hsum (I := ZSeg (-R) R) (fun v => cumPortsErr (hlegA w) ((hlegA w).A' r (1 - ZSeg.val v)) (hFinCast r))) u :=
      hTA'.2.2.1
    rw [← E.mean_mul (1 + 2 * cM) ha1, ← E.mean_mul (cM + 2 * cM ^ 2) ha2,
      ← E.mean_mul (cM ^ 2) ha3, ← E.mean_mul (cM ^ 2) ha4,
      ← E.mean_add (approx_mul _ ha1) (approx_mul _ ha2),
      ← E.mean_add (approx_add (approx_mul _ ha1) (approx_mul _ ha2)) (approx_mul _ ha3),
      ← E.mean_mul cV (approx_add (approx_add (approx_mul _ ha1) (approx_mul _ ha2)) (approx_mul _ ha3)),
      ← E.mean_add (approx_mul cV (approx_add (approx_add (approx_mul _ ha1) (approx_mul _ ha2)) (approx_mul _ ha3))) (approx_mul _ ha4)]
    exact congrArg E.mean (funext fun (w : Ω) => by
      unfold stepFwdErr
      have hconst_sum := hsum_const smV ((1 + 2 * cM) * (hlegA w).stepCompErr r +
        (cM + 2 * cM ^ 2) * cumCompErr (hlegA w) (hFinCast r) +
        cM ^ 2 * hsum (I := ZSeg (-R) R) (fun v' => cumPortsErr (hlegA w) ((hlegA w).E r v') (hFinCast r)))
      have hmul_sum := hsum_mul_left smV (cM ^ 2) (hTA'.2.2.2 w)
      dsimp only [cV]
      rw [← hconst_sum, ← hmul_sum, ← hsum_add smV (approx_const _ _) (approx_mul _ (hTA'.2.2.2 w))]
      exact congrArg (hsum (I := ZSeg (-R) R)) (funext fun v => by rw [hcardM_eq w w0]; ring))
  have hmul_much {c x : G.R} (hc : W1.Grow p.val c.val 1) (hx : W1.Much p.val x.val 1) :
      W1.Much p.val (c * x).val 1 := by
    change W1.Much p.val (c.val * x.val) 1; rw [mul_comm]; exact much_mul_grow hx hc
  have hadd_much {x y : G.R} (hx : W1.Much p.val x.val 1) (hy : W1.Much p.val y.val 1) :
      W1.Much p.val (x + y).val 1 :=
    much_add hx hy
  have hgr_2cM : W1.Grow p.val (2 * cM).val 1 := by
    change W1.Grow p.val (2 * cM.val) 1
    exact grow_mul_nat 2 hcM_gr
  have hgr_12cM : W1.Grow p.val (1 + 2 * cM).val 1 := by
    change W1.Grow p.val (1 + 2 * cM.val) 1
    exact grow_add (grow_one p.val) (grow_mul_nat 2 hcM_gr)
  have hgr_cM2 : W1.Grow p.val (cM ^ 2).val 1 := by
    have hsqM : (cM ^ 2).val = cM.val * cM.val := by rw [sq]; rfl
    rw [hsqM]; exact grow_mul hcM_gr hcM_gr
  have hgr_cM_2cM2 : W1.Grow p.val (cM + 2 * cM ^ 2).val 1 := by
    have hsqM : (cM ^ 2).val = cM.val * cM.val := by rw [sq]; rfl
    change W1.Grow p.val (cM.val + 2 * (cM ^ 2).val) 1
    rw [hsqM]; exact grow_add hcM_gr (grow_mul_nat 2 (grow_mul hcM_gr hcM_gr))
  have hbwd_much : W1.Much p.val (((path (hval r + 1)).cut (hintToReal t)).leak ((path (hval r) + a r).cut (hintToReal t))).val 1 :=
    much_of_le (Cut.leak_nonneg _ _) hbwd_le
      (hmul_much hcM_gr (hadd_much (hadd_much (hstepComp_much r) (hmul_much hgr_2cM (hcumComp_much (hFinSucc r))))
        (hmul_much hcM_gr (hsum_ports_E_much r))))
  have hfwd_much : W1.Much p.val (((path (hval r) + a r).cut (hintToReal t)).leak ((path (hval r + 1)).cut (hintToReal t))).val 1 :=
    much_of_le (Cut.leak_nonneg _ _) hfwd_le
      (hadd_much (hmul_much hcV (hadd_much (hadd_much (hmul_much hgr_12cM (hstepComp_much r))
        (hmul_much hgr_cM_2cM2 (hcumComp_much (hFinCast r)))) (hmul_much hgr_cM2 (hsum_ports_E_much r))))
        (hmul_much hgr_cM2 (hsum_ports_A'_much r)))
  exact le_antisymm ((wall_le (E := E)).mpr hbwd_much) ((wall_le (E := E)).mpr hfwd_much)

end GPolyBridge

end LabCablesAndDp

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
