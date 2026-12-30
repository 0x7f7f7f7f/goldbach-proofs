import Conjectures.Bsd.S1P751XtrLiveScores.M05aLabRay

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Lab channel algebra, Bay, Score, Fold, Curve bending, Reel, Bits, Horn, and Wave
   for S1P751XtrLiveScores (zero deferred helpers). -/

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
open LabCore LabCore.Lab
open scoped Classical

namespace LabCore.Lab

/-! ## 1. `AlmostEq` / `AlmostLE` / `hsum` Coarse Algebra Helpers -/

section CoarseAlgebra
variable {G : Scale}

theorem unaryInternal_M05b {α β : Type} {I : Obj.{0}} (f : α → β) {g : I → fixed α}
    (hg : IsInternal g) : IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ : α => f x) hg hg
  refine ⟨w, funext fun i => ?_⟩
  rw [← congrFun hw i]
  obtain ⟨j, fg, hfg⟩ := hy_single_germ (g i)
  rw [← hfg, hyMap₂_germ, hyMap_germ]

theorem hsum_empty {I : Obj.{0}} (sm : G.Small I) (hne : ¬ Nonempty I) (f : I → G.R) :
    hsum (I := I) f = 0 := by
  have hf : f = fun _ => 0 := funext fun i => (hne ⟨i⟩).elim
  rw [hf, hsum_zero sm]

theorem mod_of_abs_le {x y : Hy ℝ} (my : G.Mod y) (h : |x| ≤ |y|) : G.Mod x := by
  obtain ⟨n, hn⟩ := my
  exact ⟨n, h.trans hn⟩

theorem mod_of_grow {p x : Hy ℝ} (hx : W1.Grow p x 1) (mp : G.Mod p) : G.Mod x := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := mp
  rw [abs_one, mul_one] at hk hm
  refine ⟨k * max m 1, ?_⟩
  rw [abs_one, mul_one]
  have hp_le : max 2 |p| ≤ max 2 |G.v| ^ max m 1 := by
    apply max_le
    · calc (2 : Hy ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ max 2 |G.v| ^ 1 := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 1
        _ ≤ max 2 |G.v| ^ max m 1 := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (le_max_right m 1)
    · exact hm.trans (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (le_max_left m 1))
  calc |x| ≤ max 2 |p| ^ k := hk
    _ ≤ (max 2 |G.v| ^ max m 1) ^ k := pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hp_le k
    _ = max 2 |G.v| ^ (k * max m 1) := by rw [← pow_mul, mul_comm]

theorem res_two (G : Scale) : res G 2 = 2 := by
  rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; norm_num

theorem hintToReal_zero : hintToReal (0 : Hy ℤ) = 0 := by
  rw [show (0 : Hy ℤ) = germ Stage.first (fun _ => (0 : ℤ)) from (germ_const _ _).symm,
    show (0 : Hy ℝ) = germ Stage.first (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
  unfold hintToReal; rw [hyMap_germ]; simp

theorem hintToReal_one : hintToReal (1 : Hy ℤ) = 1 := by
  rw [show (1 : Hy ℤ) = germ Stage.first (fun _ => (1 : ℤ)) from (germ_const _ _).symm,
    show (1 : Hy ℝ) = germ Stage.first (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
  unfold hintToReal; rw [hyMap_germ]; simp

theorem hint_neg_le_self {r : Hy ℤ} (hr : 0 ≤ r) : -r ≤ r := by
  obtain ⟨j, fr, rfl⟩ := hy_single_germ r
  rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at hr
  have hr' := (hyPred₂_iff (· ≤ ·)).mp hr
  change hyPred₂ (· ≤ ·) (hyMap Neg.neg _) _
  rw [hyMap_germ, hyPred₂_iff]
  exact hr'.mono fun _ hk => by omega

theorem hint_nonneg_of_neg_le {r z : Hy ℤ} (h1 : -r ≤ z) (h2 : z ≤ r) : 0 ≤ r := by
  obtain ⟨j, fr, fz, rfl, rfl⟩ := hy_pair_germ r z
  change hyPred₂ (· ≤ ·) (hyMap Neg.neg _) _ at h1
  rw [hyMap_germ] at h1
  have h1' := (hyPred₂_iff (· ≤ ·)).mp h1
  have h2' := (hyPred₂_iff (· ≤ ·)).mp h2
  rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr ((h1'.and h2').mono fun _ ⟨a, b⟩ => by omega)

theorem hint_neg_le_neg {a b : Hy ℤ} (h : a ≤ b) : -b ≤ -a := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  have h' := (hyPred₂_iff (· ≤ ·)).mp h
  change hyPred₂ (· ≤ ·) (hyMap Neg.neg _) (hyMap Neg.neg _)
  rw [hyMap_germ, hyMap_germ, hyPred₂_iff]
  exact h'.mono fun _ hk => by omega

theorem hint_neg_neg (a : Hy ℤ) : -(-a) = a := by
  obtain ⟨j, fa, rfl⟩ := hy_single_germ a
  change hyMap Neg.neg (hyMap Neg.neg _) = _
  rw [hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.neg_neg _)

theorem hnatToReal_nonneg (n : Hy ℕ) : (0 : Hy ℝ) ≤ hnatToReal n := by
  obtain ⟨j, fn, rfl⟩ := hy_single_germ n
  rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
  unfold hnatToReal; rw [hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)

theorem mod_pow2 {x : Hy ℝ} (mx : G.Mod x) : G.Mod (x ^ 2) := by
  rw [sq]; exact mod_mul mx mx

theorem res_pow2_of_mod {x : Hy ℝ} (mx : G.Mod x) : res G (x ^ 2) = res G x ^ 2 := by
  rw [sq, sq, res_mul_of_mod mx mx]

theorem approx_div {I : Obj.{0}} (c : G.R) {f : I → G.R} (hf : ∃ u, Approx f u) :
    ∃ u, Approx (fun i => f i / c) u := by
  obtain ⟨u, hu⟩ := approx_mul c⁻¹ hf
  exact ⟨u, fun i => by simpa only [div_eq_inv_mul] using hu i⟩

theorem approx_slice_left {I J : Obj.{0}} {f : I → J → G.R}
    (hf : ∃ u, Approx (I := ProdObj I J) (fun p => f (left p) (right p)) u) (i : I) :
    ∃ u, Approx (fun j => f i j) u := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ (zip_internal (internalConst J i) (internalId J))
  exact ⟨w, fun j => by rw [← congrFun hw j]; simpa only [left_zip, right_zip] using hu (zip i j)⟩

theorem approx_slice_right {I J : Obj.{0}} {f : I → J → G.R}
    (hf : ∃ u, Approx (I := ProdObj I J) (fun p => f (left p) (right p)) u) (j : J) :
    ∃ u, Approx (fun i => f i j) u := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ (zip_internal (internalId I) (internalConst I j))
  exact ⟨w, fun i => by rw [← congrFun hw i]; simpa only [left_zip, right_zip] using hu (zip i j)⟩

theorem hintToReal_neg (z : Hy ℤ) : hintToReal (-z) = -hintToReal z := by
  obtain ⟨j, fz, rfl⟩ := hy_single_germ z
  change hyMap (fun a : ℤ => (a : ℝ)) (hyMap Neg.neg _) = hyMap Neg.neg (hyMap (fun a : ℤ => (a : ℝ)) _)
  rw [hyMap_germ, hyMap_germ, hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_neg _)

theorem hintToReal_add (a b : Hy ℤ) : hintToReal (a + b) = hintToReal a + hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· + ·) _ _) = hyMap₂ (· + ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_add _ _)

theorem hintToReal_sub (a b : Hy ℤ) : hintToReal (a - b) = hintToReal a - hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· - ·) _ _) = hyMap₂ (· - ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_sub _ _)

theorem hintToReal_le_iff {a b : Hy ℤ} : hintToReal a ≤ hintToReal b ↔ a ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  change hyPred₂ (· ≤ ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _) ↔ hyPred₂ (· ≤ ·) _ _
  rw [hyMap_germ, hyMap_germ, hyPred₂_iff, hyPred₂_iff]
  exact ⟨fun h => h.mono fun _ hk => by exact_mod_cast hk, fun h => h.mono fun _ hk => by exact_mod_cast hk⟩

theorem hintToReal_mono {a b : Hy ℤ} (h : a ≤ b) : hintToReal a ≤ hintToReal b :=
  hintToReal_le_iff.mpr h

theorem hint_add_nonneg {a b : Hy ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at ha hb ⊢
  change hyPred₂ (· ≤ ·) _ _ at ha hb
  change hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _)
  rw [hyMap₂_germ, hyPred₂_iff]; rw [hyPred₂_iff] at ha hb
  exact (ha.and hb).mono fun _ ⟨h1, h2⟩ => Int.add_nonneg h1 h2

theorem internal_real_le {P : Obj.{0}} {f g : P → Hy ℝ}
    (hf : IsInternal (A := P) (B := fixed ℝ) f) (hg : IsInternal (A := P) (B := fixed ℝ) g) :
    ∃ p : IPred P, ∀ i, Truth (ieval p i) ↔ f i ≤ g i := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x ≤ y) hf hg
  refine ⟨q, fun i => ?_⟩
  rw [← congrFun hq i]
  obtain ⟨j, ff, fg, hff, hfg⟩ := hy_pair_germ (f i) (g i)
  rw [← hff, ← hfg, hyMap₂_germ]
  have ht (p : Sample → Prop) : Truth (germ j p) ↔ ∀ᶠ k in base j, p k := by
    unfold Truth
    have h1 : (germEquiv Prop (germ j p)).val = (gc Prop True).val ↔ germ j p = germ j (fun _ => True) := by
      rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [ht]; exact (hyPred₂_iff (· ≤ ·)).symm

theorem internal_nat_lt {P : Obj.{0}} {f g : P → Hy ℕ}
    (hf : IsInternal (A := P) (B := fixed ℕ) f) (hg : IsInternal (A := P) (B := fixed ℕ) g) :
    ∃ p : IPred P, ∀ i, Truth (ieval p i) ↔ f i < g i := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x < y) hf hg
  refine ⟨q, fun i => ?_⟩
  rw [← congrFun hq i]
  obtain ⟨j, ff, fg, hff, hfg⟩ := hy_pair_germ (f i) (g i)
  rw [← hff, ← hfg, hyMap₂_germ]
  have ht (p : Sample → Prop) : Truth (germ j p) ↔ ∀ᶠ k in base j, p k := by
    unfold Truth
    have h1 : (germEquiv Prop (germ j p)).val = (gc Prop True).val ↔ germ j p = germ j (fun _ => True) := by
      rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [ht]; exact (hyPred₂_iff (· < ·)).symm

theorem grow_of_mod_grow {p : G.R} {x : Hy ℝ} (mx : G.Mod x) (hx : W1.Grow p.val x 1) :
    W1.Grow p.val (res G x).val 1 := by
  have ht : G.Tiny (x - (res G x).val) := res_approx mx
  have hle1 : |(res G x).val - x| ≤ 1 := by
    by_contra hgt
    have hge : (1 : Hy ℝ) ≤ |(res G x).val - x| := (lt_of_not_ge hgt).le
    exact ht ⟨0, by rw [pow_zero, one_mul, abs_one, abs_sub_comm]; exact hge⟩
  have habs : |(res G x).val| ≤ |x| + 1 := by
    have h1 := (abs_le.mp hle1).1; have h2 := (abs_le.mp hle1).2
    have h3 := le_abs_self x; have h4 := neg_abs_le x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact grow_of_abs_le (grow_add (grow_of_abs_le hx (by rw [abs_abs])) (grow_one p.val))
    (by rw [abs_of_nonneg (add_nonneg (abs_nonneg x) (by norm_num))]; exact habs)

theorem mod_half (G : Scale) : G.Mod ((1 : Hy ℝ) / 2) := by
  have h1 : |((1 : Hy ℝ) / 2)| ≤ |(1 : Hy ℝ)| := by norm_num
  exact mod_of_abs_le (mod_one G) h1

theorem res_half (G : Scale) : res G ((1 : Hy ℝ) / 2) = 1 / 2 := by
  have h2 : (2 : G.R) * res G ((1 : Hy ℝ) / 2) = 1 := by
    rw [← res_two G, ← res_mul_of_mod (mod_two G) (mod_half G),
      show (2 : Hy ℝ) * ((1 : Hy ℝ) / 2) = 1 by ring, res_one]
  linarith

theorem internal_ite_real {I : Obj.{0}} (p : IPred I) {f g : I → Hy ℝ}
    (hf : IsInternal (A := I) (B := fixed ℝ) f) (hg : IsInternal (A := I) (B := fixed ℝ) g) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => if Truth (ieval p i) then f i else g i) := by
  obtain ⟨uF, huF⟩ := hf; obtain ⟨uG, huG⟩ := hg
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload p).trans (arrTok hI (fixedTok Prop j0)))
  obtain ⟨r2, fs, hfs⟩ := exists_pay ((tok_payload uF).trans (arrTok (atStage hI r1) (fixedTok ℝ r1.stage)))
  obtain ⟨r3, gs, hgs⟩ := exists_pay ((tok_payload uG).trans (arrTok (atStage (atStage hI r1) r2) (fixedTok ℝ r2.stage)))
  let hI' := atStage (atStage (atStage hI r1) r2) r3
  let arr : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r3.stage))
    (fun k a => if ps (r2 (r3 k)) a then fs (r3 k) a else gs k a)
  have harr_pay : payload arr = pay r3.stage (fun k a => if ps (r2 (r3 k)) a then fs (r3 k) a else gs k a) := payPack _ _
  refine ⟨arr, funext fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  have he_arr := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt harr_pay q) his.symm)
  have he_p := fixedPay (evalPay (fixedTok Prop q.stage) (payAt (payAt (payAt hps.symm r2) r3) q) his.symm)
  have he_f := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hfs.symm r3) q) his.symm)
  have he_g := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hgs.symm q) his.symm)
  rw [he_arr, congrFun huF i, congrFun huG i, he_f, he_g]
  have htr : Truth (ieval p i) ↔ ∀ᶠ k in base q.stage, ps (r2 (r3 (q k))) (is k) := by
    rw [he_p]; unfold Truth
    have h1 : (germEquiv Prop (germ q.stage (fun k => ps (r2 (r3 (q k))) (is k)))).val = (gc Prop True).val ↔
        germ q.stage (fun k => ps (r2 (r3 (q k))) (is k)) = germ q.stage (fun _ => True) := by
      rw [show germ q.stage (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  by_cases hp : Truth (ieval p i)
  · rw [ite_eq_left hp]; exact germ_eq.mpr ((htr.mp hp).mono fun k hk => (ite_eq_left hk).symm)
  · rw [ite_eq_right hp]
    have hnot : ∀ᶠ k in base q.stage, ¬ ps (r2 (r3 (q k))) (is k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun k => Classical.em (ps (r2 (r3 (q k))) (is k)))).resolve_left (mt htr.mpr hp)
    exact germ_eq.mpr (hnot.mono fun k hk => (ite_eq_right hk).symm)

theorem internal_and_pred {I : Obj.{0}} {p q : I → Prop}
    (hp : ∃ u : IPred I, ∀ i, Truth (ieval u i) ↔ p i)
    (hq : ∃ v : IPred I, ∀ i, Truth (ieval v i) ↔ q i) :
    ∃ w : IPred I, ∀ i, Truth (ieval w i) ↔ p i ∧ q i := by
  obtain ⟨u, hu⟩ := hp; obtain ⟨v, hv⟩ := hq
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : Prop => a ∧ b) ⟨u, rfl⟩ ⟨v, rfl⟩
  refine ⟨w, fun i => ?_⟩
  rw [← hu i, ← hv i, ← congrFun hw i]
  obtain ⟨j, fu, fv, hfu, hfv⟩ := hy_pair_germ (ieval u i) (ieval v i)
  rw [← hfu, ← hfv, hyMap₂_germ]
  have ht (f : Sample → Prop) : Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
    unfold Truth
    have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔ germ j f = germ j (fun _ => True) := by
      rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [ht, ht, ht]; exact ⟨fun h => ⟨h.mono fun _ a => a.1, h.mono fun _ a => a.2⟩, fun ⟨a, b⟩ => a.and b⟩

theorem internal_or_pred {I : Obj.{0}} {p q : I → Prop}
    (hp : ∃ u : IPred I, ∀ i, Truth (ieval u i) ↔ p i)
    (hq : ∃ v : IPred I, ∀ i, Truth (ieval v i) ↔ q i) :
    ∃ w : IPred I, ∀ i, Truth (ieval w i) ↔ p i ∨ q i := by
  obtain ⟨u, hu⟩ := hp; obtain ⟨v, hv⟩ := hq
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : Prop => a ∨ b) ⟨u, rfl⟩ ⟨v, rfl⟩
  refine ⟨w, fun i => ?_⟩
  rw [← hu i, ← hv i, ← congrFun hw i]
  obtain ⟨j, fu, fv, hfu, hfv⟩ := hy_pair_germ (ieval u i) (ieval v i)
  rw [← hfu, ← hfv, hyMap₂_germ]
  have ht (f : Sample → Prop) : Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
    unfold Truth
    have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔ germ j f = germ j (fun _ => True) := by
      rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
        fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
    rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [ht, ht, ht]
  exact ⟨fun h => (Ultrafilter.eventually_or (f := uf.map (trim j))).mp h,
    fun h => h.elim (fun a => a.mono fun _ => Or.inl) (fun b => b.mono fun _ => Or.inr)⟩

theorem ceilR_le_int {a : Hy ℝ} {r : Hy ℤ} (h : a ≤ hintToReal r) :
    hyMap (fun x : ℝ => ⌈x⌉) a ≤ r := by
  obtain ⟨j, fa, fr, rfl, rfl⟩ := hy_pair_germ a r
  unfold hintToReal at h; rw [hyMap_germ] at h
  change hyPred₂ (· ≤ ·) (hyMap (fun x : ℝ => ⌈x⌉) _) _
  rw [hyMap_germ, hyPred₂_iff]
  exact ((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => Int.ceil_le.mpr hk

theorem almostEq_refl (p x : Hy ℝ) : W1.AlmostEq p x x := by
  change W1.Much p (x - x) 1; rw [sub_self]; exact much_zero p

theorem almostEq_symm {p x y : Hy ℝ} (h : W1.AlmostEq p x y) : W1.AlmostEq p y x := by
  change W1.Much p (x - y) 1 at h; change W1.Much p (y - x) 1
  rw [← neg_sub]; exact much_neg h

theorem almostEq_trans {p x y z : Hy ℝ} (h1 : W1.AlmostEq p x y) (h2 : W1.AlmostEq p y z) :
    W1.AlmostEq p x z := by
  change W1.Much p (x - y) 1 at h1; change W1.Much p (y - z) 1 at h2
  change W1.Much p (x - z) 1
  rw [show x - z = (x - y) + (y - z) by ring]
  exact much_add h1 h2

theorem almostEq_add {p a b c d : Hy ℝ} (h1 : W1.AlmostEq p a b) (h2 : W1.AlmostEq p c d) :
    W1.AlmostEq p (a + c) (b + d) := by
  change W1.Much p (a - b) 1 at h1; change W1.Much p (c - d) 1 at h2
  change W1.Much p ((a + c) - (b + d)) 1
  rw [show (a + c) - (b + d) = (a - b) + (c - d) by ring]
  exact much_add h1 h2

theorem almostEq_sub {p a b c d : Hy ℝ} (h1 : W1.AlmostEq p a b) (h2 : W1.AlmostEq p c d) :
    W1.AlmostEq p (a - c) (b - d) := by
  change W1.Much p (a - b) 1 at h1; change W1.Much p (c - d) 1 at h2
  change W1.Much p ((a - c) - (b - d)) 1
  rw [show (a - c) - (b - d) = (a - b) + -(c - d) by ring]
  exact much_add h1 (much_neg h2)

theorem almostEq_mul_left {p c a b : Hy ℝ} (hc : W1.Grow p c 1) (h : W1.AlmostEq p a b) :
    W1.AlmostEq p (c * a) (c * b) := by
  change W1.Much p (a - b) 1 at h; change W1.Much p (c * a - c * b) 1
  rw [← mul_sub, mul_comm]; exact much_mul_grow h hc

theorem almostLE_refl (p x : Hy ℝ) : W1.AlmostLE p x x := by
  change W1.Much p (max (x - x) 0) 1; rw [sub_self, max_self]; exact much_zero p

theorem almostLE_of_le {p x y : Hy ℝ} (h : x ≤ y) : W1.AlmostLE p x y := by
  change W1.Much p (max (x - y) 0) 1; rw [max_eq_right (sub_nonpos.mpr h)]; exact much_zero p

theorem almostLE_trans {p x y z : Hy ℝ} (h1 : W1.AlmostLE p x y) (h2 : W1.AlmostLE p y z) :
    W1.AlmostLE p x z := by
  change W1.Much p (max (x - y) 0) 1 at h1; change W1.Much p (max (y - z) 0) 1 at h2
  change W1.Much p (max (x - z) 0) 1
  have hle : |max (x - z) 0| ≤ |max (x - y) 0 + max (y - z) 0| := by
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    exact max_le (by linarith [le_max_left (x - y) 0, le_max_left (y - z) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact much_of_abs_le (much_add h1 h2) hle

theorem almostLE_add {p a b c d : Hy ℝ} (h1 : W1.AlmostLE p a b) (h2 : W1.AlmostLE p c d) :
    W1.AlmostLE p (a + c) (b + d) := by
  change W1.Much p (max (a - b) 0) 1 at h1; change W1.Much p (max (c - d) 0) 1 at h2
  change W1.Much p (max ((a + c) - (b + d)) 0) 1
  have hle : |max ((a + c) - (b + d)) 0| ≤ |max (a - b) 0 + max (c - d) 0| := by
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    exact max_le (by linarith [le_max_left (a - b) 0, le_max_left (c - d) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact much_of_abs_le (much_add h1 h2) hle

theorem almostLE_of_le_almostEq {p : Hy ℝ} {x y z : Hy ℝ} (h1 : x ≤ y) (h2 : W1.AlmostEq p y z) :
    W1.AlmostLE p x z :=
  almostLE_trans (almostLE_of_le h1) (almostLE_of_almostEq h2)

theorem almostEq_of_squeeze {p a b c : Hy ℝ} (hlo : a ≤ b) (ha : W1.AlmostEq p a c)
    (hhi : W1.AlmostLE p b c) : W1.AlmostEq p b c :=
  almostEq_of_le_le hhi (almostLE_trans (almostLE_of_almostEq (almostEq_symm ha)) (almostLE_of_le hlo))

theorem much_of_almostLE_zero {p : Hy ℝ} {x : G.R} (hx : 0 ≤ x) (h : W1.AlmostLE p x.val 0) :
    W1.Much p x.val 1 := by
  change W1.Much p (max (x.val - 0) 0) 1 at h
  have hmax : max (x.val - 0) 0 = x.val := by rw [sub_zero, max_eq_left (show (0 : Hy ℝ) ≤ x.val from hx)]
  rwa [hmax] at h

theorem hsum_much_of_pointwise {I : Obj.{0}} (sm : G.Small I) {p : G.R}
    (hc : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1)
    {f : I → G.R} (hf : ∃ u, Approx f u) (hpt : ∀ i : I, W1.Much p.val (f i).val 1) :
    W1.Much p.val (hsum (I := I) f).val 1 := by
  by_cases hne : Nonempty I
  · have : HFinite I := ⟨sm.1⟩
    obtain ⟨u, hu⟩ := hf
    obtain ⟨uabs, huabs⟩ := unaryInternal_M05b (fun x : ℝ => |x|) ⟨u, rfl⟩
    obtain ⟨i0, hi0⟩ := internal_max_attained uabs
    have habs_mem : |(f i0).val| ∈ G.coefficient := by
      rcases le_total (0 : Hy ℝ) (f i0).val with h | h
      · rw [abs_of_nonneg h]; exact (f i0).property
      · rw [abs_of_nonpos h]; exact G.coefficient.neg_mem (f i0).property
    have hbd (i : I) : f i ≤ |f i0| := by
      have habs_hy (x : Hy ℝ) : hyMap abs x = |x| := by
        obtain ⟨j, fx, rfl⟩ := hy_single_germ x
        change hyMap abs (germ j fx) = hyMap₂ max (germ j fx) (hyMap Neg.neg (germ j fx))
        rw [hyMap_germ, hyMap_germ, hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
      have h1 : |ieval u i| ≤ |ieval u i0| := by
        have h1' : (ieval uabs i : Hy ℝ) ≤ ieval uabs i0 := hi0 i
        rw [← congrFun huabs i, ← congrFun huabs i0, habs_hy, habs_hy] at h1'
        exact h1'
      have hd1 : G.Tiny (|ieval u i| - |(f i).val|) :=
        tiny_of_abs_le (hu i) (abs_abs_sub_abs_le_abs_sub _ _)
      have hd2 : G.Tiny (|ieval u i0| - |(f i0).val|) :=
        tiny_of_abs_le (hu i0) (abs_abs_sub_abs_le_abs_sub _ _)
      by_contra hlt
      have hpos : 0 < (f i).val - |(f i0).val| := sub_pos.mpr (lt_of_not_ge hlt)
      apply nontiny_mem (G.coefficient.sub_mem (f i).property habs_mem) hpos.ne'
      apply tiny_of_abs_le (tiny_add (tiny_neg hd1) hd2)
      change |((f i).val - |(f i0).val|)| ≤ _
      rw [abs_of_pos hpos]
      have h2 : (f i).val - |(f i0).val| ≤ -(|ieval u i| - |(f i).val|) + (|ieval u i0| - |(f i0).val|) := by
        linarith only [h1, le_abs_self (f i).val]
      exact h2.trans (le_abs_self _)
    have hbd_neg (i : I) : -|f i0| ≤ f i := by
      have habs_hy (x : Hy ℝ) : hyMap abs x = |x| := by
        obtain ⟨j, fx, rfl⟩ := hy_single_germ x
        change hyMap abs (germ j fx) = hyMap₂ max (germ j fx) (hyMap Neg.neg (germ j fx))
        rw [hyMap_germ, hyMap_germ, hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
      have h1 : |ieval u i| ≤ |ieval u i0| := by
        have h1' : (ieval uabs i : Hy ℝ) ≤ ieval uabs i0 := hi0 i
        rw [← congrFun huabs i, ← congrFun huabs i0, habs_hy, habs_hy] at h1'
        exact h1'
      have hd1 : G.Tiny (|ieval u i| - |(f i).val|) :=
        tiny_of_abs_le (hu i) (abs_abs_sub_abs_le_abs_sub _ _)
      have hd2 : G.Tiny (|ieval u i0| - |(f i0).val|) :=
        tiny_of_abs_le (hu i0) (abs_abs_sub_abs_le_abs_sub _ _)
      by_contra hlt
      have hpos : 0 < -|(f i0).val| - (f i).val := sub_pos.mpr (lt_of_not_ge hlt)
      apply nontiny_mem (G.coefficient.sub_mem (G.coefficient.neg_mem habs_mem) (f i).property) hpos.ne'
      apply tiny_of_abs_le (tiny_add (tiny_neg hd1) hd2)
      change |(-|(f i0).val| - (f i).val)| ≤ _
      rw [abs_of_pos hpos]
      have h2 : -|(f i0).val| - (f i).val ≤ -(|ieval u i| - |(f i).val|) + (|ieval u i0| - |(f i0).val|) := by
        linarith only [h1, neg_abs_le (f i).val]
      exact h2.trans (le_abs_self _)
    have hhi : hsum (I := I) f ≤ res G (hnatToReal (hcard I)) * |f i0| := by
      rw [← hsum_const sm |f i0|]; exact hsum_le sm ⟨u, hu⟩ (approx_const I |f i0|) hbd
    have hlo : -(res G (hnatToReal (hcard I)) * |f i0|) ≤ hsum (I := I) f := by
      rw [← mul_neg, ← hsum_const sm (-|f i0|)]
      exact hsum_le sm (approx_const I (-|f i0|)) ⟨u, hu⟩ hbd_neg
    have habs : |(hsum (I := I) f).val| ≤ |(res G (hnatToReal (hcard I)) * |f i0|).val| := by
      rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ (res G (hnatToReal (hcard I)) * |f i0|).val from
        mul_nonneg (res_nonneg_of_mod sm.2 (hnatToReal_nonneg _)) (abs_nonneg _))]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hm0 : W1.Much p.val (|f i0|).val 1 := by
      change W1.Much p.val |(f i0).val| 1
      exact much_of_abs_le (hpt i0) (by rw [abs_abs])
    refine much_of_abs_le ?_ habs
    change W1.Much p.val ((res G (hnatToReal (hcard I))).val * (|f i0|).val) 1
    rw [mul_comm]; exact much_mul_grow hm0 hc
  · rw [hsum_empty sm hne]; exact much_zero p.val

theorem hsum_almostEq_zero {I : Obj.{0}} (sm : G.Small I) {p : G.R}
    (hc : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1)
    {f : I → G.R} (hf : ∃ u, Approx f u) (hpt : ∀ i : I, W1.AlmostEq p.val (f i).val 0) :
    W1.AlmostEq p.val (hsum (I := I) f).val 0 := by
  change W1.Much p.val ((hsum (I := I) f).val - 0) 1; rw [sub_zero]
  exact hsum_much_of_pointwise sm hc hf fun i => by
    have hi := hpt i; change W1.Much p.val ((f i).val - 0) 1 at hi; rwa [sub_zero] at hi

theorem hsum_almostEq {I : Obj.{0}} (sm : G.Small I) {p : G.R}
    (hc : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1)
    {f g : I → G.R} (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v)
    (hpt : ∀ i : I, W1.AlmostEq p.val (f i).val (g i).val) :
    W1.AlmostEq p.val (hsum (I := I) f).val (hsum (I := I) g).val := by
  change W1.Much p.val (hsum (I := I) f - hsum (I := I) g).val 1
  rw [← hsum_sub sm hf hg]
  exact hsum_much_of_pointwise sm hc (approx_sub hf hg) hpt

theorem hsum_almostLE {I : Obj.{0}} (sm : G.Small I) {p : G.R}
    (hc : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1)
    {f g : I → G.R} (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v)
    (hpt : ∀ i : I, W1.AlmostLE p.val (f i).val (g i).val) :
    W1.AlmostLE p.val (hsum (I := I) f).val (hsum (I := I) g).val := by
  have hmax_val (a b : G.R) : (max a b).val = max a.val b.val := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (show a.val ≤ b.val from h)]
    · rw [max_eq_left h, max_eq_left (show b.val ≤ a.val from h)]
  have hmax_app : ∃ u, Approx (fun i => max (f i - g i) 0) u := by
    obtain ⟨u1, hu1⟩ := hf; obtain ⟨u2, hu2⟩ := hg
    obtain ⟨ud, hud⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨u1, rfl⟩ ⟨u2, rfl⟩
    obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => max x y) ⟨ud, rfl⟩
      (internalConst I (B := fixed ℝ) 0)
    refine ⟨w, fun i => ?_⟩
    have hwi : (ieval w i : Hy ℝ) = max ((ieval u1 i : Hy ℝ) - ieval u2 i) 0 := by
      rw [← congrFun hw i, ← congrFun hud i]; rfl
    have hsubv : (f i - g i).val = (f i).val - (g i).val := rfl
    have h0v : (0 : G.R).val = 0 := rfl
    have hmv : (max (f i - g i) 0).val = max ((f i).val - (g i).val) 0 := by rw [hmax_val, hsubv, h0v]
    change G.Tiny ((ieval w i : Hy ℝ) - (max (f i - g i) 0).val)
    rw [hwi, hmv]
    have hdiff : G.Tiny ((ieval u1 i - ieval u2 i) - ((f i).val - (g i).val)) := by
      rw [show (ieval u1 i : Hy ℝ) - ieval u2 i - ((f i).val - (g i).val) =
        (ieval u1 i - (f i).val) + -(ieval u2 i - (g i).val) by ring]
      exact tiny_add (hu1 i) (tiny_neg (hu2 i))
    have hlip : |max ((ieval u1 i : Hy ℝ) - ieval u2 i) 0 - max ((f i).val - (g i).val) 0| ≤
        |(ieval u1 i - ieval u2 i) - ((f i).val - (g i).val)| := by
      rcases le_total ((ieval u1 i : Hy ℝ) - ieval u2 i) 0 with h1 | h1 <;>
        rcases le_total ((f i).val - (g i).val) 0 with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
        exact (by linarith : (f i).val - (g i).val ≤ -((ieval u1 i - ieval u2 i) - ((f i).val - (g i).val))).trans (neg_le_abs _)
      · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
        exact (by linarith : (ieval u1 i : Hy ℝ) - ieval u2 i ≤ (ieval u1 i - ieval u2 i) - ((f i).val - (g i).val)).trans (le_abs_self _)
      · rw [max_eq_left h1, max_eq_left h2]
    exact tiny_of_abs_le hdiff hlip
  have hm := hsum_much_of_pointwise sm hc hmax_app fun i => by
    rw [hmax_val]; exact hpt i
  have hle : hsum (I := I) f - hsum (I := I) g ≤ hsum (I := I) (fun i => max (f i - g i) 0) := by
    rw [← hsum_sub sm hf hg]
    exact hsum_le sm (approx_sub hf hg) hmax_app fun i => le_max_left _ _
  have hnn : 0 ≤ hsum (I := I) (fun i => max (f i - g i) 0) :=
    (hsum_zero sm).symm.trans_le (hsum_le sm (approx_const I 0) hmax_app fun i => le_max_right _ _)
  change W1.Much p.val (max ((hsum (I := I) f).val - (hsum (I := I) g).val) 0) 1
  refine much_of_abs_le hm ?_
  rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (show (0 : Hy ℝ) ≤ (hsum (I := I) (fun i => max (f i - g i) 0)).val from hnn)]
  exact max_le (show (hsum (I := I) f).val - (hsum (I := I) g).val ≤ _ from hle) hnn

end CoarseAlgebra

/-! ## 2. `Opp`, `Splits`, `Bay`, `Score`, and `Fold` -/

section BayAndFold
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {p : G.R} {X X' Y Y' Z W : E.Ray}

structure Ray.Opp (p : G.R) (X X' : E.Ray) : Prop where
  fst : X.Mild p
  snd : X'.Mild p
  cancel : Ray.Near p (X + X') 0

def Ray.Splits (p : G.R) (Z X X' : E.Ray) : Prop :=
  W1.AlmostEq p.val (Z.pair X + Z.pair X').val 0

theorem Ray.super (X Y Z : E.Ray) : X.pair Y + X.pair Z ≤ X.pair (Y + Z) := by
  rw [X.pair_comm, X.pair_comm, X.pair_comm]; exact Y.pair_super Z X

theorem Ray.Splits.symm (h : Ray.Splits p Z X X') : Ray.Splits p Z X' X := by
  unfold Ray.Splits at *; rwa [add_comm]

theorem Ray.Splits.eq (h : Ray.Splits p Z X X') :
    W1.AlmostEq p.val (X.pair Z + X'.pair Z).val 0 := by
  rw [X.pair_comm, X'.pair_comm]; exact h

theorem Ray.Opp.symm (h : Ray.Opp p X X') : Ray.Opp p X' X :=
  ⟨h.snd, h.fst, X.plus_comm X' ▸ h.cancel⟩

theorem Ray.Opp.upper (h : Ray.Opp p X X') (mz : Z.Mild p) :
    W1.AlmostLE p.val (Z.pair X + Z.pair X').val 0 := by
  have h1 := h.cancel.pair_r mz
  rw [Z.pair_zero] at h1
  exact almostLE_of_le_almostEq (Z.super X X') h1

theorem Ray.Splits.add (u : Ray.Opp p X X') (my : Y.Mild p) (mz : Z.Mild p)
    (a : Ray.Splits p Y X X') (b : Ray.Splits p Z X X') :
    Ray.Splits p (Y + Z) X X' := by
  have hlo : (Y.pair X + Y.pair X') + (Z.pair X + Z.pair X') ≤
      (Y + Z).pair X + (Y + Z).pair X' := by
    linarith [Y.pair_super Z X, Y.pair_super Z X']
  have hhi := u.upper (my.add mz)
  have hab : W1.AlmostEq p.val ((Y.pair X + Y.pair X').val + (Z.pair X + Z.pair X').val) 0 := by
    simpa only [add_zero] using almostEq_add a b
  exact almostEq_of_squeeze hlo hab hhi

theorem Ray.add_length (X Y : E.Ray) : X.d2 (X + Y) = Y.energy := by
  rw [Ray.d2_formula, Ray.energy_add, Ray.pair_comm X (X + Y), X.plus_comm Y, Ray.sum_pair Y X]
  rw [Y.pair_comm X]; ring

theorem Ray.Opp.self (h : Ray.Opp p X X') : Ray.Splits p X X X' := by
  have g := h.symm.cancel.pair_l h.fst
  rw [Ray.zero_pair, X'.sum_pair, X'.pair_comm] at g
  unfold Ray.energy at g
  have h0 : (0 : G.R).val = 0 := rfl
  rw [h0] at g
  unfold Ray.Splits; rwa [add_comm]

theorem Ray.Opp.energy (h : Ray.Opp p X X') :
    W1.AlmostEq p.val X.energy.val X'.energy.val := by
  have h1 := h.self; have h2 := h.symm.self
  unfold Ray.Splits at h1 h2; rw [X'.pair_comm X, add_comm] at h2
  have he1 : X.energy = X.pair X := rfl
  have he2 : X'.energy = X'.pair X' := rfl
  have hv1 : (X.pair X + X.pair X').val = (X.pair X).val + (X.pair X').val := rfl
  have hv2 : (X.pair X' + X'.pair X').val = (X.pair X').val + (X'.pair X').val := rfl
  change W1.Much p.val ((X.pair X + X.pair X').val - 0) 1 at h1
  change W1.Much p.val ((X.pair X' + X'.pair X').val - 0) 1 at h2
  rw [hv1, sub_zero] at h1; rw [hv2, sub_zero] at h2
  rw [he1, he2]
  change W1.Much p.val ((X.pair X).val - (X'.pair X').val) 1
  have heq : (X.pair X).val - (X'.pair X').val =
      ((X.pair X).val + (X.pair X').val) + -((X.pair X').val + (X'.pair X').val) := by ring
  rw [heq]; exact much_add h1 (much_neg h2)

theorem Ray.Opp.translate (h : Ray.Opp p X X') (m : Y.Mild p) (s : Ray.Splits p Y X X') :
    Ray.Near p (Y + X + X') Y := by
  have a := (Y + X).sharp_self X' Y
  rw [Y.add_length] at a
  have hu := h.upper (Ray.Mild.add m h.fst)
  have hsp : (Y + X).pair X = Y.pair X + X.energy := Y.sum_pair X
  have he := h.energy
  have hrew : X.energy + X'.energy + 2 * ((Y + X).pair X' - Y.pair X') =
      (X'.energy - X.energy) + 2 * ((Y + X).pair X + (Y + X).pair X') - 2 * (Y.pair X + Y.pair X') := by
    rw [hsp]; ring
  rw [hrew] at a
  have h1 : W1.AlmostLE p.val (X'.energy.val - X.energy.val) 0 := by
    have hh := almostLE_of_almostEq (almostEq_symm he)
    change W1.Much p.val (max (X'.energy.val - X.energy.val) 0) 1 at hh
    change W1.Much p.val (max (X'.energy.val - X.energy.val - 0) 0) 1
    rwa [sub_zero]
  have h2 : W1.AlmostLE p.val (2 * ((Y + X).pair X + (Y + X).pair X').val) 0 := by
    change W1.Much p.val (max (((Y + X).pair X + (Y + X).pair X').val - 0) 0) 1 at hu
    change W1.Much p.val (max (2 * ((Y + X).pair X + (Y + X).pair X').val - 0) 0) 1
    rw [sub_zero] at hu ⊢
    have hmax : max (2 * ((Y + X).pair X + (Y + X).pair X').val) 0 =
        2 * max ((Y + X).pair X + (Y + X).pair X').val 0 := by
      rcases le_total ((Y + X).pair X + (Y + X).pair X').val 0 with hle | hle
      · rw [max_eq_right hle, mul_zero, max_eq_right (by linarith)]
      · rw [max_eq_left hle, max_eq_left (by linarith)]
    rw [hmax]; exact much_mul_nat 2 hu
  have h3 : W1.AlmostLE p.val (-(2 * (Y.pair X + Y.pair X').val)) 0 := by
    apply almostLE_of_almostEq
    change W1.Much p.val ((Y.pair X + Y.pair X').val - 0) 1 at s
    change W1.Much p.val (-(2 * (Y.pair X + Y.pair X').val) - 0) 1
    rw [sub_zero] at s ⊢
    exact much_neg (much_mul_nat 2 s)
  have htot := almostLE_add (almostLE_add h1 h2) h3
  simp only [add_zero] at htot
  have hle_tot : ((Y + X + X').d2 Y).val ≤
      (X'.energy.val - X.energy.val) + 2 * ((Y + X).pair X + (Y + X).pair X').val +
      -(2 * (Y.pair X + Y.pair X').val) := by
    have ha' : ((Y + X + X').d2 Y).val ≤ _ := a
    change _ ≤ ((X'.energy.val - X.energy.val) + 2 * ((Y + X).pair X + (Y + X).pair X').val) -
      2 * (Y.pair X + Y.pair X').val at ha'
    linarith
  exact much_of_almostLE_zero ((Y + X + X').d2_nonneg Y) (almostLE_trans (almostLE_of_le hle_tot) htot)

theorem Ray.Opp.add_pair (h : Ray.Opp p X X') (m : Y.Mild p) (n : Z.Mild p)
    (s : Ray.Splits p Y X X') (t : Ray.Splits p Z X X') :
    W1.AlmostEq p.val ((Y + X).pair Z).val (Y.pair Z + X.pair Z).val := by
  have h1 := Y.pair_super X Z
  have h2 := (Y + X).pair_super X' Z
  have h3 := (h.translate m s).pair_l n
  have h4 := t.eq
  have hhi : W1.AlmostLE p.val ((Y + X).pair Z).val (Y.pair Z + X.pair Z).val := by
    have heq : (Y + X).pair Z - (Y.pair Z + X.pair Z) ≤
        ((Y + X + X').pair Z - Y.pair Z) - (X.pair Z + X'.pair Z) := by linarith
    have hr : W1.AlmostEq p.val (((Y + X + X').pair Z - Y.pair Z) - (X.pair Z + X'.pair Z)).val 0 := by
      have hv1 : (((Y + X + X').pair Z - Y.pair Z) - (X.pair Z + X'.pair Z)).val =
          ((Y + X + X').pair Z).val - (Y.pair Z).val - ((X.pair Z).val + (X'.pair Z).val) := rfl
      have hv2 : (X.pair Z + X'.pair Z).val = (X.pair Z).val + (X'.pair Z).val := rfl
      change W1.Much p.val (((Y + X + X').pair Z).val - (Y.pair Z).val) 1 at h3
      change W1.Much p.val ((X.pair Z + X'.pair Z).val - 0) 1 at h4
      rw [hv2, sub_zero] at h4
      change W1.Much p.val ((((Y + X + X').pair Z - Y.pair Z) - (X.pair Z + X'.pair Z)).val - 0) 1
      rw [hv1, sub_zero, sub_eq_add_neg]
      exact much_add h3 (much_neg h4)
    have hle0 := almostLE_of_le_almostEq (show ((Y + X).pair Z - (Y.pair Z + X.pair Z)).val ≤ _ from heq) hr
    have hsubv : ((Y + X).pair Z - (Y.pair Z + X.pair Z)).val = ((Y + X).pair Z).val - (Y.pair Z + X.pair Z).val := rfl
    change W1.Much p.val (max (((Y + X).pair Z - (Y.pair Z + X.pair Z)).val - 0) 0) 1 at hle0
    change W1.Much p.val (max (((Y + X).pair Z).val - (Y.pair Z + X.pair Z).val) 0) 1
    rwa [hsubv, sub_zero] at hle0
  exact almostEq_of_le_le hhi (almostLE_of_le h1)

theorem Ray.opp_by_test (m : X.Mild p) (n : X'.Mild p)
    (s : Ray.Splits p X X X') (t : Ray.Splits p X' X X') : Ray.Opp p X X' := by
  refine ⟨m, n, Ray.near_zero.mpr ?_⟩
  have heq : (X + X').energy.val = (X.pair X + X.pair X').val + (X'.pair X + X'.pair X').val := by
    have h1 := X.energy_add X'
    have hc := X.pair_comm X'
    have hv : (X + X').energy.val = (X.pair X).val + (X'.pair X').val + 2 * (X.pair X').val := by
      have h1v := congrArg Subtype.val h1; exact h1v
    have hcv : (X.pair X').val = (X'.pair X).val := congrArg Subtype.val hc
    change (X + X').energy.val = ((X.pair X).val + (X.pair X').val) + ((X'.pair X).val + (X'.pair X').val)
    linarith
  rw [heq]
  change W1.Much p.val ((X.pair X + X.pair X').val - 0) 1 at s
  change W1.Much p.val ((X'.pair X + X'.pair X').val - 0) 1 at t
  rw [sub_zero] at s t
  exact much_add s t

/-- A calibrated system `Bay E p` generated by seed axes. -/
structure Bay (E : Lab C) (p : G.R) where
  seed : E.Ray → E.Ray → Prop
  symm {x y} : seed x y → seed y x
  mild {x y} : seed x y → x.Mild p
  splits {x x' y y'} : seed x x' → seed y y' → Ray.Splits p x y y'

namespace Bay
variable (F : Bay E p)

structure Cal (X : E.Ray) : Prop where
  mild : X.Mild p
  splits {y y'} : F.seed y y' → Ray.Splits p X y y'

structure Beam (X X' : E.Ray) : Prop where
  fst : F.Cal X
  snd : F.Cal X'
  splits {z} : F.Cal z → Ray.Splits p z X X'

def Span (X : E.Ray) : Prop := ∃ Y, F.Beam X Y

theorem cal (h : F.seed X X') : F.Cal X := ⟨F.mild h, F.splits h⟩
theorem beam (h : F.seed X X') : F.Beam X X' :=
  ⟨F.cal h, F.cal (F.symm h), fun t => t.splits h⟩

variable {F}

theorem Beam.symm (h : F.Beam X X') : F.Beam X' X :=
  ⟨h.snd, h.fst, fun t => (h.splits t).symm⟩

theorem Beam.mild (h : F.Beam X X') : X.Mild p := h.fst.mild

theorem Beam.opp (h : F.Beam X X') : Ray.Opp p X X' :=
  Ray.opp_by_test h.mild h.symm.mild (h.splits h.fst) (h.splits h.snd)

theorem Beam.span (h : F.Beam X X') : F.Span X := ⟨_, h⟩
theorem Span.cal (h : F.Span X) : F.Cal X := h.choose_spec.fst
theorem Span.mild (h : F.Span X) : X.Mild p := h.cal.mild

theorem Cal.near (h : F.Cal X) (k : Ray.Near p X Y) : F.Cal Y :=
  ⟨h.mild.near k, fun a =>
    almostEq_trans (almostEq_add (k.symm.pair_l (F.mild a)) (k.symm.pair_l (F.mild (F.symm a)))) (h.splits a)⟩

theorem Beam.near (h : F.Beam X X') (a : Ray.Near p X Y) (b : Ray.Near p X' Y') : F.Beam Y Y' :=
  ⟨h.fst.near a, h.snd.near b, fun k =>
    almostEq_trans (almostEq_add (a.symm.pair_r k.mild) (b.symm.pair_r k.mild)) (h.splits k)⟩

theorem Span.near (h : F.Span X) (a : Ray.Near p X Y) : F.Span Y :=
  (h.choose_spec.near a (Ray.Near.refl _)).span

theorem Cal.ext (h : F.Cal X) (k : F.Cal Y)
    (e : ∀ Z, F.Cal Z → W1.AlmostEq p.val (X.pair Z).val (Y.pair Z).val) : Ray.Near p X Y := by
  unfold Ray.Near; rw [Ray.d2_formula]; unfold Ray.energy
  have h1 := e X h; have h2 := e Y k; have hc := X.pair_comm Y
  change W1.Much p.val ((X.pair X).val - (Y.pair X).val) 1 at h1
  change W1.Much p.val ((X.pair Y).val - (Y.pair Y).val) 1 at h2
  have hcv : (X.pair Y).val = (Y.pair X).val := congrArg Subtype.val hc
  have heq : (X.pair X + Y.pair Y - 2 * X.pair Y).val =
      ((X.pair X).val - (Y.pair X).val) + -((X.pair Y).val - (Y.pair Y).val) := by
    have hv : (X.pair X + Y.pair Y - 2 * X.pair Y).val = (X.pair X).val + (Y.pair Y).val - 2 * (X.pair Y).val := rfl
    rw [hv, hcv]; ring
  rw [heq]; exact much_add h1 (much_neg h2)

theorem Cal.zero : F.Cal 0 :=
  ⟨Ray.Mild.zero, fun _ => by unfold Ray.Splits; rw [Ray.zero_pair, Ray.zero_pair, add_zero]; exact almostEq_refl _ _⟩

theorem Beam.zero : F.Beam 0 0 :=
  ⟨Cal.zero, Cal.zero, fun _ => by unfold Ray.Splits; rw [Ray.pair_zero, add_zero]; exact almostEq_refl _ _⟩

theorem Span.zero : F.Span 0 := Beam.zero.span

theorem Cal.add (h : F.Cal X) (k : F.Cal Y) : F.Cal (X + Y) :=
  ⟨Ray.Mild.add h.mild k.mild, fun a => Ray.Splits.add (F.beam a).opp h.mild k.mild (h.splits a) (k.splits a)⟩

theorem Span.add_pair (hx : F.Span X) (hy : F.Cal Y) (hz : F.Cal Z) :
    W1.AlmostEq p.val ((Y + X).pair Z).val (Y.pair Z + X.pair Z).val := by
  obtain ⟨_, h⟩ := hx
  exact h.opp.add_pair hy.mild hz.mild (h.splits hy) (h.splits hz)

theorem Beam.add (h : F.Beam X X') (k : F.Beam Y Y') : F.Beam (X + Y) (X' + Y') := by
  refine ⟨h.fst.add k.fst, h.snd.add k.snd, fun {z} g => ?_⟩
  unfold Ray.Splits; rw [Ray.pair_comm z (X + Y), Ray.pair_comm z (X' + Y')]
  have h1 := k.span.add_pair h.fst g
  have h2 := k.symm.span.add_pair h.snd g
  have h3 := (h.splits g).eq
  have h4 := (k.splits g).eq
  have ha := almostEq_add h1 h2
  have hb : W1.AlmostEq p.val (((X.pair z + Y.pair z).val) + ((X'.pair z + Y'.pair z).val)) 0 := by
    have heq : (X.pair z + Y.pair z).val + (X'.pair z + Y'.pair z).val =
        (X.pair z + X'.pair z).val + (Y.pair z + Y'.pair z).val := by
      change ((X.pair z).val + (Y.pair z).val) + ((X'.pair z).val + (Y'.pair z).val) =
        ((X.pair z).val + (X'.pair z).val) + ((Y.pair z).val + (Y'.pair z).val); ring
    rw [heq]; simpa only [add_zero] using almostEq_add h3 h4
  exact almostEq_trans ha hb

theorem Span.add (h : F.Span X) (k : F.Span Y) : F.Span (X + Y) :=
  (h.choose_spec.add k.choose_spec).span

theorem Beam.dual (h : F.Beam X X') (k : F.Beam Y Y') (e : Ray.Near p X Y) : Ray.Near p X' Y' :=
  h.snd.ext k.snd fun z g => by
    have h1 := (h.splits g).eq; have h2 := (k.splits g).eq; have h3 := e.pair_l g.mild
    change W1.Much p.val ((X.pair z + X'.pair z).val - 0) 1 at h1
    change W1.Much p.val ((Y.pair z + Y'.pair z).val - 0) 1 at h2
    change W1.Much p.val ((X.pair z).val - (Y.pair z).val) 1 at h3
    change W1.Much p.val ((X'.pair z).val - (Y'.pair z).val) 1
    rw [sub_zero] at h1 h2
    have heq : (X'.pair z).val - (Y'.pair z).val =
        ((X.pair z + X'.pair z).val) + -((Y.pair z + Y'.pair z).val) + -((X.pair z).val - (Y.pair z).val) := by
      change _ = ((X.pair z).val + (X'.pair z).val) + -((Y.pair z).val + (Y'.pair z).val) + -((X.pair z).val - (Y.pair z).val)
      ring
    rw [heq]; exact much_add (much_add h1 (much_neg h2)) (much_neg h3)

theorem Beam.d2 (x : F.Cal X) (y : F.Beam Y Y') :
    W1.AlmostEq p.val (X.d2 Y).val (X + Y').energy.val := by
  rw [Ray.d2_formula, Ray.energy_add]
  have he := y.opp.energy; have hs := y.splits x
  change W1.Much p.val (Y.energy.val - Y'.energy.val) 1 at he
  change W1.Much p.val ((X.pair Y + X.pair Y').val - 0) 1 at hs
  change W1.Much p.val ((X.energy + Y.energy - 2 * X.pair Y).val - (X.energy + Y'.energy + 2 * X.pair Y').val) 1
  rw [sub_zero] at hs
  have heq : (X.energy + Y.energy - 2 * X.pair Y).val - (X.energy + Y'.energy + 2 * X.pair Y').val =
      (Y.energy.val - Y'.energy.val) + -(2 * (X.pair Y + X.pair Y').val) := by
    change (X.energy.val + Y.energy.val - 2 * (X.pair Y).val) - (X.energy.val + Y'.energy.val + 2 * (X.pair Y').val) =
      (Y.energy.val - Y'.energy.val) + -(2 * ((X.pair Y).val + (X.pair Y').val))
    ring
  rw [heq]; exact much_add he (much_neg (much_mul_nat 2 hs))

/-- Sum certificate `F.Score a X` through `p`. -/
structure Score (F : Bay E p) {I : Obj.{0}} (sm : G.Small I) (a : I → E.Ray) (X : E.Ray) : Prop where
  card : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1
  span : ∀ i, F.Span (a i)
  cal : F.Cal X
  pair_approx : ∀ Z : E.Ray, ∃ u, Approx (fun i => (a i).pair Z) u
  eq {Z : E.Ray} : F.Cal Z → W1.AlmostEq p.val (X.pair Z).val (hsum (I := I) (fun i => (a i).pair Z)).val
  le {Z : E.Ray} : Z.Mild p → W1.AlmostLE p.val (hsum (I := I) (fun i => (a i).pair Z)).val (X.pair Z).val

theorem Score.beam {I : Obj.{0}} {sm : G.Small I} {a b : I → E.Ray}
    (h : F.Score sm a X) (k : F.Score sm b X') (g : ∀ i, F.Beam (a i) (b i)) :
    F.Beam X X' := by
  refine ⟨h.cal, k.cal, fun {z} mz => ?_⟩
  have hzero : W1.AlmostEq p.val (hsum (I := I) (fun i => (a i).pair z) + hsum (I := I) (fun i => (b i).pair z)).val 0 := by
    rw [← hsum_add sm (h.pair_approx z) (k.pair_approx z)]
    exact hsum_almostEq_zero sm h.card (approx_add (h.pair_approx z) (k.pair_approx z)) fun i => ((g i).splits mz).eq
  unfold Ray.Splits; rw [Ray.pair_comm z X, Ray.pair_comm z X']
  exact almostEq_trans (almostEq_add (h.eq mz) (k.eq mz)) hzero

theorem match_values {F' : Bay E p} {I J : Obj.{0}} {smI : G.Small I} {smJ : G.Small J}
    {a : I → E.Ray} {b : J → E.Ray}
    (h : F.Score smI a X) (k : F'.Score smJ b Y)
    (g : ∀ Z, Z.Mild p → W1.AlmostEq p.val (hsum (I := I) (fun i => (a i).pair Z)).val
      (hsum (I := J) (fun j => (b j).pair Z)).val) :
    Ray.Near p X Y := by
  have hx1 := h.eq h.cal
  have hx2 := k.le h.cal.mild
  have hy1 := k.eq k.cal
  have hy2 := h.le k.cal.mild
  have gx := g X h.cal.mild
  have gy := g Y k.cal.mild
  have h1 : W1.AlmostLE p.val (X.pair X).val (Y.pair X).val :=
    almostLE_trans (almostLE_of_almostEq (almostEq_trans hx1 gx)) hx2
  have h2 : W1.AlmostLE p.val (Y.pair Y).val (X.pair Y).val :=
    almostLE_trans (almostLE_of_almostEq (almostEq_trans hy1 (almostEq_symm gy))) hy2
  have h3 := almostLE_add h1 h2
  have hrew : (X.d2 Y).val = ((X.pair X).val + (Y.pair Y).val) - ((Y.pair X).val + (X.pair Y).val) := by
    rw [X.d2_formula, Y.pair_comm X]; unfold Ray.energy
    change (X.pair X).val + (Y.pair Y).val - 2 * (X.pair Y).val = _; ring
  apply much_of_almostLE_zero (X.d2_nonneg Y)
  change W1.Much p.val (max (((X.pair X).val + (Y.pair Y).val) - ((Y.pair X).val + (X.pair Y).val)) 0) 1 at h3
  change W1.Much p.val (max ((X.d2 Y).val - 0) 0) 1
  rwa [sub_zero, hrew]

theorem cal_of_support {I : Obj.{0}} (sm : G.Small I) {a : I → E.Ray}
    (c : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1)
    (pa : ∀ Z : E.Ray, ∃ u, Approx (fun i => (a i).pair Z) u)
    (ha : ∀ i, F.Cal (a i)) (m : X.Mild p)
    (s : ∀ Z, Z.Mild p → W1.AlmostLE p.val (hsum (I := I) (fun i => (a i).pair Z)).val (X.pair Z).val) :
    F.Cal X := by
  refine ⟨m, fun {y y'} k => ?_⟩
  have hzero : W1.AlmostEq p.val (hsum (I := I) (fun i => (a i).pair y) + hsum (I := I) (fun i => (a i).pair y')).val 0 := by
    rw [← hsum_add sm (pa y) (pa y')]
    exact hsum_almostEq_zero sm c (approx_add (pa y) (pa y')) fun i => (ha i).splits k
  have u := (F.beam k).opp
  have hlo := almostLE_add (s y u.fst) (s y' u.snd)
  have hhi := u.upper m
  exact almostEq_of_le_le hhi (almostLE_trans (almostLE_of_almostEq (almostEq_symm hzero)) hlo)

end Bay

/-- Additive path `Fold p a path` through `p`. -/
structure Fold (p : G.R) {n : Hy ℕ} (a : HFin n → E.Ray) (path : Hy ℕ → E.Ray) : Prop where
  zero : Ray.Near p (path 0) 0
  mild : ∀ i, i ≤ n → (path i).Mild p
  step : ∀ i : HFin n, Ray.Near p (path (hval i + 1)) (path (hval i) + a i)
  pair_approx : ∀ Z : E.Ray, (∃ u, Approx (fun i : HFin n => (a i).pair Z) u) ∧
    (∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) ((path k).pair Z).val)

namespace Fold
variable {n : Hy ℕ} {a : HFin n → E.Ray} {path : Hy ℕ → E.Ray}

def mask (a : HFin n → E.Ray) (j : Hy ℕ) (i : HFin n) : E.Ray :=
  if hval i < j then a i else 0

theorem clip (h : Fold p a path) (j : Hy ℕ) :
    Fold p (mask a j) (fun i => path (min i j)) where
  zero := by simpa only [min_eq_left (nat_zero_le j)] using h.zero
  mild i hi := h.mild (min i j) ((min_le_left i j).trans hi)
  step i := by
    unfold mask
    split_ifs with k
    · rw [min_eq_left k.le, min_eq_left (nat_succ_le_of_lt k)]; exact h.step i
    · rw [min_eq_right (le_of_not_gt k), min_eq_right ((le_of_not_gt k).trans (nat_le_succ _)), Ray.plus_zero]
      exact Ray.Near.refl _
  pair_approx Z := by
    obtain ⟨⟨ua, hua⟩, ⟨up, hup⟩⟩ := h.pair_approx Z
    refine ⟨?_, ?_⟩
    · have hp := internal_nat_lt (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) j)
      obtain ⟨w, hw⟩ := approx_ite hp ⟨ua, hua⟩ (approx_const (HFin n) 0)
      refine ⟨w, fun i => ?_⟩
      have hwi := hw i
      dsimp only at hwi ⊢
      unfold mask
      split_ifs at hwi ⊢ with hk
      · exact hwi
      · rw [Ray.zero_pair]; exact hwi
    · obtain ⟨umin, humin⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => min x y)
        (internalId (fixed ℕ)) (internalConst (fixed ℕ) (B := fixed ℕ) j)
      obtain ⟨w, hw⟩ := internalComp ⟨up, rfl⟩ ⟨umin, rfl⟩
      refine ⟨w, fun k hk => ?_⟩
      rw [← congrFun hw k, ← congrFun humin k]
      exact hup (min k j) ((min_le_left k j).trans hk)

theorem support (mn : G.Mod (hnatToReal n))
    (c : W1.Grow p.val (res G (hnatToReal (hcard (HFin n)))).val 1)
    (h : Fold p a path) (m : Z.Mild p) :
    W1.AlmostLE p.val (hsum (I := HFin n) (fun i => (a i).pair Z)).val ((path n).pair Z).val := by
  have sm : G.Small (HFin n) := ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩
  obtain ⟨pa, up, hup⟩ := h.pair_approx Z
  have htel := hsum_hFin_step mn (f := fun k => (path k).pair Z) hup
  have hstep_app : ∃ u, Approx (I := HFin n) (fun i => (path (hval i + 1)).pair Z - (path (hval i)).pair Z) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨up, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u0, hu0⟩ := internalComp ⟨up, rfl⟩ (hval_internal n)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact hup _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u0, fun i => by rw [← congrFun hu0 i]; exact hup _ (hFin_val_lt i).le⟩
  have hle : W1.AlmostLE p.val (hsum (I := HFin n) (fun i => (a i).pair Z)).val
      ((path n).pair Z - (path 0).pair Z).val := by
    rw [← htel]
    refine hsum_almostLE sm c pa hstep_app fun i => ?_
    have hsup := (path (hval i)).pair_super (a i) Z
    have hnear := (h.step i).symm.pair_l m
    have hsub1 : ((path (hval i) + a i).pair Z - (path (hval i)).pair Z).val =
        ((path (hval i) + a i).pair Z).val - ((path (hval i)).pair Z).val := rfl
    have hsub2 : ((path (hval i + 1)).pair Z - (path (hval i)).pair Z).val =
        ((path (hval i + 1)).pair Z).val - ((path (hval i)).pair Z).val := rfl
    have hle_i : ((a i).pair Z).val ≤ ((path (hval i) + a i).pair Z - (path (hval i)).pair Z).val := by
      have hsupv : ((path (hval i)).pair Z).val + ((a i).pair Z).val ≤ ((path (hval i) + a i).pair Z).val := hsup
      rw [hsub1]; linarith
    have heq_i : W1.AlmostEq p.val ((path (hval i) + a i).pair Z - (path (hval i)).pair Z).val
        ((path (hval i + 1)).pair Z - (path (hval i)).pair Z).val := by
      rw [hsub1, hsub2]; exact almostEq_sub hnear (almostEq_refl _ _)
    exact almostLE_of_le_almostEq hle_i heq_i
  have hz0 : W1.AlmostEq p.val ((path 0).pair Z).val 0 := by
    have h0v : (0 : G.R).val = 0 := rfl
    have hp0 := h.zero.pair_l m; rw [Ray.zero_pair, h0v] at hp0; exact hp0
  have hadd0 : W1.AlmostEq p.val ((path n).pair Z - (path 0).pair Z).val ((path n).pair Z).val := by
    have hsubn : ((path n).pair Z - (path 0).pair Z).val = ((path n).pair Z).val - ((path 0).pair Z).val := rfl
    rw [hsubn]
    simpa only [sub_zero] using almostEq_sub (almostEq_refl p.val ((path n).pair Z).val) hz0
  exact almostLE_trans hle (almostLE_of_almostEq hadd0)

theorem cal {F : Bay E p} (mn : G.Mod (hnatToReal n))
    (c : W1.Grow p.val (res G (hnatToReal (hcard (HFin n)))).val 1)
    (h : Fold p a path) (g : ∀ i, F.Cal (a i)) (j : Hy ℕ) (hj : j ≤ n) :
    F.Cal (path j) := by
  have sm : G.Small (HFin n) := ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩
  have hk := h.clip j
  have hmin : path (min n j) = path j := congrArg path (min_eq_right hj)
  rw [← hmin]
  refine ⟨hk.mild n le_rfl, fun {y y'} k => ?_⟩
  have hzero : W1.AlmostEq p.val (hsum (I := HFin n) (fun i => (mask a j i).pair y) +
      hsum (I := HFin n) (fun i => (mask a j i).pair y')).val 0 := by
    rw [← hsum_add sm (hk.pair_approx y).1 (hk.pair_approx y').1]
    exact hsum_almostEq_zero sm c (approx_add (hk.pair_approx y).1 (hk.pair_approx y').1) fun i => by
      unfold mask
      by_cases hi : hval i < j
      · rw [ite_eq_left hi]; exact (g i).splits k
      · rw [ite_eq_right hi]; exact Bay.Cal.zero.splits k
  have u := (F.beam k).opp
  have hlo := almostLE_add (hk.support mn c u.fst) (hk.support mn c u.snd)
  have hhi := u.upper (hk.mild n le_rfl)
  exact almostEq_of_le_le hhi (almostLE_trans (almostLE_of_almostEq (almostEq_symm hzero)) hlo)

theorem score {F : Bay E p} (mn : G.Mod (hnatToReal n))
    (c : W1.Grow p.val (res G (hnatToReal (hcard (HFin n)))).val 1)
    (h : Fold p a path) (g : ∀ i, F.Span (a i)) :
    F.Score ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩ a (path n) := by
  have sm : G.Small (HFin n) := ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩
  have ca := h.cal mn c (fun i => (g i).cal)
  refine ⟨c, g, ca n le_rfl, fun Z => (h.pair_approx Z).1, fun {Z} m => ?_, fun m => h.support mn c m⟩
  obtain ⟨pa, up, hup⟩ := h.pair_approx Z
  have htel := hsum_hFin_step mn (f := fun k => (path k).pair Z) hup
  have hstep_app : ∃ u, Approx (I := HFin n) (fun i => (path (hval i + 1)).pair Z - (path (hval i)).pair Z) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨up, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u0, hu0⟩ := internalComp ⟨up, rfl⟩ (hval_internal n)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact hup _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u0, fun i => by rw [← congrFun hu0 i]; exact hup _ (hFin_val_lt i).le⟩
  have heq : W1.AlmostEq p.val ((path n).pair Z - (path 0).pair Z).val
      (hsum (I := HFin n) (fun i => (a i).pair Z)).val := by
    rw [← htel]
    refine hsum_almostEq sm c hstep_app pa fun i => ?_
    have h1 := (h.step i).pair_l m.mild
    have h2 := (g i).add_pair (ca (hval i) (hFin_val_lt i).le) m
    have h12 := almostEq_trans h1 h2
    have hsubi : ((path (hval i + 1)).pair Z - (path (hval i)).pair Z).val =
        ((path (hval i + 1)).pair Z).val - ((path (hval i)).pair Z).val := rfl
    have haddi : ((path (hval i)).pair Z + (a i).pair Z).val =
        ((path (hval i)).pair Z).val + ((a i).pair Z).val := rfl
    rw [hsubi]; rw [haddi] at h12
    have hs := almostEq_sub h12 (almostEq_refl p.val ((path (hval i)).pair Z).val)
    simpa only [add_sub_cancel_left] using hs
  have hz0 : W1.AlmostEq p.val ((path 0).pair Z).val 0 := by
    have h0v : (0 : G.R).val = 0 := rfl
    have hp0 := h.zero.pair_l m.mild; rw [Ray.zero_pair, h0v] at hp0; exact hp0
  have hadd0 : W1.AlmostEq p.val ((path n).pair Z).val ((path n).pair Z - (path 0).pair Z).val := by
    have hsubn : ((path n).pair Z - (path 0).pair Z).val = ((path n).pair Z).val - ((path 0).pair Z).val := rfl
    rw [hsubn]
    simpa only [sub_zero] using almostEq_sub (almostEq_refl p.val ((path n).pair Z).val) (almostEq_symm hz0)
  exact almostEq_trans hadd0 heq

theorem score_at {F : Bay E p} (mn : G.Mod (hnatToReal n))
    (c : W1.Grow p.val (res G (hnatToReal (hcard (HFin n)))).val 1)
    (h : Fold p a path) (g : ∀ i, F.Span (a i)) (j : Hy ℕ) (hj : j ≤ n) :
    F.Score ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩ (mask a j) (path j) := by
  have hmin : path (min n j) = path j := by rw [min_eq_right hj]
  rw [← hmin]
  exact (h.clip j).score mn c fun i => by
    unfold mask
    by_cases hk : hval i < j
    · rw [ite_eq_left hk]; exact g i
    · rw [ite_eq_right hk]; exact Bay.Span.zero

theorem beam {F : Bay E p} (mn : G.Mod (hnatToReal n))
    (c : W1.Grow p.val (res G (hnatToReal (hcard (HFin n)))).val 1)
    {b : HFin n → E.Ray} {path' : Hy ℕ → E.Ray}
    (h : Fold p a path) (k : Fold p b path') (g : ∀ i, F.Beam (a i) (b i)) (j : Hy ℕ) (hj : j ≤ n) :
    F.Beam (path j) (path' j) :=
  (h.score_at mn c (fun i => (g i).span) j hj).beam (k.score_at mn c (fun i => (g i).symm.span) j hj)
    fun i => by
      unfold mask
      by_cases hk : hval i < j
      · rw [ite_eq_left hk, ite_eq_left hk]; exact g i
      · rw [ite_eq_right hk, ite_eq_right hk]; exact Bay.Beam.zero

end Fold
end BayAndFold

end LabCore.Lab
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
