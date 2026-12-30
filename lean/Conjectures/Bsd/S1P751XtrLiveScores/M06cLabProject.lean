import Conjectures.Bsd.S1P751XtrLiveScores.M06c1LabProject

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   LabCore.Lab Wave/Curve extensions and Cable Wire/Twin/Cost (part 2). -/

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
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore DitherCodec LabProject
open scoped Classical

namespace LabProject

/-! ## 3. `LabCore.Lab` Extensions (`split_of_bits`, `Near.high`, `Horn.high`, `Wave`, `Curve`) -/

end LabProject

namespace LabCore.Lab
open LabProject

section WaveAndCurve
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {p : G.R}

private theorem lp_unaryInternal' {I : Obj.{0}} {α β : Type} (f : α → β) {g : I → Hy α}
    (hg : IsInternal (A := I) (B := fixed α) g) :
    IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ => f x) hg hg
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fi, hfi⟩ := hy_single_germ (g i)
  rw [← hfi, hyMap₂_germ, hyMap_germ]

private theorem lp_hintToReal_lt_iff' {a b : Hy ℤ} : hintToReal a < hintToReal b ↔ a < b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  unfold hintToReal
  change hyPred₂ (· < ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _) ↔ hyPred₂ (· < ·) _ _
  rw [hyMap_germ, hyMap_germ, hyPred₂_iff, hyPred₂_iff]
  exact ⟨fun h => h.mono fun _ hk => by exact_mod_cast hk, fun h => h.mono fun _ hk => by exact_mod_cast hk⟩

private theorem lp_mod_max' {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) : G.Mod (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem lp_zseg_val_internal' (a b : Hy ℤ) :
    IsInternal (A := ZSeg a b) (B := fixed ℤ) (fun i => ZSeg.val i) := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y)
    (internalConst (ZSeg a b) (B := fixed ℤ) a)
    (lp_unaryInternal' (fun n : ℕ => (n : ℤ)) (hval_internal (zsegLen a b)))
  refine ⟨w, funext fun i => ?_⟩
  rw [← congrFun hw i]; rfl

omit [EngineHxLaws C] in
private theorem lp_mean_hsum_eq' {I : Obj.{0}} (smI : G.Small I) {f : I → E.Ω → G.R}
    (hf : ∃ u, Approx (I := ProdObj I E.Ω) (fun p => f (left p) (right p)) u) :
    hsum (I := I) (fun i => E.mean (fun w => f i w)) = E.mean (fun w => hsum (I := I) (fun i => f i w)) := by
  unfold Lab.mean
  rw [hsum_div smI E.mass (approx_ravg_of_pair (f := f) hf), ravg_hsum_comm (f := f) smI hf]

theorem Curve.Tame.flip {f : Curve G} (t : f.Tame p) : f.flip.Tame p := fun x hx => by
  change W1.Grow p.val (-f (-x)) 1
  exact grow_of_abs_le (t (grow_of_abs_le hx (by rw [abs_neg]))) (by rw [abs_neg])

theorem Curve.Whole.flip {f : Curve G} (h : f.Whole) : f.flip.Whole := by
  intro x
  have h1 := h (-x)
  change hintToReal (hyMap (fun r : ℝ => ⌊r⌋) (-f (-hintToReal x))) = -f (-hintToReal x)
  rw [← hintToReal_neg, ← h1, ← hintToReal_neg]
  generalize hz : -hyMap (fun r : ℝ => ⌊r⌋) (f (hintToReal (-x))) = z
  obtain ⟨j, fz, rfl⟩ := hy_single_germ z
  unfold hintToReal; rw [hyMap_germ, hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => by simp)

/-- Positive-part square curve `sun` (`Lab/Cost.lean`). -/
def Curve.sun (f : Curve G) : Curve G where
  run x := max (f x) 0 ^ 2
  mono _ _ h := pow_le_pow_left₀ (le_max_right _ _) (max_le_max (f.mono h) le_rfl) _
  mod _ m := mod_pow2 (lp_mod_max' (f.mod m) (mod_zero G))
  internal P u hu := by
    have hm := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => max a b)
      (f.internal P u hu) (internalConst P.obj (B := fixed ℝ) 0)
    obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) hm hm
    refine ⟨w, funext fun q => ?_⟩
    rw [← congrFun hw q, sq]; rfl

theorem Curve.Tame.sun {f : Curve G} (t : f.Tame p) : f.sun.Tame p := fun x m => by
  change W1.Grow p.val (max (f x) 0 ^ 2) 1; rw [sq]
  have hm : W1.Grow p.val (max (f x) 0) 1 :=
    grow_of_abs_le (t m) (by
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left h])
  exact grow_mul hm hm

theorem Curve.threshold (f : Curve G) {r : Hy ℤ} (n : 0 ≤ r) (m : G.Mod (hintToReal r)) (t : Hy ℝ) :
    ∃ j : Hy ℤ, ∀ i : Hy ℤ, -r ≤ i → i ≤ r → (t ≤ f (hintToReal i) ↔ j ≤ i) := by
  let I : Obj.{0} := ZSeg (-r) r
  have smI : G.Small I := zseg_small (by rw [hintToReal_neg]; exact mod_neg m) m
  have : HFinite I := ⟨smI.1⟩
  have : Nonempty I := ⟨zsegMk r (hint_neg_le_self n) le_rfl⟩
  let g : I → Hy ℤ := fun i => if t ≤ f (hintToReal (ZSeg.val i)) then ZSeg.val i else r + 1
  have hg_int : IsInternal (A := I) (B := fixed ℤ) g := by
    have hfr := f.internal ⟨I, small_testable smI⟩ _ (lp_unaryInternal' (fun z : ℤ => (z : ℝ)) (lp_zseg_val_internal' (-r) r))
    obtain ⟨q, hq⟩ := internal_real_le (internalConst I (B := fixed ℝ) t) hfr
    obtain ⟨u1, hu1⟩ := lp_zseg_val_internal' (-r) r
    obtain ⟨u2, hu2⟩ := internalConst I (B := fixed ℤ) (r + 1)
    obtain ⟨j0, α, hI⟩ := obj_single_tok I
    obtain ⟨r1, ps, hps⟩ := exists_pay ((tok_payload q).trans (arrTok hI (fixedTok Prop j0)))
    obtain ⟨r2, as, has⟩ := exists_pay ((tok_payload u1).trans (arrTok (atStage hI r1) (fixedTok ℤ r1.stage)))
    obtain ⟨r3, bs, hbs⟩ := exists_pay ((tok_payload u2).trans (arrTok (atStage (atStage hI r1) r2) (fixedTok ℤ r2.stage)))
    let hI' := atStage (atStage (atStage hI r1) r2) r3
    let arr : Arr I (fixed ℤ) := pack (arrTok hI' (fixedTok ℤ r3.stage))
      (fun k a => if ps (r2 (r3 k)) a then as (r3 k) a else bs k a)
    have harr_pay : payload arr = pay r3.stage (fun k a => if ps (r2 (r3 k)) a then as (r3 k) a else bs k a) := payPack _ _
    refine ⟨arr, funext fun i => ?_⟩
    obtain ⟨s, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have he_arr := fixedPay (evalPay (fixedTok ℤ s.stage) (payAt harr_pay s) his.symm)
    have he_p := fixedPay (evalPay (fixedTok Prop s.stage) (payAt (payAt (payAt hps.symm r2) r3) s) his.symm)
    have he_a := fixedPay (evalPay (fixedTok ℤ s.stage) (payAt (payAt has.symm r3) s) his.symm)
    have he_b := fixedPay (evalPay (fixedTok ℤ s.stage) (payAt hbs.symm s) his.symm)
    have htr : Truth (ieval q i) ↔ ∀ᶠ k in base s.stage, ps (r2 (r3 (s k))) (is k) := by
      rw [he_p]; unfold Truth
      have h1 : (germEquiv Prop (germ s.stage (fun k => ps (r2 (r3 (s k))) (is k)))).val = (gc Prop True).val ↔
          germ s.stage (fun k => ps (r2 (r3 (s k))) (is k)) = germ s.stage (fun _ => True) := by
        rw [show germ s.stage (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
        exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
          fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
      rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
    have hqi : Truth (ieval q i) ↔ t ≤ f (hintToReal (ZSeg.val i)) := hq i
    dsimp only [g]; rw [he_arr]
    by_cases hp : t ≤ f (hintToReal (ZSeg.val i))
    · rw [ite_eq_left hp, congrFun hu1 i, he_a]
      exact germ_eq.mpr ((htr.mp (hqi.mpr hp)).mono fun k hk => (ite_eq_left hk).symm)
    · rw [ite_eq_right hp, congrFun hu2 i, he_b]
      have hnot : ∀ᶠ k in base s.stage, ¬ ps (r2 (r3 (s k))) (is k) :=
        ((Ultrafilter.eventually_or (f := uf.map (trim s.stage))).mp
          (Eventually.of_forall fun k => Classical.em _)).resolve_left (mt htr.mpr (mt hqi.mp hp))
      exact germ_eq.mpr (hnot.mono fun k hk => (ite_eq_right hk).symm)
  obtain ⟨uR, huR⟩ := lp_unaryInternal' (fun z : ℤ => -(z : ℝ)) hg_int
  obtain ⟨a, ha⟩ := internal_max_attained uR
  have hmin (i : I) : g a ≤ g i := by
    have h1 : (ieval uR i : Hy ℝ) ≤ ieval uR a := ha i
    rw [← congrFun huR i, ← congrFun huR a] at h1
    have hneg (z : Hy ℤ) : hyMap (fun x : ℤ => -(x : ℝ)) z = -hintToReal z := by
      obtain ⟨j, fz, rfl⟩ := hy_single_germ z
      unfold hintToReal; change hyMap _ _ = hyMap Neg.neg (hyMap _ _)
      rw [hyMap_germ, hyMap_germ, hyMap_germ]
    rw [hneg, hneg, neg_le_neg_iff, hintToReal_le_iff] at h1; exact h1
  refine ⟨g a, fun i hlo hhi => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · refine (hmin (zsegMk i hlo hhi)).trans ?_
    dsimp only [g]; rw [zsegMk_val i hlo hhi, ite_eq_left hk]
  · dsimp only [g] at hk
    by_cases hta : t ≤ f (hintToReal (ZSeg.val a))
    · rw [ite_eq_left hta] at hk; exact hta.trans (f.mono (hintToReal_mono hk))
    · rw [ite_eq_right hta] at hk
      exfalso
      have hlt : i < r + 1 := by
        obtain ⟨j, fi, fr, rfl, rfl⟩ := hy_pair_germ i r
        have h' := (hyPred₂_iff (· ≤ ·)).mp hhi
        rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
        change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _)
        rw [hyMap₂_germ, hyPred₂_iff]; exact h'.mono fun _ h => by omega
      exact not_lt_of_ge hk hlt

theorem Ray.bend_cut {f : Curve G} {r : Hy ℤ} (nn : 0 ≤ r) {X : E.Ray} (x : X.ZBox r) {t : Hy ℝ} {j : Hy ℤ}
    (e : ∀ i : Hy ℤ, -r ≤ i → i ≤ r → (t ≤ f (hintToReal i) ↔ j ≤ i)) :
    (X.bend f).cut t = X.cut (hintToReal j) := by
  apply Cut.ext; intro w
  change (flagRescore (X w) f.run f.mono (fun hx => f.mod hx) f.internal).cut t = (X w).cut (hintToReal j)
  apply le_antisymm
  · apply (cut_flagRescore_le (X := X w) (f := f.run) (hf_mono := f.mono)
      (hf_mod := fun hx => f.mod hx) (hf_int := f.internal)).mpr
    intro a ht
    rcases lt_or_ge (hintToReal r) a with hhi | hhi
    · rw [(x w).within.high hhi]; exact bot_le
    · let za : Hy ℤ := hyMap (fun u : ℝ => ⌈u⌉) a
      have hza_eq : (X w).cut a = (X w).cut (hintToReal za) := ((x w).integral a).symm
      rcases lt_or_ge za (-r) with hlo | hlo
      · have hle_a : a ≤ hintToReal (-r) := (le_ceilR a).trans (hintToReal_mono hlo.le)
        have htr : t ≤ f (hintToReal (-r)) := ht.trans (f.mono hle_a)
        have hj : j ≤ -r := (e (-r) le_rfl (hint_neg_le_self nn)).mp htr
        rw [hza_eq, (x w).within.low (hintToReal_mono hlo.le), (x w).within.low (hintToReal_mono hj)]
      · have hza_hi : za ≤ r := ceilR_le_int hhi
        have htr : t ≤ f (hintToReal za) := ht.trans (f.mono (le_ceilR a))
        have hj : j ≤ za := (e za hlo hza_hi).mp htr
        rw [hza_eq]; exact (X w).antitone (hintToReal_mono hj)
  · rcases lt_or_ge r j with hhi | hhi
    · rw [(x w).within.high (lp_hintToReal_lt_iff'.mpr hhi)]; exact bot_le
    · rcases lt_or_ge j (-r) with hlo | hlo
      · rw [(x w).within.low (hintToReal_mono hlo.le)]
        have htr : t ≤ f (hintToReal (-r)) := (e (-r) le_rfl (hint_neg_le_self nn)).mpr hlo.le
        rw [← (x w).within.low (le_rfl : hintToReal (-r) ≤ hintToReal (-r))]
        exact le_cut_flagRescore (X := X w) (f := f.run) (hf_mono := f.mono)
          (hf_mod := fun hx => f.mod hx) (hf_int := f.internal) htr
      · have htr : t ≤ f (hintToReal j) := (e j hlo hhi).mpr le_rfl
        exact le_cut_flagRescore (X := X w) (f := f.run) (hf_mono := f.mono)
          (hf_mod := fun hx => f.mod hx) (hf_int := f.internal) htr

theorem Ray.bend_cuts {X : E.Ray} (x : X.Whole p) (f : Curve G) (t : Hy ℝ) :
    ∃ j : Hy ℤ, (X.bend f).cut t = X.cut (hintToReal j) := by
  obtain ⟨r, n, m, z⟩ := x
  obtain ⟨j, e⟩ := f.threshold n (mod_of_grow m (mod_mem p.property)) t
  exact ⟨j, Ray.bend_cut n z e⟩

theorem Ray.Whole.bend {X : E.Ray} (h : X.Whole p) {f : Curve G} (t : f.Tame p) (wf : f.Whole) :
    (X.bend f).Whole p := by
  obtain ⟨r, nn, gr, hx⟩ := h
  let b : Hy ℤ := max (hyMap (fun x : ℝ => ⌈x⌉) |f (hintToReal r)|) (hyMap (fun x : ℝ => ⌈x⌉) |f (-hintToReal r)|)
  have hb_nn : 0 ≤ b := by
    refine le_trans ?_ (le_max_left _ _)
    rw [← hintToReal_le_iff, hintToReal_zero]; exact (abs_nonneg _).trans (le_ceilR _)
  have hceil_gr {x : Hy ℝ} (hg : W1.Grow p.val x 1) : W1.Grow p.val (hintToReal (hyMap (fun u : ℝ => ⌈u⌉) |x|)) 1 := by
    have hle : hintToReal (hyMap (fun u : ℝ => ⌈u⌉) |x|) ≤ |x| + 1 := by
      obtain ⟨j, fx, rfl⟩ := hy_single_germ x
      have hab : |germ j fx| = germ j (fun k => |fx k|) := by
        change hyMap₂ max (germ j fx) (hyMap Neg.neg (germ j fx)) = _
        rw [hyMap_germ, hyMap₂_germ]; exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
      unfold hintToReal
      rw [hab, hyMap_germ, hyMap_germ, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
      change hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _)
      rw [hyMap₂_germ, hyPred₂_iff]
      exact Eventually.of_forall fun k => (Int.ceil_lt_add_one |fx k|).le
    have hnn' : (0 : Hy ℝ) ≤ hintToReal (hyMap (fun u : ℝ => ⌈u⌉) |x|) := (abs_nonneg x).trans (le_ceilR |x|)
    exact grow_of_abs_le (grow_add (grow_of_abs_le hg (by rw [abs_abs])) (grow_one p.val))
      (by rw [abs_of_nonneg hnn', abs_of_nonneg (add_nonneg (abs_nonneg x) (by norm_num))]; exact hle)
  have hb_gr : W1.Grow p.val (hintToReal b) 1 := by
    rcases le_total (hyMap (fun x : ℝ => ⌈x⌉) |f (hintToReal r)|) (hyMap (fun x : ℝ => ⌈x⌉) |f (-hintToReal r)|) with hle | hle
    · dsimp only [b]; rw [max_eq_right hle]; exact hceil_gr (t (grow_of_abs_le gr (by rw [abs_neg])))
    · dsimp only [b]; rw [max_eq_left hle]; exact hceil_gr (t gr)
  have hfr_le : |f (hintToReal r)| ≤ hintToReal b :=
    (le_ceilR _).trans (hintToReal_mono (le_max_left _ _))
  have hfnr_le : |f (-hintToReal r)| ≤ hintToReal b :=
    (le_ceilR _).trans (hintToReal_mono (le_max_right _ _))
  refine ⟨b, hb_nn, hb_gr, fun w => ⟨fun a => ?_, ⟨fun hlo => ?_, fun hhi => ?_⟩⟩⟩
  · obtain ⟨j1, hj1⟩ := f.threshold nn (mod_of_grow gr (mod_mem p.property)) (hintToReal (hyMap (fun u : ℝ => ⌈u⌉) a))
    have hiff : ∀ i : Hy ℤ, -r ≤ i → i ≤ r → (a ≤ f (hintToReal i) ↔ j1 ≤ i) := fun i h1 h2 => by
      rw [← hj1 i h1 h2]
      have hint_fi : hintToReal (hyMap (fun u : ℝ => ⌊u⌋) (f (hintToReal i))) = f (hintToReal i) := wf i
      rw [← hint_fi]
      constructor
      · intro ha; exact hintToReal_mono (ceilR_le_int ha)
      · intro hc; exact (le_ceilR a).trans hc
    have e1 := Ray.bend_cut nn hx hj1
    have e2 := Ray.bend_cut nn hx hiff
    exact congrArg (fun c : E.Cut => c w) (e1.trans e2.symm)
  · have htr : _ ≤ f (hintToReal (-r)) := hlo.trans (by
      rw [hintToReal_neg, hintToReal_neg]
      linarith only [neg_abs_le (f (-hintToReal r)), hfnr_le])
    apply top_unique
    rw [← (hx w).within.low (le_rfl : hintToReal (-r) ≤ hintToReal (-r))]
    exact le_cut_flagRescore (X := X w) (f := f.run) (hf_mono := f.mono)
      (hf_mod := fun hx => f.mod hx) (hf_int := f.internal) htr
  · apply bot_unique
    apply (cut_flagRescore_le (X := X w) (f := f.run) (hf_mono := f.mono)
      (hf_mod := fun hx => f.mod hx) (hf_int := f.internal)).mpr
    intro a ha
    have hgt : hintToReal r < a := by
      by_contra hle; push Not at hle
      have h1 : f a ≤ f (hintToReal r) := f.mono hle
      have h2 : f (hintToReal r) ≤ hintToReal b := (le_abs_self _).trans hfr_le
      linarith
    rw [(hx w).within.high hgt]

set_option maxHeartbeats 600000 in
theorem Ray.split_of_bits {X X' Z : E.Ray} (o : Ray.OppBits p X X') (s : Ray.SplitBits p Z X X')
    (x : X.Whole p) (x' : X'.Whole p) (z : Z.Whole p) :
    Ray.Splits p Z X X' := by
  obtain ⟨r, n, m, u, v⟩ := x.fits x'
  obtain ⟨a, n', m', b⟩ := z
  let R : Reel p := ⟨r, n, m⟩
  let Q : Reel p := ⟨a, n', m'⟩
  unfold Ray.Splits
  rw [Q.pair_zbox R b u, Q.pair_zbox R b v]
  have haX := Reel.pair_spin_approx Q R Z X
  have haX' := Reel.pair_spin_approx Q R Z X'
  let fX : Q.Edge → R.Edge → G.R := fun j i => (Z.bend (spinCurve G (Q.mark j))).pair (X.bend (spinCurve G (R.mark i)))
  let fX' : Q.Edge → R.Edge → G.R := fun j i => (Z.bend (spinCurve G (Q.mark j))).pair (X'.bend (spinCurve G (1 - R.mark i)))
  let fX0 : Q.Edge → R.Edge → G.R := fun j i => (Z.bend (spinCurve G (Q.mark j))).pair (X'.bend (spinCurve G (R.mark i)))
  have hrev (j : Q.Edge) :
      hsum (I := R.Edge) (fun i => fX0 j i) =
      hsum (I := R.Edge) (fun i => fX' j i) :=
    R.sum_back (f := fun k => (Z.bend (spinCurve G (Q.mark j))).pair (X'.bend (spinCurve G k)))
      (approx_slice_left (f := fX0) haX' j)
  have hrev_app : ∃ u0, Approx (I := ProdObj Q.Edge R.Edge) (fun q => fX' (left q) (right q)) u0 := by
    obtain ⟨u0, hu0⟩ := haX'
    obtain ⟨φ, hφ⟩ := zip_internal (in_left (I := Q.Edge) (J := R.Edge))
      (internalComp ⟨Reel.turnArr R.count, rfl⟩ (in_right (I := Q.Edge) (J := R.Edge)))
    obtain ⟨w, hw⟩ := internalComp ⟨u0, rfl⟩ ⟨φ, hφ⟩
    refine ⟨w, fun q => ?_⟩
    have hq0 : ieval w q = ieval u0 (zip (left q) (ieval (Reel.turnArr R.count) (right q))) := by
      rw [← congrFun hw q]
    have hq := hu0 (zip (left q) (ieval (Reel.turnArr R.count) (right q)))
    dsimp only [fX'] at hq ⊢; rw [hq0]
    rwa [left_zip, right_zip, R.mark_turn (right q)] at hq
  rw [congrArg (hsum (I := Q.Edge)) (funext hrev)]
  have hS1 : ∃ u, Approx (I := Q.Edge) (fun j => hsum (I := R.Edge) (fun i => fX j i)) u := by
    obtain ⟨u, hu⟩ := approx_hsum R.small haX
    refine ⟨u, fun j => ?_⟩
    have hj := hu j
    dsimp only at hj
    have heq : (fun i => (Z.bend (spinCurve G (Q.mark (left (zip j i))))).pair
        (X.bend (spinCurve G (R.mark (right (zip j i)))))) = (fun i => fX j i) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hj
  have hS2 : ∃ u, Approx (I := Q.Edge) (fun j => hsum (I := R.Edge) (fun i => fX' j i)) u := by
    obtain ⟨u, hu⟩ := approx_hsum R.small hrev_app
    refine ⟨u, fun j => ?_⟩
    have hj := hu j
    dsimp only at hj
    have heq : (fun i => fX' (left (zip j i)) (right (zip j i))) = (fun i => fX' j i) :=
      funext fun i => by rw [left_zip, right_zip]
    rwa [heq] at hj
  change W1.AlmostEq p.val
    (hsum (I := Q.Edge) (fun j => hsum (I := R.Edge) (fun i => fX j i)) +
     hsum (I := Q.Edge) (fun j => hsum (I := R.Edge) (fun i => fX' j i))).val 0
  rw [← hsum_add (f := fun j => hsum (I := R.Edge) (fun i => fX j i))
    (g := fun j => hsum (I := R.Edge) (fun i => fX' j i)) Q.small hS1 hS2]
  refine hsum_almostEq_zero Q.small Q.short (approx_add hS1 hS2) fun j => ?_
  have hs1 := approx_slice_left (f := fX) haX j
  have hs2 := approx_slice_left (f := fX') hrev_app j
  rw [← hsum_add (f := fX j) (g := fX' j) R.small hs1 hs2]
  refine hsum_almostEq_zero R.small R.short (approx_add hs1 hs2) fun i => ?_
  exact (Ray.spin_iff o (Q.mark j) (R.mark i)).mpr (s (Q.mark j) (R.mark i))

private theorem code_val_int_aux {V : C.Obj} {X : Flag V} (hx : X.integral)
    {F : Frame V} (x : F.Code X) {k : F.index} (hm : 0 < F.mass k) :
    ∃ z : Hy ℤ, x.val k = hintToReal z := by
  let z : Hy ℤ := hyMap (fun a : ℝ => ⌊a⌋) (x.val k)
  refine ⟨z, ?_⟩
  have hle : hintToReal z ≤ x.val k := by
    obtain ⟨j, fx, hfx⟩ := hy_single_germ (x.val k)
    dsimp only [z]; unfold hintToReal; rw [← hfx]
    change hyPred₂ (· ≤ ·) (hyMap (fun a : ℤ => (a : ℝ)) (hyMap (fun r : ℝ => ⌊r⌋) _)) _
    rw [hyMap_germ, hyMap_germ, hyPred₂_iff]
    exact Eventually.of_forall fun _ => Int.floor_le _
  by_contra hne
  have hlt : hintToReal z < x.val k := lt_of_le_of_ne hle (Ne.symm hne)
  have hlt_c : x.val k < ceilR (x.val k) := by
    obtain ⟨j, fx, hfx⟩ := hy_single_germ (x.val k)
    dsimp only [z] at hlt; unfold hintToReal at hlt; unfold ceilR hintToReal
    rw [← hfx] at hlt ⊢
    change hyPred₂ (· < ·) (hyMap (fun a : ℤ => (a : ℝ)) (hyMap (fun r : ℝ => ⌊r⌋) _)) _ at hlt
    change hyPred₂ (· < ·) _ (hyMap (fun a : ℤ => (a : ℝ)) (hyMap (fun r : ℝ => ⌈r⌉) _))
    rw [hyMap_germ, hyMap_germ] at hlt ⊢
    exact (hyPred₂_iff (· < ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt).mono fun s hk => by
      have h1 : ⌊fx s⌋ < ⌈fx s⌉ := by
        have : (⌊fx s⌋ : ℝ) < (⌈fx s⌉ : ℝ) := hk.trans_le (Int.le_ceil _); exact_mod_cast this
      have h2 : (⌊fx s⌋ : ℝ) + 1 ≤ (⌈fx s⌉ : ℝ) := by
        have h2z : ⌊fx s⌋ + 1 ≤ ⌈fx s⌉ := Int.add_one_le_iff.mpr h1; exact_mod_cast h2z
      linarith [Int.lt_floor_add_one (fx s)])
  have hhi : X.cut (ceilR (x.val k)) ≤ F.high k := x.high hlt_c
  unfold ceilR at hhi; rw [hx (x.val k)] at hhi
  have hm0 : F.mass k = 0 := F.cross_zero ((x.low k).trans hhi)
  linarith

theorem Ray.le_high_of_near {X Y : E.Ray} (hx : X.Integral) (hy : Y.Integral)
    (e : Ray.Near p X Y) (i : Hy ℤ) : X.high p i ≤ Y.high p i := by
  have hq : (X.cut (hintToReal i)).leak (Y.cut (hintToReal i)) ≤ X.d2 Y := by
    unfold Cut.leak Ray.d2
    refine E.mean_mono (E.cut_leak_approx (X.cut (hintToReal i)) (Y.cut (hintToReal i)))
      (E.ray_d2_approx X Y) fun w => ?_
    obtain ⟨F, x, y, _⟩ := flagFrame (X w) (Y w)
    change subLeak ((X w).cut (hintToReal i)) ((Y w).cut (hintToReal i)) ≤ _
    rw [subLeak_eq, ((x.marks (hintToReal i)).sup (y.marks (hintToReal i))).dim,
      (y.marks (hintToReal i)).dim, flag_d_sq_pair, flag_d_sq_code x y]
    have hps := approx_ite (internal_or_pred
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal i)) x.internal)
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal i)) y.internal))
      (frame_mass_approx F) (approx_const F.index 0)
    have hpy := approx_ite (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal i)) y.internal)
      (frame_mass_approx F) (approx_const F.index 0)
    rw [← hsum_sub F.small hps hpy]
    have hsq_app : ∃ u, Approx (I := F.index) (fun k => (x.res k - y.res k) ^ 2 * F.mass k) u := by
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx x x) (frame_code_pair_approx y y))
        (approx_mul 2 (frame_code_pair_approx x y))
      refine ⟨u, fun k => ?_⟩
      have heq : (x.res k - y.res k) ^ 2 * F.mass k =
          x.res k * x.res k * F.mass k + y.res k * y.res k * F.mass k -
          2 * (x.res k * y.res k * F.mass k) := by ring
      dsimp only; rw [heq]; exact hu k
    refine hsum_le F.small (approx_sub hps hpy) hsq_app fun k => ?_
    by_cases h1 : hintToReal i ≤ x.val k <;> by_cases h2 : hintToReal i ≤ y.val k
    · simp only [h1, h2, or_self, ite_true, sub_self]; exact mul_nonneg (sq_nonneg _) (F.mass_nonneg k)
    · simp only [h1, h2, true_or, ite_true, ite_false, sub_zero]
      rcases (F.mass_nonneg k).eq_or_lt with hm0 | hmpos
      · rw [← hm0, mul_zero]
      · obtain ⟨zx, hzx⟩ := code_val_int_aux (hx w) x hmpos
        obtain ⟨zy, hzy⟩ := code_val_int_aux (hy w) y hmpos
        rw [hzx] at h1; rw [hzy] at h2
        rw [hintToReal_le_iff] at h1 h2; push Not at h2
        have hge1 : (1 : Hy ℝ) ≤ hintToReal zx - hintToReal zy := by
          rw [← hintToReal_sub, ← hintToReal_one, hintToReal_le_iff]
          obtain ⟨j, fa, fb, fc, rfl, rfl, rfl⟩ := hy_triple_germ i zx zy
          have ha' := (hyPred₂_iff (· ≤ ·)).mp h1
          have hb' := (hyPred₂_iff (· < ·)).mp h2
          rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
          change hyPred₂ (· ≤ ·) _ (hyMap₂ (· - ·) _ _)
          rw [hyMap₂_germ, hyPred₂_iff]
          filter_upwards [ha', hb'] with _ p1 p2
          omega
        have hres1 : (1 : G.R) ≤ x.res k - y.res k := by
          have h3 := res_mono (mod_one G) (mod_sub (x.mod k) (y.mod k)) (show (1 : Hy ℝ) ≤ x.val k - y.val k by rw [hzx, hzy]; exact hge1)
          rw [res_one, res_sub_of_mod (x.mod k) (y.mod k)] at h3; exact h3
        have hsq1 : (1 : G.R) ≤ (x.res k - y.res k) ^ 2 := by nlinarith only [hres1]
        nlinarith only [hsq1, F.mass_nonneg k]
    · simp only [h1, h2, or_true, ite_true, sub_self]; exact mul_nonneg (sq_nonneg _) (F.mass_nonneg k)
    · simp only [h1, h2, or_self, ite_false, sub_self]; exact mul_nonneg (sq_nonneg _) (F.mass_nonneg k)
  rw [Ray.high, Ray.high, wall_le]
  exact much_of_le (Cut.leak_nonneg _ _) hq e

theorem Ray.Near.high {X Y : E.Ray} (e : Ray.Near p X Y) (hx : X.Integral) (hy : Y.Integral) (i : Hy ℤ) :
    X.high p i = Y.high p i :=
  le_antisymm (Ray.le_high_of_near hx hy e i) (Ray.le_high_of_near hy hx e.symm i)

theorem Ray.horn {X Y Z : E.Ray} (e : Ray.Near p (X + Y) Z)
    (x : X.Whole p) (y : Y.Whole p) (z : Z.Whole p) : Ray.Horn p X Y Z := by
  intro i j
  rw [← Ray.Near.high e (x.add y).integral z.integral, Ray.high, Ray.high, Ray.high, ← wall_inf]
  refine wall_mono p (fun w => ?_)
  exact (flagAdd_adds (X w) (Y w) (hintToReal (i + j)) _).mp le_rfl (hintToReal i) (hintToReal j) (by rw [hintToReal_add])

theorem Ray.Horn.high {X Y Z : E.Ray} (h : Ray.Horn p X Y Z) (x : X.Whole p) (t : Hy ℤ) :
    (X + Y).high p t ≤ Z.high p t := by
  obtain ⟨r, nnr, hgr, hx⟩ := x
  have mr : G.Mod (hintToReal r) := mod_of_grow hgr (mod_mem p.property)
  let I : Obj.{0} := ZSeg (-r) r
  have smI : G.Small I := zseg_small (by rw [hintToReal_neg]; exact mod_neg mr) mr
  have hcI : W1.Grow p.val (res G (hnatToReal (hcard I))).val 1 := by
    dsimp only [I]; rw [zseg_card_eq (hint_neg_le_self nnr), hintToReal_neg,
      show hintToReal r - -hintToReal r + 1 = 2 * hintToReal r + 1 by ring]
    exact grow_of_mod_grow (mod_add (mod_mul (mod_two G) mr) (mod_one G)) (grow_add (grow_mul_nat 2 hgr) (grow_one p.val))
  let fLk : I → E.Ω → G.R := fun i w =>
    subLeak ((X w).cut (hintToReal (ZSeg.val i)) ⊓ (Y w).cut (hintToReal (t - ZSeg.val i))) ((Z w).cut (hintToReal t))
  have hpair : ∃ u, Approx (I := ProdObj I E.Ω) (fun q => fLk (left q) (right q)) u := by
    let P : Probe := ⟨ProdObj I E.Ω, testable_prod (small_testable smI) E.test⟩
    obtain ⟨uR, huR⟩ := in_right (I := I) (J := E.Ω)
    have hW : Plot (I := P) (fun q => (E.V (ieval uR q)).wire) := E.legal_wire P uR
    have ht1 : IsInternal (A := P.obj) (B := fixed ℝ) (fun q => hintToReal (ZSeg.val (left q))) :=
      lp_unaryInternal' (fun z : ℤ => (z : ℝ)) (internalComp (lp_zseg_val_internal' (-r) r) in_left)
    have ht2 : IsInternal (A := P.obj) (B := fixed ℝ) (fun q => hintToReal (t - ZSeg.val (left q))) :=
      lp_unaryInternal' (fun z : ℤ => (z : ℝ))
        (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℤ => a - b) (internalConst P.obj (B := fixed ℤ) t)
          (internalComp (lp_zseg_val_internal' (-r) r) in_left))
    have hA : C.zoneSpace.plot (I := P) (fun q => Law.code ((X (ieval uR q)).cut (hintToReal (ZSeg.val (left q)))).zone) := by
      have h1 := (X.legal P uR).1 P (iid P.obj) _ ht1
      convert h1 using 1; funext q
      have hi : ieval (iid P.obj) q = q := idEval P.obj q
      have hcongr : ∀ a b : P.obj, a = b →
          Law.code ((X (ieval uR a)).cut (hintToReal (ZSeg.val (left q)))).zone =
          Law.code ((X (ieval uR b)).cut (hintToReal (ZSeg.val (left q)))).zone := fun a b h => by subst h; rfl
      exact (hcongr _ _ hi).symm
    have hB : C.zoneSpace.plot (I := P) (fun q => Law.code ((Y (ieval uR q)).cut (hintToReal (t - ZSeg.val (left q)))).zone) := by
      have h1 := (Y.legal P uR).1 P (iid P.obj) _ ht2
      convert h1 using 1; funext q
      have hi : ieval (iid P.obj) q = q := idEval P.obj q
      have hcongr : ∀ a b : P.obj, a = b →
          Law.code ((Y (ieval uR a)).cut (hintToReal (t - ZSeg.val (left q)))).zone =
          Law.code ((Y (ieval uR b)).cut (hintToReal (t - ZSeg.val (left q)))).zone := fun a b h => by subst h; rfl
      exact (hcongr _ _ hi).symm
    have hC : C.zoneSpace.plot (I := P) (fun q => Law.code ((Z (ieval uR q)).cut (hintToReal t)).zone) := by
      have h1 := (Z.legal P uR).1 P (iid P.obj) (fun _ => hintToReal t) (internalConst P.obj (B := fixed ℝ) (hintToReal t))
      convert h1 using 1; funext q
      have hi : ieval (iid P.obj) q = q := idEval P.obj q
      have hcongr : ∀ a b : P.obj, a = b →
          Law.code ((Z (ieval uR a)).cut (hintToReal t)).zone =
          Law.code ((Z (ieval uR b)).cut (hintToReal t)).zone := fun a b h => by subst h; rfl
      exact (hcongr _ _ hi).symm
    have hprod := EnginePlot.Coherent.legal_prod hW hW
    have hfst := EnginePlot.Coherent.legal_fst hW hW
    have hsnd := EnginePlot.Coherent.legal_snd hW hW
    have hsub := EnginePlot.Coherent.legal_hsub hprod hW hfst hsnd
    have hadd := EnginePlot.Coherent.legal_hadd hprod hW hfst hsnd
    have hInf : C.zoneSpace.plot (I := P) (fun q => Law.code (((X (ieval uR q)).cut (hintToReal (ZSeg.val (left q))) ⊓
        (Y (ieval uR q)).cut (hintToReal (t - ZSeg.val (left q)))).zone)) :=
      C.legal_imageZone _ _ _ _ hprod hW (C.legal_cutZone _ _ _ _ hprod hW (C.legal_prodZone _ _ _ _ hW hW hA hB) hsub) hfst
    have hSup : C.zoneSpace.plot (I := P) (fun q => Law.code ((((X (ieval uR q)).cut (hintToReal (ZSeg.val (left q))) ⊓
        (Y (ieval uR q)).cut (hintToReal (t - ZSeg.val (left q)))) ⊔ (Z (ieval uR q)).cut (hintToReal t)).zone)) :=
      C.legal_imageZone _ _ _ _ hprod hW (C.legal_prodZone _ _ _ _ hW hW hInf hC) hadd
    obtain ⟨u, hu⟩ := approx_sub (C.legal_length (P := P) _ _ hW hSup) (C.legal_length (P := P) _ _ hW hC)
    refine ⟨u, fun q => ?_⟩
    have hq : right q = ieval uR q := congrFun huR q
    have hrew : fLk (left q) (right q) =
        C.length ((((X (ieval uR q)).cut (hintToReal (ZSeg.val (left q))) ⊓
          (Y (ieval uR q)).cut (hintToReal (t - ZSeg.val (left q)))) ⊔ (Z (ieval uR q)).cut (hintToReal t)).zone) -
        C.length ((Z (ieval uR q)).cut (hintToReal t)).zone := by
      dsimp only [fLk]
      have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
          subLeak ((X w1).cut (hintToReal (ZSeg.val (left q))) ⊓ (Y w1).cut (hintToReal (t - ZSeg.val (left q)))) ((Z w1).cut (hintToReal t)) =
          C.length ((((X w2).cut (hintToReal (ZSeg.val (left q))) ⊓
            (Y w2).cut (hintToReal (t - ZSeg.val (left q)))) ⊔ (Z w2).cut (hintToReal t)).zone) -
          C.length ((Z w2).cut (hintToReal t)).zone := fun w1 w2 h => by
        subst h; rw [subLeak_eq]; unfold Sub.dim; ring
      exact hcongr _ _ hq
    dsimp only; rw [hrew]; exact hu q
  have hle : ((X + Y).cut (hintToReal t)).leak (Z.cut (hintToReal t)) ≤
      hsum (I := I) (fun i => (X.cut (hintToReal (ZSeg.val i)) ⊓ Y.cut (hintToReal (t - ZSeg.val i))).leak (Z.cut (hintToReal t))) := by
    unfold Cut.leak
    change E.mean _ ≤ hsum (I := I) (fun i => E.mean (fun w => fLk i w))
    rw [lp_mean_hsum_eq' (f := fLk) smI hpair]
    refine E.mean_mono (E.cut_leak_approx ((X + Y).cut (hintToReal t)) (Z.cut (hintToReal t)))
      (approx_hsum_right (f := fLk) smI hpair) fun w => ?_
    change subLeak ((flagAdd (X w) (Y w)).cut (hintToReal t)) ((Z w).cut (hintToReal t)) ≤ _
    rw [flagAdd_cut_zOn (hx w) (hint_neg_le_self nnr) (by rw [hintToReal_neg]; exact mod_neg mr) mr (Y w) t]
    exact subJoin_leak smI _ ((Z w).cut (hintToReal t))
  rw [Ray.high, Ray.high, wall_le]
  have hzero : W1.AlmostEq p.val (hsum (I := I) (fun i =>
      (X.cut (hintToReal (ZSeg.val i)) ⊓ Y.cut (hintToReal (t - ZSeg.val i))).leak (Z.cut (hintToReal t)))).val 0 :=
    hsum_almostEq_zero smI hcI (approx_div E.mass (approx_ravg_of_pair (f := fLk) hpair)) fun i => by
      have ha := h (ZSeg.val i) (t - ZSeg.val i)
      rw [add_sub_cancel, Ray.high, Ray.high, Ray.high, ← wall_inf, wall_le] at ha
      change W1.Much p.val (_ - 0) 1; rwa [sub_zero]
  change W1.Much p.val (_ - 0) 1 at hzero; rw [sub_zero] at hzero
  exact much_of_le (Cut.leak_nonneg _ _) hle hzero

theorem Bay.Wave.eq {F : Bay E p} {X X' Y Y' : E.Ray} (x : F.Wave X X') (y : F.Wave Y Y')
    (a : ∀ i, X.high p i ≤ Y.high p i) (b : ∀ i, X'.high p i ≤ Y'.high p i) : Ray.Near p X Y := by
  apply Ray.near_of_high x.fst y.fst; intro i
  apply wall_eq_of_dim (a i)
  have hc1 := wall_compl_dim (x.compl i)
  have hc2 := wall_compl_dim (y.compl i)
  have hle := wall_dim_le (b (1 - i))
  change W1.Much p.val ((X.cut (hintToReal i)).dim.val + (X'.cut (hintToReal (1 - i))).dim.val - 1) 1 at hc1
  change W1.Much p.val ((Y.cut (hintToReal i)).dim.val + (Y'.cut (hintToReal (1 - i))).dim.val - 1) 1 at hc2
  have heq : (Y.cut (hintToReal i)).dim.val - (X.cut (hintToReal i)).dim.val =
      ((Y.cut (hintToReal i)).dim.val + (Y'.cut (hintToReal (1 - i))).dim.val - 1) -
      ((X.cut (hintToReal i)).dim.val + (X'.cut (hintToReal (1 - i))).dim.val - 1) +
      ((X'.cut (hintToReal (1 - i))).dim.val - (Y'.cut (hintToReal (1 - i))).dim.val) := by ring
  change W1.Much p.val (max ((Y.cut (hintToReal i)).dim.val - (X.cut (hintToReal i)).dim.val) 0) 1
  change W1.Much p.val (max ((X'.cut (hintToReal (1 - i))).dim.val - (Y'.cut (hintToReal (1 - i))).dim.val) 0) 1 at hle
  have h1 : W1.AlmostLE p.val ((Y.cut (hintToReal i)).dim.val - (X.cut (hintToReal i)).dim.val) 0 := by
    rw [heq]
    have hm1 : W1.AlmostLE p.val (((Y.cut (hintToReal i)).dim.val + (Y'.cut (hintToReal (1 - i))).dim.val - 1) -
        ((X.cut (hintToReal i)).dim.val + (X'.cut (hintToReal (1 - i))).dim.val - 1)) 0 := by
      apply almostLE_of_almostEq
      change W1.Much p.val (_ - 0) 1; rw [sub_zero, sub_eq_add_neg]; exact much_add hc2 (much_neg hc1)
    have hm2 : W1.AlmostLE p.val ((X'.cut (hintToReal (1 - i))).dim.val - (Y'.cut (hintToReal (1 - i))).dim.val) 0 := by
      change W1.Much p.val (max (_ - 0) 0) 1; rwa [sub_zero]
    simpa only [add_zero] using almostLE_add hm1 hm2
  change W1.Much p.val (max (_ - 0) 0) 1 at h1; rwa [sub_zero] at h1

theorem Bay.Wave.add_iff {F : Bay E p} {X X' Y Y' Z Z' : E.Ray}
    (x : F.Wave X X') (y : F.Wave Y Y') (z : F.Wave Z Z') :
    Ray.Near p (X + Y) Z ↔ Ray.Horn p X Y Z ∧ Ray.Horn p X' Y' Z' :=
  ⟨fun e => ⟨Ray.horn e x.fst y.fst z.fst, Ray.horn ((x.add y).beam.dual z.beam e) x.snd y.snd z.snd⟩,
   fun h => (x.add y).eq z (h.1.high x.fst) (h.2.high x.snd)⟩

theorem Bay.Wave.bend {F : Bay E p} {f : Curve G} {X X' : E.Ray}
    (x : F.Wave X X') (t : f.Tame p) (w : f.Whole) :
    F.Wave (X.bend f) (X'.bend f.flip) :=
  ⟨x.beam.bendZ t x.fst x.snd, x.fst.bend t w, x.snd.bend t.flip w.flip⟩

theorem Bay.Wave.energy {X X' : E.Ray} {F : Bay E p} (x : F.Wave X X')
    (f : Curve G) (t : f.Tame p) :
    W1.AlmostEq p.val (X.bend f).energy.val ((X.bend f.sun).tr + (X'.bend f.flip.sun).tr).val := by
  have e := ((x.beam.symm.bendZ t.flip.sun x.snd x.fst).opp.cancel).tr
  rw [Ray.tr_add, Ray.tr_zero] at e
  have h0 : (0 : G.R).val = 0 := rfl
  rw [h0] at e
  have hk : (X.bend f).energy = (X.bend f.sun).tr - (X.bend f.flip.sun.flip).tr := by
    unfold Ray.energy Ray.pair Ray.tr
    rw [← E.mean_sub (E.ray_tr_approx (X.bend f.sun)) (E.ray_tr_approx (X.bend f.flip.sun.flip))]
    congr 1; funext w
    obtain ⟨Fr, a, _, _⟩ := flagFrame (X w) (X w)
    let af : Fr.Code ((X.bend f) w) := a.combine a (fun u _ => f u)
      ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
    let asun : Fr.Code ((X.bend f.sun) w) := a.combine a (fun u _ => f.sun u)
      ⟨fun hk _ => f.sun.mono hk, fun hk _ => f.sun.mod hk, fun P u _ hu _ => f.sun.internal P u hu⟩
    let aneg : Fr.Code ((X.bend f.flip.sun.flip) w) := a.combine a (fun u _ => f.flip.sun.flip u)
      ⟨fun hk _ => f.flip.sun.flip.mono hk, fun hk _ => f.flip.sun.flip.mod hk,
       fun P u _ hu _ => f.flip.sun.flip.internal P u hu⟩
    rw [af.pair af, flagTr_code asun, flagTr_code aneg]
    change _ = hsum (I := Fr.index) (fun i => res G (asun.val i) * Fr.mass i) -
      hsum (I := Fr.index) (fun i => res G (aneg.val i) * Fr.mass i)
    rw [← hsum_sub Fr.small (frame_res_mul_mass_approx Fr asun.val asun.internal asun.mod)
        (frame_res_mul_mass_approx Fr aneg.val aneg.internal aneg.mod)]
    refine congrArg (hsum (I := Fr.index)) (funext fun k => ?_)
    change (res G (f (a.val k)) * res G (f (a.val k))) * Fr.mass k =
      res G (max (f (a.val k)) 0 ^ 2) * Fr.mass k - res G (-(max (-f (-(-(a.val k)))) 0 ^ 2)) * Fr.mass k
    rw [neg_neg]
    have mf := f.mod (a.mod k)
    have hmax1 := mod_pow2 (lp_mod_max' mf (mod_zero G))
    have hmax2 := mod_pow2 (lp_mod_max' (mod_neg mf) (mod_zero G))
    rw [res_neg_of_mod hmax2, neg_mul, sub_neg_eq_add, ← add_mul, ← res_add_of_mod hmax1 hmax2,
      ← res_mul_of_mod mf mf]
    congr 2
    rcases le_total (f (a.val k)) 0 with hle | hle
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]; ring
  rw [hk]
  change W1.Much p.val (((X'.bend f.flip.sun).tr + (X.bend f.flip.sun.flip).tr).val - 0) 1 at e
  rw [sub_zero] at e
  change W1.Much p.val (((X.bend f.sun).tr - (X.bend f.flip.sun.flip).tr).val -
    ((X.bend f.sun).tr + (X'.bend f.flip.sun).tr).val) 1
  have hrew : ((X.bend f.sun).tr - (X.bend f.flip.sun.flip).tr).val -
      ((X.bend f.sun).tr + (X'.bend f.flip.sun).tr).val =
      -((X'.bend f.flip.sun).tr + (X.bend f.flip.sun.flip).tr).val := by
    change ((X.bend f.sun).tr.val - (X.bend f.flip.sun.flip).tr.val) -
      ((X.bend f.sun).tr.val + (X'.bend f.flip.sun).tr.val) =
      -((X'.bend f.flip.sun).tr.val + (X.bend f.flip.sun.flip).tr.val); ring
  rw [hrew]; exact much_neg e

end WaveAndCurve
end LabCore.Lab

/-! ## 4. `LabCablesAndDp.Cable` Combinators (`Wire`, `Twin`, `bay`, `one`, `cost`, `energy`) -/

namespace LabCablesAndDp
open LabProject

section CableCombinators
variable {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} {C' : HXSysGlobal H μ}
variable [EngineHxLaws C] [EngineHxLaws C'] {E : Lab C} {D : Lab C'}
variable {p : G.R} {q : H.R} {L : Hy ℝ}

private theorem lp_unaryInternal'' {I : Obj.{0}} {α β : Type} (f : α → β) {g : I → Hy α}
    (hg : IsInternal (A := I) (B := fixed α) g) :
    IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ => f x) hg hg
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fi, hfi⟩ := hy_single_germ (g i)
  rw [← hfi, hyMap₂_germ, hyMap_germ]

private theorem lp_mod_max'' {S : Scale} {a b : Hy ℝ} (ha : S.Mod a) (hb : S.Mod b) : S.Mod (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem lp_tiny_mul_approx'' {S : Scale} {a a' b b' : Hy ℝ}
    (ha : S.Tiny (a - a')) (hb : S.Tiny (b - b')) (ma' : S.Mod a') (mb' : S.Mod b') :
    S.Tiny (a * b - a' * b') := by
  have ma : S.Mod a := by
    have h := mod_add (mod_of_tiny ha) ma'; rwa [sub_add_cancel] at h
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact tiny_add (by rw [mul_comm]; exact tiny_mul_mod hb ma) (tiny_mul_mod ha mb')

private theorem lp_hintToReal_mul'' (a b : Hy ℤ) : hintToReal (a * b) = hintToReal a * hintToReal b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  unfold hintToReal
  change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· * ·) _ _) = hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _)
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.cast_mul _ _)

private theorem lp_grow_of_grow'' {p0 q0 x : Hy ℝ} (h : W1.Grow p0 q0 1) (hx : W1.Grow q0 x 1) :
    W1.Grow p0 x 1 := by
  obtain ⟨m, hm⟩ := h; obtain ⟨n, hn⟩ := hx
  rw [abs_one, mul_one] at hm hn
  refine ⟨m * n + n, ?_⟩
  rw [abs_one, mul_one]
  have hbase : max 2 |q0| ≤ max 2 |p0| ^ (m + 1) := by
    apply max_le
    · calc (2 : Hy ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ max 2 |p0| ^ 1 := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 1
        _ ≤ max 2 |p0| ^ (m + 1) := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (Nat.succ_le_succ (Nat.zero_le m))
    · exact hm.trans (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (Nat.le_succ m))
  calc |x| ≤ max 2 |q0| ^ n := hn
    _ ≤ (max 2 |p0| ^ (m + 1)) ^ n := pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hbase n
    _ = max 2 |p0| ^ ((m + 1) * n) := (pow_mul _ _ _).symm
    _ = max 2 |p0| ^ (m * n + n) := by ring_nf

private theorem lp_almostLE_mul_nonneg'' {p0 L0 a b : Hy ℝ} (hLnn : 0 ≤ L0) (hL : W1.Grow p0 L0 1)
    (h : W1.AlmostLE p0 a b) : W1.AlmostLE p0 (L0 * a) (L0 * b) := by
  change W1.Much p0 (max (a - b) 0) 1 at h
  change W1.Much p0 (max (L0 * a - L0 * b) 0) 1
  have hm : max (L0 * a - L0 * b) 0 = L0 * max (a - b) 0 := by
    rw [← mul_sub]
    rcases le_total (a - b) 0 with h1 | h1
    · rw [max_eq_right h1, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hLnn h1)]
    · rw [max_eq_left h1, max_eq_left (mul_nonneg hLnn h1)]
  rw [hm, mul_comm]; exact much_mul_grow h hL

set_option maxHeartbeats 600000 in
/-- Cross-scale `AlmostLE` on `hsum` over a small index `I` whose card is tame at `p`. -/
theorem hsum_almostLE_cross {I : Obj.{0}} (smG : G.Small I) (smH : H.Small I)
    (hc : W1.Grow p.val (hnatToReal (hcard I)) 1)
    {f : I → G.R} {g : I → H.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v)
    (hal : W1.Grow q.val p.val 1 ∧ W1.Grow p.val q.val 1)
    (hLnn : 0 ≤ L) (hLgr : W1.Grow p.val L 1)
    (hfb : W1.Grow p.val (hsum (I := I) f).val 1)
    (hgb : ∀ i : I, W1.Grow p.val (g i).val 1)
    (hpt : ∀ i : I, W1.AlmostLE p.val (g i).val (L * (f i).val)) :
    W1.AlmostLE p.val (hsum (I := I) g).val (L * (hsum (I := I) f).val) := by
  by_cases hne : Nonempty I
  · have : HFinite I := ⟨smG.1⟩
    obtain ⟨uf, huf⟩ := hf; obtain ⟨ug, hug⟩ := hg
    have hsf : hsum (I := I) f = res G (hnatToReal (hcard I)) * ErXtrClean.ravg f := by
      rw [Approx.hsum_eq smG huf, approx_ravg_eq huf, sumInternal_eq_card_mul_mean uf,
        res_mul_of_mod smG.2 huf.mean_mod]
    have hsg : hsum (I := I) g = res H (hnatToReal (hcard I)) * ErXtrClean.ravg g := by
      rw [Approx.hsum_eq smH hug, approx_ravg_eq hug, sumInternal_eq_card_mul_mean ug,
        res_mul_of_mod smH.2 hug.mean_mod]
    have havg := ravg_almostLE_cross (p := p) (q := q) ⟨uf, huf⟩ ⟨ug, hug⟩ hal hLnn hLgr hpt
    have hmul := lp_almostLE_mul_nonneg'' (hnatToReal_nonneg (hcard I)) hc havg
    have hcg_err : W1.Much p.val ((res G (hnatToReal (hcard I))).val - hnatToReal (hcard I)) 1 :=
      much_of_abs_le (much_change (mod_mem p.property) (res_approx smG.2)) (by rw [abs_sub_comm])
    have hch_err : W1.Much p.val ((res H (hnatToReal (hcard I))).val - hnatToReal (hcard I)) 1 :=
      much_change hal.1 (much_of_abs_le (much_change (mod_mem q.property) (res_approx smH.2)) (by rw [abs_sub_comm]))
    have hrf_gr : W1.Grow p.val (ErXtrClean.ravg f).val 1 := by
      have hcard_ge1 : (1 : Hy ℝ) ≤ hnatToReal (hcard I) := by
        have hpos : (0 : Hy ℕ) < hcard I := by
          obtain ⟨i0⟩ := hne
          obtain ⟨j0, α, hI⟩ := obj_single_tok I
          obtain ⟨r, xs, _⟩ := exists_pay ((tok_payload i0).trans hI)
          have hfin := (finiteAt (atStage hI r)).mp smG.1
          rw [cardAt (atStage hI r), show (0 : Hy ℕ) = germ r.stage (fun _ => (0 : ℕ)) from (germ_const _ _).symm]
          refine (hyPred₂_iff (· < ·)).mpr (hfin.mono fun k hfk => ?_)
          let _ : Fintype (α (r k)) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨xs k⟩
        obtain ⟨j, fc, hfc⟩ := hy_single_germ (hcard I)
        rw [← hfc, show (0 : Hy ℕ) = germ j (fun _ => (0 : ℕ)) from (germ_const _ _).symm] at hpos
        rw [← hfc, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
        unfold hnatToReal; rw [hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hpos).mono fun _ h => by exact_mod_cast h)
      have hres_ge : (1 : G.R) ≤ res G (hnatToReal (hcard I)) := by
        simpa only [res_one] using res_mono (mod_one G) smG.2 hcard_ge1
      have hle : |(ErXtrClean.ravg f).val| ≤ |(hsum (I := I) f).val| := by
        rw [hsf]; change |(ErXtrClean.ravg f).val| ≤ |(res G (hnatToReal (hcard I))).val * (ErXtrClean.ravg f).val|
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) (show (1 : Hy ℝ) ≤ (res G (hnatToReal (hcard I))).val from hres_ge))]
        nlinarith [abs_nonneg (ErXtrClean.ravg f).val, show (1 : Hy ℝ) ≤ (res G (hnatToReal (hcard I))).val from hres_ge]
      exact grow_of_abs_le hfb hle
    have hrg_gr : W1.Grow p.val (ErXtrClean.ravg g).val 1 := by
      obtain ⟨ug_abs, hug_abs⟩ := lp_unaryInternal'' (fun x : ℝ => |x|) ⟨ug, rfl⟩
      obtain ⟨i0, hi0⟩ := internal_max_attained ug_abs
      have habs_hy (x : Hy ℝ) : hyMap abs x = |x| := by
        obtain ⟨j, fx, rfl⟩ := hy_single_germ x
        change hyMap abs (germ j fx) = hyMap₂ max (germ j fx) (hyMap Neg.neg (germ j fx))
        rw [hyMap_germ, hyMap_germ, hyMap₂_germ]; exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
      obtain ⟨i_lo, i_hi, hlo, hhi⟩ := meanInternal_bounds ug
      have hbd1 : |meanInternal ug| ≤ |ieval ug i0| := by
        have h1 : |ieval ug i_lo| ≤ |ieval ug i0| := by
          have := hi0 i_lo; rw [← congrFun hug_abs i_lo, ← congrFun hug_abs i0, habs_hy, habs_hy] at this; exact this
        have h2 : |ieval ug i_hi| ≤ |ieval ug i0| := by
          have := hi0 i_hi; rw [← congrFun hug_abs i_hi, ← congrFun hug_abs i0, habs_hy, habs_hy] at this; exact this
        exact abs_le.mpr ⟨by linarith [neg_abs_le (ieval ug i_lo)], by linarith [le_abs_self (ieval ug i_hi)]⟩
      have htiny_0 : W1.Much p.val (ieval ug i0 - (g i0).val) 1 :=
        much_change hal.1 (much_change (mod_mem q.property) (hug i0))
      have htiny_m : W1.Much p.val (meanInternal ug - (ErXtrClean.ravg g).val) 1 := by
        rw [approx_ravg_eq hug]; exact much_change hal.1 (much_change (mod_mem q.property) (res_approx hug.mean_mod))
      have hgi0 : W1.Grow p.val (ieval ug i0) 1 := by
        rw [show (ieval ug i0 : Hy ℝ) = (ieval ug i0 - (g i0).val) + (g i0).val by ring]
        exact grow_add (grow_of_much htiny_0) (hgb i0)
      have hm_gr : W1.Grow p.val (meanInternal ug) 1 := grow_of_abs_le hgi0 hbd1
      rw [show (ErXtrClean.ravg g).val = meanInternal ug + -(meanInternal ug - (ErXtrClean.ravg g).val) by ring]
      exact grow_add hm_gr (grow_of_much (much_neg htiny_m))
    have he1 : W1.AlmostEq p.val (hsum (I := I) g).val (hnatToReal (hcard I) * (ErXtrClean.ravg g).val) := by
      rw [hsg]; change W1.Much p.val ((res H (hnatToReal (hcard I))).val * (ErXtrClean.ravg g).val - hnatToReal (hcard I) * (ErXtrClean.ravg g).val) 1
      rw [← sub_mul]; exact much_mul_grow hch_err hrg_gr
    have he2 : W1.AlmostEq p.val (hnatToReal (hcard I) * (L * (ErXtrClean.ravg f).val)) (L * (hsum (I := I) f).val) := by
      rw [hsf]; change W1.Much p.val (hnatToReal (hcard I) * (L * (ErXtrClean.ravg f).val) - L * ((res G (hnatToReal (hcard I))).val * (ErXtrClean.ravg f).val)) 1
      rw [show hnatToReal (hcard I) * (L * (ErXtrClean.ravg f).val) - L * ((res G (hnatToReal (hcard I))).val * (ErXtrClean.ravg f).val) =
        -((res G (hnatToReal (hcard I))).val - hnatToReal (hcard I)) * (L * (ErXtrClean.ravg f).val) by ring]
      exact much_mul_grow (much_neg hcg_err) (grow_mul hLgr hrf_gr)
    exact almostLE_trans (almostLE_of_almostEq he1) (almostLE_trans hmul (almostLE_of_almostEq he2))
  · rw [hsum_empty smG hne, hsum_empty smH hne]
    change W1.AlmostLE p.val 0 (L * 0); rw [mul_zero]; exact almostLE_refl p.val 0

namespace Cable
variable {F : Bay E p} {P : Cable E p D q L}
variable {X X' Y Y' Z Z' : E.Ray} {U U' V V' W W' : D.Ray}

theorem complementary {a a' : E.Cut} {u u' : D.Cut} (x : P.link a u) (y : P.link a' u')
    (h : IsCompl (wall p a) (wall p a')) : IsCompl (wall q u) (wall q u') :=
  (P.go x y x y x (green h le_rfl)).left

theorem mono {a a' c : E.Cut} {u u' w : D.Cut} (x : P.link a u) (y : P.link a' u') (z : P.link c w)
    (h : IsCompl (wall p a) (wall p a')) (le : wall p a ≤ wall p c) : wall q u ≤ wall q w := by
  simpa using (P.go x y x y z (green h le)).horn

theorem congr {a a' c : E.Cut} {u u' w : D.Cut} (x : P.link a u) (y : P.link a' u') (z : P.link c w)
    (h : IsCompl (wall p a) (wall p a')) (e : wall p a = wall p c) : wall q u = wall q w :=
  le_antisymm (mono x y z h e.le) (mono z y x (e ▸ h) e.ge)

/-- Ray transport (bits linked). -/
structure Wire (P : Cable E p D q L) (X : E.Ray) (U : D.Ray) : Prop where
  src : X.Whole p
  dst : U.Whole q
  cut (i : Hy ℤ) : P.link (X.cut (hintToReal i)) (U.cut (hintToReal i))

/-- Wave transport. -/
structure Twin (P : Cable E p D q L) (F : Bay E p) (X X' : E.Ray) (U U' : D.Ray) : Prop where
  wave : F.Wave X X'
  fst : P.Wire X U
  snd : P.Wire X' U'

namespace Twin

theorem symm (x : P.Twin F X X' U U') : P.Twin F X' X U' U :=
  ⟨x.wave.symm, x.snd, x.fst⟩

theorem eq (x : P.Twin F X X' U U') (y : P.Wire Y V) (e : Ray.Near p X Y) : Ray.Near q U V :=
  Ray.near_of_high x.fst.dst y.dst fun i =>
    Cable.congr (x.fst.cut i) (x.snd.cut (1 - i)) (y.cut i) (x.wave.compl i)
      (Ray.Near.high e x.fst.src.integral y.src.integral i)

theorem compl (x : P.Twin F X X' U U') : Ray.OppBits q U U' :=
  fun i => Cable.complementary (x.fst.cut i) (x.snd.cut (1 - i)) (x.wave.compl i)

theorem green (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V')
    {c w} (z : P.link c w) (i j : Hy ℤ) (le : X.high p i ⊓ Y.high p j ≤ wall p c) :
    Green (U.high q i) (U'.high q (1 - i)) (V.high q j) (V'.high q (1 - j)) (wall q w) :=
  P.go (x.fst.cut i) (x.snd.cut (1 - i)) (y.fst.cut j) (y.snd.cut (1 - j)) z
    ⟨x.wave.compl i, y.wave.compl j, x.wave.split y.wave i j, le⟩

theorem split (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V') : Ray.SplitBits q U V V' :=
  fun i j => (x.green y (x.fst.cut i) i j inf_le_left).ports

theorem horn (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V') (z : P.Wire Z W)
    (h : Ray.Horn p X Y Z) : Ray.Horn q U V W :=
  fun i j => (x.green y (z.cut (i + j)) i j (h i j)).horn

end Twin

/-- Induced calibrated system on transported waves. -/
def bay (P : Cable E p D q L) (F : Bay E p) : Bay D q where
  seed U U' := ∃ X X', P.Twin F X X' U U'
  symm := by rintro _ _ ⟨_, _, h⟩; exact ⟨_, _, h.symm⟩
  mild := by rintro _ _ ⟨_, _, h⟩; exact ray_whole_mild h.fst.dst
  splits := by
    rintro _ _ _ _ ⟨_, _, x⟩ ⟨_, _, y⟩
    exact Ray.split_of_bits y.compl (x.split y) y.fst.dst y.snd.dst x.fst.dst

theorem Twin.out (x : P.Twin F X X' U U') : (P.bay F).Wave U U' :=
  ⟨(P.bay F).beam ⟨_, _, x⟩, x.fst.dst, x.snd.dst⟩

theorem Twin.add (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V')
    (z : P.Twin F Z Z' W W') (e : Ray.Near p (X + Y) Z) : Ray.Near q (U + V) W := by
  obtain ⟨h, k⟩ := (x.wave.add_iff y.wave z.wave).mp e
  exact (x.out.add_iff y.out z.out).mpr ⟨x.horn y z.fst h, x.symm.horn y.symm z.snd k⟩

theorem Wire.zero : P.Wire 0 0 :=
  ⟨Ray.Whole.zero, Ray.Whole.zero, fun i => by
    rw [ray_cut_zero, ray_cut_zero]; split_ifs
    · exact P.top
    · exact P.bot⟩

theorem Twin.zero : P.Twin F 0 0 0 0 := ⟨Bay.Wave.zero, Wire.zero, Wire.zero⟩

theorem Wire.box (x : P.Wire X U) :
    ∃ r : Hy ℤ, 0 ≤ r ∧ W1.Grow p.val (hintToReal r) 1 ∧ X.ZBox r ∧ U.ZBox r := by
  obtain ⟨r, n, m, a⟩ := x.src
  obtain ⟨s, l, k, b⟩ := x.dst
  rcases le_total r s with h | h
  · exact ⟨s, l, lp_grow_of_grow'' P.aligned.2 k, a.mono h, b⟩
  · exact ⟨r, n, m, a, b.mono h⟩

theorem one (P : Cable E p D q L) : W1.AlmostLE p.val 1 L := by
  have e := P.len P.top
  rw [Cut.dim_top, Cut.dim_top] at e
  have h1 : (1 : G.R).val = 1 := rfl
  have h1' : (1 : H.R).val = 1 := rfl
  rw [h1, h1', mul_one] at e; exact e

theorem match_tame (P : Cable E p D q L) {f : Curve G} {g : Curve H}
    (eq : f.run = g.run) (t : f.Tame p) : g.Tame q := fun x h => by
  have h1 : f x = g x := congrFun eq x
  rw [← h1]
  exact lp_grow_of_grow'' P.aligned.1 (t (lp_grow_of_grow'' P.aligned.2 h))

theorem Wire.link_bend {f : Curve G} {g : Curve H} (x : P.Wire X U) (eq : f.run = g.run) (t : Hy ℝ) :
    P.link ((X.bend f).cut t) ((U.bend g).cut t) := by
  obtain ⟨r, n, m, a, b⟩ := x.box
  obtain ⟨j, e⟩ := f.threshold n (mod_of_grow m (mod_mem p.property)) t
  rw [Ray.bend_cut n a e]
  have eg : ∀ i : Hy ℤ, -r ≤ i → i ≤ r → (t ≤ g (hintToReal i) ↔ j ≤ i) := fun i h1 h2 => by
    have : f (hintToReal i) = g (hintToReal i) := congrFun eq (hintToReal i)
    rw [← this]; exact e i h1 h2
  rw [Ray.bend_cut n b eg]
  exact x.cut j

theorem Wire.bend {f : Curve G} {g : Curve H} (x : P.Wire X U) (eq : f.run = g.run)
    (t : f.Tame p) (w : f.Whole) : P.Wire (X.bend f) (U.bend g) :=
  ⟨x.src.bend t w, x.dst.bend (P.match_tame eq t) (fun z => by
      have : f (hintToReal z) = g (hintToReal z) := congrFun eq (hintToReal z)
      rw [← this]; exact w z),
   fun i => x.link_bend eq (hintToReal i)⟩

theorem Twin.bend {f : Curve G} {g : Curve H} (x : P.Twin F X X' U U') (eq : f.run = g.run)
    (t : f.Tame p) (w : f.Whole) :
    P.Twin F (X.bend f) (X'.bend f.flip) (U.bend g) (U'.bend g.flip) :=
  ⟨x.wave.bend t w, x.fst.bend eq t w,
   x.snd.bend (funext fun y => by simp only [Curve.flip_run]; exact congrArg Neg.neg (congrFun eq (-y))) t.flip w.flip⟩

set_option maxHeartbeats 800000 in
/-- Cost comparison for nonnegative tame rescoring (`Lab/Cost.lean`). -/
theorem Wire.cost {f : Curve G} {g : Curve H} (x : P.Wire X U) (eq : f.run = g.run)
    (t : f.Tame p) (pos : ∀ a, 0 ≤ f a) :
    W1.AlmostLE p.val (U.bend g).tr.val (L * (X.bend f).tr.val) := by
  obtain ⟨r, n, m, a, b⟩ := x.box
  have align := P.aligned
  have bud := P.budget
  have u := P.match_tame eq t
  let R : Reel p := ⟨r, n, m⟩
  let S : Reel q := ⟨r, n, lp_grow_of_grow'' align.1 m⟩
  have e_start : R.start f = S.start g := congrFun eq (hintToReal (-r))
  have ep : 0 ≤ R.start f := pos _
  have hmain : W1.AlmostLE p.val ((U.bend g).tr - res H (S.start g)).val
      (L * ((X.bend f).tr - res G (R.start f)).val) := by
    rw [R.trace f t a, S.trace g u b]
    have hcard_gr : W1.Grow p.val (hnatToReal (hcard R.Edge)) 1 := by
      rw [card_fin]
      have heq : hnatToReal R.count = 2 * hintToReal R.r := by
        rw [← nat_z_real, R.count_val, lp_hintToReal_mul'', show hintToReal (2 : Hy ℤ) = 2 by
          change hyMap (fun z : ℤ => (z : ℝ)) (std 2) = std 2; rw [hyMap_std]; norm_num]
      rw [heq]; exact grow_mul_nat 2 R.tame
    have hmark_eq (i : R.Edge) : S.mark i = R.mark i := rfl
    have hrise_eq (i : R.Edge) : R.rise f i = S.rise g i := by
      unfold Reel.rise; rw [hmark_eq i, congrFun eq, congrFun eq]
    have hf_app : ∃ v, Approx (I := R.Edge) (fun i => res G (R.rise f i) * (X.cut (hintToReal (R.mark i))).dim) v := by
      let P' : Probe := ⟨ProdObj R.Edge E.Ω, testable_prod (small_testable R.small) E.test⟩
      obtain ⟨uR, huR⟩ := in_right (I := R.Edge) (J := E.Ω)
      have hW := E.legal_wire P' uR
      have hDen := E.legal_den P' uR
      have hX : C.zoneSpace.plot (I := P') (fun q => Law.code ((X (ieval uR q)).cut (hintToReal (R.mark (left q)))).zone) := by
        have h1 := (X.legal P' uR).1 P' (iid P'.obj) _ (lp_unaryInternal'' (fun z : ℤ => (z : ℝ)) (internalComp R.mark_internal in_left))
        convert h1 using 1; funext q
        have hi : ieval (iid P'.obj) q = q := idEval P'.obj q
        have hcongr : ∀ a b : P'.obj, a = b →
            Law.code ((X (ieval uR a)).cut (hintToReal (R.mark (left q)))).zone =
            Law.code ((X (ieval uR b)).cut (hintToReal (R.mark (left q)))).zone := fun a b h => by subst h; rfl
        exact (hcongr _ _ hi).symm
      obtain ⟨uc, huc⟩ := approx_sub (C.legal_length (P := P') _ _ hW hX) (C.legal_length (P := P') _ _ hW hDen)
      let fDimX : R.Edge → E.Ω → G.R := fun i w => ((X w).cut (hintToReal (R.mark i))).dim
      have hdim_pair : ∃ v, Approx (I := ProdObj R.Edge E.Ω) (fun q => fDimX (left q) (right q)) v :=
        ⟨uc, fun q => by
          dsimp only [fDimX]
          have hq : right q = ieval uR q := congrFun huR q
          have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
              ((X w1).cut (hintToReal (R.mark (left q)))).dim =
              C.length ((X w2).cut (hintToReal (R.mark (left q)))).zone - C.length (E.V w2).den := fun w1 w2 h => by subst h; rfl
          rw [hcongr _ _ hq]; exact huc q⟩
      obtain ⟨u2, hu2⟩ := approx_div E.mass (approx_ravg_of_pair (f := fDimX) hdim_pair)
      obtain ⟨u1, hu1⟩ := R.rise_internal f
      obtain ⟨v, hv⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u1, rfl⟩ ⟨u2, rfl⟩
      refine ⟨v, fun i => ?_⟩
      rw [← congrFun hv i]
      have h1 : G.Tiny (ieval u1 i - (res G (R.rise f i)).val) := by
        rw [← congrFun hu1 i]; exact res_approx (R.rise_mod f t i)
      exact lp_tiny_mul_approx'' h1 (hu2 i) (mod_mem (res G (R.rise f i)).property)
        (mod_mem (X.cut (hintToReal (R.mark i))).dim.property)
    have hg_app : ∃ v, Approx (I := S.Edge) (fun i => res H (S.rise g i) * (U.cut (hintToReal (S.mark i))).dim) v := by
      let P' : Probe := ⟨ProdObj S.Edge D.Ω, testable_prod (small_testable S.small) D.test⟩
      obtain ⟨uR, huR⟩ := in_right (I := S.Edge) (J := D.Ω)
      have hW := D.legal_wire P' uR
      have hDen := D.legal_den P' uR
      have hU : C'.zoneSpace.plot (I := P') (fun q => Law.code ((U (ieval uR q)).cut (hintToReal (S.mark (left q)))).zone) := by
        have h1 := (U.legal P' uR).1 P' (iid P'.obj) _ (lp_unaryInternal'' (fun z : ℤ => (z : ℝ)) (internalComp S.mark_internal in_left))
        convert h1 using 1; funext q
        have hi : ieval (iid P'.obj) q = q := idEval P'.obj q
        have hcongr : ∀ a b : P'.obj, a = b →
            Law.code ((U (ieval uR a)).cut (hintToReal (S.mark (left q)))).zone =
            Law.code ((U (ieval uR b)).cut (hintToReal (S.mark (left q)))).zone := fun a b h => by subst h; rfl
        exact (hcongr _ _ hi).symm
      obtain ⟨uc, huc⟩ := approx_sub (C'.legal_length (P := P') _ _ hW hU) (C'.legal_length (P := P') _ _ hW hDen)
      let fDimU : S.Edge → D.Ω → H.R := fun i w => ((U w).cut (hintToReal (S.mark i))).dim
      have hdim_pair : ∃ v, Approx (I := ProdObj S.Edge D.Ω) (fun q => fDimU (left q) (right q)) v :=
        ⟨uc, fun q => by
          dsimp only [fDimU]
          have hq : right q = ieval uR q := congrFun huR q
          have hcongr : ∀ w1 w2 : D.Ω, w1 = w2 →
              ((U w1).cut (hintToReal (S.mark (left q)))).dim =
              C'.length ((U w2).cut (hintToReal (S.mark (left q)))).zone - C'.length (D.V w2).den := fun w1 w2 h => by subst h; rfl
          rw [hcongr _ _ hq]; exact huc q⟩
      obtain ⟨u2, hu2⟩ := approx_div D.mass (approx_ravg_of_pair (f := fDimU) hdim_pair)
      obtain ⟨u1, hu1⟩ := S.rise_internal g
      obtain ⟨v, hv⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℝ => a * b) ⟨u1, rfl⟩ ⟨u2, rfl⟩
      refine ⟨v, fun i => ?_⟩
      rw [← congrFun hv i]
      have h1 : H.Tiny (ieval u1 i - (res H (S.rise g i)).val) := by
        rw [← congrFun hu1 i]; exact res_approx (S.rise_mod g u i)
      exact lp_tiny_mul_approx'' h1 (hu2 i) (mod_mem (res H (S.rise g i)).property)
        (mod_mem (U.cut (hintToReal (S.mark i))).dim.property)
    have hfb : W1.Grow p.val (hsum (I := R.Edge) (fun i => res G (R.rise f i) * (X.cut (hintToReal (R.mark i))).dim)).val 1 := by
      rw [← R.trace f t a]
      have htr_gr : W1.Grow p.val (X.bend f).tr.val 1 := by
        have htr_sq := (X.bend f).tr_diff 0
        rw [Ray.tr_zero, sub_zero, Ray.d2_zero] at htr_sq
        have hmild : (X.bend f).Mild p := by
          have hm1 : (X.bend f).energy ≤ (res G (max |f (hintToReal r)| |f (-hintToReal r)|)) ^ 2 := by
            unfold Ray.energy Ray.pair
            have hM_mod : G.Mod (max |f (hintToReal r)| |f (-hintToReal r)|) :=
              lp_mod_max'' (mod_of_abs_le (mod_of_grow (t m) (mod_mem p.property)) (by rw [abs_abs]))
                (mod_of_abs_le (mod_of_grow (t (grow_of_abs_le m (by rw [abs_neg]))) (mod_mem p.property)) (by rw [abs_abs]))
            rw [← E.mean_const_dim (res G (max |f (hintToReal r)| |f (-hintToReal r)|) ^ 2)]
            refine E.mean_mono (E.ray_pair_approx (X.bend f) (X.bend f)) (approx_mul _ E.dim_approx) fun w => ?_
            obtain ⟨Fr, xa, _, _⟩ := flagFrame (X w) (X w)
            let xf : Fr.Code ((X.bend f) w) := xa.combine xa (fun u _ => f u)
              ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
            rw [xf.pair xf, ← Fr.sum_mass, ← hsum_mul_left Fr.small _ (frame_mass_approx Fr)]
            refine hsum_le Fr.small (frame_code_pair_approx xf xf) (approx_mul _ (frame_mass_approx Fr)) fun k => ?_
            rcases (Fr.mass_nonneg k).eq_or_lt with hm0 | hmpos
            · rw [← hm0, mul_zero, mul_zero]
            · have hlo : -hintToReal r ≤ xa.val k := by
                by_contra hlt
                have htop : (X w).cut (-hintToReal r) = ⊤ := (a w).within.low (by rw [hintToReal_neg])
                have hle := (xa.marks (-hintToReal r)).no hlt
                rw [htop] at hle; linarith [Fr.cross_zero (le_top.trans hle)]
              have hhi : xa.val k ≤ hintToReal r := by
                by_contra hlt; push Not at hlt
                have hbot : (X w).cut (xa.val k) = ⊥ := (a w).within.high hlt
                have hle := (xa.marks (xa.val k)).yes le_rfl
                rw [hbot] at hle; linarith [Fr.cross_zero (hle.trans bot_le)]
              have habs : |f (xa.val k)| ≤ max |f (hintToReal r)| |f (-hintToReal r)| :=
                abs_le.mpr ⟨by linarith [neg_abs_le (f (-hintToReal r)), f.mono hlo, le_max_right |f (hintToReal r)| |f (-hintToReal r)|],
                  (f.mono hhi).trans ((le_abs_self _).trans (le_max_left _ _))⟩
              have hsq : f (xa.val k) ^ 2 ≤ max |f (hintToReal r)| |f (-hintToReal r)| ^ 2 := by
                rw [← sq_abs (f (xa.val k))]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              have hres : xf.res k ^ 2 ≤ res G (max |f (hintToReal r)| |f (-hintToReal r)|) ^ 2 := by
                have h1 := res_mono (mod_pow2 (f.mod (xa.mod k))) (mod_pow2 hM_mod) hsq
                rwa [res_pow2_of_mod (f.mod (xa.mod k)), res_pow2_of_mod hM_mod] at h1
              have hmul := mul_le_mul_of_nonneg_right hres (Fr.mass_nonneg k)
              simpa only [sq, mul_comm (Fr.mass k)] using hmul
          have hM_gr : W1.Grow p.val (max |f (hintToReal r)| |f (-hintToReal r)|) 1 := by
            have h1 := grow_of_abs_le (t m) (by rw [abs_abs])
            have h2 := grow_of_abs_le (t (grow_of_abs_le m (by rw [abs_neg]))) (by rw [abs_abs])
            exact grow_of_abs_le (grow_add h1 h2) (by
              rw [abs_of_nonneg (le_trans (abs_nonneg (f (hintToReal r))) (le_max_left _ _)),
                abs_of_nonneg (add_nonneg (abs_nonneg (f (hintToReal r))) (abs_nonneg (f (-hintToReal r))))]
              exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
          have hR2 : W1.Grow p.val (res G (max |f (hintToReal r)| |f (-hintToReal r)|) ^ 2).val 1 := by
            have h1 := grow_of_mod_grow (mod_of_grow hM_gr (mod_mem p.property)) hM_gr
            change W1.Grow p.val ((res G _).val ^ 2) 1; rw [sq]; exact grow_mul h1 h1
          exact grow_of_le (Ray.energy_nonneg _) hm1 hR2
        exact grow_of_sq_le htr_sq hmild
      change W1.Grow p.val ((X.bend f).tr.val - (res G (R.start f)).val) 1
      rw [sub_eq_add_neg]
      exact grow_add htr_gr (grow_of_abs_le (grow_of_mod_grow (R.start_mod f t) (R.start_tame f t)) (by rw [abs_neg]))
    have hgb (i : S.Edge) : W1.Grow p.val (res H (S.rise g i) * (U.cut (hintToReal (S.mark i))).dim).val 1 := by
      have h1 : W1.Grow p.val (res H (S.rise g i)).val 1 :=
        lp_grow_of_grow'' align.2 (grow_of_mod_grow (S.rise_mod g u i) (S.rise_tame g u i))
      have h2 : W1.Grow p.val (U.cut (hintToReal (S.mark i))).dim.val 1 :=
        grow_of_abs_le (grow_one p.val) (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ (U.cut (hintToReal (S.mark i))).dim.val from Cut.dim_nonneg _), abs_one]; exact Cut.unit _)
      exact grow_mul h1 h2
    refine hsum_almostLE_cross (I := R.Edge) R.small S.small hcard_gr hf_app hg_app align bud.1 bud.2 hfb hgb fun i => ?_
    rw [hmark_eq i, ← hrise_eq i]
    have hlen := P.len (x.cut (R.mark i))
    have hr_nn : 0 ≤ R.rise f i := R.rise_nn f i
    have hr_gr : W1.Grow p.val (R.rise f i) 1 := R.rise_tame f t i
    have hrm_g : W1.Much p.val ((res G (R.rise f i)).val - R.rise f i) 1 :=
      much_of_abs_le (much_change (mod_mem p.property) (res_approx (R.rise_mod f t i))) (by rw [abs_sub_comm])
    have hrm_h : W1.Much p.val ((res H (R.rise f i)).val - R.rise f i) 1 :=
      much_change align.1 (much_of_abs_le (much_change (mod_mem q.property) (res_approx (x := R.rise f i) (by rw [hrise_eq i]; exact S.rise_mod g u i))) (by rw [abs_sub_comm]))
    have h1 := lp_almostLE_mul_nonneg'' hr_nn hr_gr hlen
    have hxu : W1.Grow p.val (X.cut (hintToReal (R.mark i))).dim.val 1 :=
      grow_of_abs_le (grow_one p.val) (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ (X.cut (hintToReal (R.mark i))).dim.val from Cut.dim_nonneg _), abs_one]; exact Cut.unit _)
    have huu : W1.Grow p.val (U.cut (hintToReal (R.mark i))).dim.val 1 :=
      grow_of_abs_le (grow_one p.val) (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ (U.cut (hintToReal (R.mark i))).dim.val from Cut.dim_nonneg _), abs_one]; exact Cut.unit _)
    have he1 : W1.AlmostEq p.val (res H (R.rise f i) * (U.cut (hintToReal (R.mark i))).dim).val
        (R.rise f i * (U.cut (hintToReal (R.mark i))).dim.val) := by
      change W1.Much p.val ((res H (R.rise f i)).val * (U.cut (hintToReal (R.mark i))).dim.val - R.rise f i * (U.cut (hintToReal (R.mark i))).dim.val) 1
      rw [← sub_mul]; exact much_mul_grow hrm_h huu
    have he2 : W1.AlmostEq p.val (R.rise f i * (L * (X.cut (hintToReal (R.mark i))).dim.val))
        (L * (res G (R.rise f i) * (X.cut (hintToReal (R.mark i))).dim).val) := by
      change W1.Much p.val (R.rise f i * (L * (X.cut (hintToReal (R.mark i))).dim.val) - L * ((res G (R.rise f i)).val * (X.cut (hintToReal (R.mark i))).dim.val)) 1
      rw [show R.rise f i * (L * (X.cut (hintToReal (R.mark i))).dim.val) - L * ((res G (R.rise f i)).val * (X.cut (hintToReal (R.mark i))).dim.val) =
        -((res G (R.rise f i)).val - R.rise f i) * (L * (X.cut (hintToReal (R.mark i))).dim.val) by ring]
      exact much_mul_grow (much_neg hrm_g) (grow_mul bud.2 hxu)
    exact almostLE_trans (almostLE_of_almostEq he1) (almostLE_trans h1 (almostLE_of_almostEq he2))
  have hst_one : W1.AlmostLE p.val (res H (S.start g)).val (L * (res G (R.start f)).val) := by
    have h1 := lp_almostLE_mul_nonneg'' ep (R.start_tame f t) P.one
    rw [mul_one] at h1
    have he1 : W1.AlmostEq p.val (res H (S.start g)).val (R.start f) := by
      rw [e_start]; exact much_change align.1 (much_of_abs_le (much_change (mod_mem q.property) (res_approx (S.start_mod g u))) (by rw [abs_sub_comm]))
    have he2 : W1.AlmostEq p.val (R.start f * L) (L * (res G (R.start f)).val) := by
      change W1.Much p.val (R.start f * L - L * (res G (R.start f)).val) 1
      rw [show R.start f * L - L * (res G (R.start f)).val = (R.start f - (res G (R.start f)).val) * L by ring]
      exact much_mul_grow (much_change (mod_mem p.property) (res_approx (R.start_mod f t))) bud.2
    exact almostLE_trans (almostLE_of_almostEq he1) (almostLE_trans h1 (almostLE_of_almostEq he2))
  have hadd := almostLE_add hmain hst_one
  have hlhs : ((U.bend g).tr - res H (S.start g)).val + (res H (S.start g)).val = (U.bend g).tr.val := by
    change ((U.bend g).tr.val - (res H (S.start g)).val) + (res H (S.start g)).val = _; ring
  have hrhs : L * ((X.bend f).tr - res G (R.start f)).val + L * (res G (R.start f)).val = L * (X.bend f).tr.val := by
    change L * ((X.bend f).tr.val - (res G (R.start f)).val) + L * (res G (R.start f)).val = _; ring
  rwa [hlhs, hrhs] at hadd

theorem Twin.energy {f : Curve G} {g : Curve H} (x : P.Twin F X X' U U')
    (eq : f.run = g.run) (t : f.Tame p) :
    W1.AlmostLE p.val (U.bend g).energy.val (L * (X.bend f).energy.val) := by
  have u := P.match_tame eq t
  have esun : f.sun.run = g.sun.run := funext fun y => by
    change max (f y) 0 ^ 2 = max (g y) 0 ^ 2; rw [congrFun eq y]
  have efsun : f.flip.sun.run = g.flip.sun.run := funext fun y => by
    change max (-f (-y)) 0 ^ 2 = max (-g (-y)) 0 ^ 2; rw [congrFun eq (-y)]
  have h1 := x.fst.cost esun t.sun (fun _ => sq_nonneg _)
  have h2 := x.snd.cost efsun t.flip.sun (fun _ => sq_nonneg _)
  have hsum := almostLE_add h1 h2
  rw [← mul_add] at hsum
  have heU : W1.AlmostEq p.val (U.bend g).energy.val ((U.bend g.sun).tr + (U'.bend g.flip.sun).tr).val :=
    much_change P.aligned.1 (x.out.energy g u)
  have heX := x.wave.energy f t
  have hLX : W1.AlmostEq p.val (L * ((X.bend f.sun).tr + (X'.bend f.flip.sun).tr).val) (L * (X.bend f).energy.val) :=
    almostEq_mul_left P.budget.2 (almostEq_symm heX)
  exact almostLE_trans (almostLE_of_almostEq heU) (almostLE_trans hsum (almostLE_of_almostEq hLX))

end Cable
end CableCombinators

end LabCablesAndDp

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
