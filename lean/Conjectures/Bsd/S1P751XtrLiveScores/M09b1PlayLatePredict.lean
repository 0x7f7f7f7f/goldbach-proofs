import Conjectures.Bsd.S1P751XtrLiveScores.M08d2PlayCastRehearse

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Play/Pay, Play/Span, Play/Local, Play/Curves, Play/Late, and Play/Predict
   for S1P751XtrLiveScores. -/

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
open W3.XTR (Packet Tape Menu Preserves Pure hpermApply Bit Temp htail accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials GradeOps GradeBins PlayDeck PlayBuild PlayBand LaunchCore LaunchWind PlayTaylor LaunchPack PlayCast
open scoped Classical

section ScaleBridges

private theorem accuracy_mod_deep (G : Scale) [PlayerDials.Deep G] : G.Mod accuracy.v :=
  mod_of_scale_le PlayerDials.Deep.high
    (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide))
      (ErXtrClean.XTR.Lab.scale_moderate accuracy))

private theorem locPrice_mod_deep (G : Scale) [PlayerDials.Deep G] : G.Mod locPrice.v :=
  mod_of_scale_le PlayerDials.Deep.high
    (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 510000000) (by decide))
      (ErXtrClean.XTR.Lab.scale_moderate locPrice))

private theorem q503_grow_acc : W1.Grow (Q 503000000) accuracy.v 1 :=
  (scaleOf_mod (W3.XTR.qBelow 503000000 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate accuracy)

private theorem q100_grow_locPrice : W1.Grow (Q 100) locPrice.v 1 :=
  (scaleOf_mod (W3.XTR.qBelow 100 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate locPrice)

private theorem grow_polish_q (G : Scale) [PlayerDials.Deep G] {i : ℕ} (hi : i ≤ 509000000) :
    W1.Grow polish.v (res G (Q i)).val 1 :=
  grow_changeBase
    (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).1
    (grow_of_mod_grow (q_mod_deep (G := G) (hi.trans (by omega))) (q_grow_peak (G := G) hi))

private theorem grow_polish_aim (G : Scale) [PlayerDials.Deep G] :
    W1.Grow polish.v (aim G).val 1 :=
  grow_changeBase
    (grow_changeBase (q_mod_of_le (i := 503000000) (j := 509000000) (hj := by decide) (by decide)) q503_grow_acc)
    (ErXtrClean.XTR.Lab.res_growth (G := G) (accuracy_mod_deep G)).1

private theorem grow_peak_aim (G : Scale) [PlayerDials.Deep G] :
    W1.Grow (peak G).val (aim G).val 1 :=
  grow_changeBase (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).2 (grow_polish_aim G)

private theorem grow_peak_jGoal (G : Scale) [PlayerDials.Deep G] :
    W1.Grow (peak G).val (jGoal G).val 1 :=
  grow_of_mod_grow (q_mod_deep (G := G) (i := 505000000) (by decide)) (q_grow_peak (G := G) (i := 505000000) (by decide))

private theorem grow_jGoal_aim (G : Scale) [PlayerDials.Deep G] :
    W1.Grow (jGoal G).val (aim G).val 1 :=
  grow_changeBase
    (grow_changeBase
      (q_grow_res_L (G := G) (i := 503000000) (j := 505000000) (by decide) (by decide))
      q503_grow_acc)
    (ErXtrClean.XTR.Lab.res_growth (G := G) (accuracy_mod_deep G)).1

private theorem grow_q_res_q_res (G H : Scale) [PlayerDials.Deep G] [PlayerDials.Deep H]
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 510000000) :
    W1.Grow (res G (Q j)).val (res H (Q i)).val 1 :=
  grow_changeBase
    (q_grow_res_L (G := G) (i := i) (j := j) hij hj)
    (grow_val_res_L (G := H) (q_mod_deep (G := H) (hij.trans hj)))

private theorem grow_q_res_aim (G H : Scale) [PlayerDials.Deep G] [PlayerDials.Deep H]
    {j : ℕ} (hj1 : 503000000 ≤ j) (hj2 : j ≤ 510000000) :
    W1.Grow (res G (Q j)).val (aim H).val 1 :=
  grow_changeBase
    (grow_changeBase (q_grow_res_L (G := G) hj1 hj2) q503_grow_acc)
    (ErXtrClean.XTR.Lab.res_growth (G := H) (accuracy_mod_deep H)).1

private theorem grow_dGoal_price (G H : Scale) [PlayerDials.Deep G] [PlayerDials.Deep H] :
    W1.Grow (dGoal H).val (price G).val 1 :=
  grow_changeBase
    (grow_changeBase
      (q_grow_res_L (G := H) (i := 100) (j := 503500000) (by decide) (by decide))
      q100_grow_locPrice)
    (ErXtrClean.XTR.Lab.res_growth (G := G) (locPrice_mod_deep G)).1

private theorem real_zero_nat_L : hnatToReal (0 : Hy ℕ) = 0 := by
  unfold hnatToReal
  rw [show (0 : Hy ℕ) = std 0 from rfl, hyMap_std]
  rfl

end ScaleBridges

/-! ## 1. `Play/Pay`: Expense Bounds for Scaled Rays, Distances, Tails, and Constants -/

namespace PlayDeck.Deck

section PlayPay
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {H : Scale} [PlayerDials.Deep H] {μ : Sig H} {B : HXSysGlobal H μ} [EngineHxLaws B] {D : Lab B}
variable {L : Hy ℝ} {d : Deck E} {e : Deck D}

theorem Expense.power (k : d.Expense e L) (g : Gain) (t : Tok) :
    W1.AlmostLE polish.v (g.on (e.tok t)).energy.val (L * (g.on (d.tok t)).energy.val) :=
  k.energy t (f := g.curve G) (g := g.curve H) rfl g.tame

private theorem both_d {G0 : Scale} [PlayerDials.Deep G0] {κ0 : Sig G0} {C0 : HXSysGlobal G0 κ0}
    [EngineHxLaws C0] {E0 : Lab C0} (d0 : Deck E0) (g : Gain) (t u : Tok) :
    W1.AlmostEq polish.v ((g.on (d0.tok t)).d2 (g.on (d0.tok u))).val
      (g.val ^ 2 * ((d0.tok t).d2 (d0.tok u)).val) := by
  rw [Gain.d2]
  have hmod_g : G0.Mod (g.val ^ 2) := mod_pow2 (g.mod G0)
  have hres_eq : g.cash G0 ^ 2 * (d0.tok t).d2 (d0.tok u) =
      res G0 (g.val ^ 2 * ((d0.tok t).d2 (d0.tok u)).val) := by
    unfold Gain.cash
    rw [← res_pow2_of_mod (g.mod G0)]
    exact ((res_mul_of_mod hmod_g (mod_mem ((d0.tok t).d2 (d0.tok u)).property)).trans
      (congrArg (res G0 (g.val ^ 2) * ·) (res_val ((d0.tok t).d2 (d0.tok u))))).symm
  rw [hres_eq]
  have ht := tiny_neg (res_approx (mod_mul hmod_g (mod_mem ((d0.tok t).d2 (d0.tok u)).property)))
  rw [neg_sub] at ht
  exact much_of_tiny_mod (polish_mod_deep G0) ht

theorem Expense.distance (k : d.Expense e L) (g : Gain) (t u : Tok) :
    W1.AlmostLE polish.v ((g.on (e.tok t)).d2 (g.on (e.tok u))).val
      (L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val) := by
  have h1 := k.d2 t u
  have hg2 : polish.Mod (g.val ^ 2) := mod_pow2 g.small
  have h2 : W1.AlmostLE polish.v (g.val ^ 2 * ((e.tok t).d2 (e.tok u)).val)
      (g.val ^ 2 * (L * ((d.tok t).d2 (d.tok u)).val)) := by
    change W1.Much polish.v (max (g.val ^ 2 * ((e.tok t).d2 (e.tok u)).val - g.val ^ 2 * (L * ((d.tok t).d2 (d.tok u)).val)) 0) 1
    have heq : max (g.val ^ 2 * ((e.tok t).d2 (e.tok u)).val - g.val ^ 2 * (L * ((d.tok t).d2 (d.tok u)).val)) 0 =
        max (((e.tok t).d2 (e.tok u)).val - L * ((d.tok t).d2 (d.tok u)).val) 0 * (g.val ^ 2) := by
      rw [← mul_sub, mul_comm, max_mul_of_nonneg _ _ (sq_nonneg g.val), zero_mul]
    rw [heq]; exact much_mul_grow h1 hg2
  rw [mul_left_comm (g.val ^ 2) L] at h2
  have hbe := both_d e g t u
  have hbd := both_d d g t u
  have hLbd : W1.AlmostEq polish.v (L * (g.val ^ 2 * ((d.tok t).d2 (d.tok u)).val))
      (L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val) := by
    have hm := much_mul_grow (almostEq_symm_L hbd) k.mild
    rw [mul_comm] at hm
    have hring : L * (g.val ^ 2 * ((d.tok t).d2 (d.tok u)).val - ((g.on (d.tok t)).d2 (g.on (d.tok u))).val) =
        L * (g.val ^ 2 * ((d.tok t).d2 (d.tok u)).val) - L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val := by ring
    rwa [hring] at hm
  have hm := much_add (much_add hbe h2) hLbd
  change W1.Much polish.v (max (((g.on (e.tok t)).d2 (g.on (e.tok u))).val - L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val) 0) 1
  rcases le_total 0 (((g.on (e.tok t)).d2 (g.on (e.tok u))).val - L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val) with h0 | h0
  · rw [max_eq_left h0]
    have hle : ((g.on (e.tok t)).d2 (g.on (e.tok u))).val - L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val ≤
        (((g.on (e.tok t)).d2 (g.on (e.tok u))).val - g.val ^ 2 * ((e.tok t).d2 (e.tok u)).val) +
        max (g.val ^ 2 * ((e.tok t).d2 (e.tok u)).val - L * (g.val ^ 2 * ((d.tok t).d2 (d.tok u)).val)) 0 +
        (L * (g.val ^ 2 * ((d.tok t).d2 (d.tok u)).val) - L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val) := by
      linarith only [le_max_left (g.val ^ 2 * ((e.tok t).d2 (e.tok u)).val - L * (g.val ^ 2 * ((d.tok t).d2 (d.tok u)).val)) 0]
    exact much_of_abs_le hm (by rw [abs_of_nonneg h0]; exact hle.trans (le_abs_self _))
  · rw [max_eq_right h0]; exact much_zero _

private def excessCurve (G0 : Scale) [PlayerDials.Deep G0] (g : Gain) (b : Hy ℝ) : Curve G0 where
  run x := (peeling G0 b).run ((g.curve G0).run x)
  mono := (peeling G0 b).mono.comp (g.curve G0).mono
  mod _ m := (peeling G0 b).mod ((g.curve G0).mod m)
  internal P u hu := (peeling G0 b).internal P _ ((g.curve G0).internal P u hu)

private theorem excess_energy {G0 : Scale} [PlayerDials.Deep G0] {κ0 : Sig G0}
    {C0 : HXSysGlobal G0 κ0} [EngineHxLaws C0] {E0 : Lab C0} (X : E0.Ray) (g : Gain) (b : Hy ℝ) :
    burn (g.on X) b = (X.bend (excessCurve G0 g b)).energy := by
  have heq : (g.on X).bend (peeling G0 b) = X.bend (excessCurve G0 g b) := by
    apply Ray.ext; intro w
    exact flagRescore_comp (X w) (g.curve G0).mono (peeling G0 b).mono
      (fun hm => (g.curve G0).mod hm) (fun hm => (peeling G0 b).mod hm)
      (g.curve G0).internal (peeling G0 b).internal
  unfold burn; rw [heq]

theorem Expense.excess (k : d.Expense e L) (g : Gain) (t : Tok) (b : Hy ℝ) :
    W1.AlmostLE polish.v (burn (g.on (e.tok t)) b).val (L * (burn (g.on (d.tok t)) b).val) := by
  rw [excess_energy, excess_energy]
  refine k.energy t (f := excessCurve G g b) (g := excessCurve H g b) rfl fun x hx => ?_
  have hc := g.tame hx
  have hle : |peel b (g.val * x)| ≤ |g.val * x| := by
    unfold peel
    rcases le_total (|b| / 2) (g.val * x) with h1 | h1
    · rw [max_eq_right (by linarith only [h1]), min_eq_left (by linarith only [h1, abs_nonneg b]), add_zero,
        abs_of_nonneg (show 0 ≤ g.val * x - |b| / 2 by linarith only [h1]),
        abs_of_nonneg (show 0 ≤ g.val * x by linarith only [h1, abs_nonneg b])]
      linarith only [abs_nonneg b]
    · rcases le_total (g.val * x) (-(|b| / 2)) with h2 | h2
      · rw [max_eq_left (by linarith only [h2, abs_nonneg b]), min_eq_right (by linarith only [h2]), zero_add,
          abs_of_nonpos (show g.val * x + |b| / 2 ≤ 0 by linarith only [h2]),
          abs_of_nonpos (show g.val * x ≤ 0 by linarith only [h2, abs_nonneg b])]
        linarith only [abs_nonneg b]
      · rw [max_eq_left (by linarith only [h1]), min_eq_left (by linarith only [h2]), add_zero, abs_zero]
        exact abs_nonneg _
  exact grow_of_abs_le_L hc hle

private def centeredCurve (G0 : Scale) [PlayerDials.Deep G0] (g : Gain) (b : Fuel) : Curve G0 where
  run x := g.val * x - b.val
  mono _ _ h := sub_le_sub_right (mul_le_mul_of_nonneg_left h g.nn) _
  mod _ m := mod_sub (mod_mul (g.mod G0) m)
    (mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) b.high))
  internal P _ hu := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y)
    (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y) (internalConst P.obj (B := fixed ℝ) g.val) hu)
    (internalConst P.obj (B := fixed ℝ) b.val)

private theorem centered_energy {G0 : Scale} [PlayerDials.Deep G0] {κ0 : Sig G0}
    {C0 : HXSysGlobal G0 κ0} [EngineHxLaws C0] {E0 : Lab C0} (X : E0.Ray) (g : Gain) (b : Fuel) :
    (g.on X).d2 (b.constant E0) = (X.bend (centeredCurve G0 g b)).energy := by
  unfold Fuel.constant Ray.energy Ray.pair Ray.d2; congr 1; funext w
  obtain ⟨Fr, cX⟩ := FrameMetric.frame_one (X w)
  let h1 : Fr.Code ((g.on X) w) :=
    FrameMetric.codeRescore cX (g.curve G0).run (g.curve G0).mono
      (fun hm => (g.curve G0).mod hm) (g.curve G0).internal
  have hmb : G0.Mod b.val :=
    mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) b.high)
  let h2 : Fr.Code ((Ray.const E0 b.val hmb) w) := FrameMetric.codeConst Fr b.val hmb
  let h3 : Fr.Code ((X.bend (centeredCurve G0 g b)) w) :=
    FrameMetric.codeRescore cX (centeredCurve G0 g b).run (centeredCurve G0 g b).mono
      (fun hm => (centeredCurve G0 g b).mod hm) (centeredCurve G0 g b).internal
  rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code h1 h2, FrameMetric.flag_pair_code h3 h3]
  congr 1; funext i
  have hc1 : h1.res i = res G0 (g.val * cX.val i) := rfl
  have hc2 : h2.res i = res G0 b.val := rfl
  have hc3 : h3.res i = res G0 (g.val * cX.val i - b.val) := rfl
  rw [hc1, hc2, hc3, res_sub_of_mod (mod_mul (g.mod G0) (cX.mod i)) hmb]; ring

theorem Expense.center (k : d.Expense e L) (g : Gain) (t : Tok) (b : Fuel) :
    W1.AlmostLE polish.v ((g.on (e.tok t)).d2 (b.constant D)).val
      (L * ((g.on (d.tok t)).d2 (b.constant E)).val) := by
  rw [centered_energy, centered_energy]
  refine k.energy t (f := centeredCurve G g b) (g := centeredCurve H g b) rfl fun x hx => ?_
  have hb_gr : W1.Grow (peak G).val b.val 1 :=
    grow_changeBase (q_grow_peak (G := G) (i := 503000000) (by decide))
      (grow_changeBase q503_grow_acc b.high)
  have hnb : W1.Grow (peak G).val (-b.val) 1 := by obtain ⟨m, hm⟩ := hb_gr; exact ⟨m, by rwa [abs_neg]⟩
  change W1.Grow (peak G).val (g.val * x - b.val) 1
  rw [sub_eq_add_neg]; exact grow_add (g.tame hx) hnb

end PlayPay
end PlayDeck.Deck

namespace PlayLate

/-! ## 2. `Play/Span`: Telescoping and Initial-Segment Averaging -/

section PlaySpan
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]

theorem gain_step {n : Hy ℕ} (pos : 0 < n) (le : n ≤ N)
    (f : Hy ℕ → G.R) (hf : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (f k).val) :
    ∃ i : Bank, hval i < n ∧ f n - f 0 ≤ res G (hnatToReal n) * (f (hval i + 1) - f (hval i)) := by
  have mn : G.Mod (hnatToReal n) :=
    mod_of_abs_le (Deck.bank_mod_deep G) (by
      rw [abs_of_nonneg (real_nat_nn n), abs_of_nonneg (real_nat_nn N)]
      exact real_le_iff.mpr le)
  have smn : G.Small (HFin n) := small_hFin mn
  have : HFinite (HFin n) := finite_fin n
  have hne : Nonempty (HFin n) := ⟨(hFin_of_lt pos).choose⟩
  obtain ⟨u, hu⟩ := hf
  have hdiff_app : ∃ v, Approx (I := HFin n) (fun i => f (hval i + 1) - f (hval i)) v := by
    obtain ⟨u1, hu1⟩ := internalComp ⟨u, rfl⟩
      (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) 1))
    obtain ⟨u0, hu0⟩ := internalComp ⟨u, rfl⟩ (hval_internal n)
    exact approx_sub
      ⟨u1, fun i => by rw [← congrFun hu1 i]; exact hu _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u0, fun i => by rw [← congrFun hu0 i]; exact hu _ (hFin_val_lt i).le⟩
  obtain ⟨i, hi⟩ := exists_max_approx hdiff_app hne
  have hlt_N : hval i < N := lt_of_lt_of_le (hFin_val_lt i) le
  obtain ⟨b, hb⟩ := hFin_of_lt hlt_N
  refine ⟨b, by rw [hb]; exact hFin_val_lt i, ?_⟩
  rw [hb, ← hsum_hFin_step mn hu]
  refine (hsum_le smn hdiff_app (approx_const_PB (HFin n) _) hi).trans ?_
  rw [hsum_const smn, card_fin]

theorem tiny_span {n : Hy ℕ} (le : n ≤ N) (m : W1.Grow accuracy.v (hnatToReal n) (hnatToReal J))
    (f : Hy ℕ → G.R) (hf : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (f k).val)
    (step : ∀ i : Bank, hval i < n → W1.Much (aim G).val (res G (hnatToReal J) * (f (hval i + 1) - f (hval i))).val 1) :
    W1.AlmostEq (aim G).val (f n).val (f 0).val := by
  have h0_le : (0 : Hy ℕ) ≤ n := nat_zero_le n
  rcases h0_le.eq_or_lt with h0 | pos
  · rw [← h0]; exact almostEq_refl _ _
  obtain ⟨i, ha, hu⟩ := gain_step pos le f hf
  have hneg_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (-f k).val := by
    obtain ⟨u, hu'⟩ := hf
    obtain ⟨un, hun⟩ := internalComp (unaryInternalP Neg.neg (internalId (fixed ℝ))) ⟨u, rfl⟩
    refine ⟨un, fun k hk => ?_⟩
    rw [← congrFun hun k]
    have h1 := hu' k hk
    have hneg_eq : -f k = res G (-(f k).val) :=
      ((res_neg_of_mod (mod_mem (f k).property)).trans (congrArg Neg.neg (res_val (f k)))).symm
    rw [hneg_eq]
    have ht1 : G.Tiny (-ieval u k - -(f k).val) := by
      have := tiny_neg h1
      rwa [neg_sub, show (f k).val - ieval u k = -ieval u k - -(f k).val by ring] at this
    have ht2 : G.Tiny (-(f k).val - (res G (-(f k).val)).val) := res_approx (mod_neg (mod_mem (f k).property))
    change G.Tiny (-ieval u k - (res G (-(f k).val)).val)
    rw [show -ieval u k - (res G (-(f k).val)).val =
        (-ieval u k - -(f k).val) + (-(f k).val - (res G (-(f k).val)).val) by ring]
    exact tiny_add ht1 ht2
  obtain ⟨k, hb, hv⟩ := gain_step pos le (fun x => -f x) hneg_app
  rw [neg_sub_neg, neg_sub_neg] at hv
  -- `res G n / res G J ≼[aim G] 1`!
  have hJ_pos : (0 : Hy ℝ) < hnatToReal J := lt_of_lt_of_le (by norm_num) (q_ge_two 505000000)
  have hJ_inv : (res G (hnatToReal J))⁻¹ = res G (hnatToReal J)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← res_mul_of_mod (q_mod_deep (i := 505000000) (by omega)) (q_inv_mod_deep G 505000000),
      mul_inv_cancel₀ hJ_pos.ne', res_one G]
  have hratio : W1.Grow (aim G).val (res G (hnatToReal n) * (res G (hnatToReal J))⁻¹).val 1 := by
    have hr_real : W1.Grow accuracy.v (hnatToReal n * (hnatToReal J)⁻¹) 1 := by
      obtain ⟨c, hc⟩ := m
      refine ⟨c, ?_⟩
      rw [abs_one, mul_one, abs_mul, abs_of_pos (inv_pos.mpr hJ_pos)]
      rw [abs_of_nonneg (real_nat_nn J)] at hc
      rw [← mul_le_mul_iff_left₀ hJ_pos, mul_assoc, inv_mul_cancel₀ hJ_pos.ne', mul_one]
      exact hc
    have hr_aim : W1.Grow (aim G).val (hnatToReal n * (hnatToReal J)⁻¹) 1 :=
      grow_changeBase (ErXtrClean.XTR.Lab.res_growth (G := G) (accuracy_mod_deep G)).2 hr_real
    have mn : G.Mod (hnatToReal n) := mod_of_abs_le (Deck.bank_mod_deep G) (by
      rw [abs_of_nonneg (real_nat_nn n), abs_of_nonneg (real_nat_nn N)]; exact real_le_iff.mpr le)
    rw [hJ_inv, ← res_mul_of_mod mn (q_inv_mod_deep G 505000000)]
    exact grow_res_of_mod_L (mod_mul mn (q_inv_mod_deep G 505000000)) hr_aim
  have hmul_step (idx : Bank) (hlt : hval idx < n) :
      W1.Much (aim G).val (res G (hnatToReal n) * (f (hval idx + 1) - f (hval idx))).val 1 := by
    have hrew : res G (hnatToReal n) * (f (hval idx + 1) - f (hval idx)) =
        (res G (hnatToReal n) * (res G (hnatToReal J))⁻¹) * (res G (hnatToReal J) * (f (hval idx + 1) - f (hval idx))) := by
      have hne : res G (hnatToReal J) ≠ 0 := by
        intro h0
        have h1 : res G (hnatToReal J) * (res G (hnatToReal J))⁻¹ = 1 := by
          rw [hJ_inv, ← res_mul_of_mod (q_mod_deep (i := 505000000) (by omega)) (q_inv_mod_deep G 505000000),
            mul_inv_cancel₀ hJ_pos.ne', res_one G]
        rw [h0, zero_mul] at h1; exact zero_ne_one h1
      field_simp [hne]
    rw [hrew, mul_comm]
    exact much_mul_res_grow_L (step idx hlt) hratio
  have hup := hmul_step i ha
  have hdn := hmul_step k hb
  -- `-(res n * (f(k+1) - f(k))) ≤ f n - f 0 ≤ res n * (f(i+1) - f(i))`
  have hsub_m : W1.Much (aim G).val (f n - f 0).val 1 := by
    rcases le_total 0 (f n - f 0) with hnn | hnp
    · exact much_of_res_le_L hnn hu hup
    · have hnn2 : 0 ≤ f 0 - f n := sub_nonneg.mpr (sub_nonpos.mp hnp)
      have hdn' : W1.Much (aim G).val (-(res G (hnatToReal n) * (f (hval k + 1) - f (hval k)))).val 1 := by
        have hneg_eq : -(res G (hnatToReal n) * (f (hval k + 1) - f (hval k))) =
            res G (-(res G (hnatToReal n) * (f (hval k + 1) - f (hval k))).val) :=
          ((res_neg_of_mod (mod_mem (res G (hnatToReal n) * (f (hval k + 1) - f (hval k))).property)).trans
            (congrArg Neg.neg (res_val _))).symm
        rw [hneg_eq]
        exact much_res_val_L (mod_neg (mod_mem (res G (hnatToReal n) * (f (hval k + 1) - f (hval k))).property)) (much_neg hdn)
      have hle2 : f 0 - f n ≤ -(res G (hnatToReal n) * (f (hval k + 1) - f (hval k))) := by
        have : res G (hnatToReal n) * (f (hval k) - f (hval k + 1)) =
            -(res G (hnatToReal n) * (f (hval k + 1) - f (hval k))) := by ring
        rwa [← this]
      have hm2 := much_of_res_le_L hnn2 hle2 hdn'
      have hneg_eq : f n - f 0 = -(f 0 - f n) := by ring
      rw [hneg_eq]
      have hneg_eq2 : -(f 0 - f n) = res G (-(f 0 - f n).val) :=
        ((res_neg_of_mod (mod_mem (f 0 - f n).property)).trans (congrArg Neg.neg (res_val _))).symm
      rw [hneg_eq2]; exact much_res_val_L (mod_neg (mod_mem (f 0 - f n).property)) (much_neg hm2)
  exact almostEq_of_res_sub_L hsub_m

theorem mask_avg {n : Hy ℕ} (le : n ≤ N) :
    let _ : HFinite Bank := finite_fin bankSize
    ErXtrClean.ravg (fun i : Bank => if hval i < n then (1 : G.R) else 0) =
      pool.cash G * res G (hnatToReal n) := by
  dsimp only
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  have happ : ∃ u, Approx (I := Bank) (fun i => if hval i < n then (1 : G.R) else 0) u := by
    have hpred := internal_nat_lt (hval_internal N) (internalConst Bank (B := fixed ℕ) n)
    obtain ⟨u, hu⟩ := internal_ite_real_pred hpred (internalConst Bank (B := fixed ℝ) 1) (internalConst Bank (B := fixed ℝ) 0)
    refine ⟨u, fun i => ?_⟩
    rw [← congrFun hu i]; dsimp only
    by_cases h : hval i < n
    · rw [ite_eq_left h, ite_eq_left h, ← res_one G]; exact res_approx (mod_one G)
    · rw [ite_eq_right h, ite_eq_right h, ← res_zero G]; exact res_approx (mod_zero G)
  rw [Deck.bank_avg _ happ]; congr 1
  have hsum_eq : hsum (I := Bank) (fun i => if hval i < n then (1 : G.R) else 0) = res G (hnatToReal n) := by
    have mn : G.Mod (hnatToReal n) := mod_of_abs_le (Deck.bank_mod_deep G) (by
      rw [abs_of_nonneg (real_nat_nn n), abs_of_nonneg (real_nat_nn N)]; exact real_le_iff.mpr le)
    -- Split `hsum` over `Bank` into `hsum` over `HFin n`!
    -- Easiest via `hsum_hFin_step` on `g k := res G (hnatToReal (min k n))`!
    let g (k : Hy ℕ) : G.R := res G (hnatToReal (min k n))
    have hg_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ N → G.EqMod (ieval u k) (g k).val := by
      have hmin := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => min a b) (internalId (fixed ℕ)) (internalConst (fixed ℕ) (B := fixed ℕ) n)
      obtain ⟨u, hu⟩ := internalComp (unaryInternalP (fun k : ℕ => (k : ℝ)) (internalId (fixed ℕ))) hmin
      refine ⟨u, fun k hk => ?_⟩
      rw [← congrFun hu k]
      have hm_k : G.Mod (hnatToReal (min k n)) :=
        mod_of_abs_le mn (by
          rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _)]
          exact real_le_iff.mpr (min_le_right _ _))
      exact res_approx hm_k
    have hstep (i : Bank) : (if hval i < n then (1 : G.R) else 0) = g (hval i + 1) - g (hval i) := by
      unfold g
      by_cases h : hval i < n
      · rw [ite_eq_left h, min_eq_left (nat_succ_le_of_lt h), min_eq_left h.le, real_add_nat, real_one_nat]
        have hmi : G.Mod (hnatToReal (hval i)) :=
          mod_of_abs_le mn (by rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _)]; exact real_le_iff.mpr h.le)
        rw [res_add_of_mod hmi (mod_one G), res_one G]; ring
      · rw [ite_eq_right h]
        have hge : n ≤ hval i := not_lt.mp h
        have hge1 : n ≤ hval i + 1 := hge.trans (nat_le_succ _)
        rw [min_eq_right hge1, min_eq_right hge, sub_self]
    have hfn : (fun i : Bank => if hval i < n then (1 : G.R) else 0) = fun i => g (hval i + 1) - g (hval i) :=
      funext hstep
    rw [hfn, hsum_hFin_step (Deck.bank_mod_deep G) hg_app.choose_spec]
    unfold g
    rw [min_eq_right le, min_eq_left (nat_zero_le n), real_zero_nat_L, res_zero G, sub_zero]
  exact hsum_eq

theorem prefix_avg {f : Bank → G.R} (hf : ∃ u, Approx (I := Bank) f u)
    (m : ∀ i : Bank, W1.Grow (jGoal G).val (f i).val 1)
    (i : Bank) (p : W1.Grow (Q 505000000) (hnatToReal (hval i)) 1)
    (eq : ∀ k : Bank, hval i ≤ hval k → W1.AlmostEq (jGoal G).val (f i).val (f k).val) :
    let _ : HFinite Bank := finite_fin bankSize
    W1.AlmostEq (jGoal G).val (f i).val (ErXtrClean.ravg f).val := by
  dsimp only
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  have habs_app : ∃ u, Approx (I := Bank) (fun j => |f j - f i|) u := by
    obtain ⟨u, hu⟩ := approx_sub hf (approx_const_PB Bank (f i))
    obtain ⟨ua, hua⟩ := internalComp (unaryInternalP (fun r : ℝ => |r|) (internalId (fixed ℝ))) ⟨u, rfl⟩
    refine ⟨ua, fun j => ?_⟩
    rw [← congrFun hua j]; dsimp only
    have h1 := hu j
    have hyabs : hyMap (fun r : ℝ => |r|) (ieval u j) = |ieval u j| := by
      obtain ⟨st, fx, hfx⟩ := hy_single_germ (ieval u j)
      rw [← hfx, hyMap_germ]
      change germ st (fun k => |fx k|) = hyMap₂ max (germ st fx) (hyMap Neg.neg (germ st fx))
      rw [hyMap_germ, hyMap₂_germ]
      exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
    have habs_eq : |f j - f i| = res G |(f j - f i).val| := by
      rcases le_total 0 (f j - f i) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (show (0 : Hy ℝ) ≤ (f j - f i).val from h), res_val]
      · rw [abs_of_nonpos h, abs_of_nonpos (show (f j - f i).val ≤ 0 from h)]
        exact ((res_neg_of_mod (mod_mem (f j - f i).property)).trans (congrArg Neg.neg (res_val (f j - f i)))).symm
    rw [hyabs, habs_eq]
    have ht1 : G.Tiny (|ieval u j| - |(f j - f i).val|) :=
      tiny_of_abs_le h1 (abs_abs_sub_abs_le _ _)
    have ht2 : G.Tiny (|(f j - f i).val| - (res G |(f j - f i).val|).val) :=
      res_approx (mod_abs (mod_mem (f j - f i).property))
    change G.Tiny (|ieval u j| - (res G |(f j - f i).val|).val)
    rw [show |ieval u j| - (res G |(f j - f i).val|).val =
        (|ieval u j| - |(f j - f i).val|) + (|(f j - f i).val| - (res G |(f j - f i).val|).val) by ring]
    exact tiny_add ht1 ht2
  obtain ⟨u, hmax⟩ := exists_max_approx habs_app nonempty_bank
  let w (j : Bank) : G.R := if hval j < hval i then 1 else 0
  have hw_app : ∃ v, Approx (I := Bank) w v := by
    have hpred := internal_nat_lt (hval_internal N) (internalConst Bank (B := fixed ℕ) (hval i))
    obtain ⟨v, hv⟩ := internal_ite_real_pred hpred (internalConst Bank (B := fixed ℝ) 1) (internalConst Bank (B := fixed ℝ) 0)
    refine ⟨v, fun j => ?_⟩
    rw [← congrFun hv j]; unfold w
    by_cases h : hval j < hval i
    · rw [ite_eq_left h, ite_eq_left h, ← res_one G]; exact res_approx (mod_one G)
    · rw [ite_eq_right h, ite_eq_right h, ← res_zero G]; exact res_approx (mod_zero G)
  -- `ravg (fun k => f k - f i) = ravg (head) + ravg (tail)`!
  let tail_fn (k : Bank) : G.R := if hval k < hval i then 0 else f k - f i
  have htail_app : ∃ v, Approx (I := Bank) tail_fn v := by
    have hpred := internal_nat_lt (hval_internal N) (internalConst Bank (B := fixed ℕ) (hval i))
    obtain ⟨us, hus⟩ := approx_sub hf (approx_const_PB Bank (f i))
    obtain ⟨v, hv⟩ := internal_ite_real_pred hpred (internalConst Bank (B := fixed ℝ) 0) ⟨us, rfl⟩
    refine ⟨v, fun k => ?_⟩
    rw [← congrFun hv k]; unfold tail_fn
    by_cases h : hval k < hval i
    · rw [ite_eq_left h, ite_eq_left h, ← res_zero G]; exact res_approx (mod_zero G)
    · rw [ite_eq_right h, ite_eq_right h]; exact hus k
  have htail_m : W1.AlmostEq (jGoal G).val (ErXtrClean.ravg tail_fn).val (0 : G.R).val := by
    rw [← PlayBand.ravg_const (I := Bank) (0 : G.R)]
    refine almostEq_ravg htail_app (approx_const_PB Bank 0) fun k => ?_
    unfold tail_fn; by_cases h : hval k < hval i
    · rw [ite_eq_left h]; exact almostEq_refl _ _
    · rw [ite_eq_right h]
      have h1 := almostEq_symm_L (eq k (not_lt.mp h))
      have h2 := res_sub_of_almostEq_L h1
      have h0 : G.Tiny (0 : G.R).val := by
        rw [← res_zero G]; have := tiny_neg (res_approx (mod_zero G)); rwa [zero_sub, neg_neg] at this
      have h3 := much_add h2 (much_of_tiny_mod (mod_mem (jGoal G).property) (tiny_neg h0))
      have heq : (f k - f i).val + -(0 : G.R).val = (f k - f i).val - (0 : G.R).val := (sub_eq_add_neg _ _).symm
      rwa [heq] at h3
  have ha_le : ErXtrClean.ravg f - f i ≤ |f u - f i| * ErXtrClean.ravg w + ErXtrClean.ravg tail_fn := by
    have hsub : ErXtrClean.ravg f - f i = ErXtrClean.ravg (fun k => f k - f i) := by
      rw [ravg_sub hf (approx_const_PB Bank (f i)), PlayBand.ravg_const (I := Bank) (f i)]
    rw [hsub, ← ravg_mul |f u - f i| hw_app, ← ravg_add (approx_mul _ hw_app) htail_app]
    refine ravg_mono (approx_sub hf (approx_const_PB Bank (f i))) (approx_add (approx_mul _ hw_app) htail_app) fun k => ?_
    unfold w tail_fn
    by_cases h : hval k < hval i
    · rw [ite_eq_left h, ite_eq_left h, mul_one, add_zero]
      exact (le_abs_self _).trans (hmax k)
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add]
  have hb_le : f i - ErXtrClean.ravg f ≤ |f u - f i| * ErXtrClean.ravg w - ErXtrClean.ravg tail_fn := by
    have hsub : f i - ErXtrClean.ravg f = ErXtrClean.ravg (fun k => f i - f k) := by
      rw [ravg_sub (approx_const_PB Bank (f i)) hf, PlayBand.ravg_const (I := Bank) (f i)]
    rw [hsub, ← ravg_mul |f u - f i| hw_app, ← ravg_sub (approx_mul _ hw_app) htail_app]
    refine ravg_mono (approx_sub (approx_const_PB Bank (f i)) hf) (approx_sub (approx_mul _ hw_app) htail_app) fun k => ?_
    unfold w tail_fn
    by_cases h : hval k < hval i
    · rw [ite_eq_left h, ite_eq_left h, mul_one, sub_zero]
      have h1 : f i - f k ≤ |f k - f i| := by
        have := neg_le_abs (f k - f i); linarith only [this]
      exact h1.trans (hmax k)
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_sub, neg_sub]
  have hc : W1.Much (jGoal G).val (ErXtrClean.ravg w).val 1 := by
    unfold w; rw [mask_avg (hFin_val_lt i).le]
    have hm1 : W1.Much (Q 505000000) ((Q 506000000)⁻¹ * hnatToReal (hval i)) 1 :=
      much_mul_grow (q_inv_much_of_lt (i := 505000000) (j := 506000000) (by omega)) p
    have hm2 := much_change (grow_val_res_L (q_mod_deep (G := G) (i := 505000000) (by decide))) hm1
    have hmi : G.Mod (hnatToReal (hval i)) :=
      mod_of_abs_le (Deck.bank_mod_deep G) (by
        rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn N)]
        exact real_le_iff.mpr (hFin_val_lt i).le)
    have heq : pool.cash G * res G (hnatToReal (hval i)) = res G ((Q 506000000)⁻¹ * hnatToReal (hval i)) := by
      unfold Gain.cash; rw [pool_val, ← res_mul_of_mod (q_inv_mod_deep G 506000000) hmi]
    rw [heq]; exact much_res_val_L (mod_mul (q_inv_mod_deep G 506000000) hmi) hm2
  have hmax_gr : W1.Grow (jGoal G).val |f u - f i|.val 1 := by
    have hsub_gr : W1.Grow (jGoal G).val (f u - f i).val 1 := by
      have hnb : W1.Grow (jGoal G).val (-(f i).val) 1 := by obtain ⟨c, hc⟩ := m i; exact ⟨c, by rwa [abs_neg]⟩
      have heq : f u - f i = res G ((f u).val - (f i).val) :=
        ((res_sub_of_mod (mod_mem (f u).property) (mod_mem (f i).property)).trans
          (congrArg₂ (· - ·) (res_val (f u)) (res_val (f i)))).symm
      rw [heq]
      exact grow_res_of_mod_L (mod_sub (mod_mem (f u).property) (mod_mem (f i).property))
        (by rw [sub_eq_add_neg]; exact grow_add (m u) hnb)
    rcases le_total 0 (f u - f i) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      have hneg : -(f u - f i) = res G (-(f u - f i).val) :=
        ((res_neg_of_mod (mod_mem (f u - f i).property)).trans (congrArg Neg.neg (res_val (f u - f i)))).symm
      rw [hneg]
      obtain ⟨c, hc⟩ := hsub_gr
      exact grow_res_of_mod_L (mod_neg (mod_mem (f u - f i).property)) ⟨c, by rwa [abs_neg]⟩
  have hterm1 : W1.Much (jGoal G).val (|f u - f i| * ErXtrClean.ravg w).val 1 := by
    rw [mul_comm]; exact much_mul_res_grow_L hc hmax_gr
  have hterm2 : W1.Much (jGoal G).val (ErXtrClean.ravg tail_fn).val 1 := by
    have h0 : G.Tiny (0 : G.R).val := by
      rw [← res_zero G]; have := tiny_neg (res_approx (mod_zero G)); rwa [zero_sub, neg_neg] at this
    have h1 := much_add htail_m (much_of_tiny_mod (mod_mem (jGoal G).property) h0)
    rwa [sub_add_cancel] at h1
  have hadd_m : W1.Much (jGoal G).val (|f u - f i| * ErXtrClean.ravg w + ErXtrClean.ravg tail_fn).val 1 :=
    much_add_res_L hterm1 hterm2
  have hsub_m' : W1.Much (jGoal G).val (|f u - f i| * ErXtrClean.ravg w - ErXtrClean.ravg tail_fn).val 1 :=
    much_sub_res_L hterm1 hterm2
  have hres_m : W1.Much (jGoal G).val (f i - ErXtrClean.ravg f).val 1 := by
    rcases le_total 0 (f i - ErXtrClean.ravg f) with hnn | hnp
    · exact much_of_res_le_L hnn hb_le hsub_m'
    · have hnn2 : 0 ≤ ErXtrClean.ravg f - f i := sub_nonneg.mpr (sub_nonpos.mp hnp)
      have hm2 := much_of_res_le_L hnn2 ha_le hadd_m
      have heq : f i - ErXtrClean.ravg f = -(ErXtrClean.ravg f - f i) := by ring
      rw [heq]
      have hneg : -(ErXtrClean.ravg f - f i) = res G (-(ErXtrClean.ravg f - f i).val) :=
        ((res_neg_of_mod (mod_mem (ErXtrClean.ravg f - f i).property)).trans (congrArg Neg.neg (res_val _))).symm
      rw [hneg]; exact much_res_val_L (mod_neg (mod_mem (ErXtrClean.ravg f - f i).property)) (much_neg hm2)
  exact almostEq_of_res_sub_L hres_m

end PlaySpan

/-! ## 3. `Play/Local` & `Play/Curves`: Local Gaussian Heat Comparison and Curves -/

section PlayLocal

private theorem germ_add_L (j : Stage) (f g : Sample → ℝ) :
    germ j f + germ j g = germ j (fun k => f k + g k) := hyMap₂_germ (· + ·) j f g
private theorem germ_sub_L (j : Stage) (f g : Sample → ℝ) :
    germ j f - germ j g = germ j (fun k => f k - g k) := hyMap₂_germ (· - ·) j f g
private theorem germ_mul_L (j : Stage) (f g : Sample → ℝ) :
    germ j f * germ j g = germ j (fun k => f k * g k) := hyMap₂_germ (· * ·) j f g
private theorem germ_div_L (j : Stage) (f g : Sample → ℝ) :
    germ j f / germ j g = germ j (fun k => f k / g k) := hyMap₂_germ (· / ·) j f g
private theorem germ_min_L (j : Stage) (f g : Sample → ℝ) :
    min (germ j f) (germ j g) = germ j (fun k => min (f k) (g k)) := hyMap₂_germ min j f g
private theorem germ_sq_L (j : Stage) (f : Sample → ℝ) :
    germ j f ^ 2 = germ j (fun k => f k ^ 2) := by
  rw [sq, germ_mul_L]; exact germ_eq.mpr (Eventually.of_forall fun k => (sq (f k)).symm)
private theorem germ_abs_L (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)
private theorem htail_germ_L (j : Stage) (fs fx : Sample → ℝ) :
    htail (germ j fs) (germ j fx) = germ j (fun k => W3.Normal.tail (fs k) (fx k)) :=
  hyMap₂_germ W3.Normal.tail j fs fx
private theorem howe_germ_L (j : Stage) (fs fx : Sample → ℝ) :
    howe (germ j fs) (germ j fx) = germ j (fun k => W3.Normal.owe (fs k) (fx k)) :=
  hyMap₂_germ W3.Normal.owe j fs fx
private theorem hcdf_germ_L (j : Stage) (fs fx : Sample → ℝ) :
    hcdf (germ j fs) (germ j fx) = germ j (fun k => PlayTaylor.curve (fs k) (fx k)) :=
  hyMap₂_germ PlayTaylor.curve j fs fx

private theorem hsqrt_sq_L {x : Hy ℝ} (hx : 0 ≤ x) : hsqrt x ^ 2 = x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  have hnn : ∀ᶠ k in base j, 0 ≤ fx k := by
    rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hx
    exact (hyPred₂_iff (· ≤ ·)).mp hx
  change hyMap Real.sqrt (germ j fx) ^ 2 = germ j fx
  rw [hyMap_germ, germ_sq_L]
  exact germ_eq.mpr (hnn.mono fun k hk => Real.sq_sqrt hk)

private theorem htail_taylor {s : Hy ℝ} (hs : 0 < s) (x y : Hy ℝ) :
    |htail s (x + y) ^ 2 - htail s x ^ 2 - 2 * y * howe s x - hcdf s x * y ^ 2| ≤
      min 1 (2 * |y| / s) * y ^ 2 := by
  obtain ⟨j1, fs, fx, hfs, hfx⟩ := hy_pair_germ s x
  obtain ⟨j2, fy, hfy⟩ := hy_single_germ y
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hs' : s = germ q1.stage (fun k => fs (q1 k)) :=
    hfs.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fs).symm)
  have hx' : x = germ q1.stage (fun k => fx (q1 k)) :=
    hfx.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fx).symm)
  have hy' : y = germ q1.stage (fun k => fy (q2 k)) :=
    hfy.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q2 fy).symm)
  have hpos_ev : ∀ᶠ k in base q1.stage, 0 < fs (q1 k) := by
    rw [hs', show (0 : Hy ℝ) = germ q1.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hs
    exact (hyPred₂_iff (· < ·)).mp hs
  rw [hs', hx', hy',
    show (2 : Hy ℝ) = germ q1.stage (fun _ => (2 : ℝ)) from (germ_const _ _).symm,
    show (1 : Hy ℝ) = germ q1.stage (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
  simp only [germ_add_L, htail_germ_L, howe_germ_L, hcdf_germ_L, germ_sq_L, germ_mul_L,
    germ_sub_L, germ_abs_L, germ_div_L, germ_min_L]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hpos_ev.mono fun k hk => PlayTaylor.taylor hk (fx (q1 k)) (fy (q2 k)))

private theorem htail_heat {s : Hy ℝ} (hs : 0 < s) (x a r : Hy ℝ) (e : a ^ 2 + s ^ 2 = r ^ 2) :
    |htail r x ^ 2 - htail s x ^ 2 - hcdf s x * a ^ 2| ≤ std taylorC * (|a| / s) * a ^ 2 := by
  obtain ⟨j1, fs, fx, hfs, hfx⟩ := hy_pair_germ s x
  obtain ⟨j2, fa, fr, hfa, hfr⟩ := hy_pair_germ a r
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hs' : s = germ q1.stage (fun k => fs (q1 k)) :=
    hfs.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fs).symm)
  have hx' : x = germ q1.stage (fun k => fx (q1 k)) :=
    hfx.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fx).symm)
  have ha' : a = germ q1.stage (fun k => fa (q2 k)) :=
    hfa.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q2 fa).symm)
  have hr' : r = germ q1.stage (fun k => fr (q2 k)) :=
    hfr.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q2 fr).symm)
  have hpos_ev : ∀ᶠ k in base q1.stage, 0 < fs (q1 k) := by
    rw [hs', show (0 : Hy ℝ) = germ q1.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hs
    exact (hyPred₂_iff (· < ·)).mp hs
  have he_ev : ∀ᶠ k in base q1.stage, fa (q2 k) ^ 2 + fs (q1 k) ^ 2 = fr (q2 k) ^ 2 := by
    rw [hs', ha', hr', germ_sq_L, germ_sq_L, germ_sq_L, germ_add_L] at e
    exact germ_eq.mp e
  rw [hs', hx', ha', hr', show std taylorC = germ q1.stage (fun _ => taylorC) from (germ_const _ _).symm]
  simp only [htail_germ_L, hcdf_germ_L, germ_sq_L, germ_mul_L, germ_sub_L, germ_abs_L, germ_div_L]
  exact (hyPred₂_iff (· ≤ ·)).mpr ((hpos_ev.and he_ev).mono fun k ⟨hk, hek⟩ =>
    PlayTaylor.heat hk (fx (q1 k)) (fa (q2 k)) (fr (q2 k)) hek)

private theorem peel_square_L {b y : Hy ℝ} (hb : 0 ≤ b) (hy : b < |y|) :
    y ^ 2 ≤ 4 * peel b y ^ 2 := by
  unfold peel
  rw [abs_of_nonneg hb]
  rcases le_total 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy
    have h1 : 0 ≤ y - b / 2 := by linarith only [hy, hb]
    have h2 : 0 ≤ y + b / 2 := by linarith only [h0, hb]
    rw [max_eq_right h1, min_eq_left h2, add_zero]
    have h3 : y / 2 ≤ y - b / 2 := by linarith only [hy]
    nlinarith only [h3, h0]
  · rw [abs_of_nonpos h0] at hy
    have h1 : y - b / 2 ≤ 0 := by linarith only [h0, hb]
    have h2 : y + b / 2 ≤ 0 := by linarith only [hy, hb]
    rw [max_eq_left h1, min_eq_right h2, zero_add]
    have h3 : -y / 2 ≤ -(y + b / 2) := by linarith only [hy]
    nlinarith only [h3, h0]

private theorem shifted {s t : Hy ℝ} (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (hnatToReal J * t ^ 2)) (x y : Hy ℝ) :
    |htail s (x + t * y) ^ 2 - htail s x ^ 2 - 2 * t * y * howe s x -
        hcdf s x * (t ^ 2 * Deck.squareVal y)| ≤
      t ^ 2 * (δ⁻¹ + 8 * peel clip y ^ 2) := by
  have hδ := δ_pos
  have pos : 0 < s := (inv_pos.mpr hδ).trans_le hs
  have e : |htail s (x + t * y) ^ 2 - htail s x ^ 2 - 2 * t * y * howe s x - hcdf s x * (t ^ 2 * y ^ 2)| ≤
      min 1 (2 * |t * y| / s) * (t ^ 2 * y ^ 2) := by
    have h1 := htail_taylor pos x (t * y)
    rwa [mul_pow, ← mul_assoc 2 t y] at h1
  by_cases k : |y| ≤ clip
  · unfold Deck.squareVal; rw [min_eq_left k, sq_abs]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    -- `min 1 (2 * |t * y| / s) * y ^ 2 ≤ δ⁻¹ ≤ δ⁻¹ + 8 * peel clip y ^ 2`
    have hbd1 : min 1 (2 * |t * y| / s) * y ^ 2 ≤ (2 * |t| * clip ^ 3) * δ := by
      have hmin : min 1 (2 * |t * y| / s) ≤ 2 * |t * y| / s := min_le_right _ _
      have hs_inv : s⁻¹ ≤ δ := by
        rw [inv_le_comm₀ pos hδ]; exact hs
      have h1 : 2 * |t * y| / s * y ^ 2 ≤ (2 * |t| * |y| * δ) * y ^ 2 := by
        rw [div_eq_mul_inv, abs_mul]
        have := mul_le_mul_of_nonneg_left hs_inv (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg t)) (abs_nonneg y))
        exact mul_le_mul_of_nonneg_right (by linarith only [this]) (sq_nonneg y)
      have hy3 : |y| * y ^ 2 ≤ clip ^ 3 := by
        rw [← sq_abs y]
        have hnn : 0 ≤ |y| := abs_nonneg y
        have hcl : 0 ≤ clip := (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le
        have h2 : |y| ^ 2 ≤ clip ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hcl]; exact k)
        nlinarith only [k, h2, hnn, hcl]
      have h2 : (2 * |t| * |y| * δ) * y ^ 2 ≤ (2 * |t| * clip ^ 3) * δ := by
        have hmul := mul_le_mul_of_nonneg_left hy3 (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg t)) hδ.le)
        linarith only [hmul]
      exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg y)).trans (h1.trans h2)
    have hbd2 : (2 * |t| * clip ^ 3) * δ ≤ δ⁻¹ := by
      -- Square both sides: `4 * t^2 * clip^6 * δ^2 ≤ δ⁻²`, i.e. `4 * (J * t^2) * clip^6 * δ^4 ≤ J`!
      have hJ_pos : (0 : Hy ℝ) < hnatToReal J := lt_of_lt_of_le (by norm_num) (q_ge_two 505000000)
      have hmod : (W3.XTR.qScale 504000001 (by decide)).Mod (4 * (hnatToReal J * t ^ 2) * clip ^ 6 * δ ^ 4) := by
        have m4 : (W3.XTR.qScale 504000001 (by decide)).Mod 4 := by
          rw [show (4 : Hy ℝ) = 2 * 2 by norm_num]; exact mod_mul (mod_two _) (mod_two _)
        have mjt : (W3.XTR.qScale 504000001 (by decide)).Mod (hnatToReal J * t ^ 2) :=
          mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 504000001) (hi := by decide) (hj := by decide) (by decide)) small
        have mc : (W3.XTR.qScale 504000001 (by decide)).Mod clip := q_mod (i := 504000000) (j := 504000001) (by decide)
        have mδ : (W3.XTR.qScale 504000001 (by decide)).Mod δ := q_mod (i := 503500000) (j := 504000001) (by decide)
        have mc6 : (W3.XTR.qScale 504000001 (by decide)).Mod (clip ^ 6) := by
          rw [show clip ^ 6 = (clip ^ 2) * (clip ^ 2) * (clip ^ 2) by ring]
          exact mod_mul (mod_mul (mod_pow2 mc) (mod_pow2 mc)) (mod_pow2 mc)
        have mδ4 : (W3.XTR.qScale 504000001 (by decide)).Mod (δ ^ 4) := by
          rw [show δ ^ 4 = (δ ^ 2) * (δ ^ 2) by ring]
          exact mod_mul (mod_pow2 mδ) (mod_pow2 mδ)
        exact mod_mul (mod_mul (mod_mul m4 mjt) mc6) mδ4
      have hJ_big : 4 * (hnatToReal J * t ^ 2) * clip ^ 6 * δ ^ 4 ≤ hnatToReal J :=
        (le_abs_self _).trans (q_bound (i := 504000001) (j := 505000000) (hi := by decide) (by decide) hmod)
      have hsq : ((2 * |t| * clip ^ 3) * δ) ^ 2 ≤ (δ⁻¹) ^ 2 := by
        have h1 : 4 * t ^ 2 * clip ^ 6 * δ ^ 4 ≤ 1 := by
          rw [← mul_le_mul_iff_left₀ hJ_pos, one_mul]
          linarith only [hJ_big]
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hδ.le 2))
        have hL : ((2 * |t| * clip ^ 3) * δ) ^ 2 = 4 * t ^ 2 * clip ^ 6 * δ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
        have hR : 4 * t ^ 2 * clip ^ 6 * δ ^ 4 * (δ ^ 2)⁻¹ = 4 * t ^ 2 * clip ^ 6 * δ ^ 2 := by
          field_simp [hδ.ne']
        rw [hL, inv_pow]; linarith only [h2, hR]
      have hnn1 : 0 ≤ (2 * |t| * clip ^ 3) * δ :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg t))
          (pow_nonneg (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le 3)) hδ.le
      exact (abs_le_of_sq_le_sq' hsq (inv_nonneg.mpr hδ.le)).2
    linarith only [hbd1, hbd2, sq_nonneg (peel clip y)]
  · push Not at k
    have cp := hcdf_unit s x
    have hcl_nn : 0 ≤ clip := (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le
    have l1 : 0 ≤ hcdf s x * (t ^ 2 * Deck.squareVal y) :=
      mul_nonneg cp.1 (mul_nonneg (sq_nonneg t) (sq_nonneg _))
    have l2 : hcdf s x * (t ^ 2 * Deck.squareVal y) ≤ t ^ 2 * y ^ 2 := by
      refine (mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) (sq_nonneg _)) cp.2).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      have h1 : min |y| clip ≤ |y| := min_le_left _ _
      have h2 : 0 ≤ min |y| clip := le_min (abs_nonneg y) hcl_nn
      rw [← sq_abs y]; nlinarith only [h1, h2]
    have m : t ^ 2 * y ^ 2 ≤ t ^ 2 * (4 * peel clip y ^ 2) :=
      mul_le_mul_of_nonneg_left (peel_square_L hcl_nn k) (sq_nonneg t)
    have z := e.trans (mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) (sq_nonneg y)) (min_le_left _ _))
    have b1 : 0 ≤ hcdf s x * (t ^ 2 * y ^ 2) := mul_nonneg cp.1 (mul_nonneg (sq_nonneg t) (sq_nonneg y))
    have b2 : hcdf s x * (t ^ 2 * y ^ 2) ≤ t ^ 2 * y ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) (sq_nonneg y)) cp.2
    have hnn_d : 0 ≤ t ^ 2 * δ⁻¹ := mul_nonneg (sq_nonneg t) (inv_nonneg.mpr hδ.le)
    rw [abs_le] at z ⊢
    constructor <;> linarith only [m, l1, l2, z.1, z.2, b1, b2, hnn_d]

private theorem diffuse {s t r : Hy ℝ} (f : Fuel) (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (hnatToReal J * t ^ 2)) (x : Hy ℝ)
    (e : s ^ 2 + f.val * t ^ 2 = r ^ 2) :
    |htail r x ^ 2 - htail s x ^ 2 - hcdf s x * (f.val * t ^ 2)| ≤ t ^ 2 * δ⁻¹ := by
  have hδ := δ_pos
  have pos : 0 < s := (inv_pos.mpr hδ).trans_le hs
  let a := hsqrt f.val * t
  have eq : a ^ 2 = f.val * t ^ 2 := by
    unfold a; rw [mul_pow, hsqrt_sq_L f.pos.le]
  have step : a ^ 2 + s ^ 2 = r ^ 2 := by rw [eq, add_comm, e]
  rw [← eq]
  refine (htail_heat pos x a r step).trans ?_
  rw [eq, ← mul_assoc, mul_comm _ (t ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  -- `std taylorC * (|a| / s) * f.val ≤ δ⁻¹`
  have hJ_pos : (0 : Hy ℝ) < hnatToReal J := lt_of_lt_of_le (by norm_num) (q_ge_two 505000000)
  have hs_inv : s⁻¹ ≤ δ := (inv_le_comm₀ pos hδ).mpr hs
  have h1 : std taylorC * (|a| / s) * f.val ≤ std taylorC * |a| * δ * f.val := by
    rw [div_eq_mul_inv]
    have hC_nn : (0 : Hy ℝ) ≤ std taylorC := by
      rw [show (0 : Hy ℝ) = germ Stage.first (fun _ => (0 : ℝ)) from (germ_const _ _).symm,
        show std taylorC = germ Stage.first (fun _ => taylorC) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => taylorC_nonneg)
    have hnn := mul_nonneg hC_nn (abs_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hs_inv hnn
    have h3 := mul_le_mul_of_nonneg_right h2 f.pos.le
    linarith only [h3]
  refine h1.trans ?_
  -- Square both sides: `(std taylorC * |a| * δ * f.val)^2 = std taylorC^2 * f.val^3 * t^2 * δ^2 ≤ δ⁻²`!
  have hmod_C : accuracy.Mod (std taylorC) := by
    obtain ⟨k, hk⟩ := exists_nat_gt |taylorC|
    refine ⟨k, ?_⟩
    rw [abs_one, mul_one]
    have h2 : (2 : Hy ℝ) ^ k ≤ max 2 |accuracy.v| ^ k :=
      pow_le_pow_left₀ (by norm_num) (le_max_left _ _) k
    have hpow2 : (2 : Hy ℝ) ^ k = germ Stage.first (fun _ => (2 : ℝ) ^ k) := by
      clear hk h2; induction k with
      | zero => rw [pow_zero]; exact (germ_const _ _).symm
      | succ m ih =>
        rw [pow_succ, ih, show (2 : Hy ℝ) = germ Stage.first (fun _ => (2 : ℝ)) from (germ_const _ _).symm, germ_mul_L]
        exact germ_eq.mpr (Eventually.of_forall fun _ => (pow_succ (2 : ℝ) m).symm)
    have hlt : |std taylorC| ≤ (2 : Hy ℝ) ^ k := by
      rw [show std taylorC = germ Stage.first (fun _ => taylorC) from (germ_const _ _).symm, germ_abs_L, hpow2]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ =>
        hk.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le))
    exact hlt.trans h2
  have hmod_all : (W3.XTR.qScale 503500001 (by decide)).Mod
      (std taylorC ^ 2 * f.val ^ 3 * (hnatToReal J * t ^ 2) * δ ^ 4) := by
    have hord : accuracy ≤ W3.XTR.qScale 503500001 (by decide) :=
      ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 503500001) (hi := by decide) (hj := by decide) (by decide)
    have mC : (W3.XTR.qScale 503500001 (by decide)).Mod (std taylorC) := mod_of_scale_le hord hmod_C
    have mf : (W3.XTR.qScale 503500001 (by decide)).Mod f.val := mod_of_scale_le hord f.high
    have mjt : (W3.XTR.qScale 503500001 (by decide)).Mod (hnatToReal J * t ^ 2) := mod_of_scale_le hord small
    have mδ : (W3.XTR.qScale 503500001 (by decide)).Mod δ := q_mod (i := 503500000) (j := 503500001) (by decide)
    have mf3 : (W3.XTR.qScale 503500001 (by decide)).Mod (f.val ^ 3) := by
      rw [show f.val ^ 3 = f.val * (f.val ^ 2) by ring]; exact mod_mul mf (mod_pow2 mf)
    have mδ4 : (W3.XTR.qScale 503500001 (by decide)).Mod (δ ^ 4) := by
      rw [show δ ^ 4 = (δ ^ 2) * (δ ^ 2) by ring]; exact mod_mul (mod_pow2 mδ) (mod_pow2 mδ)
    exact mod_mul (mod_mul (mod_mul (mod_pow2 mC) mf3) mjt) mδ4
  have hJ_big : std taylorC ^ 2 * f.val ^ 3 * (hnatToReal J * t ^ 2) * δ ^ 4 ≤ hnatToReal J :=
    (le_abs_self _).trans (q_bound (i := 503500001) (j := 505000000) (hi := by decide) (by decide) hmod_all)
  have hsq : (std taylorC * |a| * δ * f.val) ^ 2 ≤ (δ⁻¹) ^ 2 := by
    have hL : (std taylorC * |a| * δ * f.val) ^ 2 = std taylorC ^ 2 * f.val ^ 3 * t ^ 2 * δ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, eq]; ring
    have hle1 : std taylorC ^ 2 * f.val ^ 3 * t ^ 2 * δ ^ 4 ≤ 1 := by
      rw [← mul_le_mul_iff_left₀ hJ_pos, one_mul]; linarith only [hJ_big]
    have hmul := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (pow_nonneg hδ.le 2))
    have hR : std taylorC ^ 2 * f.val ^ 3 * t ^ 2 * δ ^ 4 * (δ ^ 2)⁻¹ =
        std taylorC ^ 2 * f.val ^ 3 * t ^ 2 * δ ^ 2 := by field_simp [hδ.ne']
    rw [hL, inv_pow]; linarith only [hmul, hR]
  exact (abs_le_of_sq_le_sq' hsq (inv_nonneg.mpr hδ.le)).2

theorem local_heat {s t r : Hy ℝ} (f : Fuel) (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (hnatToReal J * t ^ 2)) (x y : Hy ℝ)
    (e : s ^ 2 + f.val * t ^ 2 = r ^ 2) :
    |htail s (x + t * y) ^ 2 - htail r x ^ 2 - 2 * t * (y * howe s x) -
        t ^ 2 * (Deck.squareVal y * hcdf s x - f.val * hcdf s x)| ≤
      t ^ 2 * (2 * δ⁻¹ + 8 * peel clip y ^ 2) := by
  have a := abs_le.mp (shifted hs small x y)
  have b := abs_le.mp (diffuse f hs small x e)
  rw [abs_le]
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

end PlayLocal

namespace Heat
variable (G : Scale) [PlayerDials.Deep G]

theorem htail_mono_L (s : Hy ℝ) {x y : Hy ℝ} (h : x ≤ y) : htail s x ≤ htail s y := by
  obtain ⟨j1, fx, fy, hfx, hfy⟩ := hy_pair_germ x y
  obtain ⟨j2, fs, hfs⟩ := hy_single_germ s
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hx' : x = germ q1.stage (fun k => fx (q1 k)) := hfx.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fx).symm)
  have hy' : y = germ q1.stage (fun k => fy (q1 k)) := hfy.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fy).symm)
  have hs' : s = germ q1.stage (fun k => fs (q2 k)) := hfs.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q2 fs).symm)
  rw [hx', hy'] at h
  have hev := (hyPred₂_iff (· ≤ ·)).mp h
  rw [hs', hx', hy', htail_germ_L, htail_germ_L]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hev.mono fun k hk => PlayTaylor.tail_mono (fs (q2 k)) hk)

private theorem howe_mono_L (s : Hy ℝ) {x y : Hy ℝ} (h : x ≤ y) : howe s x ≤ howe s y := by
  obtain ⟨j1, fx, fy, hfx, hfy⟩ := hy_pair_germ x y
  obtain ⟨j2, fs, hfs⟩ := hy_single_germ s
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hx' : x = germ q1.stage (fun k => fx (q1 k)) := hfx.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fx).symm)
  have hy' : y = germ q1.stage (fun k => fy (q1 k)) := hfy.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fy).symm)
  have hs' : s = germ q1.stage (fun k => fs (q2 k)) := hfs.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q2 fs).symm)
  rw [hx', hy'] at h
  have hev := (hyPred₂_iff (· ≤ ·)).mp h
  rw [hs', hx', hy', howe_germ_L, howe_germ_L]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hev.mono fun k hk => PlayTaylor.owe_mono (fs (q2 k)) hk)

private theorem hcdf_mono_L {s : Hy ℝ} (hs : 0 < s) {x y : Hy ℝ} (h : x ≤ y) : hcdf s x ≤ hcdf s y := by
  obtain ⟨j1, fx, fy, hfx, hfy⟩ := hy_pair_germ x y
  obtain ⟨j2, fs, hfs⟩ := hy_single_germ s
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hx' : x = germ q1.stage (fun k => fx (q1 k)) := hfx.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fx).symm)
  have hy' : y = germ q1.stage (fun k => fy (q1 k)) := hfy.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q1 fy).symm)
  have hs' : s = germ q1.stage (fun k => fs (q2 k)) := hfs.symm.trans (congrArg (germEquiv ℝ).symm (g_reidx q2 fs).symm)
  have hpos : ∀ᶠ k in base q1.stage, 0 < fs (q2 k) := by
    rw [hs', show (0 : Hy ℝ) = germ q1.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hs
    exact (hyPred₂_iff (· < ·)).mp hs
  rw [hx', hy'] at h
  have hev := (hyPred₂_iff (· ≤ ·)).mp h
  rw [hs', hx', hy', hcdf_germ_L, hcdf_germ_L]
  exact (hyPred₂_iff (· ≤ ·)).mpr ((hpos.and hev).mono fun k ⟨hp, hk⟩ => PlayTaylor.curve_mono hp hk)

theorem htail_mod {A : Scale} {s a : Hy ℝ} (ms : A.Mod s) (ma : A.Mod a) : A.Mod (htail s a) := by
  have h1 := htail_lip s a 0 0
  rw [htail_zero, max_self, sub_zero, sub_zero, sub_zero] at h1
  exact mod_of_abs_le (mod_add (mod_abs ms) (mod_abs ma)) (by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg a))]; exact h1)

private theorem howe_mod {A : Scale} {s a : Hy ℝ} (ms : A.Mod s) (ma : A.Mod a) : A.Mod (howe s a) := by
  have h1 := howe_lip s a 0 0
  have h0 : howe 0 0 = 0 := by
    unfold howe; rw [show (0 : Hy ℝ) = germ Stage.first (fun _ => (0 : ℝ)) from (germ_const _ _).symm, hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => by simp [W3.Normal.owe])
  rw [h0, sub_zero, sub_zero, sub_zero] at h1
  exact mod_of_abs_le (mod_add (mod_abs ms) (mod_abs ma)) (by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg a))]; exact h1)

def hot (a s : Hy ℝ) (m : accuracy.Mod a) (n : accuracy.Mod s) : Curve G where
  run x := htail s (x + a)
  mono _ _ h := htail_mono_L s (add_le_add h le_rfl)
  mod _ hx := htail_mod
    (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) n))
    (mod_add hx (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) m)))
  internal P _ hu := ErXtrClean.XTR.Scan.binaryInternal W3.Normal.tail
    (internalConst P.obj (B := fixed ℝ) s)
    (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) hu (internalConst P.obj (B := fixed ℝ) a))

theorem hotSoft (a s : Hy ℝ) (m : accuracy.Mod a) (n : accuracy.Mod s) {p : G.R}
    (k : W1.Grow p.val accuracy.v 1) : (hot G a s m n).Gentle p 1 where
  lip {x y} h := by
    change htail s (y + a) - htail s (x + a) ≤ 1 * (y - x)
    have h1 := (le_abs_self _).trans (htail_lip s (y + a) s (x + a))
    rw [sub_self, abs_zero, zero_add, add_sub_add_right_eq_sub, abs_of_nonneg (sub_nonneg.mpr h)] at h1
    linarith only [h1]
  small := grow_one _
  zero := by
    change W1.Grow p.val (htail s (0 + a)) 1
    rw [zero_add]
    exact grow_changeBase k (htail_mod n m)

def slope (a s : Hy ℝ) (m : accuracy.Mod a) (n : accuracy.Mod s) : Curve G where
  run x := howe s (x + a)
  mono _ _ h := howe_mono_L s (add_le_add h le_rfl)
  mod _ hx := howe_mod
    (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) n))
    (mod_add hx (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) m)))
  internal P _ hu := ErXtrClean.XTR.Scan.binaryInternal W3.Normal.owe
    (internalConst P.obj (B := fixed ℝ) s)
    (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) hu (internalConst P.obj (B := fixed ℝ) a))

theorem slopeSoft (a s : Hy ℝ) (m : accuracy.Mod a) (n : accuracy.Mod s) {p : G.R}
    (k : W1.Grow p.val accuracy.v 1) : (slope G a s m n).Gentle p 1 where
  lip {x y} h := by
    change howe s (y + a) - howe s (x + a) ≤ 1 * (y - x)
    have h1 := (le_abs_self _).trans (howe_lip s (y + a) s (x + a))
    rw [sub_self, abs_zero, zero_add, add_sub_add_right_eq_sub, abs_of_nonneg (sub_nonneg.mpr h)] at h1
    linarith only [h1]
  small := grow_one _
  zero := by
    change W1.Grow p.val (howe s (0 + a)) 1
    rw [zero_add]
    exact grow_changeBase k (howe_mod n m)

theorem slopeTame (a s : Hy ℝ) (m : accuracy.Mod a) (n : accuracy.Mod s) :
    (slope G a s m n).Tame (peak G) := by
  intro x hx
  have hk : W1.Grow (peak G).val accuracy.v 1 :=
    grow_changeBase (q_grow_peak (G := G) (i := 503000000) (by decide)) q503_grow_acc
  have h0 : W1.Grow (peak G).val (howe s a) 1 := grow_changeBase hk (howe_mod n m)
  have hdiff : W1.Grow (peak G).val (howe s (x + a) - howe s a) 1 :=
    grow_of_abs_le_L hx (by
      have hl := howe_lip s (x + a) s a
      rwa [sub_self, abs_zero, zero_add, add_sub_cancel_right] at hl)
  change W1.Grow (peak G).val (howe s (x + a)) 1
  have hsum := grow_add hdiff h0
  rwa [sub_add_cancel] at hsum

omit [PlayerDials.Deep G] in
def lamp (a s : Hy ℝ) (p : 0 < s) : Curve G where
  run x := hcdf s (x + a)
  mono _ _ h := hcdf_mono_L p (add_le_add h le_rfl)
  mod x _ := mod_of_abs_le (mod_one G) (by
    have h := hcdf_unit s (x + a); rw [abs_of_nonneg h.1, abs_one]; exact h.2)
  internal P _ hu := ErXtrClean.XTR.Scan.binaryInternal PlayTaylor.curve
    (internalConst P.obj (B := fixed ℝ) s)
    (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) hu (internalConst P.obj (B := fixed ℝ) a))

omit [PlayerDials.Deep G] in
theorem lampTame (a s : Hy ℝ) (p : 0 < s) : (lamp G a s p).Tame (peak G) := fun x _ =>
  grow_of_abs_le_L (grow_one _) (by
    change |hcdf s (x + a)| ≤ |1|
    have h := hcdf_unit s (x + a); rw [abs_of_nonneg h.1, abs_one]; exact h.2)

variable {G}
variable {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

omit [PlayerDials.Deep G] in
theorem pale (a s : Hy ℝ) (p : 0 < s) (X : E.Ray) : Pale (X.bend (lamp G a s p)) := fun w =>
  flagRescore_within (X w) (lamp G a s p).mono (fun hm => (lamp G a s p).mod hm) (lamp G a s p).internal
    (fun x => (hcdf_unit s (x + a)).1) (fun x => (hcdf_unit s (x + a)).2)

theorem hot_zero (a s : Hy ℝ) (m : accuracy.Mod a) (n : accuracy.Mod s) :
    ((0 : E.Ray).bend (hot G a s m n)).energy = res G (htail s a ^ 2) := by
  have hmod_t : G.Mod (htail s a) :=
    htail_mod
      (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) n))
      (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) m))
  have hzero_bend : ((0 : E.Ray).bend (hot G a s m n)) = Ray.const E (htail s a) hmod_t := by
    apply Ray.ext; intro w
    have h1 := flagRescore_zero (V := E.V w) (hot G a s m n).mono (fun hm => (hot G a s m n).mod hm) (hot G a s m n).internal
    change flagRescore (flagZero (E.V w)) (hot G a s m n).run (hot G a s m n).mono
      (fun hm => (hot G a s m n).mod hm) (hot G a s m n).internal = flagConst (E.V w) (htail s a) hmod_t
    simpa only [hot, zero_add] using h1
  rw [hzero_bend]
  unfold Ray.energy Ray.pair
  rw [← E.mean_const_dim (res G (htail s a ^ 2))]
  congr 1; funext w
  obtain ⟨Fr, _⟩ := FrameMetric.frame_one (flagZero (E.V w))
  let hc : Fr.Code ((Ray.const E (htail s a) hmod_t) w) := FrameMetric.codeConst Fr (htail s a) hmod_t
  rw [FrameMetric.flag_pair_code hc hc, ← Fr.sum_mass, ← hsum_mul_left Fr.small _ (frame_mass_approx Fr)]
  congr 1; funext i
  change res G (htail s a) * res G (htail s a) * Fr.mass i = res G (htail s a ^ 2) * Fr.mass i
  rw [res_pow2_of_mod hmod_t, sq]

theorem off (a : Hy ℝ) (m : accuracy.Mod a) (X : E.Ray) :
    (X.bend (hot G a 0 m (mod_zero _))).energy = X.tail2 0 (res G a) := by
  have hma : G.Mod a :=
    mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) m)
  unfold Ray.energy Ray.tail2 Ray.pair; congr 1; funext w
  obtain ⟨Fr, cX⟩ := FrameMetric.frame_one (X w)
  let hc : Fr.Code ((X.bend (hot G a 0 m (mod_zero _))) w) :=
    FrameMetric.codeRescore cX (hot G a 0 m (mod_zero _)).run (hot G a 0 m (mod_zero _)).mono
      (fun hm => (hot G a 0 m (mod_zero _)).mod hm) (hot G a 0 m (mod_zero _)).internal
  let h0 : Fr.Code (flagZero (E.V w)) := FrameMetric.codeZero Fr
  change R12EngineLift.Flag.pairCuts _ _ = (X.val w).tail (flagZero (E.V w)) (res G a) ^ 2
  rw [FrameMetric.flag_pair_code hc hc, FrameMetric.flag_tail_sq_code cX h0 hma]
  congr 1; funext i
  have hz : h0.res i = 0 := FrameMetric.code_zero_val_canonical i
  rw [hz, sub_zero, sq]
  have h1 : hc.res i = res G (max (cX.val i + a) 0) := by
    change res G (htail 0 (cX.val i + a)) = _; rw [htail_zero]
  have h2 : max (cX.res i + res G a) 0 = res G (max (cX.val i + a) 0) := by
    change max (res G (cX.val i) + res G a) 0 = res G (max (cX.val i + a) 0)
    rw [← res_add_of_mod (cX.mod i) hma, ← res_zero G]
    rcases le_total (cX.val i + a) 0 with h | h
    · rw [max_eq_right h, max_eq_right (res_mono (mod_add (cX.mod i) hma) (mod_zero G) h)]
    · rw [max_eq_left h, max_eq_left (res_mono (mod_zero G) (mod_add (cX.mod i) hma) h)]
  rw [h1, h2]

theorem fade (a s : Hy ℝ) (m : accuracy.Mod a) (n : accuracy.Mod s)
    (tiny : accuracy.Tiny s) (X : E.Ray) :
    Ray.Near (aim G) (X.bend (hot G a s m n)) (X.bend (hot G a 0 m (mod_zero _))) := by
  have hms : G.Mod s :=
    mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) n)
  have hle : (X.bend (hot G a s m n)).d2 (X.bend (hot G a 0 m (mod_zero _))) ≤ res G (s ^ 2) := by
    unfold Ray.d2
    rw [← E.mean_const_dim (res G (s ^ 2))]
    refine E.mean_mono (E.ray_d2_approx _ _) (approx_mul _ E.dim_approx) fun w => ?_
    obtain ⟨Fr, cX⟩ := FrameMetric.frame_one (X w)
    let h1 : Fr.Code ((X.bend (hot G a s m n)) w) :=
      FrameMetric.codeRescore cX (hot G a s m n).run (hot G a s m n).mono
        (fun hm => (hot G a s m n).mod hm) (hot G a s m n).internal
    let h2 : Fr.Code ((X.bend (hot G a 0 m (mod_zero _))) w) :=
      FrameMetric.codeRescore cX (hot G a 0 m (mod_zero _)).run (hot G a 0 m (mod_zero _)).mono
        (fun hm => (hot G a 0 m (mod_zero _)).mod hm) (hot G a 0 m (mod_zero _)).internal
    rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code h1 h2, ← Fr.sum_mass, ← hsum_mul_left Fr.small _ (frame_mass_approx Fr)]
    refine hsum_le Fr.small (FrameMetric.frame_sq_sub_mul_mass_approx Fr h1 h2) (approx_mul _ (frame_mass_approx Fr)) fun i => ?_
    have hpt : (htail s (cX.val i + a) - htail 0 (cX.val i + a)) ^ 2 ≤ s ^ 2 := by
      have hl := htail_lip s (cX.val i + a) 0 (cX.val i + a)
      rw [sub_zero, sub_self, abs_zero, add_zero] at hl
      rw [← sq_abs (htail s (cX.val i + a) - htail 0 (cX.val i + a)), ← sq_abs s]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hl)
    have hm1 := (hot G a s m n).mod (cX.mod i)
    have hm2 := (hot G a 0 m (mod_zero _)).mod (cX.mod i)
    have hres := res_mono (mod_pow2 (mod_sub hm1 hm2)) (mod_pow2 hms) hpt
    rw [res_pow2_of_mod (mod_sub hm1 hm2), res_sub_of_mod hm1 hm2] at hres
    exact mul_le_mul_of_nonneg_right hres (Fr.mass_nonneg i)
  have htsq : W1.Much (aim G).val (res G (s ^ 2)).val 1 := by
    have hm1 : W1.Much accuracy.v (s ^ 2) 1 := by rw [sq]; exact much_mul_grow tiny n
    have hm2 : W1.Much (aim G).val (s ^ 2) 1 :=
      much_change (ErXtrClean.XTR.Lab.res_growth (G := G) (accuracy_mod_deep G)).1 hm1
    exact much_res_val_L (mod_pow2 hms) hm2
  exact much_of_res_le_L (Ray.d2_nonneg _ _) hle htsq

end Heat

end PlayLate

/-! ## 4. `Play/Late`: Stabilized Deck After Slicing and Second Dither -/

namespace PlayDeck.Deck
open PlayLate

section LateSection
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

structure Late (d : Deck E) (f : Fuel) : Prop where
  plays : d.Plays
  melt : d.Melt
  mild (u : Pairing) (s : Bit) : (d.X u s).Mild (dGoal G)
  tail (u : Pairing) (s : Bit) : W1.Much (dGoal G).val (burn (d.X u s) clip).val 1
  mean (s : Bit) : Ray.Near (jGoal G) (d.M live s) 0
  vane : Ray.Near (aim G) (d.Vane live plus) (f.constant E)

theorem Band.inside {d : Deck E} (b : d.Band) :
    Ray.Near (aim G) ((Deck.slice b.slice).Vane spare plus) (b.fuel.constant b.slice.tray.lab) := by
  let S := b.slice.tray.lab
  let R : S.Ray := b.slice.tray.see (d.raw plus)
  have hm_b : G.Mod (divisor.val * hintToReal b.j - b.fuel.val) := by
    have m1 : G.Mod (divisor.val * hintToReal b.j - b.fuel.val) :=
      mod_of_abs_le (mod_one G) (by
        have hlt1 : |divisor.val * hintToReal b.j - b.fuel.val| ≤ 1 := by
          by_contra hgt; push Not at hgt
          exact b.narrow ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
        rwa [abs_one])
    exact m1
  have hm_f : G.Mod b.fuel.val :=
    mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by omega)) b.fuel.high)
  have hdist : (divisor.on R).d2 (b.fuel.constant S) ≤ res G (divisor.val * hintToReal b.j - b.fuel.val) ^ 2 := by
    unfold Fuel.constant Ray.d2
    rw [← S.mean_const_dim (res G (divisor.val * hintToReal b.j - b.fuel.val) ^ 2)]
    refine S.mean_mono (S.ray_d2_approx _ _) (approx_mul _ S.dim_approx) fun w => ?_
    have hw : (R w).Within (hintToReal b.i) (hintToReal b.j) := b.slice.within w
    obtain ⟨Fr, cR⟩ := FrameMetric.frame_one (R w)
    let cD : Fr.Code ((divisor.on R) w) :=
      FrameMetric.codeRescore cR (divisor.curve G).run (divisor.curve G).mono
        (fun hm => (divisor.curve G).mod hm) (divisor.curve G).internal
    let cF : Fr.Code ((Ray.const S b.fuel.val hm_f) w) := FrameMetric.codeConst Fr b.fuel.val hm_f
    rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code cD cF, ← Fr.sum_mass, ← hsum_mul_left Fr.small _ (frame_mass_approx Fr)]
    refine hsum_le Fr.small (FrameMetric.frame_sq_sub_mul_mass_approx Fr cD cF) (approx_mul _ (frame_mass_approx Fr)) fun i => ?_
    rcases eq_or_lt_of_le (Fr.mass_nonneg i) with hm0 | hmpos
    · rw [← hm0, mul_zero, mul_zero]
    · have hbd := PlayBand.code_val_within_PB hw cR hmpos
      have hlo : b.fuel.val ≤ divisor.val * cR.val i := by
        rw [b.center]; exact mul_le_mul_of_nonneg_left hbd.1 divisor.nn
      have hhi : divisor.val * cR.val i ≤ divisor.val * hintToReal b.j :=
        mul_le_mul_of_nonneg_left hbd.2 divisor.nn
      have hpt : (divisor.val * cR.val i - b.fuel.val) ^ 2 ≤ (divisor.val * hintToReal b.j - b.fuel.val) ^ 2 := by
        have h1 : 0 ≤ divisor.val * cR.val i - b.fuel.val := by linarith only [hlo]
        have h2 : divisor.val * cR.val i - b.fuel.val ≤ divisor.val * hintToReal b.j - b.fuel.val := by linarith only [hhi]
        nlinarith only [h1, h2]
      have hres := res_mono (mod_pow2 (mod_sub (mod_mul (divisor.mod G) (cR.mod i)) hm_f)) (mod_pow2 hm_b) hpt
      rw [res_pow2_of_mod (mod_sub (mod_mul (divisor.mod G) (cR.mod i)) hm_f),
        res_sub_of_mod (mod_mul (divisor.mod G) (cR.mod i)) hm_f, res_pow2_of_mod hm_b] at hres
      have hcF_i : cF.res i = res G b.fuel.val := rfl
      rw [hcF_i]
      exact mul_le_mul_of_nonneg_right hres hmpos.le
  have hnarrow_sq : W1.Much (aim G).val (res G (divisor.val * hintToReal b.j - b.fuel.val) ^ 2).val 1 := by
    have hlt1 : |divisor.val * hintToReal b.j - b.fuel.val| ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact b.narrow ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
    have h1 : W1.Much accuracy.v ((divisor.val * hintToReal b.j - b.fuel.val) ^ 2) 1 := by
      rw [sq]; exact much_mul_grow b.narrow (grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact hlt1))
    have h2 : W1.Much (aim G).val ((divisor.val * hintToReal b.j - b.fuel.val) ^ 2) 1 :=
      much_change (ErXtrClean.XTR.Lab.res_growth (G := G) (accuracy_mod_deep G)).1 h1
    rw [← res_pow2_of_mod hm_b]
    exact much_res_val_L (mod_pow2 hm_b) h2
  exact much_of_res_le_L (Ray.d2_nonneg _ _) hdist hnarrow_sq

variable {H : Scale} [PlayerDials.Deep H] {μ : Sig H} {B : HXSysGlobal H μ} [EngineHxLaws B]
variable {D : Lab B} {e : Deck D} {L : Hy ℝ}

omit [PlayerDials.Deep G] [PlayerDials.Deep H] in
private theorem much_of_expense_bound {p : H.R} {q : G.R} {x : H.R} {y : G.R}
    (hx : 0 ≤ x)
    (hstep : W1.AlmostLE polish.v x.val (L * y.val))
    (hp_pol : W1.Grow polish.v p.val 1)
    (hp_q : W1.Grow q.val p.val 1)
    (hL : W1.Grow q.val L 1)
    (hy : W1.Much q.val y.val 1) :
    W1.Much p.val x.val 1 := by
  have h1 := much_change hp_pol hstep
  have hLy_q : W1.Much q.val (L * y.val) 1 := by rw [mul_comm]; exact much_mul_grow hy hL
  have hLy : W1.Much p.val (L * y.val) 1 := much_change hp_q hLy_q
  have hle : x.val ≤ max (x.val - L * y.val) 0 + L * y.val := by
    linarith only [le_max_left (x.val - L * y.val) 0]
  have hnn : (0 : Hy ℝ) ≤ x.val := hx
  exact much_of_abs_le (much_add h1 hLy) (by rw [abs_of_nonneg hnn]; exact hle.trans (le_abs_self _))

theorem Band.sent {d : Deck E} (b : d.Band) (k : (Deck.slice b.slice).Expense e L)
    (m : accuracy.Mod L) :
    Ray.Near (aim H) (e.Vane spare plus) (b.fuel.constant D) := by
  have h := k.center divisor (ipair (pathName spare spread N) plus) b.fuel
  have hp_pol : W1.Grow polish.v (aim H).val 1 := grow_polish_aim H
  have hp_q : W1.Grow (aim G).val (aim H).val 1 :=
    grow_changeBase (ErXtrClean.XTR.Lab.res_growth (G := G) (accuracy_mod_deep G)).2
      (ErXtrClean.XTR.Lab.res_growth (G := H) (accuracy_mod_deep H)).1
  have hL : W1.Grow (aim G).val L 1 :=
    grow_changeBase (ErXtrClean.XTR.Lab.res_growth (G := G) (accuracy_mod_deep G)).2 m
  exact much_of_expense_bound (Ray.d2_nonneg _ _) h hp_pol hp_q hL b.inside

theorem Expense.melt {d : Deck E} (k : d.Expense e L) (n : W1.Grow δ L 1) (u : d.Melt) : e.Melt := by
  intro b v hv
  have h := k.distance cool (ipair (pathName b (linear v) N) plus) (ipair (readName (marks b v N)) plus)
  have hp_pol : W1.Grow polish.v (nGoal H).val 1 := grow_polish_q H (i := 506000000) (by decide)
  have hp_q : W1.Grow (nGoal G).val (nGoal H).val 1 :=
    grow_q_res_q_res G H (i := 506000000) (j := 506000000) le_rfl (by decide)
  have hL : W1.Grow (nGoal G).val L 1 :=
    grow_changeBase (q_grow_res_L (G := G) (i := 503500000) (j := 506000000) (by decide) (by decide)) n
  exact much_of_expense_bound (Ray.d2_nonneg _ _) h hp_pol hp_q hL (u b v hv)

variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

theorem First.late {d : Deck (room Ω pos)}
    (h : d.First) (p : d.Plays) (ev : d.Even)
    (b : d.Band) (k : (Deck.slice b.slice).Expense e L) (m : accuracy.Mod L)
    (q : e.Plays) : e.Late b.fuel := by
  let cost := L * b.slice.tray.share⁻¹.val
  have hn : W1.Grow δ cost 1 := by
    have hm1 : W1.Grow δ L 1 :=
      grow_changeBase (q_grow_of_le_PB (i := 503000000) (j := 503500000) (by decide))
        (grow_changeBase q503_grow_acc m)
    have hm2 : W1.Grow δ b.slice.tray.share⁻¹.val 1 :=
      grow_changeBase (grow_val_res_L (q_mod_deep (G := G) (i := 503500000) (by decide))) b.thick
    simpa only [mul_one] using grow_mul hm1 hm2
  have ht : d.Expense e cost := (slice_expense b.slice).trans k
  have hpol_d : W1.Grow polish.v (dGoal H).val 1 := grow_polish_q H (i := 503500000) (by decide)
  have hpol_a : W1.Grow polish.v (aim H).val 1 := grow_polish_aim H
  have hpol_j : W1.Grow polish.v (jGoal H).val 1 := grow_polish_q H (i := 505000000) (by decide)
  refine ⟨q, ht.melt hn (h.melt p), ?_, ?_, ?_, ?_⟩
  · intro u s
    have hpow := ht.power cool (ipair (readName (oneSet u)) s)
    have h1 := much_change hpol_d hpow
    have hlt1 : max ((e.X u s).energy.val - cost * (d.X u s).energy.val) 0 ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact h1 ⟨0, by rw [pow_zero, abs_one, one_mul, abs_of_nonneg (le_max_right _ _)]; exact hgt.le⟩
    have hgr_cost : W1.Grow (dGoal H).val cost 1 :=
      grow_changeBase (grow_res_base_PB (q_mod_deep (G := H) (i := 503500000) (by decide))) hn
    have hgr_d : W1.Grow (dGoal H).val (d.X u s).energy.val 1 :=
      grow_changeBase (grow_dGoal_price G H) (h.mild u s)
    have hprod : W1.Grow (dGoal H).val (cost * (d.X u s).energy.val) 1 := by
      simpa only [mul_one] using grow_mul hgr_cost hgr_d
    have hle : (e.X u s).energy.val ≤ 1 + cost * (d.X u s).energy.val := by
      linarith only [hlt1, le_max_left ((e.X u s).energy.val - cost * (d.X u s).energy.val) 0]
    exact grow_of_abs_le_L (grow_add (grow_one _) hprod) (by
      have hnn : (0 : Hy ℝ) ≤ (e.X u s).energy.val := Ray.energy_nonneg _
      rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hle)]; exact hle)
  · intro u s
    have hex := ht.excess cool (ipair (readName (oneSet u)) s) clip
    have hq_d : W1.Grow (dGoal G).val (dGoal H).val 1 :=
      grow_q_res_q_res G H (i := 503500000) (j := 503500000) le_rfl (by decide)
    have hcost_d : W1.Grow (dGoal G).val cost 1 :=
      grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 503500000) (by decide))) hn
    exact much_of_expense_bound (Ray.energy_nonneg _) hex hpol_d hq_d hcost_d (h.burn_clip u s)
  · intro s
    rw [Ray.near_zero]
    have hpow := ht.power (pool * cool) (ipair (pathName live (linear ones) N) s)
    have hq_j : W1.Grow (jGoal G).val (jGoal H).val 1 :=
      grow_q_res_q_res G H (i := 505000000) (j := 505000000) le_rfl (by decide)
    have hcost_j : W1.Grow (jGoal G).val cost 1 :=
      grow_changeBase (q_grow_res_L (G := G) (i := 503500000) (j := 505000000) (by decide) (by decide)) hn
    exact much_of_expense_bound (Ray.energy_nonneg _) hpow hpol_j hq_j hcost_j (Ray.near_zero.mp (h.mean p live s))
  · refine Ray.Near.trans ?_ (b.sent k m)
    have hdist := ht.distance divisor (ipair (pathName live spread N) plus) (ipair (pathName spare spread N) plus)
    have hq_a : W1.Grow (jGoal G).val (aim H).val 1 :=
      grow_q_res_aim G H (j := 505000000) (by decide) (by decide)
    have hcost_j : W1.Grow (jGoal G).val cost 1 :=
      grow_changeBase (q_grow_res_L (G := G) (i := 503500000) (j := 505000000) (by decide) (by decide)) hn
    exact much_of_expense_bound (Ray.d2_nonneg _ _) hdist hpol_a hq_a hcost_j (h.vane p ev live spare plus)

end LateSection

/-! ## 5. `Play/Predict`: First and Second Moment Predictions -/

section PredictSection
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

structure Predict (d : Deck (room Ω pos)) (i : Bank) (Z : (room Ω pos).Ray) : Prop where
  cal : d.bay.Cal Z
  moves (k : Bank) (ge : hval i ≤ hval k) :
    ∃ a : HPerm Ω, Ray.Near (peak G) (Z.pull a) Z ∧ d.Spot a (ipair live i) (ipair live k)

variable {d : Deck (room Ω pos)}

theorem Plays.predict (p : d.Plays) (m : d.Free) (i : Bank) (q : Page) (s : Bit)
    {c : Curve G} (t : c.Tame (peak G)) :
    d.Predict i ((d.path live q s (hval i)).bend c) := by
  have w := d.path_wave live q s (hval i)
  refine ⟨w.beam.fst.bendZ t w.fst, fun k ge => ?_⟩
  obtain ⟨a, h⟩ := m (switch k i)
  refine ⟨a, ?_, by simpa only [switch_left] using h k⟩
  rw [Ray.bend_pull]
  have h1 : ((d.path live q s (hval i)).pull a).Whole (peak G) := by
    obtain ⟨r, hr0, hr_gr, hbox⟩ := w.fst
    exact ⟨r, hr0, hr_gr, fun z => hbox (hpermApply a z)⟩
  obtain ⟨g1, d1, hgen, heq1, heq2, _⟩ := t.gentle h1 w.fst
  rw [heq1, heq2]
  refine (p.hold live q s (hFin_val_lt i).le fun j lt => ?_).bend hgen
  have jki1 : j ≠ k := fun hjk => not_lt_of_ge (hjk ▸ ge) lt
  have jki2 : j ≠ i := fun hji => (lt_irrefl (hval i)) (hji ▸ lt)
  simpa only [switch_other jki1 jki2] using h j

theorem Plays.model (p : d.Plays) (m : d.Free) (g : Gain) (v : Weights) (s : Bit) (i : Bank)
    {c : Curve G} (t : c.Tame (peak G)) :
    d.Predict i ((d.line g v s (hval i)).bend c) := by
  let r := (g * cool).curve G
  let b : Curve G := ⟨fun x => c.run (r.run x), c.mono.comp r.mono,
    fun _ hm => c.mod (r.mod hm), fun P u hu => c.internal P _ (r.internal P u hu)⟩
  have bt : b.Tame (peak G) := fun _ hm => t ((g * cool).tame hm)
  set R := d.path live (linear v) s (hval i)
  have heq : ((g * cool).on R).bend c = R.bend b := by
    apply Ray.ext; intro w
    exact flagRescore_comp (R w) r.mono c.mono (fun hm => r.mod hm) (fun hm => c.mod hm) r.internal c.internal
  rw [Deck.line, heq]
  exact p.predict m i (linear v) s bt

variable {f : Fuel} {i : Bank} {Z : (room Ω pos).Ray}

theorem Late.X_j {d0 : Deck E} (l : d0.Late f) (u : Pairing) (s : Bit) :
    (d0.X u s).Mild (jGoal G) :=
  grow_changeBase (q_grow_res_PB (G := G) (i := 503500000) (j := 505000000) (by decide) (by decide) (by decide)) (l.mild u s)

theorem Late.W_j {d0 : Deck E} (l : d0.Late f) (u : Pairing) (s : Bit) :
    (d0.Wind u s).Mild (jGoal G) := by
  have hwe := d0.wind_energy u s
  have hc4 : W1.Grow (jGoal G).val (res G (2 * clip ^ 4)).val 1 := by
    have h1 : W1.Grow (Q 505000000) (2 * clip ^ 4) 1 := by
      have hc : W1.Grow (Q 505000000) clip 1 := q_grow_of_le_PB (i := 504000000) (j := 505000000) (by decide)
      have hc2 : W1.Grow (Q 505000000) (clip ^ 2) 1 := by rw [sq]; simpa only [mul_one] using grow_mul hc hc
      have hc4' : W1.Grow (Q 505000000) (clip ^ 4) 1 := by
        rw [show clip ^ 4 = clip ^ 2 * clip ^ 2 by ring]; simpa only [mul_one] using grow_mul hc2 hc2
      simpa only [mul_one] using grow_mul (by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)) hc4'
    have mclip := q_mod_deep (G := G) (i := 504000000) (by decide)
    exact grow_res_of_mod_L (mod_mul (mod_two G) (by rw [show clip ^ 4 = (clip ^ 2) ^ 2 by ring]; exact mod_pow2 (mod_pow2 mclip)))
      (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by decide))) h1)
  have hp2 : W1.Grow (jGoal G).val (2 * punch G ^ 2).val 1 := by
    have h1 : W1.Grow (Q 505000000) (2 * (2 * clip) ^ 2) 1 := by
      have hc : W1.Grow (Q 505000000) clip 1 := q_grow_of_le_PB (i := 504000000) (j := 505000000) (by decide)
      have h2c : W1.Grow (Q 505000000) (2 * clip) 1 := by
        simpa only [mul_one] using grow_mul (by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)) hc
      have h2c2 : W1.Grow (Q 505000000) ((2 * clip) ^ 2) 1 := by rw [sq]; simpa only [mul_one] using grow_mul h2c h2c
      simpa only [mul_one] using grow_mul (by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)) h2c2
    have m2c := mod_mul (mod_two G) (q_mod_deep (G := G) (i := 504000000) (by decide))
    have heq : (2 * punch G ^ 2 : G.R) = res G (2 * (2 * clip) ^ 2) := by
      unfold punch; rw [res_mul_of_mod (mod_two G) (mod_pow2 m2c), res_two G, res_pow2_of_mod m2c]
    rw [heq]
    exact grow_res_of_mod_L (mod_mul (mod_two G) (mod_pow2 m2c))
      (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by decide))) h1)
  have hmul : W1.Grow (jGoal G).val (2 * punch G ^ 2 * (d0.X u s).energy).val 1 := by
    have heq : 2 * punch G ^ 2 * (d0.X u s).energy = res G ((2 * punch G ^ 2).val * (d0.X u s).energy.val) :=
      ((res_mul_of_mod (mod_mem (2 * punch G ^ 2).property) (mod_mem (d0.X u s).energy.property)).trans
        (congrArg₂ (· * ·) (res_val _) (res_val _))).symm
    rw [heq]; exact grow_res_of_mod_L (mod_mul (mod_mem (2 * punch G ^ 2).property) (mod_mem (d0.X u s).energy.property))
      (by simpa only [mul_one] using grow_mul hp2 (l.X_j u s))
  have hsum : W1.Grow (jGoal G).val (res G (2 * clip ^ 4) + 2 * punch G ^ 2 * (d0.X u s).energy).val 1 := by
    have heq : res G (2 * clip ^ 4) + 2 * punch G ^ 2 * (d0.X u s).energy =
        res G ((res G (2 * clip ^ 4)).val + (2 * punch G ^ 2 * (d0.X u s).energy).val) :=
      ((res_add_of_mod (mod_mem (res G (2 * clip ^ 4)).property) (mod_mem (2 * punch G ^ 2 * (d0.X u s).energy).property)).trans
        (congrArg₂ (· + ·) (res_val _) (res_val _))).symm
    rw [heq]; exact grow_res_of_mod_L (mod_add (mod_mem (res G (2 * clip ^ 4)).property) (mod_mem (2 * punch G ^ 2 * (d0.X u s).energy).property))
      (grow_add hc4 hmul)
  exact grow_of_abs_le_L hsum (by
    have hnn : (0 : Hy ℝ) ≤ (d0.Wind u s).energy.val := Ray.energy_nonneg _
    have hwe' : (d0.Wind u s).energy.val ≤ (res G (2 * clip ^ 4) + 2 * punch G ^ 2 * (d0.X u s).energy).val := hwe
    rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hwe')]; exact hwe')

omit [PlayerDials.Deep G] in
private theorem grow_pair_of_mild {p : G.R} {A B : E.Ray} (ha : A.Mild p) (hb : B.Mild p) :
    W1.Grow p.val (A.pair B).val 1 := by
  have hcs := A.cs B
  have hprod : W1.Grow p.val (A.energy * B.energy).val 1 := by
    have heq : A.energy * B.energy = res G (A.energy.val * B.energy.val) :=
      ((res_mul_of_mod (mod_mem A.energy.property) (mod_mem B.energy.property)).trans
        (congrArg₂ (· * ·) (res_val _) (res_val _))).symm
    rw [heq]; exact grow_res_of_mod_L (mod_mul (mod_mem A.energy.property) (mod_mem B.energy.property))
      (by simpa only [mul_one] using grow_mul ha hb)
  have hsq_r : W1.Grow p.val ((A.pair B) ^ 2).val 1 :=
    grow_of_abs_le_L hprod (by
      have hnn : (0 : Hy ℝ) ≤ ((A.pair B) ^ 2).val := sq_nonneg (A.pair B)
      have hcs' : ((A.pair B) ^ 2).val ≤ (A.energy * B.energy).val := hcs
      rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hcs')]; exact hcs')
  have hsq : W1.Grow p.val ((A.pair B).val ^ 2) 1 := by
    have heq : (A.pair B) ^ 2 = res G ((A.pair B).val ^ 2) :=
      ((res_pow2_of_mod (mod_mem (A.pair B).property)).trans (congrArg (· ^ 2) (res_val (A.pair B)))).symm
    rw [heq] at hsq_r
    have ht := res_approx (mod_pow2 (mod_mem (A.pair B).property))
    have hm := much_of_tiny_mod (mod_mem p.property) ht
    have hlt1 : |(A.pair B).val ^ 2 - (res G ((A.pair B).val ^ 2)).val| ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hm ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
    have hdiff_gr : W1.Grow p.val ((A.pair B).val ^ 2 - (res G ((A.pair B).val ^ 2)).val) 1 :=
      grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact hlt1)
    have hadd := grow_add hdiff_gr hsq_r
    rwa [sub_add_cancel] at hadd
  have hle : |(A.pair B).val| ≤ |(A.pair B).val ^ 2| + 1 := by
    rw [abs_pow]; nlinarith only [sq_nonneg (|(A.pair B).val| - 1), abs_nonneg (A.pair B).val]
  exact grow_of_abs_le_L (grow_add (grow_of_abs_le_L hsq (by rw [abs_abs])) (grow_one _))
    (by rw [abs_of_nonneg (add_nonneg (abs_nonneg ((A.pair B).val ^ 2)) zero_le_one)]; exact hle)

theorem Predict.avgX (h : d.Predict i Z) (l : d.Late f)
    (n : W1.Grow (Q 505000000) (hnatToReal (hval i)) 1)
    (z : Z.Mild (jGoal G)) (s : Bit) :
    W1.AlmostEq (jGoal G).val ((d.X (ipair live i) s).pair Z).val ((d.M live s).pair Z).val := by
  have : HFinite Bank := finite_fin bankSize
  have : Testable Bank := small_testable (small_bank G)
  have : Nonempty Bank := nonempty_bank
  have hX_app : ∃ u, Approx (I := Bank) (fun k => (d.X (ipair live k) s).pair Z) u :=
    (cool.legal_on ((d.legal_x_s s).comp (StackOps.internal_ipair (internalConst Bank live) (internalId Bank)))).pair_approx Z
  have heq : W1.AlmostEq (jGoal G).val ((d.X (ipair live i) s).pair Z).val
      (ErXtrClean.ravg (fun k : Bank => (d.X (ipair live k) s).pair Z)).val := by
    refine prefix_avg hX_app (fun k => grow_pair_of_mild (l.X_j (ipair live k) s) z) i n fun k ge => ?_
    obtain ⟨a, y, b⟩ := h.moves k ge
    rw [← Ray.pull_pair (d.X (ipair live i) s) Z a]
    exact much_change (grow_peak_jGoal G)
      ((b.X s).pair y (pull_mild (d.X_beam (ipair live i) s).fst.mild a) (pull_mild h.cal.mild a))
  exact almostEq_trans_L heq (almostEq_symm_L (much_change (grow_peak_jGoal G)
    (l.plays.M_pair live s h.cal)))

theorem Predict.avgWind (h : d.Predict i Z) (l : d.Late f)
    (n : W1.Grow (Q 505000000) (hnatToReal (hval i)) 1)
    (z : Z.Mild (jGoal G)) (s : Bit) :
    W1.AlmostEq (jGoal G).val ((d.Wind (ipair live i) s).pair Z).val ((d.Vane live s).pair Z).val := by
  have : HFinite Bank := finite_fin bankSize
  have : Testable Bank := small_testable (small_bank G)
  have : Nonempty Bank := nonempty_bank
  have hW_app : ∃ u, Approx (I := Bank) (fun k => (d.Wind (ipair live k) s).pair Z) u := by
    have hf : (fun k : Bank => (d.Wind (ipair live k) s).pair Z) =
        fun k => (dry.on (d.atom live spread s k)).pair Z :=
      funext fun k => by unfold Deck.Wind Deck.atom; rw [spread_apply]
    rw [hf]; exact (dry.legal_on (d.legal_atom_bank live spread s)).pair_approx Z
  have heq : W1.AlmostEq (jGoal G).val ((d.Wind (ipair live i) s).pair Z).val
      (ErXtrClean.ravg (fun k : Bank => (d.Wind (ipair live k) s).pair Z)).val := by
    refine prefix_avg hW_app (fun k => grow_pair_of_mild (l.W_j (ipair live k) s) z) i n fun k ge => ?_
    obtain ⟨a, y, b⟩ := h.moves k ge
    rw [← Ray.pull_pair (d.Wind (ipair live i) s) Z a]
    exact much_change (grow_peak_jGoal G)
      ((b.Wind s).pair y (pull_mild (d.Wind_beam (ipair live i) s).fst.mild a) (pull_mild h.cal.mild a))
  exact almostEq_trans_L heq (almostEq_symm_L (much_change (grow_peak_jGoal G)
    (l.plays.V_pair live s h.cal)))

theorem Predict.first (h : d.Predict i Z) (l : d.Late f)
    (n : W1.Grow (Q 505000000) (hnatToReal (hval i)) 1)
    (z : Z.Mild (jGoal G)) (s : Bit) :
    W1.AlmostEq (jGoal G).val ((d.X (ipair live i) s).pair Z).val (0 : G.R).val := by
  have e := (l.mean s).pair_l z
  rw [Ray.zero_pair] at e
  exact almostEq_trans_L (h.avgX l n z s) e

def sqTap (d0 : Deck E) (u : Pairing) (s : Bit) (Y : E.Ray) : G.R :=
  res G (sign s) * d0.tap u s Y

theorem Predict.second (h : d.Predict i Z) (l : d.Late f)
    (n : W1.Grow (Q 505000000) (hnatToReal (hval i)) 1)
    (p : Pale Z) (s : Bit) :
    W1.AlmostEq (aim G).val (d.sqTap (ipair live i) s Z).val (res G f.val * Z.tr).val := by
  have hZ_en : Z.energy ≤ 1 := by
    unfold Ray.energy Ray.pair
    rw [← (room Ω pos).mean_const_dim 1]
    refine (room Ω pos).mean_mono ((room Ω pos).ray_pair_approx Z Z) (approx_mul 1 (room Ω pos).dim_approx) fun w => ?_
    obtain ⟨Fr, cZ⟩ := FrameMetric.frame_one (Z w)
    rw [FrameMetric.flag_pair_code cZ cZ, ← Fr.sum_mass, ← hsum_mul_left Fr.small 1 (frame_mass_approx Fr)]
    refine hsum_le Fr.small (FrameMetric.frame_mul_res_mul_mass_approx Fr cZ cZ) (approx_mul 1 (frame_mass_approx Fr)) fun k => ?_
    rcases eq_or_lt_of_le (Fr.mass_nonneg k) with hm0 | hmpos
    · rw [← hm0, mul_zero, mul_zero]
    · have hbd := PlayBand.code_val_within_PB (p w) cZ hmpos
      have h0 : (0 : G.R) ≤ cZ.res k := by
        rw [← res_zero G]; exact res_mono (mod_zero G) (cZ.mod k) hbd.1
      have h1 : cZ.res k ≤ 1 := by
        rw [← res_one G]; exact res_mono (cZ.mod k) (mod_one G) hbd.2
      have hsq : cZ.res k * cZ.res k ≤ 1 := by nlinarith only [h0, h1]
      exact mul_le_mul_of_nonneg_right hsq hmpos.le
  have hZ_le2 : Z.energy.val ≤ 2 := by
    have h1 : Z.energy.val ≤ (1 : G.R).val := hZ_en
    have ht1 : G.Tiny ((1 : G.R).val - 1) := by
      have := tiny_neg (res_approx (mod_one G)); rwa [res_one G, neg_sub] at this
    have hm := ScaleExt.tiny_iff.mp ht1 0; rw [pow_zero, inv_one] at hm
    linarith only [h1, (abs_le.mp hm.le).2]
  have hZ_mild (q : G.R) : Z.Mild q := by
    refine ⟨1, ?_⟩
    rw [pow_one, abs_one, mul_one, abs_of_nonneg (show (0 : Hy ℝ) ≤ Z.energy.val from Ray.energy_nonneg Z)]
    exact hZ_le2.trans (le_max_left _ _)
  have zj : Z.Mild (jGoal G) := hZ_mild (jGoal G)
  have za : Z.Mild (aim G) := hZ_mild (aim G)
  have he := l.vane.pair_l za
  have hfc : (f.constant (room Ω pos)).pair Z = res G f.val * Z.tr := by
    unfold Fuel.constant Ray.pair Ray.tr
    rw [← (room Ω pos).mean_mul (res G f.val) ((room Ω pos).ray_tr_approx Z)]
    congr 1; funext w
    obtain ⟨Fr, cZ⟩ := FrameMetric.frame_one (Z w)
    have hmf : G.Mod f.val :=
      mod_of_scale_le PlayerDials.Deep.high
        (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) f.high)
    let cF : Fr.Code ((Ray.const (room Ω pos) f.val hmf) w) := FrameMetric.codeConst Fr f.val hmf
    rw [FrameMetric.flag_pair_code cF cZ, flagTr_code cZ,
      ← hsum_mul_left Fr.small (res G f.val) (frame_code_tr_approx cZ)]
    congr 1; funext k
    change res G f.val * cZ.res k * Fr.mass k = res G f.val * (cZ.res k * Fr.mass k); rw [mul_assoc]
  rw [hfc] at he
  have havgW := much_change (grow_jGoal_aim G) (h.avgWind l n zj plus)
  have hW_eq := almostEq_trans_L havgW he
  have hfirst := h.first l n zj plus
  have hpunch_gr : W1.Grow (jGoal G).val (punch G).val 1 := by
    unfold punch
    have h1 : W1.Grow (Q 505000000) (2 * clip) 1 := by
      have hc := q_grow_of_le_PB (i := 504000000) (j := 505000000) (by decide)
      simpa only [mul_one] using grow_mul (by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)) hc
    exact grow_res_of_mod_L (mod_mul (mod_two G) (q_mod_deep (G := G) (i := 504000000) (by decide)))
      (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by decide))) h1)
  have hpx_m : W1.Much (aim G).val (punch G * (d.X (ipair live i) plus).pair Z).val 1 := by
    have hx0 : W1.Much (jGoal G).val ((d.X (ipair live i) plus).pair Z).val 1 := by
      have h0 : G.Tiny (0 : G.R).val := by
        rw [← res_zero G]; have := tiny_neg (res_approx (mod_zero G)); rwa [zero_sub, neg_neg] at this
      have hm := much_add hfirst (much_of_tiny_mod (mod_mem (jGoal G).property) h0)
      rwa [sub_add_cancel] at hm
    have hmul : W1.Much (jGoal G).val (punch G * (d.X (ipair live i) plus).pair Z).val 1 := by
      rw [mul_comm]; exact much_mul_res_grow_L hx0 hpunch_gr
    exact much_change (grow_jGoal_aim G) hmul
  have hu : W1.AlmostEq (aim G).val (d.tap (ipair live i) plus Z).val (res G f.val * Z.tr).val := by
    unfold Deck.tap
    have h1 := res_sub_of_almostEq_L hW_eq
    have hdiff : ((d.Wind (ipair live i) plus).pair Z - punch G * (d.X (ipair live i) plus).pair Z) - res G f.val * Z.tr =
        ((d.Wind (ipair live i) plus).pair Z - res G f.val * Z.tr) - punch G * (d.X (ipair live i) plus).pair Z := by ring
    apply almostEq_of_res_sub_L; rw [hdiff]
    exact much_sub_res_L h1 hpx_m
  have op := much_change (grow_peak_aim G) (d.tap_flip (ipair live i) plus h.cal)
  rw [rev_plus] at op
  unfold sqTap
  rcases signs s with rfl | rfl
  · rw [sign_plus, res_one G, one_mul]; exact hu
  · rw [sign_minus, res_neg_of_mod (mod_one G), res_one G, neg_one_mul]
    have h1 := res_sub_of_almostEq_L hu
    have h2 : W1.Much (aim G).val (d.tap (ipair live i) plus Z + d.tap (ipair live i) minus Z).val 1 := by
      simpa only [W1.AlmostEq, sub_zero] using op
    have hring : -d.tap (ipair live i) minus Z - res G f.val * Z.tr =
        (d.tap (ipair live i) plus Z - res G f.val * Z.tr) -
        (d.tap (ipair live i) plus Z + d.tap (ipair live i) minus Z) := by ring
    apply almostEq_of_res_sub_L; rw [hring]
    exact much_sub_res_L h1 h2

end PredictSection
end PlayDeck.Deck

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
