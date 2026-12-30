import Conjectures.Bsd.S1P751XtrLiveScores.M09b1PlayLatePredict

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Play/Walk, Play/Step, Play/CLT, Play/Target, Play/Field, Play/Accent (part 2),
   and final assembly `live_scores_proof` (ZERO `Writes O`) for S1P751XtrLiveScores. -/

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
open PlayerDials GradeOps GradeBins PlayDeck PlayBuild PlayBand LaunchCore LaunchWind PlayTaylor LaunchPack PlayCast PlayLate
open scoped Classical

namespace PlayCltScores

section CltHelpers

private abbrev bankFn (s : Sample) : ℕ := 2 ^ 2 ^ s.idx ^ (506000000 + 1)

private theorem bank_repr : N = germ Stage.first bankFn := qn_repr_at 506000000

private theorem reindexInt {x : Hy ℤ} {j : Stage} {f : Sample → ℤ}
    (hx : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  hx.trans (congrArg (germEquiv ℤ).symm (g_reidx r f).symm)

private theorem reindexReal {x : Hy ℝ} {j : Stage} {f : Sample → ℝ}
    (hx : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  hx.trans (congrArg (germEquiv ℝ).symm (g_reidx r f).symm)

private theorem hsqrt_nonneg (x : Hy ℝ) : 0 ≤ hsqrt x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
  change hyPred₂ (· ≤ ·) _ (hyMap Real.sqrt _)
  rw [hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Real.sqrt_nonneg (fx k))

private theorem hsqrt_sq {x : Hy ℝ} (hx : 0 ≤ x) : hsqrt x ^ 2 = x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  have hnn : ∀ᶠ k in base j, 0 ≤ fx k := by
    rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hx
    exact (hyPred₂_iff (· ≤ ·)).mp hx
  change hyMap Real.sqrt (germ j fx) ^ 2 = germ j fx
  rw [hyMap_germ, sq]
  change hyMap₂ (· * ·) _ _ = _
  rw [hyMap₂_germ]
  exact germ_eq.mpr (hnn.mono fun k hk => Real.mul_self_sqrt hk)

private theorem hsqrt_of_nonpos {x : Hy ℝ} (hx : x ≤ 0) : hsqrt x = 0 := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  have hnp : ∀ᶠ k in base j, fx k ≤ 0 := by
    rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hx
    exact (hyPred₂_iff (· ≤ ·)).mp hx
  rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
  change hyMap Real.sqrt (germ j fx) = _
  rw [hyMap_germ]
  exact germ_eq.mpr (hnp.mono fun k hk => Real.sqrt_eq_zero_of_nonpos hk)

private theorem mod_sqrt {A : Scale} {x : Hy ℝ} (mx : A.Mod x) : A.Mod (hsqrt x) := by
  have hle : hsqrt x ≤ 1 + |x| := by
    rcases le_total 0 x with hnn | hnp
    · have hs := hsqrt_nonneg x; have hsq := hsqrt_sq hnn
      rw [abs_of_nonneg hnn]
      nlinarith only [hs, hsq, sq_nonneg (hsqrt x - 1)]
    · rw [hsqrt_of_nonpos hnp]; linarith only [abs_nonneg x]
  exact mod_of_abs_le (mod_add (mod_one A) (mod_abs mx)) (by
    rw [abs_of_nonneg (hsqrt_nonneg x), abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg x))]
    exact hle)

private theorem hlog_two_germ (s : Stage) : hlog 2 = germ s (fun _ => Real.log 2) := by
  rw [show (2 : Hy ℝ) = germ s (fun _ => (2 : ℝ)) from (germ_const _ _).symm]
  unfold hlog; exact hyMap_germ Real.log s _

private theorem sum_fin_ite_congr {m1 m2 : ℕ} (hm : m1 = m2) {f1 : Fin m1 → ℤ} {f2 : Fin m2 → ℤ}
    (hf : HEq f1 f2) (n : ℕ) (t : ℝ) :
    (∑ i : Fin m1, if n ≤ i.val then (t * (f1 i : ℝ)) ^ 2 else 0) =
      (∑ i : Fin m2, if n ≤ i.val then (t * (f2 i : ℝ)) ^ 2 else 0) := by
  subst hm; cases hf; rfl

private theorem tsum_sq_sub_congr {A B : Type} (h : A = B) {f1 g1 : A → ℝ} {f2 g2 : B → ℝ}
    (hf : HEq f1 f2) (hg : HEq g1 g2) :
    (∑' i : A, (f1 i - g1 i) ^ 2) = (∑' i : B, (f2 i - g2 i) ^ 2) := by
  subst h; cases hf; cases hg; rfl

private theorem abs_le_one_of_much_L {p x : Hy ℝ} (h : W1.Much p x 1) : |x| ≤ 1 := by
  by_contra hgt; push Not at hgt
  exact h ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩

private theorem res_mul_R {G : Scale} (a b : G.R) : a * b = res G (a.val * b.val) := by
  have h := res_mul_of_mod (mod_mem a.property) (mod_mem b.property)
  change res G (a.val * b.val) = res G a.val * res G b.val at h
  rw [res_val a, res_val b] at h
  exact h.symm

private theorem res_add_R {G : Scale} (a b : G.R) : a + b = res G (a.val + b.val) := by
  have h := res_add_of_mod (mod_mem a.property) (mod_mem b.property)
  change res G (a.val + b.val) = res G a.val + res G b.val at h
  rw [res_val a, res_val b] at h
  exact h.symm

private theorem res_sq_R {G : Scale} (a : G.R) : res G (a.val ^ 2) = a ^ 2 := by
  rw [sq, ← res_mul_R, ← sq]

private theorem much_mul_R_L {G : Scale} {p : G.R} {a b : G.R} (h : W1.Much p.val (a.val * b.val) 1) :
    W1.Much p.val (a * b).val 1 := by
  rw [res_mul_R a b]
  exact much_res_val_L (mod_mul (mod_mem a.property) (mod_mem b.property)) h

private theorem much_neg_R_L {G : Scale} {p : G.R} {a : G.R} (h : W1.Much p.val a.val 1) :
    W1.Much p.val (-a).val 1 := by
  have hneg : -a = res G (-a.val) := by
    have h1 := res_neg_of_mod (mod_mem a.property)
    change res G (-a.val) = -(res G a.val) at h1
    rw [res_val a] at h1
    exact h1.symm
  rw [hneg]
  exact much_res_val_L (mod_neg (mod_mem a.property)) (much_neg h)

private theorem much_abs_R_L {G : Scale} {p : G.R} {a : G.R} (h : W1.Much p.val a.val 1) :
    W1.Much p.val |a|.val 1 := by
  rcases le_total 0 a with h0 | h0
  · rwa [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0]; exact much_neg_R_L h

private theorem base_reidx_ev {j : Stage} (r : Reidx j) {P : Sample → Prop}
    (h : ∀ᶠ k in base j, P k) : ∀ᶠ k in base r.stage, P (r k) := by
  change ∀ᶠ w in full, P (r (trim r.stage w))
  filter_upwards [h, r.eqv] with w hw he
  change r.run (trim r.stage w) = trim j w at he
  rw [he]; exact hw

private theorem acc_mod_deep (G : Scale) [PlayerDials.Deep G] : G.Mod accuracy.v :=
  mod_of_scale_le PlayerDials.Deep.high
    (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide))
      (ErXtrClean.XTR.Lab.scale_moderate accuracy))

private theorem q503_grow_acc : W1.Grow (Q 503000000) accuracy.v 1 :=
  (scaleOf_mod (W3.XTR.qBelow 503000000 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate accuracy)

private theorem grow_aim_acc (G : Scale) [PlayerDials.Deep G] : W1.Grow (aim G).val accuracy.v 1 :=
  (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep G)).2

private theorem grow_jGoal_acc (G : Scale) [PlayerDials.Deep G] : W1.Grow (jGoal G).val accuracy.v 1 :=
  grow_changeBase (q_grow_res_L (G := G) (i := 503000000) (j := 505000000) (by decide) (by decide)) q503_grow_acc

private theorem grow_peak_acc (G : Scale) [PlayerDials.Deep G] : W1.Grow (peak G).val accuracy.v 1 :=
  grow_changeBase (q_grow_peak (G := G) (i := 503000000) (by decide)) q503_grow_acc

private theorem grow_peak_aim (G : Scale) [PlayerDials.Deep G] : W1.Grow (peak G).val (aim G).val 1 :=
  grow_changeBase (grow_peak_acc G) (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep G)).1

private theorem grow_jGoal_aim (G : Scale) [PlayerDials.Deep G] : W1.Grow (jGoal G).val (aim G).val 1 :=
  grow_changeBase (grow_jGoal_acc G) (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep G)).1

private theorem grow_dGoal_aim (G : Scale) [PlayerDials.Deep G] : W1.Grow (dGoal G).val (aim G).val 1 :=
  grow_changeBase
    (grow_changeBase (q_grow_res_L (G := G) (i := 503000000) (j := 503500000) (by decide) (by decide)) q503_grow_acc)
    (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep G)).1

private theorem grow_q503_aim (G : Scale) [PlayerDials.Deep G] : W1.Grow (Q 503000000) (aim G).val 1 :=
  grow_changeBase q503_grow_acc (ErXtrClean.XTR.Lab.res_growth (G := G) (acc_mod_deep G)).1

private theorem d2_approx_nat_L {G : Scale} [PlayerDials.Deep G] {κ : Sig G}
    {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C} {n : Hy ℕ} (mn : G.Mod (hnatToReal n))
    {path : Hy ℕ → E.Ray} (hpath : LegalRayFam (I := HFin (n + 1)) (fun i => path (hval i)))
    (Z : E.Ray) :
    ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n →
      G.EqMod (ieval u k) ((path k).d2 Z).val := by
  let _ : HFinite (HFin (n + 1)) := finite_fin (n + 1)
  have sm1 : G.Small (HFin (n + 1)) := small_hFin (by rw [real_add_nat, real_one_nat]; exact mod_add mn (mod_one G))
  let _ : Testable (HFin (n + 1)) := small_testable sm1
  let _ : Nonempty (HFin (n + 1)) := ⟨hFinZero n⟩
  obtain ⟨w, hw⟩ := hpath.d2_approx (LegalRayFam.const Z)
  obtain ⟨u, hu⟩ := internalComp ⟨w, rfl⟩ (internal_hFinOfClamp n)
  refine ⟨u, fun k hk => ?_⟩
  rw [← congrFun hu k]
  have h := hw (hFinOfClamp n k)
  dsimp only at h
  rwa [hFinOfClamp_val, min_eq_left hk] at h

end CltHelpers

/-! ## 1. `Play/Walk`: Remaining Variance, Heat Blur, and Initial-Segment Energy Bounds -/

section PlayWalk

/-- Internal arrow `j ↦ r * ∑_{i ≥ j} (t * v i)^2` on `fixed ℕ → fixed ℝ`. -/
def lineVarFn (r t : Hy ℝ) (v : Weights) : Arr (fixed ℕ) (fixed ℝ) := by
  have hB : Bank.token = GermKit.g Stage.first (fun k => Fin (bankFn k)) :=
    fin_token bank_repr
  let a1 := exists_pay ((tok_payload (I := fixed ℝ) r).trans (fixedTok ℝ Stage.first))
  let a2 := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ a1.choose.stage))
  let a3 := exists_pay ((tok_payload v).trans (arrTok (atStage (atStage hB a1.choose) a2.choose) (fixedTok ℤ a2.choose.stage)))
  let q := (a1.choose.comp a2.choose).comp a3.choose
  exact pack (arrTok (fixedTok ℕ q.stage) (fixedTok ℝ q.stage))
    (fun k n =>
      a1.choose_spec.choose (a2.choose (a3.choose k)) *
        ∑ i : Fin (bankFn (q k)),
          if n ≤ i.val then
            (a2.choose_spec.choose (a3.choose k) * (a3.choose_spec.choose k i : ℝ)) ^ 2
          else 0)

def lineVar (r t : Hy ℝ) (v : Weights) (j : Hy ℕ) : Hy ℝ :=
  ieval (lineVarFn r t v) j

theorem internal_lineVar (r t : Hy ℝ) (v : Weights) :
    IsInternal (A := fixed ℕ) (B := fixed ℝ) (lineVar r t v) :=
  internal_eval (lineVarFn r t v)

/-- Stage-uniform germ evaluation of `lineVar` at any joint stage. -/
theorem lineVar_at {s : Stage} {ns : Sample → ℕ} {rs ts : Sample → ℝ}
    {vs : ∀ k, Fin (ns k) → ℤ} {js : Sample → ℕ}
    {r t : Hy ℝ} {v : Weights} {j : Hy ℕ}
    (hN : N = germ s ns) (hr : r = germ s rs) (ht : t = germ s ts)
    (hv : payload v = pay s vs) (hj : j = germ s js) :
    lineVar r t v j = germ s (fun k => rs k * ∑ i : Fin (ns k), if js k ≤ i.val then (ts k * (vs k i : ℝ)) ^ 2 else 0) := by
  unfold lineVar lineVarFn; dsimp only
  let hB : Bank.token = GermKit.g Stage.first (fun k => Fin (bankFn k)) := fin_token bank_repr
  let a1 := exists_pay ((tok_payload (I := fixed ℝ) r).trans (fixedTok ℝ Stage.first))
  let a2 := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ a1.choose.stage))
  let a3 := exists_pay ((tok_payload v).trans (arrTok (atStage (atStage hB a1.choose) a2.choose) (fixedTok ℤ a2.choose.stage)))
  let q := (a1.choose.comp a2.choose).comp a3.choose
  let q1 := Reidx.grow (Stage.le_joint_left q.stage s)
  let q2 := Reidx.grow (Stage.le_joint_right q.stage s)
  have hfn_pay : payload (pack (arrTok (fixedTok ℕ q.stage) (fixedTok ℝ q.stage))
      (fun k n => a1.choose_spec.choose (a2.choose (a3.choose k)) *
        ∑ i : Fin (bankFn (q k)),
          if n ≤ i.val then (a2.choose_spec.choose (a3.choose k) * (a3.choose_spec.choose k i : ℝ)) ^ 2 else 0)) =
      pay q.stage _ := payPack _ _
  have hj_pay : payload (j : fixed ℕ) = pay q1.stage (fun k => js (q2 k)) :=
    payFixed (j : fixed ℕ) (hj.trans (congrArg (germEquiv ℕ).symm (g_reidx q2 js).symm))
  have hev := fixedPay (evalPay (fixedTok ℝ q1.stage) (payAt hfn_pay q1) hj_pay)
  have hN_ev : ∀ᶠ k in base q1.stage, bankFn (q (q1 k)) = ns (q2 k) := by
    have h1 := reindexNat bank_repr (q.comp q1)
    have h2 := reindexNat hN q2
    exact germ_eq.mp (h1.symm.trans h2)
  have hr_ev : ∀ᶠ k in base q1.stage, a1.choose_spec.choose (a2.choose (a3.choose (q1 k))) = rs (q2 k) := by
    have h1 := reindexReal (reindexReal (reindexReal (fixedPay (x := (r : fixed ℝ)) a1.choose_spec.choose_spec.symm) a2.choose) a3.choose) q1
    have h2 := reindexReal hr q2
    exact germ_eq.mp (h1.symm.trans h2)
  have ht_ev : ∀ᶠ k in base q1.stage, a2.choose_spec.choose (a3.choose (q1 k)) = ts (q2 k) := by
    have h1 := reindexReal (reindexReal (fixedPay (x := (t : fixed ℝ)) a2.choose_spec.choose_spec.symm) a3.choose) q1
    have h2 := reindexReal ht q2
    exact germ_eq.mp (h1.symm.trans h2)
  have hv_ev : ∀ᶠ k in base q1.stage, HEq (a3.choose_spec.choose (q1 k)) (vs (q2 k)) := by
    have h1 : payload v = pay q1.stage (fun k => a3.choose_spec.choose (q1 k)) := payAt a3.choose_spec.choose_spec.symm q1
    have h2 : payload v = pay q1.stage (fun k => vs (q2 k)) := payAt hv q2
    exact pay_heq_of_eq (h1.symm.trans h2)
  rw [hev]
  refine (germ_eq.mpr ?_).trans (congrArg (germEquiv ℝ).symm (g_reidx q2 _))
  filter_upwards [hN_ev, hr_ev, ht_ev, hv_ev] with k hNk hrk htk hvk
  rw [hrk, htk]
  exact congrArg (rs (q2 k) * ·) (sum_fin_ite_congr hNk hvk (js (q2 k)) (ts (q2 k)))

theorem lineVar_nonneg {r : Hy ℝ} (hr : 0 ≤ r) (t : Hy ℝ) (v : Weights) (j : Hy ℕ) :
    0 ≤ lineVar r t v j := by
  have hB : Bank.token = GermKit.g Stage.first (fun k => Fin (bankFn k)) := fin_token bank_repr
  obtain ⟨q1, rs, hrs⟩ := exists_pay ((tok_payload (I := fixed ℝ) r).trans (fixedTok ℝ Stage.first))
  obtain ⟨q2, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ q1.stage))
  obtain ⟨q3, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage (atStage hB q1) q2) (fixedTok ℤ q2.stage)))
  obtain ⟨q4, js, hjs⟩ := exists_pay ((tok_payload (I := fixed ℕ) j).trans (fixedTok ℕ q3.stage))
  let q := ((q1.comp q2).comp q3).comp q4
  have hN := reindexNat bank_repr q
  have hr' := reindexReal (reindexReal (reindexReal (fixedPay (x := (r : fixed ℝ)) hrs.symm) q2) q3) q4
  have ht' := reindexReal (reindexReal (fixedPay (x := (t : fixed ℝ)) hts.symm) q3) q4
  have hv' : payload v = pay q4.stage (fun k => vs (q4 k)) := payAt hvs.symm q4
  have hj' := fixedPay (x := (j : fixed ℕ)) hjs.symm
  rw [lineVar_at hN hr' ht' hv' hj', show (0 : Hy ℝ) = germ q4.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
  have hr_ev : ∀ᶠ k in base q4.stage, 0 ≤ rs (q2 (q3 (q4 k))) := by
    rw [hr', show (0 : Hy ℝ) = germ q4.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hr
    exact (hyPred₂_iff (· ≤ ·)).mp hr
  exact (hyPred₂_iff (· ≤ ·)).mpr (hr_ev.mono fun k hk =>
    mul_nonneg hk (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity))

theorem lineVar_le_zero {r : Hy ℝ} (hr : 0 ≤ r) (t : Hy ℝ) (v : Weights) (j : Hy ℕ) :
    lineVar r t v j ≤ lineVar r t v 0 := by
  have hB : Bank.token = GermKit.g Stage.first (fun k => Fin (bankFn k)) := fin_token bank_repr
  obtain ⟨q1, rs, hrs⟩ := exists_pay ((tok_payload (I := fixed ℝ) r).trans (fixedTok ℝ Stage.first))
  obtain ⟨q2, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ q1.stage))
  obtain ⟨q3, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage (atStage hB q1) q2) (fixedTok ℤ q2.stage)))
  obtain ⟨q4, js, hjs⟩ := exists_pay ((tok_payload (I := fixed ℕ) j).trans (fixedTok ℕ q3.stage))
  let q := ((q1.comp q2).comp q3).comp q4
  have hN := reindexNat bank_repr q
  have hr' := reindexReal (reindexReal (reindexReal (fixedPay (x := (r : fixed ℝ)) hrs.symm) q2) q3) q4
  have ht' := reindexReal (reindexReal (fixedPay (x := (t : fixed ℝ)) hts.symm) q3) q4
  have hv' : payload v = pay q4.stage (fun k => vs (q4 k)) := payAt hvs.symm q4
  have hj' := fixedPay (x := (j : fixed ℕ)) hjs.symm
  have h0' : (0 : Hy ℕ) = germ q4.stage (fun _ => (0 : ℕ)) := (germ_const _ _).symm
  rw [lineVar_at hN hr' ht' hv' hj', lineVar_at hN hr' ht' hv' h0']
  have hr_ev : ∀ᶠ k in base q4.stage, 0 ≤ rs (q2 (q3 (q4 k))) := by
    rw [hr', show (0 : Hy ℝ) = germ q4.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at hr
    exact (hyPred₂_iff (· ≤ ·)).mp hr
  exact (hyPred₂_iff (· ≤ ·)).mpr (hr_ev.mono fun k hk =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
      simp only [Nat.zero_le, ite_true]; split_ifs <;> first | exact le_rfl | positivity) hk)

/-- Short active linear program scaled by gain `g`, targeting `sd`. -/
structure Walk (f : Fuel) (g : Gain) (v : Weights) (n : Hy ℕ) (sd : Hy ℝ) : Prop where
  valid : Valid v
  le : n ≤ N
  size : W1.Grow accuracy.v (hnatToReal n) (hnatToReal J)
  short (i : Bank) : n ≤ hval i → ieval v i = 0
  small (i : Bank) : accuracy.Mod (hnatToReal J * (stepGain g (ieval v i)).val ^ 2)
  total : lineVar f.val g.val v 0 = sd ^ 2
  nn : 0 ≤ sd
  bound : accuracy.Mod sd

/-- Heat sd for step `j`: remaining steps plus floor noise. -/
def blur (f : Fuel) (g : Gain) (v : Weights) (j : Hy ℕ) : Hy ℝ :=
  hsqrt (lineVar f.val g.val v j + (δ⁻¹) ^ 2)

theorem internal_blur (f : Fuel) (g : Gain) (v : Weights) :
    IsInternal (A := fixed ℕ) (B := fixed ℝ) (blur f g v) := by
  unfold blur
  exact internalComp (unaryInternalP Real.sqrt (internalId (fixed ℝ)))
    (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y)
      (internal_lineVar f.val g.val v) (internalConst (fixed ℕ) (B := fixed ℝ) ((δ⁻¹) ^ 2)))

theorem blur_sq (f : Fuel) (g : Gain) (v : Weights) (j : Hy ℕ) :
    δ⁻¹ ≤ blur f g v j ∧ blur f g v j ^ 2 = lineVar f.val g.val v j + (δ⁻¹) ^ 2 := by
  have hlv := lineVar_nonneg f.pos.le g.val v j
  have hδ := inv_pos.mpr δ_pos
  have hnn : 0 ≤ lineVar f.val g.val v j + (δ⁻¹) ^ 2 := add_nonneg hlv (sq_nonneg _)
  have hsq : blur f g v j ^ 2 = lineVar f.val g.val v j + (δ⁻¹) ^ 2 := hsqrt_sq hnn
  have hle : δ⁻¹ ≤ blur f g v j := by
    have h1 : (δ⁻¹) ^ 2 ≤ blur f g v j ^ 2 := by rw [hsq]; linarith only [hlv]
    have hbn : 0 ≤ blur f g v j := hsqrt_nonneg _
    nlinarith only [h1, hδ, hbn]
  exact ⟨hle, hsq⟩

namespace Walk
variable {f : Fuel} {g : Gain} {v : Weights} {n : Hy ℕ} {sd : Hy ℝ}

theorem soft (w : Walk f g v n sd) (j : Hy ℕ) : accuracy.Mod (blur f g v j) := by
  have hle := lineVar_le_zero f.pos.le g.val v j
  rw [w.total] at hle
  have hsq := (blur_sq f g v j).2
  have hδ : (δ⁻¹) ^ 2 ≤ 1 := by
    have h1 : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 503500000))
    nlinarith only [h1, inv_pos.mpr δ_pos]
  have hbd : blur f g v j ≤ |sd| + 1 := by
    have hnn := hsqrt_nonneg (lineVar f.val g.val v j + (δ⁻¹) ^ 2)
    have hsq_le : blur f g v j ^ 2 ≤ (|sd| + 1) ^ 2 := by
      have : (|sd| + 1) ^ 2 = sd ^ 2 + 2 * |sd| + 1 := by rw [add_sq, sq_abs]; ring
      linarith only [hsq, hle, hδ, this, abs_nonneg sd]
    nlinarith only [hnn, hsq_le, abs_nonneg sd]
  exact mod_of_abs_le (mod_add (mod_abs w.bound) (mod_one _)) (by
    have hbn : 0 ≤ blur f g v j := hsqrt_nonneg _
    rw [abs_of_nonneg hbn, abs_of_nonneg (add_nonneg (abs_nonneg sd) zero_le_one)]
    exact hbd)

theorem first (w : Walk f g v n sd) : W1.AlmostEq accuracy.v (blur f g v 0) sd := by
  have k := blur_sq f g v 0
  rw [w.total] at k
  have hδ := inv_pos.mpr δ_pos
  have hbn : 0 ≤ blur f g v 0 := hsqrt_nonneg _
  have h1 : sd ≤ blur f g v 0 := by nlinarith only [k.2, w.nn, hbn, sq_nonneg δ⁻¹]
  have h2 : blur f g v 0 ≤ sd + δ⁻¹ := by nlinarith only [k.2, w.nn, hδ, hbn]
  have hdiff : 0 ≤ blur f g v 0 - sd ∧ blur f g v 0 - sd ≤ δ⁻¹ := ⟨by linarith only [h1], by linarith only [h2]⟩
  have hδ_tiny : accuracy.Tiny δ⁻¹ :=
    much_change q503_grow_acc (q_inv_much_of_lt (i := 503000000) (j := 503500000) (by omega))
  exact much_of_le_nonneg_L hdiff.1 hdiff.2 hδ_tiny

theorem last (w : Walk f g v n sd) : blur f g v n = δ⁻¹ := by
  have h0 : lineVar f.val g.val v n = 0 := by
    have hB : Bank.token = GermKit.g Stage.first (fun k => Fin (bankFn k)) := fin_token bank_repr
    obtain ⟨q1, rs, hrs⟩ := exists_pay ((tok_payload (I := fixed ℝ) f.val).trans (fixedTok ℝ Stage.first))
    obtain ⟨q2, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) g.val).trans (fixedTok ℝ q1.stage))
    obtain ⟨q3, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage (atStage hB q1) q2) (fixedTok ℤ q2.stage)))
    obtain ⟨q4, ns, hns⟩ := exists_pay ((tok_payload (I := fixed ℕ) n).trans (fixedTok ℕ q3.stage))
    let q := ((q1.comp q2).comp q3).comp q4
    have hN := reindexNat bank_repr q
    have hr' := reindexReal (reindexReal (reindexReal (fixedPay (x := (f.val : fixed ℝ)) hrs.symm) q2) q3) q4
    have ht' := reindexReal (reindexReal (fixedPay (x := (g.val : fixed ℝ)) hts.symm) q3) q4
    have hv' : payload v = pay q4.stage (fun k => vs (q4 k)) := payAt hvs.symm q4
    have hn' := fixedPay (x := (n : fixed ℕ)) hns.symm
    rw [lineVar_at hN hr' ht' hv' hn', show (0 : Hy ℝ) = germ q4.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    have hall : ∀ᶠ k in base q4.stage, ∀ i : Fin (bankFn (q k)), ns k ≤ i.val → vs (q4 k) i = 0 := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim q4.stage))).mp
        (Eventually.of_forall fun k => Classical.em (∀ i : Fin (bankFn (q k)), ns k ≤ i.val → vs (q4 k) i = 0))
      apply hor.resolve_right
      intro hne
      obtain ⟨t, _, ht⟩ := reindex_of_eventually hne
      have hex (k : Sample) : ∃ i : Fin (bankFn (q (t k))), ns (t k) ≤ i.val ∧ vs (q4 (t k)) i ≠ 0 := by
        by_contra h; push Not at h; exact ht k h
      choose is his using hex
      let b0 : Bank := pack (atStage (fin_token hN) t) is
      have hb0 : payload b0 = pay t.stage is := payPack _ _
      have hval_b0 := valPay (reindexNat hN t) hb0
      have hle_b0 : n ≤ hval b0 := by
        rw [reindexNat hn' t, hval_b0]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (his k).1)
      have hzero := w.short b0 hle_b0
      have hev := fixedPay (evalPay (fixedTok ℤ t.stage) (payAt hv' t) hb0)
      rw [hzero, show (0 : Hy ℤ) = germ t.stage (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at hev
      obtain ⟨k, hk⟩ := (germ_eq.mp hev).exists
      exact (his k).2 hk.symm
    exact germ_eq.mpr (hall.mono fun k hk =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => by
        split_ifs with h
        · rw [hk i h]; simp
        · rfl))
  unfold blur; rw [h0, zero_add]
  have hsq := hsqrt_sq (sq_nonneg δ⁻¹)
  have hnn := hsqrt_nonneg ((δ⁻¹) ^ 2)
  have hδ := inv_pos.mpr δ_pos
  nlinarith only [hsq, hnn, hδ]

theorem step (w : Walk f g v n sd) (i : Bank) :
    blur f g v (hval i + 1) ^ 2 + f.val * (stepGain g (ieval v i)).val ^ 2 = blur f g v (hval i) ^ 2 := by
  rw [(blur_sq f g v _).2, (blur_sq f g v _).2, stepGain_val g (w.valid i), mul_pow, sq_abs, ← mul_pow]
  have hsub : lineVar f.val g.val v (hval i) - lineVar f.val g.val v (hval i + 1) =
      f.val * (g.val * hintToReal (ieval v i)) ^ 2 := by
    have hB : Bank.token = GermKit.g Stage.first (fun k => Fin (bankFn k)) := fin_token bank_repr
    obtain ⟨q1, rs, hrs⟩ := exists_pay ((tok_payload (I := fixed ℝ) f.val).trans (fixedTok ℝ Stage.first))
    obtain ⟨q2, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) g.val).trans (fixedTok ℝ q1.stage))
    obtain ⟨q3, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage (atStage hB q1) q2) (fixedTok ℤ q2.stage)))
    obtain ⟨q4, is, his⟩ := exists_pay ((tok_payload i).trans (atStage (atStage (atStage hB q1) q2) q3))
    have hN := reindexNat (reindexNat (reindexNat (reindexNat bank_repr q1) q2) q3) q4
    have hr' := reindexReal (reindexReal (reindexReal (fixedPay (x := (f.val : fixed ℝ)) hrs.symm) q2) q3) q4
    have ht' := reindexReal (reindexReal (fixedPay (x := (g.val : fixed ℝ)) hts.symm) q3) q4
    have hv' : payload v = pay q4.stage (fun k => vs (q4 k)) := payAt hvs.symm q4
    have hi_val : hval i = germ q4.stage (fun k => (is k).val) := valPay hN his.symm
    have hi1_val : hval i + 1 = germ q4.stage (fun k => (is k).val + 1) := by
      rw [hi_val, show (1 : Hy ℕ) = germ q4.stage (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
      exact hyMap₂_germ (· + ·) _ _ _
    have hvi : hintToReal (ieval v i) = germ q4.stage (fun k => (vs (q4 k) (is k) : ℝ)) := by
      have hev := fixedPay (evalPay (fixedTok ℤ q4.stage) hv' his.symm)
      rw [hev]; unfold hintToReal; exact hyMap_germ _ _ _
    rw [lineVar_at hN hr' ht' hv' hi_val, lineVar_at hN hr' ht' hv' hi1_val, hr', ht', hvi, sq]
    change hyMap₂ (fun x y : ℝ => x - y) (germ q4.stage _) (germ q4.stage _) =
      hyMap₂ (fun x y : ℝ => x * y) (germ q4.stage _)
        (hyMap₂ (fun x y : ℝ => x * y) (hyMap₂ (fun x y : ℝ => x * y) (germ q4.stage _) (germ q4.stage _))
          (hyMap₂ (fun x y : ℝ => x * y) (germ q4.stage _) (germ q4.stage _)))
    simp only [hyMap₂_germ]
    refine germ_eq.mpr (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [← mul_sub (rs (q2 (q3 (q4 k)))), ← Finset.sum_sub_distrib, Finset.sum_eq_single (is k)]
    · simp [sq]
    · intro j _ hne
      have hne' : j.val ≠ (is k).val := fun h => hne (Fin.ext h)
      split_ifs <;> first | rw [sub_self] | omega
    · simp
  linarith only [hsub]

theorem index_mod (w : Walk f g v n sd) (i : Bank) (lt : hval i < n) :
    W1.Grow (Q 505000000) (hnatToReal (hval i)) 1 := by
  have h1 : hnatToReal (hval i) ≤ hnatToReal n := real_le_iff.mpr lt.le
  have h2 := ErXtrClean.XTR.Lab.change_growth (q_grow_of_le_PB (i := 503000000) (j := 505000000) (by omega))
    (ErXtrClean.XTR.Lab.change_growth q503_grow_acc w.size)
  have h3 : W1.Grow (Q 505000000) (hnatToReal n) 1 := by
    obtain ⟨c, hc⟩ := h2
    refine ⟨c + 1, ?_⟩
    rw [abs_one, mul_one, pow_succ]
    have hJ : |hnatToReal J| ≤ max 2 |Q 505000000| := le_max_right 2 _
    exact hc.trans (mul_le_mul_of_nonneg_left hJ (pow_nonneg (le_trans (by norm_num) (le_max_left 2 _)) c))
  exact grow_of_abs_le_L h3 (by rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _)]; exact h1)

/-- Partial-sum energy moderate at `J` by step bounds and walking distance. -/
theorem mild (w : Walk f g v n sd) {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
    {d : Deck E} (l : d.Late f) (s : Bit) {j : Hy ℕ} (le : j ≤ n) :
    (d.line g v s j).Mild (jGoal G) := by
  let P (k : Hy ℕ) : G.R := (d.line g v s k).chord 0
  have fold := l.plays.line g v s
  have hz_d2 : W1.Much (peak G).val ((d.line g v s 0).d2 0).val 1 := fold.zero
  have hz : W1.Much (peak G).val (P 0).val 1 := by
    unfold P Ray.chord
    set rs0 : G.R := resSqrt ((d.line g v s 0).d2 0)
    have hsq : rs0 ^ 2 = (d.line g v s 0).d2 0 := resSqrt_sq (Ray.d2_nonneg _ _)
    have hm_sq : W1.Much (peak G).val (rs0.val ^ 2) 1 := by
      have ht : G.EqMod (rs0.val ^ 2) (res G (rs0.val ^ 2)).val := res_approx (mod_pow2 (mod_mem rs0.property))
      rw [res_sq_R rs0, hsq] at ht
      have hsum := much_add (much_of_tiny_mod (polish_mod_deep G) ht)
        (much_change (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).2 hz_d2)
      rw [sub_add_cancel] at hsum
      exact much_change (ErXtrClean.XTR.Lab.res_growth (G := G) (polish_mod_deep G)).1 hsum
    exact much_of_sq_much_L hm_sq
  suffices hPj : W1.Grow (jGoal G).val (P j).val 1 by
    have hsq : P j ^ 2 = (d.line g v s j).energy := by
      unfold P Ray.chord; rw [Ray.d2_zero]; exact resSqrt_sq (Ray.energy_nonneg _)
    have heq : (d.line g v s j).energy = res G ((P j).val * (P j).val) := by
      rw [← hsq, sq]; exact res_mul_R (P j) (P j)
    unfold Ray.Mild; rw [heq]
    exact grow_res_of_mod_L (mod_mul (mod_mem (P j).property) (mod_mem (P j).property)) (grow_mul_one_L hPj hPj)
  have h0_le : (0 : Hy ℕ) ≤ j := nat_zero_le j
  rcases h0_le.eq_or_lt with e | pos
  · rw [← e]
    exact grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact abs_le_one_of_much_L hz)
  have hP_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ j → G.EqMod (ieval u k) (P k).val := by
    have hleg := (g * cool).legal_on (d.legal_path_end live (linear v) s)
    obtain ⟨ud, hud⟩ := d2_approx_nat_L (path := fun k => d.line g v s k) (Deck.bank_mod_deep G) hleg 0
    obtain ⟨u, hu⟩ := internalComp (unaryInternalP Real.sqrt (internalId (fixed ℝ))) ⟨ud, rfl⟩
    refine ⟨u, fun k hk => ?_⟩
    rw [← congrFun hu k]
    have hkN : k ≤ N := hk.trans (le.trans w.le)
    have h1 := hud k hkN
    have hrt : G.Tiny (hsqrt (ieval ud k) - hsqrt ((d.line g v s k).d2 0).val) := by
      have hdiff_le : |hsqrt (ieval ud k) - hsqrt ((d.line g v s k).d2 0).val| ^ 2 ≤ |ieval ud k - ((d.line g v s k).d2 0).val| := by
        have hnn2 : 0 ≤ ((d.line g v s k).d2 0).val := Ray.d2_nonneg _ _
        rcases le_total 0 (ieval ud k) with hnn1 | hnp1
        · have hs1 := hsqrt_nonneg (ieval ud k)
          have hs2 := hsqrt_nonneg ((d.line g v s k).d2 0).val
          rw [sq_abs]
          have hsq1 := hsqrt_sq hnn1; have hsq2 := hsqrt_sq hnn2
          rcases le_total (hsqrt (ieval ud k)) (hsqrt ((d.line g v s k).d2 0).val) with hle' | hle'
          · rw [abs_of_nonpos (by nlinarith only [hs1, hs2, hle', hsq1, hsq2])]; nlinarith only [hs1, hs2, hle', hsq1, hsq2]
          · rw [abs_of_nonneg (by nlinarith only [hs1, hs2, hle', hsq1, hsq2])]; nlinarith only [hs1, hs2, hle', hsq1, hsq2]
        · rw [hsqrt_of_nonpos hnp1, zero_sub, abs_neg, sq_abs, hsqrt_sq hnn2,
            abs_of_nonpos (by linarith only [hnp1, hnn2])]
          linarith only [hnp1]
      exact much_of_sq_much_L (tiny_of_abs_le h1 (by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact hdiff_le))
    have ht2 : G.Tiny (hsqrt ((d.line g v s k).d2 0).val - (P k).val) := by
      have hnn : 0 ≤ ((d.line g v s k).d2 0).val := Ray.d2_nonneg _ _
      have hPk_nn : 0 ≤ (P k).val := resSqrt_nonneg _
      set a0 := hsqrt ((d.line g v s k).d2 0).val
      have hs1 : 0 ≤ a0 := hsqrt_nonneg _
      have hsq1 : a0 ^ 2 = ((d.line g v s k).d2 0).val := hsqrt_sq hnn
      have hsq2 : G.Tiny ((P k).val ^ 2 - ((d.line g v s k).d2 0).val) := by
        have ht : G.EqMod ((P k).val ^ 2) (res G ((P k).val ^ 2)).val := res_approx (mod_pow2 (mod_mem (P k).property))
        rw [res_sq_R (P k)] at ht
        have hPsq : P k ^ 2 = (d.line g v s k).d2 0 := resSqrt_sq (Ray.d2_nonneg _ _)
        rwa [hPsq] at ht
      have hle_sq : |a0 - (P k).val| ^ 2 ≤ |((P k).val ^ 2 - ((d.line g v s k).d2 0).val)| := by
        rw [sq_abs, ← hsq1]
        rcases le_total a0 (P k).val with h | h
        · rw [abs_of_nonneg (by nlinarith only [hs1, hPk_nn, h])]; nlinarith only [hs1, hPk_nn, h]
        · rw [abs_of_nonpos (by nlinarith only [hs1, hPk_nn, h])]; nlinarith only [hs1, hPk_nn, h]
      exact much_of_sq_much_L (tiny_of_abs_le hsq2 (by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact hle_sq))
    have hsum := tiny_add hrt ht2
    have heq : (hsqrt (ieval ud k) - hsqrt ((d.line g v s k).d2 0).val) +
        (hsqrt ((d.line g v s k).d2 0).val - (P k).val) =
        hsqrt (ieval ud k) - (P k).val := by ring
    rwa [heq] at hsum
  obtain ⟨i, hi_lt, hgain⟩ := gain_step pos (le.trans w.le) P hP_app
  let A := d.line g v s (hval i)
  let U := d.cell g v s i
  let B := d.line g v s (hval i + 1)
  have hcell : U.Mild (jGoal G) := by
    unfold U Deck.cell Ray.Mild
    rw [Gain.energy]
    have h1 := w.small i
    have hsg_mod : accuracy.Mod ((stepGain g (ieval v i)).val ^ 2) := by
      have hJge : (1 : Hy ℝ) ≤ hnatToReal J := le_trans (by norm_num) (q_ge_two 505000000)
      exact mod_of_abs_le h1 (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (real_nat_nn J) (sq_nonneg _))]
        nlinarith only [hJge, sq_nonneg (stepGain g (ieval v i)).val])
    have hsg_j : W1.Grow (jGoal G).val ((stepGain g (ieval v i)).cash G ^ 2).val 1 := by
      unfold Gain.cash
      rw [← res_pow2_of_mod ((stepGain g (ieval v i)).mod G)]
      exact grow_res_of_mod_L (mod_pow2 ((stepGain g (ieval v i)).mod G))
        (grow_changeBase (grow_jGoal_acc G) hsg_mod)
    rw [res_mul_R]
    exact grow_res_of_mod_L (mod_mul (mod_mem ((stepGain g (ieval v i)).cash G ^ 2).property)
        (mod_mem (d.X (ipair live i) (turn s (ieval v i))).energy.property))
      (grow_mul_one_L hsg_j (l.X_j (ipair live i) (turn s (ieval v i))))
  have hzip : W1.Grow (jGoal G).val ((A + U).chord A).val 1 := by
    have hcomm : A + U = U + A := by apply Ray.ext; intro w0; exact flagAdd_comm (A w0) (U w0)
    rw [hcomm]
    have ht := U.chord_zip 0 A
    have h0A : (0 : E.Ray) + A = A := by apply Ray.ext; intro w0; exact flagAdd_zero_left (A w0)
    rw [h0A] at ht
    have hU0 : W1.Grow (jGoal G).val (U.chord 0).val 1 := by
      have hsq : U.chord 0 ^ 2 = U.energy := by
        unfold Ray.chord; rw [Ray.d2_zero]; exact resSqrt_sq (Ray.energy_nonneg U)
      have hle : (U.chord 0).val ≤ U.energy.val + 2 := by
        have hnn : 0 ≤ (U.chord 0).val := Ray.chord_nonneg _ _
        have h1 : (U.chord 0).val ^ 2 ≤ U.energy.val + 1 := by
          have ht0 : G.EqMod ((U.chord 0).val ^ 2) (res G ((U.chord 0).val ^ 2)).val :=
            res_approx (mod_pow2 (mod_mem (U.chord 0).property))
          rw [res_sq_R (U.chord 0), hsq] at ht0
          have hlt1 := abs_le_one_of_much_L (much_of_tiny_mod (mod_one G) ht0)
          linarith only [(abs_le.mp hlt1).2]
        nlinarith only [hnn, h1, sq_nonneg ((U.chord 0).val - 1)]
      have hgr2 : W1.Grow (jGoal G).val (2 : Hy ℝ) 1 := by
        rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)
      exact grow_of_abs_le_L (grow_add hcell hgr2) (by
        have hnn : 0 ≤ (U.chord 0).val := Ray.chord_nonneg _ _
        have he_nn : 0 ≤ U.energy.val := Ray.energy_nonneg U
        rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith only [he_nn])]; exact hle)
    exact grow_of_abs_le_L hU0 (by
      have hnn : (0 : Hy ℝ) ≤ ((U + A).chord A).val := Ray.chord_nonneg _ _
      have ht' : ((U + A).chord A).val ≤ (U.chord 0).val := ht
      rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans ht')]; exact ht')
  have he : Ray.Near (peak G) B (A + U) := fold.step i
  have hB_AU : W1.Grow (jGoal G).val (B.chord (A + U)).val 1 := by
    have hlt1 : (B.d2 (A + U)).val ≤ 1 := by
      have hnn : 0 ≤ (B.d2 (A + U)).val := Ray.d2_nonneg _ _
      have habs := abs_le_one_of_much_L he
      rwa [abs_of_nonneg hnn] at habs
    have hsq : B.chord (A + U) ^ 2 = B.d2 (A + U) := resSqrt_sq (Ray.d2_nonneg _ _)
    have hle2 : (B.chord (A + U)).val ≤ 2 := by
      have hnn : 0 ≤ (B.chord (A + U)).val := Ray.chord_nonneg _ _
      have h1 : (B.chord (A + U)).val ^ 2 ≤ 2 := by
        have ht0 : G.EqMod ((B.chord (A + U)).val ^ 2) (res G ((B.chord (A + U)).val ^ 2)).val :=
          res_approx (mod_pow2 (mod_mem (B.chord (A + U)).property))
        rw [res_sq_R (B.chord (A + U)), hsq] at ht0
        have habs := abs_le_one_of_much_L (much_of_tiny_mod (mod_one G) ht0)
        linarith only [(abs_le.mp habs).2, hlt1]
      nlinarith only [hnn, h1]
    have hgr2 : W1.Grow (jGoal G).val (2 : Hy ℝ) 1 := by
      rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)
    exact grow_of_abs_le_L hgr2 (by
      have hnn : 0 ≤ (B.chord (A + U)).val := Ray.chord_nonneg _ _
      rw [abs_of_nonneg hnn, abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2)]; exact hle2)
  have hstep_le : P (hval i + 1) - P (hval i) ≤ B.chord (A + U) + (A + U).chord A := by
    have ht1 := B.chord_triangle A 0
    have ht2 := B.chord_triangle (A + U) A
    linarith only [ht1, ht2]
  have hsum_gr : W1.Grow (jGoal G).val (B.chord (A + U) + (A + U).chord A).val 1 := by
    rw [res_add_R]
    exact grow_res_of_mod_L (mod_add (mod_mem (B.chord (A + U)).property) (mod_mem ((A + U).chord A).property)) (grow_add hB_AU hzip)
  have hPj_le : P j ≤ P 0 + res G (hnatToReal j) * (B.chord (A + U) + (A + U).chord A) := by
    have hj_nn : (0 : G.R) ≤ res G (hnatToReal j) := by
      rw [← res_zero G]
      exact res_mono (mod_zero G) (mod_of_abs_le (Deck.bank_mod_deep G) (by
        rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _)]; exact real_le_iff.mpr (le.trans w.le))) (real_nat_nn j)
    have hmul := mul_le_mul_of_nonneg_left hstep_le hj_nn
    linarith only [hgain, hmul]
  have hj_gr : W1.Grow (jGoal G).val (res G (hnatToReal j)).val 1 := by
    have h1 := ErXtrClean.XTR.Lab.change_growth (q_grow_of_le_PB (i := 503000000) (j := 505000000) (by omega))
      (ErXtrClean.XTR.Lab.change_growth q503_grow_acc w.size)
    have h2 : W1.Grow (Q 505000000) (hnatToReal j) 1 := by
      obtain ⟨c, hc⟩ := h1
      refine ⟨c + 1, ?_⟩
      rw [abs_one, mul_one, pow_succ, abs_of_nonneg (real_nat_nn j)]
      rw [abs_of_nonneg (real_nat_nn n)] at hc
      have hle_j : hnatToReal j ≤ hnatToReal n := real_le_iff.mpr le
      have hJ : |hnatToReal J| ≤ max 2 |Q 505000000| := le_max_right 2 _
      exact (hle_j.trans hc).trans (mul_le_mul_of_nonneg_left hJ (pow_nonneg (le_trans (by norm_num) (le_max_left 2 _)) c))
    exact grow_res_of_mod_L (mod_of_abs_le (Deck.bank_mod_deep G) (by
        rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (real_nat_nn _)]; exact real_le_iff.mpr (le.trans w.le)))
      (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by omega))) h2)
  have hP0_gr : W1.Grow (jGoal G).val (P 0).val 1 :=
    grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact abs_le_one_of_much_L hz)
  have hrhs_gr : W1.Grow (jGoal G).val (P 0 + res G (hnatToReal j) * (B.chord (A + U) + (A + U).chord A)).val 1 := by
    have hmul_gr : W1.Grow (jGoal G).val (res G (hnatToReal j) * (B.chord (A + U) + (A + U).chord A)).val 1 := by
      rw [res_mul_R]
      exact grow_res_of_mod_L (mod_mul (mod_mem (res G (hnatToReal j)).property)
          (mod_mem (B.chord (A + U) + (A + U).chord A).property)) (grow_mul_one_L hj_gr hsum_gr)
    rw [res_add_R]
    exact grow_res_of_mod_L (mod_add (mod_mem (P 0).property)
        (mod_mem (res G (hnatToReal j) * (B.chord (A + U) + (A + U).chord A)).property)) (grow_add hP0_gr hmul_gr)
  exact grow_of_abs_le_L hrhs_gr (by
    have hnn : (0 : Hy ℝ) ≤ (P j).val := Ray.chord_nonneg _ _
    have hle' : (P j).val ≤ (P 0 + res G (hnatToReal j) * (B.chord (A + U) + (A + U).chord A)).val := hPj_le
    rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hle')]; exact hle')

end Walk
end PlayWalk

/-! ## 2. `Play/Step` & `Play/CLT`: Lindeberg Replacement and Squared-Tail CLT -/

section PlayStepClt
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

private theorem raw_heat {a r s : Hy ℝ} {f : Fuel}
    (m : accuracy.Mod a) (ns : accuracy.Mod s) (nr : accuracy.Mod r)
    (lo : δ⁻¹ ≤ s) (p : 0 < s)
    (d : Deck E) (t : Gain)
    (small : accuracy.Mod (hnatToReal J * t.val ^ 2))
    (e : s ^ 2 + f.val * t.val ^ 2 = r ^ 2)
    (A : E.Ray) (u : Pairing) (b : Bit) :
    let X := d.X u b
    let D := A.bend (Heat.slope G a s m ns)
    let C0 := A.bend (Heat.lamp G a s p)
    |((A + t.on X).bend (Heat.hot G a s m ns)).energy -
        (A.bend (Heat.hot G a r m nr)).energy -
        (2 * t.cash G) * (X.pair D) -
        t.cash G ^ 2 * (d.sqTap u b C0 - res G f.val * C0.tr)| ≤
      t.cash G ^ 2 * (res G (2 * δ⁻¹) + 8 * burn X clip) := by
  dsimp only
  set X := d.X u b
  set D := A.bend (Heat.slope G a s m ns)
  set C0 := A.bend (Heat.lamp G a s p)
  have hmf : G.Mod f.val :=
    mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by omega)) f.high)
  have hm2d : G.Mod (2 * δ⁻¹) := mod_mul (mod_two G) (q_inv_mod_deep G 503500000)
  have hm_sq : G.Mod (t.val ^ 2) := mod_pow2 (t.mod G)
  -- Express every term as `E.mean` over `w : E.Ω` and compare pointwise on a joint frame of `(A w, X w)`!
  unfold Deck.sqTap Deck.tap burn Gain.cash
  rw [d.wind u b]
  have hL_eq :
      ((A + t.on X).bend (Heat.hot G a s m ns)).energy -
        (A.bend (Heat.hot G a r m nr)).energy -
        (2 * res G t.val) * (X.pair D) -
        res G t.val ^ 2 * (res G (sign b) * ((X.bend (Deck.wallop G b)).pair C0 - Deck.punch G * (X.pair C0)) - res G f.val * C0.tr) =
      E.mean (fun w =>
        (((A + t.on X).bend (Heat.hot G a s m ns)) w).d (flagZero (E.V w)) ^ 2 -
        ((A.bend (Heat.hot G a r m nr)) w).d (flagZero (E.V w)) ^ 2 -
        (2 * res G t.val) * R12EngineLift.Flag.pairCuts (X w).cut (D w).cut -
        res G t.val ^ 2 * (res G (sign b) * (R12EngineLift.Flag.pairCuts ((X.bend (Deck.wallop G b)) w).cut (C0 w).cut -
          Deck.punch G * R12EngineLift.Flag.pairCuts (X w).cut (C0 w).cut) - res G f.val * flagTr (C0 w))) := by
    rw [← Ray.d2_zero ((A + t.on X).bend (Heat.hot G a s m ns)), ← Ray.d2_zero (A.bend (Heat.hot G a r m nr))]
    have ha1 : ∃ u, Approx (fun w => (((A + t.on X).bend (Heat.hot G a s m ns)) w).d (flagZero (E.V w)) ^ 2) u :=
      E.ray_d2_approx ((A + t.on X).bend (Heat.hot G a s m ns)) 0
    have ha2 : ∃ u, Approx (fun w => ((A.bend (Heat.hot G a r m nr)) w).d (flagZero (E.V w)) ^ 2) u :=
      E.ray_d2_approx (A.bend (Heat.hot G a r m nr)) 0
    have ha3 := E.ray_pair_approx X D
    have ha4 := E.ray_pair_approx (X.bend (Deck.wallop G b)) C0
    have ha5 := E.ray_pair_approx X C0
    have ha6 := E.ray_tr_approx C0
    have h45 := approx_sub ha4 (approx_mul (Deck.punch G) ha5)
    have h456 := approx_sub (approx_mul (res G (sign b)) h45) (approx_mul (res G f.val) ha6)
    rw [E.mean_sub (approx_sub (approx_sub ha1 ha2) (approx_mul (2 * res G t.val) ha3)) (approx_mul (res G t.val ^ 2) h456),
      E.mean_sub (approx_sub ha1 ha2) (approx_mul (2 * res G t.val) ha3),
      E.mean_sub ha1 ha2, E.mean_mul (2 * res G t.val) ha3, E.mean_mul (res G t.val ^ 2) h456,
      E.mean_sub (approx_mul (res G (sign b)) h45) (approx_mul (res G f.val) ha6),
      E.mean_mul (res G (sign b)) h45, E.mean_mul (res G f.val) ha6,
      E.mean_sub ha4 (approx_mul (Deck.punch G) ha5), E.mean_mul (Deck.punch G) ha5]
    rfl
  have hR_eq :
      res G t.val ^ 2 * (res G (2 * δ⁻¹) + 8 * (X.bend (peeling G clip)).energy) =
      E.mean (fun w => res G t.val ^ 2 * (res G (2 * δ⁻¹) * (E.V w).dim +
        8 * ((X.bend (peeling G clip)) w).d (flagZero (E.V w)) ^ 2)) := by
    rw [← Ray.d2_zero (X.bend (peeling G clip))]
    have ha : ∃ u, Approx (fun w => ((X.bend (peeling G clip)) w).d (flagZero (E.V w)) ^ 2) u :=
      E.ray_d2_approx (X.bend (peeling G clip)) 0
    rw [E.mean_mul (res G t.val ^ 2) (approx_add (approx_mul (res G (2 * δ⁻¹)) E.dim_approx) (approx_mul 8 ha)),
      E.mean_add (approx_mul (res G (2 * δ⁻¹)) E.dim_approx) (approx_mul 8 ha),
      E.mean_const_dim (res G (2 * δ⁻¹)), E.mean_mul 8 ha]
    rfl
  rw [hL_eq, hR_eq]
  unfold Lab.mean
  rw [abs_div, abs_of_pos E.mass_pos]
  refine div_le_div_of_nonneg_right ?_ E.mass_pos.le
  have hpt (w : E.Ω) :
      |(((A + t.on X).bend (Heat.hot G a s m ns)) w).d (flagZero (E.V w)) ^ 2 -
        ((A.bend (Heat.hot G a r m nr)) w).d (flagZero (E.V w)) ^ 2 -
        (2 * res G t.val) * R12EngineLift.Flag.pairCuts (X w).cut (D w).cut -
        res G t.val ^ 2 * (res G (sign b) * (R12EngineLift.Flag.pairCuts ((X.bend (Deck.wallop G b)) w).cut (C0 w).cut -
          Deck.punch G * R12EngineLift.Flag.pairCuts (X w).cut (C0 w).cut) - res G f.val * flagTr (C0 w))| ≤
      res G t.val ^ 2 * (res G (2 * δ⁻¹) * (E.V w).dim +
        8 * ((X.bend (peeling G clip)) w).d (flagZero (E.V w)) ^ 2) := by
    obtain ⟨Fr, cA, cX, _⟩ := FrameMetric.flagFrame (A w) (X w)
    let c0 : Fr.Code (flagZero (E.V w)) := Frame.Code.zero Fr
    let cTX : Fr.Code ((t.on X) w) := FrameMetric.codeRescore cX (t.curve G).run (t.curve G).mono (fun hm => (t.curve G).mod hm) (t.curve G).internal
    let cAdd : Fr.Code ((A + t.on X) w) := cA.add cTX
    let cHs : Fr.Code (((A + t.on X).bend (Heat.hot G a s m ns)) w) :=
      FrameMetric.codeRescore cAdd (Heat.hot G a s m ns).run (Heat.hot G a s m ns).mono (fun hm => (Heat.hot G a s m ns).mod hm) (Heat.hot G a s m ns).internal
    let cHr : Fr.Code ((A.bend (Heat.hot G a r m nr)) w) :=
      FrameMetric.codeRescore cA (Heat.hot G a r m nr).run (Heat.hot G a r m nr).mono (fun hm => (Heat.hot G a r m nr).mod hm) (Heat.hot G a r m nr).internal
    let cD : Fr.Code (D w) :=
      FrameMetric.codeRescore cA (Heat.slope G a s m ns).run (Heat.slope G a s m ns).mono (fun hm => (Heat.slope G a s m ns).mod hm) (Heat.slope G a s m ns).internal
    let cC : Fr.Code (C0 w) :=
      FrameMetric.codeRescore cA (Heat.lamp G a s p).run (Heat.lamp G a s p).mono (fun hm => (Heat.lamp G a s p).mod hm) (Heat.lamp G a s p).internal
    let cW : Fr.Code ((X.bend (Deck.wallop G b)) w) :=
      FrameMetric.codeRescore cX (Deck.wallop G b).run (Deck.wallop G b).mono (fun hm => (Deck.wallop G b).mod hm) (Deck.wallop G b).internal
    let cP : Fr.Code ((X.bend (peeling G clip)) w) :=
      FrameMetric.codeRescore cX (peeling G clip).run (peeling G clip).mono (fun hm => (peeling G clip).mod hm) (peeling G clip).internal
    rw [flag_d_sq_pair, flag_d_sq_pair, flag_d_sq_pair,
      FrameMetric.flag_d_sq_code cHs c0, FrameMetric.flag_d_sq_code cHr c0,
      cX.pair cD, cW.pair cC, cX.pair cC, flagTr_code cC,
      FrameMetric.flag_d_sq_code cP c0, ← Fr.sum_mass]
    have hs1 := FrameMetric.frame_sq_sub_mul_mass_approx Fr cHs c0
    have hs2 := FrameMetric.frame_sq_sub_mul_mass_approx Fr cHr c0
    have hs3 := FrameMetric.frame_mul_res_mul_mass_approx Fr cX cD
    have hs4 := FrameMetric.frame_mul_res_mul_mass_approx Fr cW cC
    have hs5 := FrameMetric.frame_mul_res_mul_mass_approx Fr cX cC
    have hs6 := frame_code_tr_approx cC
    have hs7 := FrameMetric.frame_sq_sub_mul_mass_approx Fr cP c0
    have hsm := Fr.small
    have hm_rhs_app := approx_mul (res G t.val ^ 2) (approx_add (approx_mul (res G (2 * δ⁻¹)) (frame_mass_approx Fr)) (approx_mul 8 hs7))
    have h_inner_app := approx_sub (approx_mul (res G (sign b)) (approx_sub hs4 (approx_mul (Deck.punch G) hs5))) (approx_mul (res G f.val) hs6)
    have h_lhs_app := approx_sub (approx_sub (approx_sub hs1 hs2) (approx_mul (2 * res G t.val) hs3)) (approx_mul (res G t.val ^ 2) h_inner_app)
    rw [← hsum_mul_left hsm (Deck.punch G) hs5, ← hsum_sub hsm hs4 (approx_mul (Deck.punch G) hs5),
      ← hsum_mul_left hsm (res G (sign b)) (approx_sub hs4 (approx_mul (Deck.punch G) hs5)),
      ← hsum_mul_left hsm (res G f.val) hs6,
      ← hsum_sub hsm (approx_mul (res G (sign b)) (approx_sub hs4 (approx_mul (Deck.punch G) hs5))) (approx_mul (res G f.val) hs6),
      ← hsum_mul_left hsm (res G t.val ^ 2) h_inner_app,
      ← hsum_mul_left hsm (2 * res G t.val) hs3,
      ← hsum_sub hsm hs1 hs2,
      ← hsum_sub hsm (approx_sub hs1 hs2) (approx_mul (2 * res G t.val) hs3),
      ← hsum_sub hsm (approx_sub (approx_sub hs1 hs2) (approx_mul (2 * res G t.val) hs3)) (approx_mul (res G t.val ^ 2) h_inner_app),
      ← hsum_mul_left hsm (res G (2 * δ⁻¹)) (frame_mass_approx Fr), ← hsum_mul_left hsm 8 hs7,
      ← hsum_add hsm (approx_mul (res G (2 * δ⁻¹)) (frame_mass_approx Fr)) (approx_mul 8 hs7),
      ← hsum_mul_left hsm (res G t.val ^ 2) (approx_add (approx_mul (res G (2 * δ⁻¹)) (frame_mass_approx Fr)) (approx_mul 8 hs7))]
    have hpt_idx (i : Fr.index) :
        -(res G t.val ^ 2 * (res G (2 * δ⁻¹) * Fr.mass i + 8 * ((cP.res i - c0.res i) ^ 2 * Fr.mass i))) ≤
          ((cHs.res i - c0.res i) ^ 2 * Fr.mass i - (cHr.res i - c0.res i) ^ 2 * Fr.mass i -
            2 * res G t.val * (cX.res i * cD.res i * Fr.mass i) -
            res G t.val ^ 2 * (res G (sign b) * (cW.res i * cC.res i * Fr.mass i - Deck.punch G * (cX.res i * cC.res i * Fr.mass i)) -
              res G f.val * (cC.res i * Fr.mass i))) ∧
        ((cHs.res i - c0.res i) ^ 2 * Fr.mass i - (cHr.res i - c0.res i) ^ 2 * Fr.mass i -
            2 * res G t.val * (cX.res i * cD.res i * Fr.mass i) -
            res G t.val ^ 2 * (res G (sign b) * (cW.res i * cC.res i * Fr.mass i - Deck.punch G * (cX.res i * cC.res i * Fr.mass i)) -
              res G f.val * (cC.res i * Fr.mass i))) ≤
          res G t.val ^ 2 * (res G (2 * δ⁻¹) * Fr.mass i + 8 * ((cP.res i - c0.res i) ^ 2 * Fr.mass i)) := by
      have h0z : c0.res i = 0 := res_zero G
      have hpt_i := local_heat f lo small (cA.val i + a) (cX.val i) e
      have hm_sq_y : G.Mod (Deck.squareVal (cX.val i)) :=
        mod_pow2 (mod_of_abs_le (q_mod_deep (i := 504000000) (by omega)) (by
          have hcl : 0 ≤ clip := (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 504000000)).le
          rw [abs_of_nonneg (le_min (abs_nonneg _) hcl), abs_of_nonneg hcl]; exact min_le_right _ _))
      have m8 : G.Mod (8 : Hy ℝ) := by
        rw [show (8 : Hy ℝ) = 2 * (2 * 2) by norm_num]; exact mod_mul (mod_two G) (mod_mul (mod_two G) (mod_two G))
      have hmod_L : G.Mod (htail s (cA.val i + t.val * cX.val i + a) ^ 2 - htail r (cA.val i + a) ^ 2 -
          2 * t.val * (cX.val i * howe s (cA.val i + a)) -
          t.val ^ 2 * (Deck.squareVal (cX.val i) * hcdf s (cA.val i + a) - f.val * hcdf s (cA.val i + a))) :=
        mod_sub (mod_sub (mod_sub (mod_pow2 ((Heat.hot G a s m ns).mod (cAdd.mod i))) (mod_pow2 ((Heat.hot G a r m nr).mod (cA.mod i))))
          (mod_mul (mod_mul (mod_two G) (t.mod G)) (mod_mul (cX.mod i) ((Heat.slope G a s m ns).mod (cA.mod i)))))
          (mod_mul hm_sq (mod_sub (mod_mul hm_sq_y ((Heat.lamp G a s p).mod (cA.mod i)))
            (mod_mul hmf ((Heat.lamp G a s p).mod (cA.mod i)))))
      have hmod_R : G.Mod (t.val ^ 2 * (2 * δ⁻¹ + 8 * peel clip (cX.val i) ^ 2)) :=
        mod_mul hm_sq (mod_add hm2d (mod_mul m8 (mod_pow2 ((peeling G clip).mod (cX.mod i)))))
      have halg_res :
          res G (htail s (cA.val i + t.val * cX.val i + a) ^ 2 - htail r (cA.val i + a) ^ 2 -
            2 * t.val * (cX.val i * howe s (cA.val i + a)) -
            t.val ^ 2 * (Deck.squareVal (cX.val i) * hcdf s (cA.val i + a) - f.val * hcdf s (cA.val i + a))) =
          (cHs.res i - c0.res i) ^ 2 - (cHr.res i - c0.res i) ^ 2 -
            2 * res G t.val * (cX.res i * cD.res i) -
            res G t.val ^ 2 * (res G (sign b) * (cW.res i * cC.res i - Deck.punch G * (cX.res i * cC.res i)) - res G f.val * cC.res i) := by
        rw [h0z, sub_zero, sub_zero]
        have hW_eq : sign b * (Deck.wallop G b).run (cX.val i) - sign b * (2 * clip * cX.val i) = Deck.squareVal (cX.val i) := by
          rw [Deck.wallop_eq]
          rcases signs b with rfl | rfl <;> simp only [sign, signVal_plus, signVal_minus] <;> ring
        have hm_wall := (Deck.wallop G b).mod (cX.mod i)
        have hsb_mod : G.Mod (sign b) := by
          rcases signs b with rfl | rfl
          · rw [sign_plus]; exact mod_one G
          · rw [sign_minus]; exact mod_neg (mod_one G)
        have hsq_res : res G (Deck.squareVal (cX.val i)) = res G (sign b) * (cW.res i - Deck.punch G * cX.res i) := by
          rw [← hW_eq, res_sub_of_mod (mod_mul hsb_mod hm_wall) (mod_mul hsb_mod (mod_mul (mod_mul (mod_two G) (q_mod_deep (i := 504000000) (by omega))) (cX.mod i))),
            res_mul_of_mod hsb_mod hm_wall, res_mul_of_mod hsb_mod (mod_mul (mod_mul (mod_two G) (q_mod_deep (i := 504000000) (by omega))) (cX.mod i)),
            res_mul_of_mod (mod_mul (mod_two G) (q_mod_deep (i := 504000000) (by omega))) (cX.mod i)]
          change _ = res G (sign b) * (res G ((Deck.wallop G b).run (cX.val i)) - res G (2 * clip) * res G (cX.val i))
          ring
        change res G ((Heat.hot G a s m ns).run (cAdd.val i) ^ 2 - (Heat.hot G a r m nr).run (cA.val i) ^ 2 -
          2 * t.val * (cX.val i * (Heat.slope G a s m ns).run (cA.val i)) -
          t.val ^ 2 * (Deck.squareVal (cX.val i) * (Heat.lamp G a s p).run (cA.val i) - f.val * (Heat.lamp G a s p).run (cA.val i))) = _
        rw [res_sub_of_mod (mod_sub (mod_sub (mod_pow2 ((Heat.hot G a s m ns).mod (cAdd.mod i))) (mod_pow2 ((Heat.hot G a r m nr).mod (cA.mod i))))
              (mod_mul (mod_mul (mod_two G) (t.mod G)) (mod_mul (cX.mod i) ((Heat.slope G a s m ns).mod (cA.mod i)))))
              (mod_mul hm_sq (mod_sub (mod_mul hm_sq_y ((Heat.lamp G a s p).mod (cA.mod i)))
                (mod_mul hmf ((Heat.lamp G a s p).mod (cA.mod i))))),
            res_sub_of_mod (mod_sub (mod_pow2 ((Heat.hot G a s m ns).mod (cAdd.mod i))) (mod_pow2 ((Heat.hot G a r m nr).mod (cA.mod i))))
              (mod_mul (mod_mul (mod_two G) (t.mod G)) (mod_mul (cX.mod i) ((Heat.slope G a s m ns).mod (cA.mod i)))),
            res_sub_of_mod (mod_pow2 ((Heat.hot G a s m ns).mod (cAdd.mod i))) (mod_pow2 ((Heat.hot G a r m nr).mod (cA.mod i))),
            res_pow2_of_mod ((Heat.hot G a s m ns).mod (cAdd.mod i)),
            res_pow2_of_mod ((Heat.hot G a r m nr).mod (cA.mod i)),
            res_mul_of_mod (mod_mul (mod_two G) (t.mod G)) (mod_mul (cX.mod i) ((Heat.slope G a s m ns).mod (cA.mod i))),
            res_mul_of_mod (mod_two G) (t.mod G), res_two G,
            res_mul_of_mod (cX.mod i) ((Heat.slope G a s m ns).mod (cA.mod i)),
            res_mul_of_mod hm_sq (mod_sub (mod_mul hm_sq_y ((Heat.lamp G a s p).mod (cA.mod i)))
              (mod_mul hmf ((Heat.lamp G a s p).mod (cA.mod i)))),
            res_pow2_of_mod (t.mod G),
            res_sub_of_mod (mod_mul hm_sq_y ((Heat.lamp G a s p).mod (cA.mod i)))
              (mod_mul hmf ((Heat.lamp G a s p).mod (cA.mod i))),
            res_mul_of_mod hm_sq_y ((Heat.lamp G a s p).mod (cA.mod i)),
            res_mul_of_mod hmf ((Heat.lamp G a s p).mod (cA.mod i)), hsq_res]
        change cHs.res i ^ 2 - cHr.res i ^ 2 - 2 * res G t.val * (cX.res i * cD.res i) -
          res G t.val ^ 2 * (res G (sign b) * (cW.res i - Deck.punch G * cX.res i) * cC.res i - res G f.val * cC.res i) = _
        ring
      have hrhs_res :
          res G (t.val ^ 2 * (2 * δ⁻¹ + 8 * peel clip (cX.val i) ^ 2)) =
          res G t.val ^ 2 * (res G (2 * δ⁻¹) + 8 * (cP.res i - c0.res i) ^ 2) := by
        rw [h0z, sub_zero]
        have h8 : res G (8 : Hy ℝ) = 8 := by
          rw [show (8 : Hy ℝ) = 2 * (2 * 2) by norm_num, res_mul_of_mod (mod_two G) (mod_mul (mod_two G) (mod_two G)),
            res_mul_of_mod (mod_two G) (mod_two G), res_two G]; ring
        change res G (t.val ^ 2 * (2 * δ⁻¹ + 8 * (peeling G clip).run (cX.val i) ^ 2)) = _
        rw [res_mul_of_mod hm_sq (mod_add hm2d (mod_mul m8 (mod_pow2 ((peeling G clip).mod (cX.mod i))))),
          res_pow2_of_mod (t.mod G), res_add_of_mod hm2d (mod_mul m8 (mod_pow2 ((peeling G clip).mod (cX.mod i)))),
          res_mul_of_mod m8 (mod_pow2 ((peeling G clip).mod (cX.mod i))), h8,
          res_pow2_of_mod ((peeling G clip).mod (cX.mod i))]
        rfl
      rw [add_right_comm (cA.val i) a (t.val * cX.val i)] at hpt_i
      have hlo := res_mono (mod_neg hmod_R) hmod_L (abs_le.mp hpt_i).1
      have hhi := res_mono hmod_L hmod_R (abs_le.mp hpt_i).2
      rw [res_neg_of_mod hmod_R, hrhs_res, halg_res] at hlo
      rw [hrhs_res, halg_res] at hhi
      have hmul_lo := mul_le_mul_of_nonneg_right hlo (Fr.mass_nonneg i)
      have hmul_hi := mul_le_mul_of_nonneg_right hhi (Fr.mass_nonneg i)
      exact ⟨by linarith only [hmul_lo], by linarith only [hmul_hi]⟩
    rw [abs_le]
    constructor
    · rw [← neg_one_mul, ← hsum_mul_left hsm (-1) hm_rhs_app]
      exact hsum_le hsm (approx_mul (-1) hm_rhs_app) h_lhs_app fun i => by rw [neg_one_mul]; exact (hpt_idx i).1
    · exact hsum_le hsm h_lhs_app hm_rhs_app fun i => (hpt_idx i).2
  have ha1 : ∃ u, Approx (fun w => (((A + t.on X).bend (Heat.hot G a s m ns)) w).d (flagZero (E.V w)) ^ 2) u :=
    E.ray_d2_approx ((A + t.on X).bend (Heat.hot G a s m ns)) 0
  have ha2 : ∃ u, Approx (fun w => ((A.bend (Heat.hot G a r m nr)) w).d (flagZero (E.V w)) ^ 2) u :=
    E.ray_d2_approx (A.bend (Heat.hot G a r m nr)) 0
  have ha3 := E.ray_pair_approx X D
  have ha4 := E.ray_pair_approx (X.bend (Deck.wallop G b)) C0
  have ha5 := E.ray_pair_approx X C0
  have ha6 := E.ray_tr_approx C0
  have haP : ∃ u, Approx (fun w => ((X.bend (peeling G clip)) w).d (flagZero (E.V w)) ^ 2) u :=
    E.ray_d2_approx (X.bend (peeling G clip)) 0
  have h45 := approx_sub ha4 (approx_mul (Deck.punch G) ha5)
  have h456 := approx_sub (approx_mul (res G (sign b)) h45) (approx_mul (res G f.val) ha6)
  have hLA := approx_sub (approx_sub (approx_sub ha1 ha2) (approx_mul (2 * res G t.val) ha3)) (approx_mul (res G t.val ^ 2) h456)
  have hRA := approx_mul (res G t.val ^ 2) (approx_add (approx_mul (res G (2 * δ⁻¹)) E.dim_approx) (approx_mul 8 haP))
  rw [abs_le]
  constructor
  · rw [← ravg_neg hRA]
    exact ravg_mono (approx_neg hRA) hLA fun w => (abs_le.mp (hpt w)).1
  · exact ravg_mono hLA hRA fun w => (abs_le.mp (hpt w)).2

private theorem through (t : Gain)
    (small : accuracy.Mod (hnatToReal J * t.val ^ 2))
    {H K X Gap Burn : G.R}
    (err : |H - K - (2 * t.cash G) * X - t.cash G ^ 2 * Gap| ≤
            t.cash G ^ 2 * (res G (2 * δ⁻¹) + 8 * Burn))
    (tiny : W1.Much (dGoal G).val Burn.val 1)
    (zero : W1.AlmostEq (jGoal G).val X.val (0 : G.R).val)
    (matchgap : W1.Much (aim G).val Gap.val 1) :
    W1.Much (aim G).val (res G (hnatToReal J) * (H - K)).val 1 := by
  have hm_jt2 : W1.Grow (aim G).val (res G (hnatToReal J) * t.cash G ^ 2).val 1 := by
    unfold Gain.cash
    rw [← res_pow2_of_mod (t.mod G), ← res_mul_of_mod (q_mod_deep (i := 505000000) (by omega)) (mod_pow2 (t.mod G))]
    exact grow_res_of_mod_L (mod_mul (q_mod_deep (i := 505000000) (by omega)) (mod_pow2 (t.mod G)))
      (grow_changeBase (grow_aim_acc G) small)
  have hm_jt : W1.Grow (jGoal G).val (res G (hnatToReal J) * (2 * t.cash G)).val 1 := by
    have ht_gr : W1.Grow (jGoal G).val t.val 1 := by
      have hJge : (1 : Hy ℝ) ≤ hnatToReal J := le_trans (by norm_num) (q_ge_two 505000000)
      have ht2 : accuracy.Mod (t.val ^ 2) := mod_of_abs_le small (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (real_nat_nn J) (sq_nonneg _))]
        nlinarith only [hJge, sq_nonneg t.val])
      have ht1 : accuracy.Mod t.val := mod_of_abs_le (mod_add ht2 (mod_one _)) (by
        rw [abs_of_nonneg (add_nonneg (sq_nonneg t.val) zero_le_one)]
        nlinarith only [sq_nonneg (|t.val| - 1), sq_abs t.val])
      exact grow_changeBase (grow_jGoal_acc G) ht1
    have h2J : W1.Grow (jGoal G).val (2 * hnatToReal J) 1 :=
      grow_mul_one_L (by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _))
        (q_grow_res_L (G := G) (i := 505000000) (j := 505000000) le_rfl (by decide))
    have heq : res G (hnatToReal J) * (2 * t.cash G) = res G ((2 * hnatToReal J) * t.val) := by
      unfold Gain.cash
      rw [← res_two G, ← res_mul_of_mod (mod_two G) (t.mod G), ← res_mul_of_mod (q_mod_deep (i := 505000000) (by omega)) (mod_mul (mod_two G) (t.mod G))]
      congr 1; ring
    rw [heq]; exact grow_res_of_mod_L (mod_mul (mod_mul (mod_two G) (q_mod_deep (i := 505000000) (by omega))) (t.mod G))
      (grow_mul_one_L h2J ht_gr)
  have hJ_nn : (0 : G.R) ≤ res G (hnatToReal J) := by
    rw [← res_zero G]; exact res_mono (mod_zero G) (q_mod_deep (i := 505000000) (by omega)) (real_nat_nn J)
  have htri : |res G (hnatToReal J) * (H - K)| ≤
      (res G (hnatToReal J) * t.cash G ^ 2) * (res G (2 * δ⁻¹) + 8 * Burn) +
      |(res G (hnatToReal J) * (2 * t.cash G)) * X| +
      |(res G (hnatToReal J) * t.cash G ^ 2) * Gap| := by
    have h1 : |res G (hnatToReal J) * (H - K - (2 * t.cash G) * X - t.cash G ^ 2 * Gap)| ≤
        res G (hnatToReal J) * (t.cash G ^ 2 * (res G (2 * δ⁻¹) + 8 * Burn)) := by
      rw [abs_mul, abs_of_nonneg hJ_nn]
      exact mul_le_mul_of_nonneg_left err hJ_nn
    have hring1 : res G (hnatToReal J) * (H - K - (2 * t.cash G) * X - t.cash G ^ 2 * Gap) =
        res G (hnatToReal J) * (H - K) - (res G (hnatToReal J) * (2 * t.cash G)) * X - (res G (hnatToReal J) * t.cash G ^ 2) * Gap := by ring
    have hring2 : res G (hnatToReal J) * (t.cash G ^ 2 * (res G (2 * δ⁻¹) + 8 * Burn)) =
        (res G (hnatToReal J) * t.cash G ^ 2) * (res G (2 * δ⁻¹) + 8 * Burn) := by ring
    rw [hring1, hring2] at h1
    have htri2 := abs_sub_abs_le_abs_sub (res G (hnatToReal J) * (H - K))
      ((res G (hnatToReal J) * (2 * t.cash G)) * X + (res G (hnatToReal J) * t.cash G ^ 2) * Gap)
    have hring3 : res G (hnatToReal J) * (H - K) - ((res G (hnatToReal J) * (2 * t.cash G)) * X + (res G (hnatToReal J) * t.cash G ^ 2) * Gap) =
        res G (hnatToReal J) * (H - K) - (res G (hnatToReal J) * (2 * t.cash G)) * X - (res G (hnatToReal J) * t.cash G ^ 2) * Gap := by ring
    rw [hring3] at htri2
    have htri3 := abs_add_le ((res G (hnatToReal J) * (2 * t.cash G)) * X) ((res G (hnatToReal J) * t.cash G ^ 2) * Gap)
    linarith only [h1, htri2, htri3]
  have h2d_m : W1.Much (aim G).val (res G (2 * δ⁻¹)).val 1 := by
    have hm1 := much_mul_grow (q_inv_much_of_lt (i := 503000000) (j := 503500000) (by omega))
      (by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _) : W1.Grow (Q 503000000) 2 1)
    rw [mul_comm] at hm1
    exact much_res_val_L (mod_mul (mod_two G) (q_inv_mod_deep G 503500000))
      (much_change (grow_q503_aim G) hm1)
  have h8b_m : W1.Much (aim G).val (8 * Burn).val 1 := by
    have hb_a : W1.Much (aim G).val Burn.val 1 := much_change (grow_dGoal_aim G) tiny
    have h8_gr : W1.Grow (aim G).val (8 : Hy ℝ) 1 := by
      rw [show (8 : Hy ℝ) = (1 + 1) * ((1 + 1) * (1 + 1)) by norm_num]
      have h2 := grow_add (grow_one (aim G).val) (grow_one _)
      exact grow_mul_one_L h2 (grow_mul_one_L h2 h2)
    have h8_eq : (8 : G.R) * Burn = res G (8 * Burn.val) := by
      have m8 : G.Mod (8 : Hy ℝ) := by rw [show (8 : Hy ℝ) = 2 * (2 * 2) by norm_num]; exact mod_mul (mod_two G) (mod_mul (mod_two G) (mod_two G))
      have h8r : (8 : G.R) = res G 8 := by
        rw [show (8 : Hy ℝ) = 2 * (2 * 2) by norm_num, res_mul_of_mod (mod_two G) (mod_mul (mod_two G) (mod_two G)),
          res_mul_of_mod (mod_two G) (mod_two G), res_two G]; ring
      calc (8 : G.R) * Burn = res G 8 * res G Burn.val := by rw [h8r, res_val]
        _ = _ := (res_mul_of_mod m8 (mod_mem Burn.property)).symm
    rw [h8_eq]; exact much_res_val_L (mod_mul (by rw [show (8 : Hy ℝ) = 2 * (2 * 2) by norm_num]; exact mod_mul (mod_two G) (mod_mul (mod_two G) (mod_two G))) (mod_mem Burn.property))
      (by rw [mul_comm]; exact much_mul_grow hb_a h8_gr)
  have ht1 : W1.Much (aim G).val ((res G (hnatToReal J) * t.cash G ^ 2) * (res G (2 * δ⁻¹) + 8 * Burn)).val 1 := by
    have hsum := much_add_res_L h2d_m h8b_m
    have hm1 := much_mul_grow hsum hm_jt2; rw [mul_comm] at hm1
    exact much_mul_R_L hm1
  have ht2 : W1.Much (aim G).val |(res G (hnatToReal J) * (2 * t.cash G)) * X|.val 1 := by
    have hx0 : W1.Much (jGoal G).val X.val 1 := by
      have h0 : G.Tiny (0 : G.R).val := by
        rw [← res_zero G]; have := tiny_neg (res_approx (mod_zero G)); rwa [zero_sub, neg_neg] at this
      have hm := much_add zero (much_of_tiny_mod (mod_mem (jGoal G).property) h0)
      rwa [sub_add_cancel] at hm
    have hm1 := much_mul_grow hx0 hm_jt; rw [mul_comm] at hm1
    have hm2 : W1.Much (aim G).val ((res G (hnatToReal J) * (2 * t.cash G)) * X).val 1 :=
      much_change (grow_jGoal_aim G) (much_mul_R_L hm1)
    exact much_abs_R_L hm2
  have ht3 : W1.Much (aim G).val |(res G (hnatToReal J) * t.cash G ^ 2) * Gap|.val 1 := by
    have hm1 := much_mul_grow matchgap hm_jt2; rw [mul_comm] at hm1
    exact much_abs_R_L (much_mul_R_L hm1)
  have habs_m := much_of_res_le_L (abs_nonneg _) htri (much_add_res_L (much_add_res_L ht1 ht2) ht3)
  rcases le_total 0 (res G (hnatToReal J) * (H - K)) with h | h
  · rwa [abs_of_nonneg h] at habs_m
  · rw [abs_of_nonpos h] at habs_m
    have hneg : res G (hnatToReal J) * (H - K) = -(-(res G (hnatToReal J) * (H - K))) := (neg_neg _).symm
    rw [hneg]
    exact much_neg_R_L habs_m

variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

/-- Lindeberg replacement: hot energy of next running sum versus current (`Play/Step`). -/
theorem late_step {d : Deck (room Ω pos)} {f : Fuel} {g : Gain} {v : Weights} {n : Hy ℕ} {sd a : Hy ℝ}
    (l : d.Late f) (free : d.Free) (w : Walk f g v n sd)
    (m : accuracy.Mod a) (b : Bit)
    (i : Bank) (lt : hval i < n) :
    W1.Much (aim G).val
      (res G (hnatToReal J) *
        (((d.line g v b (hval i + 1)).bend
            (Heat.hot G a (blur f g v (hval i + 1)) m (w.soft _))).energy -
          ((d.line g v b (hval i)).bend
            (Heat.hot G a (blur f g v (hval i)) m (w.soft _))).energy)).val 1 := by
  set s := blur f g v (hval i + 1)
  set r := blur f g v (hval i)
  have lo : δ⁻¹ ≤ s := (blur_sq f g v _).1
  have p : 0 < s := (inv_pos.mpr δ_pos).trans_le lo
  set A := d.line g v b (hval i)
  set A' := d.line g v b (hval i + 1)
  have first := (l.plays.model free g v b i (Heat.slopeTame G a s m (w.soft _))).first l (w.index_mod i lt)
    ((w.mild l b lt.le).bend (Heat.slopeSoft G a s m (w.soft _) (grow_jGoal_acc G))) (turn b (ieval v i))
  have second := (l.plays.model free g v b i (Heat.lampTame G a s p)).second l (w.index_mod i lt)
    (Heat.pale a s p A) (turn b (ieval v i))
  set H := Heat.hot G a s m (w.soft _)
  set K := Heat.hot G a r m (w.soft _)
  have hsec_sub : W1.Much (aim G).val (d.sqTap (ipair live i) (turn b (ieval v i)) (A.bend (Heat.lamp G a s p)) -
      res G f.val * (A.bend (Heat.lamp G a s p)).tr).val 1 :=
    res_sub_of_almostEq_L second
  have hk : W1.Much (aim G).val (res G (hnatToReal J) * (((A + d.cell g v b i).bend H).energy - (A.bend K).energy)).val 1 :=
    through _ (w.small i)
      (raw_heat m (w.soft _) (w.soft _) lo p d _ (w.small i) (w.step i) A (ipair live i) (turn b (ieval v i)))
      (l.tail _ _) first hsec_sub
  have hsoft : H.Gentle (peak G) 1 := Heat.hotSoft G a s m (w.soft _) (grow_peak_acc G)
  have hjoin : Ray.Near (peak G) A' (A + d.cell g v b i) := (l.plays.line g v b).step i
  have he : W1.AlmostEq (peak G).val (A'.bend H).energy.val ((A + d.cell g v b i).bend H).energy.val :=
    (hjoin.bend hsoft).energy ((d.line_beam g v b (hval i + 1)).fst.mild.bend hsoft)
  have hJ_gr : W1.Grow (peak G).val (res G (hnatToReal J)).val 1 :=
    grow_res_of_mod_L (q_mod_deep (i := 505000000) (by omega)) (q_grow_peak (G := G) (i := 505000000) (by decide))
  have he_sub := res_sub_of_almostEq_L he
  have hJe : W1.Much (aim G).val (res G (hnatToReal J) * ((A'.bend H).energy - ((A + d.cell g v b i).bend H).energy)).val 1 := by
    have hm1 := much_mul_grow he_sub hJ_gr; rw [mul_comm] at hm1
    exact much_change (grow_peak_aim G) (much_mul_R_L hm1)
  have hsplit : res G (hnatToReal J) * ((A'.bend H).energy - (A.bend K).energy) =
      res G (hnatToReal J) * ((A'.bend H).energy - ((A + d.cell g v b i).bend H).energy) +
      res G (hnatToReal J) * (((A + d.cell g v b i).bend H).energy - (A.bend K).energy) := by ring
  rw [hsplit]
  exact much_add_res_L hJe hk

/-- Squared-tail Central Limit Theorem along a walk (`Play/CLT.lean`). -/
theorem late_clt {d : Deck (room Ω pos)} {f : Fuel} {g : Gain} {v : Weights} {n : Hy ℕ} {sd a : Hy ℝ}
    (l : d.Late f) (free : d.Free) (w : Walk f g v n sd)
    (m : accuracy.Mod a) (b : Bit) :
    W1.AlmostEq accuracy.v ((d.line g v b N).tail2 0 (res G a)).val (htail sd a ^ 2) := by
  let H (i : Hy ℕ) : Curve G := Heat.hot G a (blur f g v i) m (w.soft i)
  let F (i : Hy ℕ) : (room Ω pos).Ray := (d.line g v b i).bend (H i)
  have hacc_a : W1.Grow (aim G).val accuracy.v 1 := grow_aim_acc G
  have hsoft (i : Hy ℕ) : (H i).Gentle (aim G) 1 := Heat.hotSoft G a (blur f g v i) m (w.soft i) hacc_a
  have hF_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (F k).energy.val := by
    have hleg_line := (g * cool).legal_on (d.legal_path_end live (linear v) b)
    have hleg_F : LegalRayFam (I := EndPos) (fun k => F (hval k)) :=
      hleg_line.bend_param (fun k => H (hval k)) fun I0 vi t hvi ht =>
        ErXtrClean.XTR.Scan.binaryInternal W3.Normal.tail
          (internalComp (internal_blur f g v) (internalComp (hval_internal (bankSize + 1)) hvi))
          (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ht (internalConst I0 a))
    obtain ⟨u, hu⟩ := d2_approx_nat_L (Deck.bank_mod_deep G) hleg_F 0
    refine ⟨u, fun k hk => ?_⟩
    simpa only [Ray.d2_zero] using hu k (hk.trans w.le)
  have hbridge : W1.AlmostEq (aim G).val (F n).energy.val (F 0).energy.val :=
    tiny_span w.le w.size (fun j => (F j).energy) hF_app (late_step l free w m b)
  let O : (room Ω pos).Ray := (0 : (room Ω pos).Ray).bend (H 0)
  have hoz : Ray.Near (aim G) O (F 0) :=
    ((l.plays.line g v b).zero.symm.mono (grow_peak_aim G)).bend (hsoft 0)
  have hop : O.energy = res G (htail (blur f g v 0) a ^ 2) := Heat.hot_zero a (blur f g v 0) m (w.soft 0)
  have hmo : O.Mild (aim G) := Ray.Mild.zero.bend (hsoft 0)
  have henergy : W1.AlmostEq (aim G).val (F n).energy.val O.energy.val :=
    almostEq_trans_L hbridge (almostEq_symm_L (hoz.energy hmo))
  have hmn : (F n).Mild (aim G) := by
    have hlt1 : |(F n).energy.val - O.energy.val| ≤ 1 := abs_le_one_of_much_L henergy
    have hdiff_gr : W1.Grow (aim G).val ((F n).energy.val - O.energy.val) 1 :=
      grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact hlt1)
    have hadd := grow_add hdiff_gr hmo
    rwa [sub_add_cancel] at hadd
  have hclose : Ray.Near (aim G) (F n) ((d.line g v b N).bend (Heat.hot G a 0 m (mod_zero _))) :=
    (((l.plays.finish g v b w.le w.short).symm.mono (grow_peak_aim G)).bend (hsoft n)).trans
      (Heat.fade a (blur f g v n) m (w.soft n) (by
        rw [w.last]
        exact much_change q503_grow_acc (q_inv_much_of_lt (i := 503000000) (j := 503500000) (by omega))) _)
  have hclose_sq := hclose.energy hmn
  rw [Heat.off] at hclose_sq
  have ht_eq : W1.AlmostEq accuracy.v ((d.line g v b N).tail2 0 (res G a)).val (res G (htail (blur f g v 0) a ^ 2)).val := by
    rw [← hop]
    exact much_change hacc_a (almostEq_trans_L (almostEq_symm_L hclose_sq) henergy)
  have ht_res : W1.AlmostEq accuracy.v (res G (htail (blur f g v 0) a ^ 2)).val (htail (blur f g v 0) a ^ 2) := by
    have hm_t : G.Mod (htail (blur f g v 0) a ^ 2) :=
      mod_pow2 (Heat.htail_mod
        (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) (w.soft 0)))
        (mod_of_scale_le PlayerDials.Deep.high (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (by decide)) m)))
    have h1 := tiny_neg (res_approx hm_t); rw [neg_sub] at h1
    exact much_of_tiny_mod (acc_mod_deep G) h1
  have hlip_sq : W1.AlmostEq accuracy.v (htail (blur f g v 0) a ^ 2) (htail sd a ^ 2) := by
    have hlip := htail_lip (blur f g v 0) a sd a
    rw [sub_self, abs_zero, add_zero] at hlip
    have hdiff_m : W1.Much accuracy.v (htail (blur f g v 0) a - htail sd a) 1 :=
      much_of_abs_le w.first hlip
    have hsum_mod : accuracy.Mod (htail (blur f g v 0) a + htail sd a) :=
      mod_add (Heat.htail_mod (w.soft 0) m) (Heat.htail_mod w.bound m)
    have hprod := much_mul_grow hdiff_m hsum_mod
    have heq : (htail (blur f g v 0) a - htail sd a) * (htail (blur f g v 0) a + htail sd a) =
        htail (blur f g v 0) a ^ 2 - htail sd a ^ 2 := by ring
    rwa [heq] at hprod
  exact almostEq_trans_L (almostEq_trans_L ht_eq ht_res) hlip_sq

end PlayStepClt

/-! ## 3. `Play/Target`: `launch`, `jump`, `sigma` Properties, `stamp_total`, and `Seating.walk` -/

section PlayTarget

private theorem hlog_two_bounds : (1 / 2 : Hy ℝ) ≤ hlog 2 ∧ hlog 2 ≤ 1 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hhalf : (1 / 2 : Hy ℝ) = germ Stage.first (fun _ => (1 / 2 : ℝ)) := by
    rw [show (1 : Hy ℝ) = germ Stage.first (fun _ => (1 : ℝ)) from (germ_const _ _).symm,
      show (2 : Hy ℝ) = germ Stage.first (fun _ => (2 : ℝ)) from (germ_const _ _).symm]
    exact hyMap₂_germ (· / ·) Stage.first _ _
  constructor
  · rw [hhalf, hlog_two_germ Stage.first]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => h1)
  · rw [hlog_two_germ Stage.first, show (1 : Hy ℝ) = germ Stage.first (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => h2)

/-- Scaling per unit of temperature (`Play/Target.lean`). -/
def launch (f : Fuel) : Gain where
  val := hsqrt (hlog 2 / (f.val * hnatToReal J))
  nn := hsqrt_nonneg _
  small := by
    have hlog_pos : (0 : Hy ℝ) < hlog 2 := lt_of_lt_of_le (by norm_num) hlog_two_bounds.1
    have hJ_pos : (0 : Hy ℝ) < hnatToReal J := lt_of_lt_of_le (by norm_num) (q_ge_two 505000000)
    have hdiv_mod : accuracy.Mod (hlog 2 / (f.val * hnatToReal J)) := by
      rw [div_eq_mul_inv, mul_inv]
      have hlog_m : accuracy.Mod (hlog 2) :=
        mod_of_abs_le (mod_one _) (by rw [abs_of_pos hlog_pos, abs_one]; exact hlog_two_bounds.2)
      have hJ_inv_m : accuracy.Mod (hnatToReal J)⁻¹ :=
        mod_of_abs_le (mod_one _) (by
          rw [abs_of_pos (inv_pos.mpr hJ_pos), abs_one]
          exact inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 505000000)))
      exact mod_mul hlog_m (mod_mul (mod_inv_of_nontiny f.low) hJ_inv_m)
    exact mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 509000000) (by decide))
      (mod_sqrt hdiv_mod)

theorem launch_gain (f : Fuel) :
    hnatToReal J * f.val * (launch f).val ^ 2 = hlog 2 ∧
    accuracy.Mod (hnatToReal J * (launch f).val ^ 2) ∧
    accuracy.Mod (launch f).val := by
  have hlog_pos : (0 : Hy ℝ) < hlog 2 := lt_of_lt_of_le (by norm_num) hlog_two_bounds.1
  have hJ_pos : (0 : Hy ℝ) < hnatToReal J := lt_of_lt_of_le (by norm_num) (q_ge_two 505000000)
  have hsq : (launch f).val ^ 2 = hlog 2 / (f.val * hnatToReal J) :=
    hsqrt_sq (div_nonneg hlog_pos.le (mul_nonneg f.pos.le hJ_pos.le))
  have h1 : hnatToReal J * f.val * (launch f).val ^ 2 = hlog 2 := by
    rw [hsq]; field_simp [f.pos.ne', hJ_pos.ne']
  have hlog_m : accuracy.Mod (hlog 2) :=
    mod_of_abs_le (mod_one _) (by rw [abs_of_pos hlog_pos, abs_one]; exact hlog_two_bounds.2)
  have h2 : accuracy.Mod (hnatToReal J * (launch f).val ^ 2) := by
    have heq : hnatToReal J * (launch f).val ^ 2 = hlog 2 * f.val⁻¹ := by
      rw [hsq]; field_simp [f.pos.ne', hJ_pos.ne']
    rw [heq]; exact mod_mul hlog_m (mod_inv_of_nontiny f.low)
  have h3 : accuracy.Mod (launch f).val := by
    have hle : (launch f).val ^ 2 ≤ hnatToReal J * (launch f).val ^ 2 := by
      have hJge : (1 : Hy ℝ) ≤ hnatToReal J := le_trans (by norm_num) (q_ge_two 505000000)
      nlinarith only [hJge, sq_nonneg (launch f).val]
    have hm2 : accuracy.Mod ((launch f).val ^ 2) :=
      mod_of_abs_le h2 (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg hJ_pos.le (sq_nonneg _))]; exact hle)
    exact mod_of_abs_le (mod_add hm2 (mod_one _)) (by
      rw [abs_of_nonneg (add_nonneg (sq_nonneg (launch f).val) zero_le_one)]
      nlinarith only [sq_nonneg (|(launch f).val| - 1), sq_abs (launch f).val])
  exact ⟨h1, h2, h3⟩

theorem launch_pos (f : Fuel) : 0 < (launch f).val := by
  have h := (launch_gain f).1
  have hlog_pos : (0 : Hy ℝ) < hlog 2 := lt_of_lt_of_le (by norm_num) hlog_two_bounds.1
  have hne : (launch f).val ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), mul_zero] at h
    exact hlog_pos.ne h
  exact lt_of_le_of_ne (launch f).nn hne.symm

/-- Per-unit gain for quantized coefficients (`Play/Target.lean`). -/
def jump (f : Fuel) : Gain where
  val := (launch f).val / δ
  nn := div_nonneg (launch f).nn δ_pos.le
  small := by
    rw [div_eq_mul_inv]
    exact mod_mul (launch f).small
      (mod_of_abs_le (mod_one _) (by
        rw [abs_of_pos (inv_pos.mpr δ_pos), abs_one]
        exact inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 503500000))))

theorem jump_gain (f : Fuel) : (jump f).val = (launch f).val / δ := rfl

theorem jump_pos (f : Fuel) : 0 < (jump f).val := div_pos (launch_pos f) δ_pos

theorem jump_cool_le_one (f : Fuel) : (jump f * cool).val ≤ 1 := by
  change ((launch f).val / δ) * K⁻¹ ≤ 1
  have hlaunch_le : (launch f).val ≤ δ := by
    have hmod := (launch_gain f).2.2
    exact (le_abs_self _).trans (q_bound (i := 503000000) (j := 503500000) (hi := by omega) (by omega) hmod)
  have hdiv1 : (launch f).val / δ ≤ 1 := (div_le_one δ_pos).mpr hlaunch_le
  have hsc : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (q_ge_two 507000000))
  have hsc_nn : 0 ≤ K⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le (by norm_num) (q_ge_two 507000000)).le
  nlinarith only [hdiv1, hsc, hsc_nn, div_nonneg (launch f).nn δ_pos.le]

theorem jump_cool_pos (f : Fuel) : 0 < (jump f * cool).val :=
  mul_pos (jump_pos f) (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (q_ge_two 507000000)))

section SigmaProps
variable {I : Obj.{0}}

theorem sigma_nonneg (v w : Temp I) : 0 ≤ sigma v w := by
  unfold sigma; dsimp only
  rw [show (0 : Hy ℝ) = germ _ (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sqrt_nonneg _)

/-- Stage-uniform germ evaluation of `sigma v w`. -/
theorem sigma_at [_fin : HFinite I] {s : Stage} {α : Sample → Type}
    (hI : I.token = g s α) {v w : Temp I} {vs ws : ∀ k, α k → ℝ}
    (hv : payload v = pay s vs) (hw : payload w = pay s ws) :
    sigma v w = germ s (fun k => Real.sqrt (Real.log 2 * ∑' i : α k, (vs k i - ws k i) ^ 2)) := by
  unfold sigma; dsimp only
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  have hx := arrTok h (fixedTok ℝ a.choose)
  let t := exists_pay ((tok_payload v).trans hx)
  let u := exists_pay ((tok_payload w).trans (atStage hx t.choose))
  let q1 := Reidx.grow (Stage.le_joint_left u.choose.stage s)
  let q2 := Reidx.grow (Stage.le_joint_right u.choose.stage s)
  have hv1 : payload v = pay q1.stage (fun k => t.choose_spec.choose (u.choose (q1 k))) :=
    payAt (payAt t.choose_spec.choose_spec.symm u.choose) q1
  have hv2 : payload v = pay q1.stage (fun k => vs (q2 k)) := payAt hv q2
  have hw1 : payload w = pay q1.stage (fun k => u.choose_spec.choose (q1 k)) := payAt u.choose_spec.choose_spec.symm q1
  have hw2 : payload w = pay q1.stage (fun k => ws (q2 k)) := payAt hw q2
  have hI_ev : ∀ᶠ k in base q1.stage, a.choose_spec.choose (t.choose (u.choose (q1 k))) = α (q2 k) := by
    have h1 := atStage (atStage (atStage h t.choose) u.choose) q1
    have h2 := atStage hI q2
    exact GermKit.geq.mp (h1.symm.trans h2)
  have hv_ev := pay_heq_of_eq (hv1.symm.trans hv2)
  have hw_ev := pay_heq_of_eq (hw1.symm.trans hw2)
  refine (congrArg (germEquiv ℝ).symm (g_reidx q1 _)).symm.trans ((germ_eq.mpr ?_).trans (congrArg (germEquiv ℝ).symm (g_reidx q2 _)))
  filter_upwards [hI_ev, hv_ev, hw_ev] with k hIk hvk hwk
  exact congrArg (fun r => Real.sqrt (Real.log 2 * r)) (tsum_sq_sub_congr hIk hvk hwk)

theorem sigma_mild [fin : HFinite I] (hsize : accuracy.Mod (hnatToReal (hcard I)))
    {v w : Temp I} (mv : ∀ i : I, accuracy.Mod (ieval v i)) (mw : ∀ i : I, accuracy.Mod (ieval w i)) :
    accuracy.Mod (sigma v w) := by
  obtain ⟨j, α, hI⟩ := obj_single_tok I
  obtain ⟨q1, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok hI (fixedTok ℝ j)))
  obtain ⟨q2, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok (atStage hI q1) (fixedTok ℝ q1.stage)))
  have hIq := atStage (atStage hI q1) q2
  have hv' : payload v = pay q2.stage (fun k => vs (q2 k)) := payAt hvs.symm q2
  have hw' : payload w = pay q2.stage ws := hws.symm
  by_cases hne : Nonempty I
  · obtain ⟨i0⟩ := hne
    obtain ⟨q3, i0s, hi0s⟩ := exists_pay ((tok_payload i0).trans hIq)
    have hfin3 := (finiteAt (atStage hIq q3)).mp fin.out
    let imax : I := pack (atStage hIq q3) (fun k =>
      if hf : Finite (α (q1 (q2 (q3 k)))) then
        letI : Finite (α (q1 (q2 (q3 k)))) := hf
        letI : Fintype (α (q1 (q2 (q3 k)))) := Fintype.ofFinite (α (q1 (q2 (q3 k))))
        (Finset.univ.exists_max_image (fun x => |vs (q2 (q3 k)) x - ws (q3 k) x|) ⟨i0s k, Finset.mem_univ _⟩).choose
      else i0s k)
    have him_pay : payload imax = pay q3.stage _ := payPack _ _
    have hmv_m := mv imax; have hmw_m := mw imax
    have hdiff_m : accuracy.Mod (ieval v imax - ieval w imax) := mod_sub hmv_m hmw_m
    have hle : sigma v w ^ 2 ≤ hlog 2 * (hnatToReal (hcard I) * (ieval v imax - ieval w imax) ^ 2) := by
      have hv_im := fixedPay (evalPay (fixedTok ℝ q3.stage) (payAt hv' q3) him_pay)
      have hw_im := fixedPay (evalPay (fixedTok ℝ q3.stage) (payAt hw' q3) him_pay)
      rw [sigma_at (atStage hIq q3) (payAt hv' q3) (payAt hw' q3), cardAt (atStage hIq q3),
        hv_im, hw_im, hlog_two_germ q3.stage]
      unfold hnatToReal; rw [hyMap_germ, sq, sq]
      change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) _ _) (hyMap₂ (· * ·) _ (hyMap₂ (· * ·) _ (hyMap₂ (· * ·) (hyMap₂ (· - ·) _ _) (hyMap₂ (· - ·) _ _))))
      simp only [hyMap₂_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr ?_
      filter_upwards [hfin3] with k hk
      let : Finite (α (q1 (q2 (q3 k)))) := hk
      let : Fintype (α (q1 (q2 (q3 k)))) := Fintype.ofFinite (α (q1 (q2 (q3 k))))
      rw [Real.mul_self_sqrt (mul_nonneg (by linarith [Real.log_two_gt_d9]) (tsum_nonneg fun _ => sq_nonneg _)),
        tsum_fintype, Nat.card_eq_fintype_card, dite_eq_left hk]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [Real.log_two_gt_d9])
      set m0 := (Finset.univ.exists_max_image (fun x => |vs (q2 (q3 k)) x - ws (q3 k) x|) ⟨i0s k, Finset.mem_univ _⟩).choose
      have hspec := (Finset.univ.exists_max_image (fun x => |vs (q2 (q3 k)) x - ws (q3 k) x|) ⟨i0s k, Finset.mem_univ _⟩).choose_spec.2
      calc ∑ i : α (q1 (q2 (q3 k))), (vs (q2 (q3 k)) i - ws (q3 k) i) ^ 2
          ≤ ∑ _i : α (q1 (q2 (q3 k))), ((vs (q2 (q3 k)) m0 - ws (q3 k) m0) * (vs (q2 (q3 k)) m0 - ws (q3 k) m0)) :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq, ← sq_abs (vs (q2 (q3 k)) i - ws (q3 k) i), ← sq_abs (vs (q2 (q3 k)) m0 - ws (q3 k) m0)]
              exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hspec i (Finset.mem_univ i))
        _ = (Fintype.card (α (q1 (q2 (q3 k)))) : ℝ) * ((vs (q2 (q3 k)) m0 - ws (q3 k) m0) * (vs (q2 (q3 k)) m0 - ws (q3 k) m0)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlog_m : accuracy.Mod (hlog 2) :=
      mod_of_abs_le (mod_one _) (by rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hlog_two_bounds.1), abs_one]; exact hlog_two_bounds.2)
    have hsq_m : accuracy.Mod (sigma v w ^ 2) :=
      mod_of_abs_le (mod_mul hlog_m (mod_mul hsize (mod_pow2 hdiff_m))) (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (lt_of_lt_of_le (by norm_num) hlog_two_bounds.1).le
          (mul_nonneg (real_nat_nn _) (sq_nonneg _)))]
        exact hle)
    exact mod_of_abs_le (mod_add hsq_m (mod_one _)) (by
      rw [abs_of_nonneg (add_nonneg (sq_nonneg (sigma v w)) zero_le_one)]
      nlinarith only [sq_nonneg (|sigma v w| - 1), sq_abs (sigma v w)])
  · have h0 : sigma v w = 0 := by
      rw [sigma_at hIq hv' hw', show (0 : Hy ℝ) = germ q2.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
      have hemp : ∀ᶠ k in base q2.stage, IsEmpty (α (q1 (q2 k))) := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim q2.stage))).mp
          (Eventually.of_forall fun k => Classical.em (IsEmpty (α (q1 (q2 k)))))
        apply hor.resolve_right; intro hne'
        obtain ⟨t, _, ht⟩ := reindex_of_eventually hne'
        have hex (k : Sample) : Nonempty (α (q1 (q2 (t k)))) := not_isEmpty_iff.mp (ht k)
        exact hne ⟨pack (atStage hIq t) (fun k => Classical.choice (hex k))⟩
      exact germ_eq.mpr (hemp.mono fun k hk => by
        let : IsEmpty (α (q1 (q2 k))) := hk
        dsimp only; rw [tsum_empty, mul_zero, Real.sqrt_zero])
    rw [h0]; exact mod_zero _

private theorem l2_triangle_fin {α : Type} [Fintype α] (a b : α → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  have ha : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have h2 : (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) ^ 2 = (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hnn := mul_nonneg (Real.sqrt_nonneg (∑ i, a i ^ 2)) (Real.sqrt_nonneg (∑ i, b i ^ 2))
    nlinarith only [h1, h2, hnn]
  have hsum : ∑ i, (a i + b i) ^ 2 = (∑ i, a i ^ 2) + 2 * (∑ i, a i * b i) + (∑ i, b i ^ 2) := by
    have : ∀ i, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : ∑ i, (a i + b i) ^ 2 ≤ (Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, hsum]; linarith only [hcs]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hle⟩

theorem sigma_stable [fin : HFinite I] (hsize : accuracy.Mod (hnatToReal (hcard I)))
    {v w v' w' : Temp I}
    (dv : ∀ i : I, W1.AlmostEq accuracy.v (ieval v' i) (ieval v i))
    (dw : ∀ i : I, W1.AlmostEq accuracy.v (ieval w' i) (ieval w i)) :
    W1.AlmostEq accuracy.v (sigma v w) (sigma v' w') := by
  have htri : |sigma v w - sigma v' w'| ≤ sigma v v' + sigma w w' := by
    obtain ⟨j, α, hI⟩ := obj_single_tok I
    obtain ⟨q1, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok hI (fixedTok ℝ j)))
    obtain ⟨q2, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok (atStage hI q1) (fixedTok ℝ q1.stage)))
    obtain ⟨q3, vs', hvs'⟩ := exists_pay ((tok_payload v').trans (arrTok (atStage (atStage hI q1) q2) (fixedTok ℝ q2.stage)))
    obtain ⟨q4, ws', hws'⟩ := exists_pay ((tok_payload w').trans (arrTok (atStage (atStage (atStage hI q1) q2) q3) (fixedTok ℝ q3.stage)))
    let q := ((q1.comp q2).comp q3).comp q4
    have hIq := atStage hI q
    have hv1 : payload v = pay q4.stage (fun k => vs (q2 (q3 (q4 k)))) := payAt (payAt (payAt hvs.symm q2) q3) q4
    have hw1 : payload w = pay q4.stage (fun k => ws (q3 (q4 k))) := payAt (payAt hws.symm q3) q4
    have hv2 : payload v' = pay q4.stage (fun k => vs' (q4 k)) := payAt hvs'.symm q4
    have hw2 : payload w' = pay q4.stage ws' := hws'.symm
    have hfin := (finiteAt hIq).mp fin.out
    rw [sigma_at hIq hv1 hw1, sigma_at hIq hv2 hw2, sigma_at hIq hv1 hv2, sigma_at hIq hw1 hw2]
    change hyPred₂ (· ≤ ·) (hyMap₂ max (hyMap₂ (· - ·) _ _) (hyMap Neg.neg (hyMap₂ (· - ·) _ _))) (hyMap₂ (· + ·) _ _)
    simp only [hyMap_germ, hyMap₂_germ, hyPred₂_iff]
    filter_upwards [hfin] with k hk
    have hk' : Finite (α (q1 (q2 (q3 (q4 k))))) := hk
    let : Finite (α (q1 (q2 (q3 (q4 k))))) := hk'
    let : Fintype (α (q1 (q2 (q3 (q4 k))))) := Fintype.ofFinite (α (q1 (q2 (q3 (q4 k)))))
    have hlog_nn : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    let x1 := vs (q2 (q3 (q4 k)))
    let y1 := ws (q3 (q4 k))
    let x2 := vs' (q4 k)
    let y2 := ws' k
    have hnorm (a b : α (q1 (q2 (q3 (q4 k)))) → ℝ) :
        Real.sqrt (Real.log 2 * ∑' i, (a i - b i) ^ 2) = Real.sqrt (Real.log 2) * Real.sqrt (∑ i, (a i - b i) ^ 2) := by
      rw [Real.sqrt_mul hlog_nn, tsum_fintype]
    change |Real.sqrt (Real.log 2 * ∑' i, (x1 i - y1 i) ^ 2) - Real.sqrt (Real.log 2 * ∑' i, (x2 i - y2 i) ^ 2)| ≤
      Real.sqrt (Real.log 2 * ∑' i, (x1 i - x2 i) ^ 2) + Real.sqrt (Real.log 2 * ∑' i, (y1 i - y2 i) ^ 2)
    rw [hnorm x1 y1, hnorm x2 y2, hnorm x1 x2, hnorm y1 y2, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h1 : Real.sqrt (∑ i, (x1 i - y1 i) ^ 2) ≤
        Real.sqrt (∑ i, (x2 i - y2 i) ^ 2) + (Real.sqrt (∑ i, (x1 i - x2 i) ^ 2) + Real.sqrt (∑ i, (y1 i - y2 i) ^ 2)) := by
      have ha := l2_triangle_fin (fun i => x2 i - y2 i) (fun i => (x1 i - x2 i) + (y2 i - y1 i))
      have hb := l2_triangle_fin (fun i => x1 i - x2 i) (fun i => y2 i - y1 i)
      have heq1 : ∀ i, x2 i - y2 i + (x1 i - x2 i + (y2 i - y1 i)) = x1 i - y1 i := fun i => by ring
      have heq2 : ∑ i, (y2 i - y1 i) ^ 2 = ∑ i, (y1 i - y2 i) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
      simp_rw [heq1] at ha; rw [heq2] at hb; linarith only [ha, hb]
    have h2 : Real.sqrt (∑ i, (x2 i - y2 i) ^ 2) ≤
        Real.sqrt (∑ i, (x1 i - y1 i) ^ 2) + (Real.sqrt (∑ i, (x1 i - x2 i) ^ 2) + Real.sqrt (∑ i, (y1 i - y2 i) ^ 2)) := by
      have ha := l2_triangle_fin (fun i => x1 i - y1 i) (fun i => (x2 i - x1 i) + (y1 i - y2 i))
      have hb := l2_triangle_fin (fun i => x2 i - x1 i) (fun i => y1 i - y2 i)
      have heq1 : ∀ i, x1 i - y1 i + (x2 i - x1 i + (y1 i - y2 i)) = x2 i - y2 i := fun i => by ring
      have heq2 : ∑ i, (x2 i - x1 i) ^ 2 = ∑ i, (x1 i - x2 i) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
      simp_rw [heq1] at ha; rw [heq2] at hb; linarith only [ha, hb]
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hsmall (u1 u2 : Temp I) (du : ∀ i : I, W1.AlmostEq accuracy.v (ieval u2 i) (ieval u1 i)) :
      W1.Much accuracy.v (sigma u1 u2) 1 := by
    by_cases hne : Nonempty I
    · obtain ⟨i0⟩ := hne
      obtain ⟨j, α, hI⟩ := obj_single_tok I
      obtain ⟨q1, us1, hus1⟩ := exists_pay ((tok_payload u1).trans (arrTok hI (fixedTok ℝ j)))
      obtain ⟨q2, us2, hus2⟩ := exists_pay ((tok_payload u2).trans (arrTok (atStage hI q1) (fixedTok ℝ q1.stage)))
      obtain ⟨q3, i0s, hi0s⟩ := exists_pay ((tok_payload i0).trans (atStage (atStage hI q1) q2))
      have hIq := atStage (atStage (atStage hI q1) q2) q3
      have hfin3 := (finiteAt hIq).mp fin.out
      let imax : I := pack hIq (fun k =>
        if hf : Finite (α (q1 (q2 (q3 k)))) then
          letI : Finite (α (q1 (q2 (q3 k)))) := hf
          letI : Fintype (α (q1 (q2 (q3 k)))) := Fintype.ofFinite (α (q1 (q2 (q3 k))))
          (Finset.univ.exists_max_image (fun x => |us1 (q2 (q3 k)) x - us2 (q3 k) x|) ⟨i0s k, Finset.mem_univ _⟩).choose
        else i0s k)
      have him_pay : payload imax = pay q3.stage _ := payPack _ _
      have hu1_im := fixedPay (evalPay (fixedTok ℝ q3.stage) (payAt (payAt hus1.symm q2) q3) him_pay)
      have hu2_im := fixedPay (evalPay (fixedTok ℝ q3.stage) (payAt hus2.symm q3) him_pay)
      have hle : sigma u1 u2 ^ 2 ≤ hlog 2 * (hnatToReal (hcard I) * (ieval u2 imax - ieval u1 imax) ^ 2) := by
        rw [sigma_at hIq (payAt (payAt hus1.symm q2) q3) (payAt hus2.symm q3), cardAt hIq,
          hu1_im, hu2_im, hlog_two_germ q3.stage]
        unfold hnatToReal; rw [hyMap_germ, sq, sq]
        change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) _ _) (hyMap₂ (· * ·) _ (hyMap₂ (· * ·) _ (hyMap₂ (· * ·) (hyMap₂ (· - ·) _ _) (hyMap₂ (· - ·) _ _))))
        simp only [hyMap₂_germ]
        refine (hyPred₂_iff (· ≤ ·)).mpr ?_
        filter_upwards [hfin3] with k hk
        let : Finite (α (q1 (q2 (q3 k)))) := hk
        let : Fintype (α (q1 (q2 (q3 k)))) := Fintype.ofFinite (α (q1 (q2 (q3 k))))
        rw [Real.mul_self_sqrt (mul_nonneg (by linarith [Real.log_two_gt_d9]) (tsum_nonneg fun _ => sq_nonneg _)),
          tsum_fintype, Nat.card_eq_fintype_card, dite_eq_left hk]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [Real.log_two_gt_d9])
        set m0 := (Finset.univ.exists_max_image (fun x => |us1 (q2 (q3 k)) x - us2 (q3 k) x|) ⟨i0s k, Finset.mem_univ _⟩).choose
        have hspec := (Finset.univ.exists_max_image (fun x => |us1 (q2 (q3 k)) x - us2 (q3 k) x|) ⟨i0s k, Finset.mem_univ _⟩).choose_spec.2
        calc ∑ i : α (q1 (q2 (q3 k))), (us1 (q2 (q3 k)) i - us2 (q3 k) i) ^ 2
            ≤ ∑ _i : α (q1 (q2 (q3 k))), ((us2 (q3 k) m0 - us1 (q2 (q3 k)) m0) * (us2 (q3 k) m0 - us1 (q2 (q3 k)) m0)) :=
              Finset.sum_le_sum fun i _ => by
                rw [← sq, ← sq_abs (us1 (q2 (q3 k)) i - us2 (q3 k) i), ← sq_abs (us2 (q3 k) m0 - us1 (q2 (q3 k)) m0),
                  abs_sub_comm (us2 (q3 k) m0)]
                exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hspec i (Finset.mem_univ i))
          _ = (Fintype.card (α (q1 (q2 (q3 k)))) : ℝ) * ((us2 (q3 k) m0 - us1 (q2 (q3 k)) m0) * (us2 (q3 k) m0 - us1 (q2 (q3 k)) m0)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hd := du imax
      have hd2 : W1.Much accuracy.v ((ieval u2 imax - ieval u1 imax) ^ 2) 1 := by
        rw [sq]; exact much_mul_grow hd (grow_of_abs_le_L (grow_one _) (by rw [abs_one]; exact abs_le_one_of_much_L hd))
      have hlog_m : accuracy.Mod (hlog 2) :=
        mod_of_abs_le (mod_one _) (by rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hlog_two_bounds.1), abs_one]; exact hlog_two_bounds.2)
      have hrhs_m : W1.Much accuracy.v (hlog 2 * (hnatToReal (hcard I) * (ieval u2 imax - ieval u1 imax) ^ 2)) 1 := by
        rw [← mul_assoc, mul_comm]; exact much_mul_grow hd2 (mod_mul hlog_m hsize)
      exact much_of_sq_much_L (much_of_le_nonneg_L (sq_nonneg _) hle hrhs_m)
    · have h0 : sigma u1 u2 = 0 := by
        obtain ⟨j, α, hI⟩ := obj_single_tok I
        obtain ⟨q1, us1, hus1⟩ := exists_pay ((tok_payload u1).trans (arrTok hI (fixedTok ℝ j)))
        obtain ⟨q2, us2, hus2⟩ := exists_pay ((tok_payload u2).trans (arrTok (atStage hI q1) (fixedTok ℝ q1.stage)))
        rw [sigma_at (atStage (atStage hI q1) q2) (payAt hus1.symm q2) hus2.symm,
          show (0 : Hy ℝ) = germ q2.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
        have hemp : ∀ᶠ k in base q2.stage, IsEmpty (α (q1 (q2 k))) := by
          have hor := (Ultrafilter.eventually_or (f := uf.map (trim q2.stage))).mp
            (Eventually.of_forall fun k => Classical.em (IsEmpty (α (q1 (q2 k)))))
          apply hor.resolve_right; intro hne'
          obtain ⟨t, _, ht⟩ := reindex_of_eventually hne'
          have hex (k : Sample) : Nonempty (α (q1 (q2 (t k)))) := not_isEmpty_iff.mp (ht k)
          exact hne ⟨pack (atStage (atStage (atStage hI q1) q2) t) (fun k => Classical.choice (hex k))⟩
        exact germ_eq.mpr (hemp.mono fun k hk => by
          let : IsEmpty (α (q1 (q2 k))) := hk
          dsimp only; rw [tsum_empty, mul_zero, Real.sqrt_zero])
      rw [h0]; exact much_zero _
  exact much_of_abs_le (much_add (hsmall v v' dv) (hsmall w w' dw))
    (by rw [abs_of_nonneg (add_nonneg (sigma_nonneg _ _) (sigma_nonneg _ _))]; exact htri)

end SigmaProps

private theorem repeat_sum {m n : ℕ} {A : Type} [Fintype A]
    (e : Fin m × A ↪ Fin n) (v : A → ℤ) (c : ℝ) :
    ∑ i : Fin n, (c * ((Function.extend e (fun t => v t.2) (fun _ => 0) i : ℤ) : ℝ)) ^ 2 =
      (m : ℝ) * ∑ j : A, (c * (v j : ℝ)) ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · simp [e.injective.extend_apply, Fintype.sum_prod_type]
  · intro i _ h
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at h
    rw [Function.extend_apply']
    · simp
    · rintro ⟨⟨j, a⟩, k⟩; exact h (j, a) k

/-- Walk variance equals target `sigma ^ 2` on the quantized grid (`Play/Target.lean`). -/
theorem stamp_total {I : Obj.{0}} [fin : HFinite I] (f : Fuel) (e : Seating I) (v w : IV I) :
    lineVar f.val (jump f).val (stamp e (changeBy v w)) 0 =
      sigma (point v) (point w) ^ 2 := by
  rw [jump_gain]
  have hk := (launch_gain f).1
  obtain ⟨j, α, hI⟩ := obj_single_tok I
  obtain ⟨q0, ms, hms⟩ := exists_pay ((tok_payload (I := fixed ℕ) copies).trans (fixedTok ℕ j))
  obtain ⟨q1, ns, hns⟩ := exists_pay ((tok_payload (I := fixed ℕ) N).trans (fixedTok ℕ q0.stage))
  let q01 := q0.comp q1
  have hI1 := atStage hI q01
  have hm1 := reindexNat (fixedPay (x := (copies : fixed ℕ)) hms.symm) q1
  have hn1 := fixedPay (x := (N : fixed ℕ)) hns.symm
  have hTag : (Tags I).token = g q1.stage (fun k => Fin (ms (q1 k)) × α (q01 k)) :=
    prodTok (fin_token hm1) hI1
  have hBank : Bank.token = g q1.stage (fun k => Fin (ns k)) := fin_token hn1
  obtain ⟨q2, es, hes⟩ := exists_pay ((tok_payload e.map).trans (arrTok hTag hBank))
  obtain ⟨q3, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage hI1 q2) (fixedTok ℤ q2.stage)))
  obtain ⟨q4, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok (atStage (atStage hI1 q2) q3) (fixedTok ℤ q3.stage)))
  obtain ⟨q5, fs, hfs⟩ := exists_pay ((tok_payload (I := fixed ℝ) f.val).trans (fixedTok ℝ q4.stage))
  obtain ⟨q6, ls, hls⟩ := exists_pay ((tok_payload (I := fixed ℝ) (launch f).val).trans (fixedTok ℝ q5.stage))
  obtain ⟨q7, ds, hds⟩ := exists_pay ((tok_payload (I := fixed ℝ) δ).trans (fixedTok ℝ q6.stage))
  let q27 := ((((q2.comp q3).comp q4).comp q5).comp q6).comp q7
  let qall := q01.comp q27
  let s := q7.stage
  have hIs := atStage hI qall
  have hms' := reindexNat hm1 q27
  have hns' := reindexNat hn1 q27
  have hfs' := reindexReal (reindexReal (fixedPay (x := (f.val : fixed ℝ)) hfs.symm) q6) q7
  have hls' := reindexReal (fixedPay (x := ((launch f).val : fixed ℝ)) hls.symm) q7
  have hds' := fixedPay (x := (δ : fixed ℝ)) hds.symm
  have hfin := (finiteAt hIs).mp fin.out
  -- Eventual injectivity of `es`:
  have hinj : ∀ᶠ k in base s, Function.Injective (es (q3 (q4 (q5 (q6 (q7 k)))))) := by
    have he_inj : Function.Injective (ieval e.map) := e.injective
    have hor := (Ultrafilter.eventually_or (f := uf.map (trim s))).mp
      (Eventually.of_forall fun k => Classical.em (Function.Injective (es (q3 (q4 (q5 (q6 (q7 k))))))))
    apply hor.resolve_right; intro hni
    obtain ⟨t, _, ht⟩ := reindex_of_eventually hni
    have hex (k : Sample) : ∃ x y, es (q3 (q4 (q5 (q6 (q7 (t k)))))) x = es (q3 (q4 (q5 (q6 (q7 (t k)))))) y ∧ x ≠ y := by
      by_contra h; push Not at h; exact ht k fun _ _ hxy => h _ _ hxy
    choose xs ys hxy using hex
    let x0 : Tags I := pack (atStage (atStage hTag q27) t) xs
    let y0 : Tags I := pack (atStage (atStage hTag q27) t) ys
    have he_pay : payload e.map = pay t.stage (fun k => es (q3 (q4 (q5 (q6 (q7 (t k))))))) :=
      payAt (payAt (payAt (payAt (payAt (payAt hes.symm q3) q4) q5) q6) q7) t
    have hx_eq : ieval e.map x0 = ieval e.map y0 := payload_inj (
      (evalPay (atStage (atStage hBank q27) t) he_pay (payPack _ _)).trans
      ((pay_eq.mpr (Eventually.of_forall fun k => (hxy k).1)).trans
        (evalPay (atStage (atStage hBank q27) t) he_pay (payPack _ _)).symm))
    have hxy_eq := pay_eq.mp ((payPack _ _).symm.trans ((congrArg payload (he_inj hx_eq)).trans (payPack _ _)))
    obtain ⟨k, hk⟩ := hxy_eq.exists
    exact (hxy k).2 hk
  -- Payloads of `stamp e (changeBy v w)`, `point v`, `point w` at stage `s`:
  have hst_pay : payload (stamp e (changeBy v w)) = pay s (fun k b =>
      Function.extend (es (q3 (q4 (q5 (q6 (q7 k)))))) (fun t => vs (q4 (q5 (q6 (q7 k)))) t.2 - ws (q5 (q6 (q7 k))) t.2) (fun _ => 0) b) := by
    let u0 : Weights := pack (arrTok (fin_token hns') (fixedTok ℤ s)) (fun k b =>
      Function.extend (es (q3 (q4 (q5 (q6 (q7 k)))))) (fun t => vs (q4 (q5 (q6 (q7 k)))) t.2 - ws (q5 (q6 (q7 k))) t.2) (fun _ => 0) b)
    have hu0 : payload u0 = pay s _ := payPack _ _
    suffices h : stamp e (changeBy v w) = u0 by rw [h]; exact hu0
    apply arr_ext; intro b
    obtain ⟨qB, bs, hbs⟩ := exists_pay ((tok_payload b).trans (fin_token hns'))
    have hev_u := fixedPay (evalPay (fixedTok ℤ qB.stage) (payAt hu0 qB) hbs.symm)
    rcases bank_cases e b with ⟨j0, i0, rfl⟩ | hmiss
    · rw [stamp_hit, isnd_ipair, change_apply]
      obtain ⟨qJ, j0s, hj0s⟩ := exists_pay ((tok_payload j0).trans (atStage (fin_token hms') qB))
      obtain ⟨qI', i0s, hi0s⟩ := exists_pay ((tok_payload i0).trans (atStage (atStage hIs qB) qJ))
      let qJI := qJ.comp qI'
      let qAll := qB.comp qJI
      have he_pay := payAt (payAt (payAt (payAt (payAt (payAt hes.symm q3) q4) q5) q6) q7) qAll
      have hpair_pay : payload (ipair j0 i0) = pay qI'.stage (fun k => (j0s (qI' k), i0s k)) :=
        ipair_pay (payAt hj0s.symm qI') hi0s.symm
      have hev_e := evalPay (atStage (fin_token hns') qAll) he_pay hpair_pay
      have hbe := pay_eq.mp (hev_e.symm.trans (payAt hbs.symm qJI))
      have hv_i := fixedPay (evalPay (fixedTok ℤ qI'.stage) (payAt (payAt (payAt (payAt (payAt hvs.symm q4) q5) q6) q7) qAll) hi0s.symm)
      have hw_i := fixedPay (evalPay (fixedTok ℤ qI'.stage) (payAt (payAt (payAt (payAt hws.symm q5) q6) q7) qAll) hi0s.symm)
      rw [hv_i, hw_i, reindexInt hev_u qJI]
      change hyMap₂ (· - ·) _ _ = _
      rw [hyMap₂_germ]
      refine germ_eq.mpr ?_
      filter_upwards [hbe, base_reidx_ev qAll hinj] with k hbk hinjk
      rw [← hbk]
      exact (hinjk.extend_apply
        (fun t => vs (q4 (q5 (q6 (q7 (qAll k))))) t.2 - ws (q5 (q6 (q7 (qAll k)))) t.2)
        (fun _ => 0) (j0s (qI' k), i0s k)).symm
    · rw [stamp_miss _ _ _ hmiss, hev_u, show (0 : Hy ℤ) = germ qB.stage (fun _ => (0 : ℤ)) from (germ_const _ _).symm]
      refine germ_eq.mpr ?_
      have hnot_im : ∀ᶠ k in base qB.stage, bs k ∉ Set.range (es (q3 (q4 (q5 (q6 (q7 (qB k))))))) := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim qB.stage))).mp
          (Eventually.of_forall fun k => Classical.em (bs k ∉ Set.range (es (q3 (q4 (q5 (q6 (q7 (qB k)))))))))
        apply hor.resolve_right; intro hin
        obtain ⟨t, _, ht⟩ := reindex_of_eventually hin
        have hex (k : Sample) : ∃ x, es (q3 (q4 (q5 (q6 (q7 (qB (t k))))))) x = bs (t k) := not_not.mp (ht k)
        choose xs hxs using hex
        let tag0 : Tags I := pack (atStage (atStage hTag q27) (qB.comp t)) xs
        have he_pay := payAt (payAt (payAt (payAt (payAt (payAt hes.symm q3) q4) q5) q6) q7) (qB.comp t)
        have hev_e := evalPay (atStage (fin_token hns') (qB.comp t)) he_pay (payPack (atStage (atStage hTag q27) (qB.comp t)) xs)
        have hEq : ieval e.map tag0 = b := payload_inj (hev_e.trans ((pay_eq.mpr (Eventually.of_forall hxs)).trans (payAt hbs.symm t).symm))
        exact hmiss tag0 hEq.symm
      exact hnot_im.mono fun k hk => by
        dsimp only
        exact (Function.extend_apply' (f := es (q3 (q4 (q5 (q6 (q7 (qB k)))))))
          (g := fun t => vs (q4 (q5 (q6 (q7 (qB k))))) t.2 - ws (q5 (q6 (q7 (qB k)))) t.2)
          (e' := fun _ => (0 : ℤ)) (bs k) hk).symm
  have hpv_pay : payload (point v) = pay s (fun k i => (vs (q4 (q5 (q6 (q7 k)))) i : ℝ) / ds k) := by
    let u0 : Temp I := pack (arrTok hIs (fixedTok ℝ s)) (fun k i => (vs (q4 (q5 (q6 (q7 k)))) i : ℝ) / ds k)
    have hu0 : payload u0 = pay s _ := payPack _ _
    suffices h : point v = u0 by rw [h]; exact hu0
    apply arr_ext; intro i
    rw [point_apply]
    obtain ⟨qI', i0s, hi0s⟩ := exists_pay ((tok_payload i).trans hIs)
    have hv_i := fixedPay (evalPay (fixedTok ℤ qI'.stage) (payAt (payAt (payAt (payAt (payAt hvs.symm q4) q5) q6) q7) qI') hi0s.symm)
    have hu_i := fixedPay (evalPay (fixedTok ℝ qI'.stage) (payAt hu0 qI') hi0s.symm)
    rw [hv_i, hu_i, reindexReal hds' qI']
    unfold hintToReal; rw [hyMap_germ]
    exact hyMap₂_germ (· / ·) _ _ _
  have hpw_pay : payload (point w) = pay s (fun k i => (ws (q5 (q6 (q7 k))) i : ℝ) / ds k) := by
    let u0 : Temp I := pack (arrTok hIs (fixedTok ℝ s)) (fun k i => (ws (q5 (q6 (q7 k))) i : ℝ) / ds k)
    have hu0 : payload u0 = pay s _ := payPack _ _
    suffices h : point w = u0 by rw [h]; exact hu0
    apply arr_ext; intro i
    rw [point_apply]
    obtain ⟨qI', i0s, hi0s⟩ := exists_pay ((tok_payload i).trans hIs)
    have hw_i := fixedPay (evalPay (fixedTok ℤ qI'.stage) (payAt (payAt (payAt (payAt hws.symm q5) q6) q7) qI') hi0s.symm)
    have hu_i := fixedPay (evalPay (fixedTok ℝ qI'.stage) (payAt hu0 qI') hi0s.symm)
    rw [hw_i, hu_i, reindexReal hds' qI']
    unfold hintToReal; rw [hyMap_germ]
    exact hyMap₂_germ (· / ·) _ _ _
  have hdiv_g : (launch f).val / δ = germ s (fun k => ls (q7 k) / ds k) := by
    rw [hls', hds']; exact hyMap₂_germ (· / ·) _ _ _
  have h0_g : (0 : Hy ℕ) = germ s (fun _ => (0 : ℕ)) := (germ_const _ _).symm
  rw [lineVar_at hns' hfs' hdiv_g hst_pay h0_g, sigma_at hIs hpv_pay hpw_pay, sq]
  change _ = hyMap₂ (· * ·) _ _
  rw [hyMap₂_germ]
  have hk_ev : ∀ᶠ k in base s, (ms (q1 (q27 k)) : ℝ) * fs (q6 (q7 k)) * ls (q7 k) ^ 2 = Real.log 2 := by
    have h1 : hnatToReal copies * f.val * (launch f).val ^ 2 = hlog 2 := hk
    have hms_s : copies = germ s (fun k => ms (q1 (q27 k))) := hms'
    rw [hms_s, hfs', hls', hlog_two_germ s] at h1
    unfold hnatToReal at h1; rw [hyMap_germ, sq] at h1
    change hyMap₂ (· * ·) (hyMap₂ (· * ·) (germ s _) (germ s _)) (hyMap₂ (· * ·) (germ s _) (germ s _)) = germ s _ at h1
    simp only [hyMap₂_germ] at h1
    exact (germ_eq.mp h1).mono fun k h => by simpa only [sq] using h
  refine germ_eq.mpr ?_
  filter_upwards [hfin, hinj, hk_ev] with k hk hinjk hkk
  let : Finite (α (qall k)) := hk
  let : Fintype (α (qall k)) := Fintype.ofFinite (α (qall k))
  rw [Real.mul_self_sqrt (mul_nonneg (by linarith [Real.log_two_gt_d9]) (tsum_nonneg fun _ => sq_nonneg _)),
    tsum_fintype]
  simp only [Nat.zero_le, ite_true]
  let emb : Fin (ms (q1 (q27 k))) × α (qall k) ↪ Fin (ns (q27 k)) :=
    ⟨es (q3 (q4 (q5 (q6 (q7 k))))), hinjk⟩
  have hr := repeat_sum emb (fun i => vs (q4 (q5 (q6 (q7 k)))) i - ws (q5 (q6 (q7 k))) i) (ls (q7 k) / ds k)
  change fs (q6 (q7 k)) * ∑ i : Fin (ns (q27 k)),
      (ls (q7 k) / ds k * ((Function.extend (⇑emb) (fun t => vs (q4 (q5 (q6 (q7 k)))) t.2 - ws (q5 (q6 (q7 k))) t.2) (fun _ => 0) i : ℤ) : ℝ)) ^ 2 = _
  rw [hr, ← mul_assoc, mul_comm (fs (q6 (q7 k))) (ms (q1 (q27 k)) : ℝ)]
  rw [← hkk, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  push_cast; ring

/-- Walk for difference of temperatures (`Play/Target.lean`). -/
theorem seating_walk {I : Obj.{0}} [HFinite I] (h : Seating I) (f : Fuel) {v w : Temp I}
    (mv : ∀ i : I, accuracy.Mod (ieval v i)) (mw : ∀ i : I, accuracy.Mod (ieval w i)) :
    Walk f (jump f) (stamp h (changeBy (quant v) (quant w)))
      (spanN I) (sigma (point (quant v)) (point (quant w))) := by
  have hV (i : I) : accuracy.Mod (ieval (point (quant v)) i) := by
    have hlt1 := abs_le_one_of_much_L (point_near mv i)
    have hdiff : accuracy.Mod (ieval (point (quant v)) i - ieval v i) :=
      mod_of_abs_le (mod_one _) (by rw [abs_one, abs_sub_comm]; exact hlt1)
    have hadd := mod_add hdiff (mv i)
    rwa [sub_add_cancel] at hadd
  have hW (i : I) : accuracy.Mod (ieval (point (quant w)) i) := by
    have hlt1 := abs_le_one_of_much_L (point_near mw i)
    have hdiff : accuracy.Mod (ieval (point (quant w)) i - ieval w i) :=
      mod_of_abs_le (mod_one _) (by rw [abs_one, abs_sub_comm]; exact hlt1)
    have hadd := mod_add hdiff (mw i)
    rwa [sub_add_cancel] at hadd
  refine ⟨stamp_change_valid h v w, seating_le h, seating_span h, seating_short h _, ?_,
    stamp_total f h (quant v) (quant w), sigma_nonneg _ _, sigma_mild h.size hV hW⟩
  intro b
  rw [stepGain_val _ (stamp_change_valid h v w b)]
  rcases bank_cases h b with ⟨j, i, rfl⟩ | k
  · rw [stamp_hit, isnd_ipair, change_apply, hintToReal_sub, jump_gain]
    have hvi := hV i; have hwi := hW i
    rw [point_apply] at hvi hwi
    have hdiff : accuracy.Mod (hintToReal (ieval (quant v) i) / δ - hintToReal (ieval (quant w) i) / δ) :=
      mod_sub hvi hwi
    have heq : hnatToReal J * ((launch f).val / δ * |hintToReal (ieval (quant v) i) - hintToReal (ieval (quant w) i)|) ^ 2 =
        (hnatToReal J * (launch f).val ^ 2) * (hintToReal (ieval (quant v) i) / δ - hintToReal (ieval (quant w) i) / δ) ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp [δ_pos.ne']
    rw [heq]; exact mod_mul (launch_gain f).2.1 (mod_pow2 hdiff)
  · rw [stamp_miss _ _ _ k, hintToReal_zero, abs_zero, mul_zero, zero_pow (by norm_num), mul_zero]
    exact mod_zero _

end PlayTarget

end PlayCltScores
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
