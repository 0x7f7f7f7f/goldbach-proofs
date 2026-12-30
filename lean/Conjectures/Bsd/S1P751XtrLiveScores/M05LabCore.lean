import Conjectures.Bsd.S1P751XtrLiveScores.M03eCat0Metric
import Mathlib.Algebra.QuadraticDiscriminant

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Core Lab abstraction for S1P751XtrLiveScores:
   - `ravg` linearity, monotonicity, reindexing, Fubini, and `hsum` interchange
   - Pointwise Flag `tr`, `over`, and `tail` metric identities
   - `Lab`, `room`, `Cut`, `Wall`, `Ports`, `Curve`, `Ray`, and ensemble CAT(0) metric. -/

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
open scoped Classical

/-! ## 1. `ravg` linearity, monotonicity, reindexing, and Fubini -/

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

namespace LabCore

section RAvgAlgebra
variable {G : Scale}

theorem meanInternal_sub {I : Obj.{0}} [fin : HFinite I]
    (u v : Arr I (fixed ℝ)) :
    ∃ w : Arr I (fixed ℝ), (∀ i, (ieval w i : Hy ℝ) = ieval u i - ieval v i) ∧
      meanInternal w = meanInternal u - meanInternal v := by
  obtain ⟨j, A, h⟩ := obj_single_tok I
  obtain ⟨r, us, eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨s, vs, ev⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage h r) (fixedTok ℝ r.stage)))
  have hi := atStage (atStage h r) s
  have hu := payAt (x := u) eu.symm s
  let ws := fun k i => us (s k) i - vs k i
  let w := pack (arrTok hi (fixedTok ℝ s.stage)) ws
  have hw : payload w = pay s.stage ws := payPack _ _
  refine ⟨w, fun i => ?_, ?_⟩
  · obtain ⟨t, x, e⟩ := exists_pay ((tok_payload i).trans hi)
    have hf := fixedTok ℝ t.stage
    rw [fixedPay (evalPay hf (payAt hw t) e.symm),
      fixedPay (evalPay hf (payAt hu t) e.symm),
      fixedPay (evalPay hf (payAt (x := v) ev.symm t) e.symm)]
    exact (hyMap₂_germ (· - ·) _ _ _).symm
  · rw [meanAt hi hw, meanAt hi hu, meanAt hi ev.symm]
    change _ = hyMap₂ (· - ·) _ _; rw [hyMap₂_germ]
    apply germ_eq.mpr
    filter_upwards [(finiteAt hi).mp fin.out] with k hk
    let _ := Fintype.ofFinite (A (r (s k)))
    simp only [ws, tsum_fintype, Finset.sum_sub_distrib, sub_div]

theorem approx_ravg_eq {I : Obj.{0}} [HFinite I] [Nonempty I]
    {f : I → G.R} {u : Arr I (fixed ℝ)} (hu : Approx f u) :
    ErXtrClean.ravg f = res G (meanInternal u) := by
  have hex : ∃ v, Approx f v := ⟨u, hu⟩
  unfold ErXtrClean.ravg; rw [dite_eq_left hex]
  obtain ⟨w, hwe, hwm⟩ := meanInternal_sub hex.choose u
  have ht : ∀ i, G.Tiny (ieval w i) := fun i => by
    rw [hwe i, show (ieval hex.choose i : Hy ℝ) - ieval u i =
      (ieval hex.choose i - (f i).val) + -(ieval u i - (f i).val) by ring]
    exact tiny_add (hex.choose_spec i) (tiny_neg (hu i))
  obtain ⟨i0, i1, hlo, hhi⟩ := meanInternal_bounds w
  have hm_tiny : G.Tiny (meanInternal hex.choose - meanInternal u) := by
    rw [← hwm]
    apply tiny_iff.mpr; intro n
    have l0 := (abs_lt.mp (tiny_iff.mp (ht i0) n)).1
    have u1 := (abs_lt.mp (tiny_iff.mp (ht i1) n)).2
    exact abs_lt.mpr ⟨lt_of_lt_of_le l0 hlo, lt_of_le_of_lt hhi u1⟩
  have hm1 := hex.choose_spec.mean_mod
  have hm2 := hu.mean_mod
  apply res_of_eqMod
  change G.Tiny (meanInternal hex.choose - (res G (meanInternal u)).val)
  rw [show meanInternal hex.choose - (res G (meanInternal u)).val =
    (meanInternal hex.choose - meanInternal u) + (meanInternal u - (res G (meanInternal u)).val) by ring]
  exact tiny_add hm_tiny (res_approx hm2)

theorem meanInternal_add {I : Obj.{0}} [fin : HFinite I]
    (u v : Arr I (fixed ℝ)) :
    ∃ w : Arr I (fixed ℝ), (∀ i, (ieval w i : Hy ℝ) = ieval u i + ieval v i) ∧
      meanInternal w = meanInternal u + meanInternal v := by
  obtain ⟨j, A, h⟩ := obj_single_tok I
  obtain ⟨r, us, eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨s, vs, ev⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage h r) (fixedTok ℝ r.stage)))
  have hi := atStage (atStage h r) s
  have hu := payAt (x := u) eu.symm s
  let ws := fun k i => us (s k) i + vs k i
  let w := pack (arrTok hi (fixedTok ℝ s.stage)) ws
  have hw : payload w = pay s.stage ws := payPack _ _
  refine ⟨w, fun i => ?_, ?_⟩
  · obtain ⟨t, x, e⟩ := exists_pay ((tok_payload i).trans hi)
    have hf := fixedTok ℝ t.stage
    rw [fixedPay (evalPay hf (payAt hw t) e.symm),
      fixedPay (evalPay hf (payAt hu t) e.symm),
      fixedPay (evalPay hf (payAt (x := v) ev.symm t) e.symm)]
    exact (hyMap₂_germ (· + ·) _ _ _).symm
  · rw [meanAt hi hw, meanAt hi hu, meanAt hi ev.symm]
    change _ = hyMap₂ (· + ·) _ _; rw [hyMap₂_germ]
    apply germ_eq.mpr
    filter_upwards [(finiteAt hi).mp fin.out] with k hk
    let _ := Fintype.ofFinite (A (r (s k)))
    simp only [ws, tsum_fintype, Finset.sum_add_distrib, add_div]

theorem meanInternal_mul {I : Obj.{0}} [fin : HFinite I] (c : Hy ℝ) (u : Arr I (fixed ℝ)) :
    ∃ w : Arr I (fixed ℝ), (∀ i, (ieval w i : Hy ℝ) = c * ieval u i) ∧
      meanInternal w = c * meanInternal u := by
  obtain ⟨j, A, h⟩ := obj_single_tok I
  obtain ⟨r, us, eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨s, cs, ec⟩ := exists_pay ((tok_payload (I := fixed ℝ) c).trans (fixedTok ℝ r.stage))
  have hi := atStage (atStage h r) s
  have hu := payAt (x := u) eu.symm s
  let ws := fun k i => cs k * us (s k) i
  let w := pack (arrTok hi (fixedTok ℝ s.stage)) ws
  have hw : payload w = pay s.stage ws := payPack _ _
  refine ⟨w, fun i => ?_, ?_⟩
  · obtain ⟨t, x, e⟩ := exists_pay ((tok_payload i).trans hi)
    have hf := fixedTok ℝ t.stage
    rw [fixedPay (evalPay hf (payAt hw t) e.symm),
      fixedPay (evalPay hf (payAt hu t) e.symm),
      reindexGerm (fixedPay (x := (c : fixed ℝ)) ec.symm) t]
    exact (hyMap₂_germ (· * ·) _ _ _).symm
  · rw [meanAt hi hw, meanAt hi hu, fixedPay (x := (c : fixed ℝ)) ec.symm]
    change _ = hyMap₂ (· * ·) _ _; rw [hyMap₂_germ]
    apply germ_eq.mpr
    filter_upwards [(finiteAt hi).mp fin.out] with k hk
    let _ := Fintype.ofFinite (A (r (s k)))
    simp only [ws, tsum_fintype, ← Finset.mul_sum, mul_div_assoc]

theorem ravg_add {I : Obj.{0}} [HFinite I] [Nonempty I] {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    ErXtrClean.ravg (fun i => f i + g i) = ErXtrClean.ravg f + ErXtrClean.ravg g := by
  obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  obtain ⟨w, hwe, hwm⟩ := meanInternal_add u v
  have hw : Approx (fun i => f i + g i) w := fun i => by
    change G.Tiny (ieval w i - ((f i).val + (g i).val))
    rw [hwe i, show (ieval u i : Hy ℝ) + ieval v i - ((f i).val + (g i).val) =
      (ieval u i - (f i).val) + (ieval v i - (g i).val) by ring]
    exact tiny_add (hu i) (hv i)
  rw [approx_ravg_eq hw, approx_ravg_eq hu, approx_ravg_eq hv, hwm]
  exact res_add_of_mod hu.mean_mod hv.mean_mod

theorem ravg_sub {I : Obj.{0}} [HFinite I] [Nonempty I] {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    ErXtrClean.ravg (fun i => f i - g i) = ErXtrClean.ravg f - ErXtrClean.ravg g := by
  obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  obtain ⟨w, hwe, hwm⟩ := meanInternal_sub u v
  have hw : Approx (fun i => f i - g i) w := fun i => by
    change G.Tiny (ieval w i - ((f i).val - (g i).val))
    rw [hwe i, show (ieval u i : Hy ℝ) - ieval v i - ((f i).val - (g i).val) =
      (ieval u i - (f i).val) + -(ieval v i - (g i).val) by ring]
    exact tiny_add (hu i) (tiny_neg (hv i))
  rw [approx_ravg_eq hw, approx_ravg_eq hu, approx_ravg_eq hv, hwm]
  exact res_sub_of_mod hu.mean_mod hv.mean_mod

theorem ravg_mul {I : Obj.{0}} [HFinite I] [Nonempty I] (c : G.R) {f : I → G.R}
    (hf : ∃ u, Approx f u) :
    ErXtrClean.ravg (fun i => c * f i) = c * ErXtrClean.ravg f := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hwe, hwm⟩ := meanInternal_mul c.val u
  have hc : G.Mod c.val := mod_mem c.property
  have hw : Approx (fun i => c * f i) w := fun i => by
    change G.Tiny (ieval w i - c.val * (f i).val)
    rw [hwe i, ← mul_sub, mul_comm]
    exact tiny_mul_mod (hu i) hc
  rw [approx_ravg_eq hw, approx_ravg_eq hu, hwm, res_mul_of_mod hc hu.mean_mod, res_val]

theorem ravg_neg {I : Obj.{0}} [HFinite I] [Nonempty I] {f : I → G.R}
    (hf : ∃ u, Approx f u) : ErXtrClean.ravg (fun i => -f i) = -ErXtrClean.ravg f := by
  simpa only [neg_one_mul] using ravg_mul (-1 : G.R) hf

theorem ravg_div {I : Obj.{0}} [HFinite I] [Nonempty I] {f : I → G.R} (c : G.R)
    (hf : ∃ u, Approx f u) : ErXtrClean.ravg (fun i => f i / c) = ErXtrClean.ravg f / c := by
  simpa only [div_eq_inv_mul] using ravg_mul c⁻¹ hf

theorem ravg_mono {I : Obj.{0}} [HFinite I] [Nonempty I] {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) (hle : ∀ i, f i ≤ g i) :
    ErXtrClean.ravg f ≤ ErXtrClean.ravg g := by
  obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  obtain ⟨w, hwe, hwm⟩ := meanInternal_sub v u
  have hw : Approx (fun i => g i - f i) w := fun i => by
    change G.Tiny (ieval w i - ((g i).val - (f i).val))
    rw [hwe i, show (ieval v i : Hy ℝ) - ieval u i - ((g i).val - (f i).val) =
      (ieval v i - (g i).val) + -(ieval u i - (f i).val) by ring]
    exact tiny_add (hv i) (tiny_neg (hu i))
  obtain ⟨i0, _, hlo, _⟩ := meanInternal_bounds w
  have hnn : 0 ≤ res G (meanInternal w) := by
    by_contra hlt
    have hpos : 0 < -(res G (meanInternal w)).val := neg_pos.mpr (lt_of_not_ge hlt)
    apply nontiny_mem (G.coefficient.neg_mem (res G (meanInternal w)).property) hpos.ne'
    have ht := tiny_add (tiny_neg (res_approx hw.mean_mod)) (hw i0)
    apply tiny_of_abs_le ht
    change |-(res G (meanInternal w)).val| ≤ _
    rw [abs_of_pos hpos]
    have hgf : (0 : Hy ℝ) ≤ (g i0 - f i0).val := sub_nonneg.mpr (hle i0)
    have h1 : -(res G (meanInternal w)).val ≤
        -((-(meanInternal w - (res G (meanInternal w)).val)) + (ieval w i0 - (g i0 - f i0).val)) := by
      linarith only [hlo, hgf]
    exact h1.trans (neg_le_abs _)
  rw [hwm, res_sub_of_mod hv.mean_mod hu.mean_mod] at hnn
  rw [approx_ravg_eq hu, approx_ravg_eq hv]
  exact sub_nonneg.mp hnn

theorem ravg_nonneg {I : Obj.{0}} [HFinite I] [Nonempty I] {f : I → G.R}
    (hf : ∃ u, Approx f u) (hnn : ∀ i, 0 ≤ f i) : 0 ≤ ErXtrClean.ravg f := by
  rw [← ravg_const I (0 : G.R)]
  exact ravg_mono (approx_const I 0) hf hnn

theorem ravg_reindex {I J : Obj.{0}} [finI : HFinite I] [neI : Nonempty I]
    [finJ : HFinite J] [neJ : Nonempty J]
    (e : Arr I J) (hbij : Function.Bijective (ieval e))
    {f : J → G.R} (hf : ∃ u, Approx f u) :
    ErXtrClean.ravg (fun i => f (ieval e i)) = ErXtrClean.ravg f := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ ⟨e, rfl⟩
  have haw : Approx (fun i => f (ieval e i)) w := fun i => by
    rw [← congrFun hw i]; exact hu (ieval e i)
  rw [approx_ravg_eq haw, approx_ravg_eq hu]
  congr 1
  obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
  obtain ⟨r1, es, hes⟩ := exists_pay ((tok_payload e).trans (arrTok hI hJ))
  obtain ⟨r2, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (atStage hJ r1) (fixedTok ℝ r1.stage)))
  let hI' := atStage (atStage hI r1) r2
  let hJ' := atStage (atStage hJ r1) r2
  let es' := fun k => es (r2 k)
  have hbij_ev : ∀ᶠ k in base r2.stage, Function.Bijective (es' k) := by
    have hinj_ev : ∀ᶠ k in base r2.stage, Function.Injective (es' k) := by
      by_contra hnot
      have hbad : ∀ᶠ k in base r2.stage, ∃ x y, es' k x = es' k y ∧ x ≠ y := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
          (Eventually.of_forall fun k => Classical.em (Function.Injective (es' k)))
        exact (hor.resolve_left hnot).mono fun k hk => by
          unfold Function.Injective at hk; push Not at hk; exact hk
      obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
      let x := pack (atStage hI' q) (fun k => (hq k).choose)
      let y := pack (atStage hI' q) (fun k => (hq k).choose_spec.choose)
      have hx_pay : payload x = pay q.stage (fun k => (hq k).choose) := payPack _ _
      have hy_pay : payload y = pay q.stage (fun k => (hq k).choose_spec.choose) := payPack _ _
      have heq : ieval e x = ieval e y := by
        apply payload_inj
        have ex := evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) hx_pay
        have ey := evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) hy_pay
        exact ex.trans ((pay_eq.mpr (Eventually.of_forall fun k => (hq k).choose_spec.choose_spec.1)).trans ey.symm)
      have hne : x ≠ y := fun h => by
        have h1 := pay_eq.mp (hx_pay.symm.trans ((congrArg payload h).trans hy_pay))
        exact (h1.and (Eventually.of_forall fun k => (hq k).choose_spec.choose_spec.2)).exists.choose_spec.2
          (h1.and (Eventually.of_forall fun k => (hq k).choose_spec.choose_spec.2)).exists.choose_spec.1
      exact hne (hbij.1 heq)
    have hsurj_ev : ∀ᶠ k in base r2.stage, Function.Surjective (es' k) := by
      by_contra hnot
      have hbad : ∀ᶠ k in base r2.stage, ∃ y, ∀ x, es' k x ≠ y := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
          (Eventually.of_forall fun k => Classical.em (Function.Surjective (es' k)))
        exact (hor.resolve_left hnot).mono fun k hk => by
          unfold Function.Surjective at hk; push Not at hk; exact hk
      obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
      let y := pack (atStage hJ' q) (fun k => (hq k).choose)
      have hy_pay : payload y = pay q.stage (fun k => (hq k).choose) := payPack _ _
      obtain ⟨x, hx⟩ := hbij.2 y
      obtain ⟨q2, xs, hxs⟩ := exists_pay ((tok_payload x).trans (atStage hI' q))
      have ex := evalPay (atStage (atStage hJ' q) q2) (payAt (payAt (payAt hes.symm r2) q) q2) hxs.symm
      have hy' := payAt hy_pay q2
      have h1 := pay_eq.mp (ex.symm.trans ((congrArg payload hx).trans hy'))
      obtain ⟨k, hk⟩ := h1.exists
      exact (hq (q2 k)).choose_spec (xs k) hk
    exact hinj_ev.and hsurj_ev
  let w' : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r2.stage)) (fun k x => us k (es' k x))
  have hw'_pay : payload w' = pay r2.stage (fun k x => us k (es' k x)) := payPack _ _
  have hw_eq : w' = w := by
    apply arr_ext; intro i
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have h1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw'_pay q) his.symm)
    have h2 := evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) his.symm
    have h3 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) h2)
    rw [h1, ← congrFun hw i, h3]
  rw [← hw_eq, meanAt hI' hw'_pay, meanAt hJ' hus.symm]
  apply germ_eq.mpr
  filter_upwards [hbij_ev, (finiteAt hI').mp finI.out, (finiteAt hJ').mp finJ.out] with k hbk hfi hfj
  have hc : Nat.card (A (r1 (r2 k))) = Nat.card (B (r1 (r2 k))) :=
    Nat.card_congr (Equiv.ofBijective (es' k) hbk)
  rw [hc]; congr 1
  exact Equiv.tsum_eq (Equiv.ofBijective (es' k) hbk) (us k)

theorem ravg_hsum_comm {I Ω : Obj.{0}} (sm : G.Small I) [finΩ : HFinite Ω] [neΩ : Nonempty Ω]
    {f : I → Ω → G.R}
    (hf_pair : ∃ u, Approx (I := ProdObj I Ω) (fun p => f (left p) (right p)) u) :
    hsum (I := I) (fun i => ErXtrClean.ravg (f i)) =
      ErXtrClean.ravg (fun w => hsum (I := I) (fun i => f i w)) := by
  haveI : HFinite I := ⟨sm.1⟩
  obtain ⟨u, hu⟩ := hf_pair
  obtain ⟨j0, A, B, hI, hΩ⟩ := obj_pair_tok I Ω
  have hp := prodTok hI hΩ
  let l0 : Arr (ProdObj I Ω) I := pack (arrTok hp hI) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj I Ω) Ω := pack (arrTok hp hΩ) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j0 (fun k => @Prod.fst (A k) (B k)) := payPack _ _
  have hr0 : payload r0 = pay j0 (fun k => @Prod.snd (A k) (B k)) := payPack _ _
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  let u' : Arr (ProdObj I Ω) (fixed ℝ) := icomp u φ
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok hp (fixedTok ℝ j0)))
  let hI' := atStage hI r; let hΩ' := atStage hΩ r
  let u_sum : Arr Ω (fixed ℝ) := pack (arrTok hΩ' (fixedTok ℝ r.stage)) (fun k w => ∑' i, us k (i, w))
  let u_avg : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r.stage)) (fun k i => (∑' w, us k (i, w)) / Nat.card (B (r k)))
  have husum_pay : payload u_sum = pay r.stage (fun k w => ∑' i, us k (i, w)) := payPack _ _
  have huavg_pay : payload u_avg = pay r.stage (fun k i => (∑' w, us k (i, w)) / Nat.card (B (r k))) := payPack _ _
  have happrox_sum : Approx (fun w => hsum (I := I) (fun i => f i w)) u_sum := by
    intro w
    obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans hΩ')
    let uw : Arr I (fixed ℝ) := pack (arrTok (atStage hI' q) (fixedTok ℝ q.stage)) (fun k i => us (q k) (i, ws k))
    have huw_pay : payload uw = pay q.stage (fun k i => us (q k) (i, ws k)) := payPack _ _
    have huw : Approx (fun i => f i w) uw := fun i => by
      obtain ⟨q2, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hI' q))
      have h1 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt huw_pay q2) his.symm)
      let p0 : ProdObj I Ω := pack (prodTok (atStage (atStage hI' q) q2) (atStage (atStage hΩ' q) q2))
        (fun s => (is s, ws (q2 s)))
      have hp0_pay : payload p0 = pay q2.stage (fun s => (is s, ws (q2 s))) := payPack _ _
      have hl_p0 : ieval l0 p0 = i := payload_inj (
        (evalPay (atStage (atStage hI' q) q2) (payAt (payAt (payAt hl0 r) q) q2) hp0_pay).trans his)
      have hr_p0 : ieval r0 p0 = w := payload_inj (
        (evalPay (atStage (atStage hΩ' q) q2) (payAt (payAt (payAt hr0 r) q) q2) hp0_pay).trans (payAt hws.symm q2).symm)
      have hφ_p0 : ieval φ p0 = zip i w := by rw [← congrFun hφ p0, hl_p0, hr_p0]
      have h2 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt (payAt hus.symm q) q2) hp0_pay)
      have h3 : (ieval u' p0 : Hy ℝ) = ieval u (zip i w) := by
        dsimp only [u']; rw [compEval, hφ_p0]
      rw [h1, ← h2, h3]; simpa only [left_zip, right_zip] using hu (zip i w)
    dsimp only
    rw [Approx.hsum_eq sm huw]
    have hev : (ieval u_sum w : Hy ℝ) = sumInternal uw := by
      rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt husum_pay q) hws.symm), sumAt (atStage hI' q) huw_pay]
    rw [hev]
    exact res_approx (by
      by_cases hneI : Nonempty I
      · rw [sumInternal_eq_card_mul_mean uw]; exact mod_mul sm.2 huw.mean_mod
      · rw [sumInternal_empty hneI uw]; exact mod_zero G)
  have happrox_avg : Approx (fun i => ErXtrClean.ravg (f i)) u_avg := by
    intro i
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    let ui : Arr Ω (fixed ℝ) := pack (arrTok (atStage hΩ' q) (fixedTok ℝ q.stage)) (fun k w => us (q k) (is k, w))
    have hui_pay : payload ui = pay q.stage (fun k w => us (q k) (is k, w)) := payPack _ _
    have hui : Approx (f i) ui := fun w => by
      obtain ⟨q2, ws, hws⟩ := exists_pay ((tok_payload w).trans (atStage hΩ' q))
      have h1 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt hui_pay q2) hws.symm)
      let p0 : ProdObj I Ω := pack (prodTok (atStage (atStage hI' q) q2) (atStage (atStage hΩ' q) q2))
        (fun s => (is (q2 s), ws s))
      have hp0_pay : payload p0 = pay q2.stage (fun s => (is (q2 s), ws s)) := payPack _ _
      have hl_p0 : ieval l0 p0 = i := payload_inj (
        (evalPay (atStage (atStage hI' q) q2) (payAt (payAt (payAt hl0 r) q) q2) hp0_pay).trans (payAt his.symm q2).symm)
      have hr_p0 : ieval r0 p0 = w := payload_inj (
        (evalPay (atStage (atStage hΩ' q) q2) (payAt (payAt (payAt hr0 r) q) q2) hp0_pay).trans hws)
      have hφ_p0 : ieval φ p0 = zip i w := by rw [← congrFun hφ p0, hl_p0, hr_p0]
      have h2 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt (payAt hus.symm q) q2) hp0_pay)
      have h3 : (ieval u' p0 : Hy ℝ) = ieval u (zip i w) := by
        dsimp only [u']; rw [compEval, hφ_p0]
      rw [h1, ← h2, h3]; simpa only [left_zip, right_zip] using hu (zip i w)
    dsimp only
    rw [approx_ravg_eq hui]
    have hev : (ieval u_avg i : Hy ℝ) = meanInternal ui := by
      rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt huavg_pay q) his.symm), meanAt (atStage hΩ' q) hui_pay]
    rw [hev]; exact res_approx hui.mean_mod
  rw [Approx.hsum_eq sm happrox_avg, approx_ravg_eq happrox_sum]
  congr 1
  rw [sumAt hI' huavg_pay, meanAt hΩ' husum_pay]
  apply germ_eq.mpr
  filter_upwards [(finiteAt hI').mp sm.1, (finiteAt hΩ').mp finΩ.out] with k hfi hfw
  let _ := Fintype.ofFinite (A (r k))
  let _ := Fintype.ofFinite (B (r k))
  simp only [tsum_fintype, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem ravg_exists_le {I : Obj.{0}} [HFinite I] [Nonempty I] {f : I → G.R}
    (hf : ∃ u, Approx f u) {c : G.R} (hc : ErXtrClean.ravg f ≤ c) :
    ∃ i : I, f i ≤ c := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u, hu⟩ := hf
  obtain ⟨i0, _, hlo, _⟩ := meanInternal_bounds u
  have hgt : 0 < (f i0 - c).val := sub_pos.mpr (hnot i0)
  have hsub : G.Tiny ((ieval u i0 - (f i0).val) + -(meanInternal u - (ErXtrClean.ravg f).val)) :=
    tiny_add (hu i0) (tiny_neg (by rw [approx_ravg_eq hu]; exact res_approx hu.mean_mod))
  apply nontiny_mem (G.coefficient.sub_mem (f i0).property c.property) hgt.ne'
  apply tiny_of_abs_le (tiny_neg hsub)
  change |(f i0 - c).val| ≤ _
  rw [abs_of_pos hgt]
  have hle_c : (ErXtrClean.ravg f).val ≤ c.val := hc
  have hbound : (f i0 - c).val ≤ -((ieval u i0 - (f i0).val) + -(meanInternal u - (ErXtrClean.ravg f).val)) := by
    change (f i0).val - c.val ≤ _; linarith only [hlo, hle_c]
  exact hbound.trans (le_abs_self _)

end RAvgAlgebra

/-! ## 2. Pointwise Flag `tr`, `over`, and `tail` metric identities -/

section PointwiseFlags
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

def flagTr (X : Flag V) : G.R := R12EngineLift.Flag.liftCuts X.cut (fun U => U.dim)

def flagOver (X Y : Flag V) : G.R :=
  ErXtrClean.Mesh.integral (fun t => subLeak (X.cut t) (Y.cut t))

theorem flagTr_code {F : Frame V} {X : Flag V} (a : F.Code X) :
    flagTr X = hsum (I := F.index) (fun i => a.res i * F.mass i) := a.tr

theorem frame_mass_approx (F : Frame V) : ∃ u, Approx F.mass u :=
  approx_sub (legalSubVal_dim (small_testable F.small) F.legal_post)
    (legalSubVal_dim (small_testable F.small) F.legal_pre)

theorem frame_res_mul_mass_approx (F : Frame V) (c : F.index → Hy ℝ)
    (hc : IsInternal (A := F.index) (B := fixed ℝ) c) (mc : ∀ i, G.Mod (c i)) :
    ∃ u, Approx (fun i => res G (c i) * F.mass i) u := by
  obtain ⟨um, hum⟩ := frame_mass_approx F
  obtain ⟨uc, huc⟩ := hc
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨uc, rfl⟩ ⟨um, rfl⟩
  refine ⟨w, fun i => ?_⟩
  have hm : (ieval w i : Hy ℝ) = c i * ieval um i := by
    have h1 : hyMap₂ (fun p q : ℝ => p * q) (ieval uc i) (ieval um i) = ieval w i := congrFun hw i
    rw [← h1, ← congrFun huc i]; rfl
  rw [hm]
  have hmu : G.Mod (ieval um i) := by
    have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval um i - (F.mass i).val) from hum i))
      (mod_mem (F.mass i).property)
    change G.Mod (ieval um i - (F.mass i).val + (F.mass i).val) at h1; rwa [sub_add_cancel] at h1
  change G.Tiny (c i * ieval um i - (res G (c i)).val * (F.mass i).val)
  rw [show c i * ieval um i - (res G (c i)).val * (F.mass i).val =
    (c i - (res G (c i)).val) * ieval um i + (res G (c i)).val * (ieval um i - (F.mass i).val) by ring]
  exact tiny_add (tiny_mul_mod (res_approx (mc i)) hmu)
    (by rw [mul_comm]; exact tiny_mul_mod (hum i) (mod_mem (res G (c i)).property))

theorem frame_code_pair_approx {F : Frame V} {X Y : Flag V} (a : F.Code X) (b : F.Code Y) :
    ∃ u, Approx (fun i => a.res i * b.res i * F.mass i) u := by
  have hint : IsInternal (A := F.index) (B := fixed ℝ) (fun i => a.val i * b.val i) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) a.internal b.internal
  have hmod : ∀ i, G.Mod (a.val i * b.val i) := fun i => mod_mul (a.mod i) (b.mod i)
  obtain ⟨u, hu⟩ := frame_res_mul_mass_approx F (fun i => a.val i * b.val i) hint hmod
  refine ⟨u, fun i => ?_⟩
  have hr : res G (a.val i * b.val i) = a.res i * b.res i := res_mul_of_mod (a.mod i) (b.mod i)
  simpa only [hr] using hu i

private theorem res_max_of_mod {G : Scale} {a b : Hy ℝ} (ma : G.Mod a) (mb : G.Mod b) :
    res G (max a b) = max (res G a) (res G b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (res_mono ma mb h)]
  · rw [max_eq_left h, max_eq_left (res_mono mb ma h)]

theorem frame_max_sub_mass_approx {F : Frame V} {X Y : Flag V} (a : F.Code X) (b : F.Code Y) :
    ∃ u, Approx (fun i => max (a.res i - b.res i) 0 * F.mass i) u := by
  have hint_sub : IsInternal (A := F.index) (B := fixed ℝ) (fun i => a.val i - b.val i) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p - q) a.internal b.internal
  have hint : IsInternal (A := F.index) (B := fixed ℝ) (fun i => max (a.val i - b.val i) 0) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => max p q) hint_sub (internalConst F.index (B := fixed ℝ) 0)
  have hmod : ∀ i, G.Mod (max (a.val i - b.val i) 0) := fun i => by
    rcases le_total (a.val i - b.val i) 0 with h | h
    · rw [max_eq_right h]; exact mod_zero G
    · rw [max_eq_left h]; exact mod_sub (a.mod i) (b.mod i)
  obtain ⟨u, hu⟩ := frame_res_mul_mass_approx F (fun i => max (a.val i - b.val i) 0) hint hmod
  refine ⟨u, fun i => ?_⟩
  have hr : res G (max (a.val i - b.val i) 0) = max (a.res i - b.res i) 0 := by
    rw [res_max_of_mod (mod_sub (a.mod i) (b.mod i)) (mod_zero G),
      res_sub_of_mod (a.mod i) (b.mod i), res_zero G]; rfl
  simpa only [hr] using hu i

theorem flag_pair_zero (X : Flag V) : Flag.pairCuts X.cut (flagZero V).cut = 0 := by
  obtain ⟨F, a, b, _⟩ := flagFrame X (flagZero V)
  rw [a.pair (Frame.Code.zero F)]
  have hz : (fun i => a.res i * (Frame.Code.zero F).res i * F.mass i) = fun _ => 0 := by
    funext i
    have h0 : (Frame.Code.zero F).res i = 0 := res_zero G
    rw [h0, mul_zero, zero_mul]
  rw [hz]; exact hsum_zero F.small

theorem flagTr_add (X Y : Flag V) : flagTr (flagAdd X Y) = flagTr X + flagTr Y := by
  obtain ⟨F, a, b, _⟩ := flagFrame X Y
  rw [flagTr_code (a.add b), flagTr_code a, flagTr_code b]
  have h1 := hsum_add F.small (frame_res_mul_mass_approx F a.val a.internal a.mod)
    (frame_res_mul_mass_approx F b.val b.internal b.mod)
  change hsum (I := F.index) (fun i => (a.add b).res i * F.mass i) =
    hsum (I := F.index) (fun i => res G (a.val i) * F.mass i) +
    hsum (I := F.index) (fun i => res G (b.val i) * F.mass i)
  rw [← h1]
  congr 1; funext i; rw [show (a.add b).res i = res G (a.val i) + res G (b.val i) from res_add_of_mod (a.mod i) (b.mod i)]; ring

theorem flagTr_zero : flagTr (flagZero V) = 0 := by
  have h := flagTr_add (flagZero V) (flagZero V)
  rw [flagAdd_zero_left] at h; linarith

theorem flagOver_eq (X Y : Flag V) : flagOver X Y = flagTr (flagSup X Y) - flagTr Y := by
  unfold flagOver flagTr R12EngineLift.Flag.liftCuts
  obtain ⟨s, hx, hy⟩ := flag_common_grain X Y
  let b : Hy ℝ := max |grainLo s| |grainHi s|
  have hbnn : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  have mb : G.Mod b := by
    have m1 : G.Mod |grainLo s| := mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp (s.mod (grainLo_mem s)))
    have m2 : G.Mod |grainHi s| := mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp (s.mod (grainHi_mem s)))
    dsimp only [b]
    rcases le_total |grainLo s| |grainHi s| with h1 | h1
    · rw [max_eq_right h1]; exact m2
    · rw [max_eq_left h1]; exact m1
  have hsupp {Z : Flag V} (hz : Grained Z.cut s) :
      Mesh.Supported (fun t => (Z.cut t).dim - (R12EngineLift.Flag.zeroCut V t).dim) b := by
    refine ⟨mb, fun t ht => ?_⟩
    dsimp only
    by_cases h1 : t ≤ -b
    · have hlo : t ≤ grainLo s := h1.trans (by linarith [neg_abs_le (grainLo s), le_max_left |grainLo s| |grainHi s|])
      rw [hz.full (fun x hx0 => hlo.trans (grainLo_le hx0)), R12EngineLift.Flag.zeroCut,
        ite_eq_left (h1.trans (neg_nonpos.mpr hbnn)), sub_self]
    · have h2 : b < t := by by_contra hle; exact ht ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
      have hhi : grainHi s < t :=
        (by linarith [le_abs_self (grainHi s), le_max_right |grainLo s| |grainHi s|] : grainHi s ≤ b).trans_lt h2
      rw [hz.empty (fun x hx0 => (le_grainHi hx0).trans_lt hhi), R12EngineLift.Flag.zeroCut,
        ite_eq_right (not_le.mpr (hbnn.trans_lt h2)), sub_self]
  have hsup_g : Grained (flagSup X Y).cut s :=
    ⟨fun h => sup_le_sup (hx.le h) (hy.le h),
     fun h => by change X.cut _ ⊔ Y.cut _ = ⊤; rw [hx.full h, hy.full h, top_sup_eq],
     fun h => by change X.cut _ ⊔ Y.cut _ = ⊥; rw [hx.empty h, hy.empty h, bot_sup_eq]⟩
  obtain ⟨u1, hu1⟩ := mesh_represents_of_legalSubVal (ErXtrClean.legal_iff.mp (flagSup X Y).legal) legalSubVal_dim mb hbnn
  obtain ⟨u2, hu2⟩ := mesh_represents_of_legalSubVal (ErXtrClean.legal_iff.mp Y.legal) legalSubVal_dim mb hbnn
  rw [← mesh_integral_sub (hsupp hsup_g) (hsupp hy) hu1 hu2]
  congr 1; funext t
  change subLeak (X.cut t) (Y.cut t) = ((X.cut t ⊔ Y.cut t).dim - (R12EngineLift.Flag.zeroCut V t).dim) -
    ((Y.cut t).dim - (R12EngineLift.Flag.zeroCut V t).dim)
  rw [subLeak_eq]; ring

theorem flagOver_code {F : Frame V} {X Y : Flag V} (a : F.Code X) (b : F.Code Y) :
    flagOver X Y = hsum (I := F.index) (fun i => max (a.res i - b.res i) 0 * F.mass i) := by
  rw [flagOver_eq, flagTr_code (a.sup b), flagTr_code b]
  have h1 := hsum_sub F.small (frame_res_mul_mass_approx F (a.sup b).val (a.sup b).internal (a.sup b).mod)
    (frame_res_mul_mass_approx F b.val b.internal b.mod)
  change hsum (I := F.index) (fun i => res G ((a.sup b).val i) * F.mass i) -
      hsum (I := F.index) (fun i => res G (b.val i) * F.mass i) = _
  rw [← h1]
  congr 1; funext i
  rw [show res G ((a.sup b).val i) = max (a.res i) (b.res i) from res_max_of_mod (a.mod i) (b.mod i)]
  change (max (a.res i) (b.res i) * F.mass i - b.res i * F.mass i) = _
  rcases le_total (a.res i) (b.res i) with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring

theorem flagOver_nonneg (X Y : Flag V) : 0 ≤ flagOver X Y := by
  obtain ⟨F, a, b, _⟩ := flagFrame X Y
  rw [flagOver_code a b]
  exact (hsum_zero F.small).symm.trans_le
    (hsum_le F.small (approx_const F.index 0) (frame_max_sub_mass_approx a b) fun i =>
      mul_nonneg (le_max_right _ _) (F.mass_nonneg i))

theorem flagOver_comm (X Y : Flag V) : flagOver X Y - flagOver Y X = flagTr X - flagTr Y := by
  obtain ⟨F, a, b, _⟩ := flagFrame X Y
  rw [flagOver_code a b, flagOver_code b a, flagTr_code a, flagTr_code b,
    ← hsum_sub F.small (frame_max_sub_mass_approx a b) (frame_max_sub_mass_approx b a)]
  have h1 := hsum_sub F.small (frame_res_mul_mass_approx F a.val a.internal a.mod)
    (frame_res_mul_mass_approx F b.val b.internal b.mod)
  change _ = hsum (I := F.index) (fun i => res G (a.val i) * F.mass i) -
    hsum (I := F.index) (fun i => res G (b.val i) * F.mass i)
  rw [← h1]
  congr 1; funext i
  change max (a.res i - b.res i) 0 * F.mass i - max (b.res i - a.res i) 0 * F.mass i =
    a.res i * F.mass i - b.res i * F.mass i
  rcases le_total (a.res i) (b.res i) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring

theorem flag_abs_tail_sub (X Y Z W : Flag V) (a : G.R) :
    |X.tail Y a - Z.tail W a| ≤ X.d Z + Y.d W :=
  FrameMetric.flag_abs_tail_sub X Y Z W a

end PointwiseFlags

/-! ## 2b. `W1.Much`, `W1.Grow`, `W1.AlmostEq`, `W1.AlmostLE`, `HPerm`, and Internal Maximum -/

section ScaleHelpers
variable {G : Scale}

theorem much_of_le {p : Hy ℝ} {x y : G.R} (hx : 0 ≤ x) (hle : x ≤ y) (hy : W1.Much p y.val 1) :
    W1.Much p x.val 1 :=
  much_of_abs_le hy (by
    rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ x.val from hx),
      abs_of_nonneg (show (0 : Hy ℝ) ≤ y.val from hx.trans hle)]
    exact hle)

theorem grow_of_le {p : Hy ℝ} {x y : G.R} (hx : 0 ≤ x) (hle : x ≤ y) (hy : W1.Grow p y.val 1) :
    W1.Grow p x.val 1 :=
  grow_of_abs_le hy (by
    rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ x.val from hx),
      abs_of_nonneg (show (0 : Hy ℝ) ≤ y.val from hx.trans hle)]
    exact hle)

theorem grow_nat (p : Hy ℝ) (n : ℕ) : W1.Grow p (n : Hy ℝ) 1 := by
  induction n with
  | zero => simpa using grow_zero p
  | succ k ih =>
    push_cast
    exact grow_add ih (grow_one p)

theorem much_mul_nat {p : Hy ℝ} (n : ℕ) {x : Hy ℝ} (hx : W1.Much p x 1) :
    W1.Much p ((n : Hy ℝ) * x) 1 := by
  rw [mul_comm]; exact much_of_le_mul hx (grow_nat p n)

theorem grow_mul_nat {p : Hy ℝ} (n : ℕ) {x : Hy ℝ} (hx : W1.Grow p x 1) :
    W1.Grow p ((n : Hy ℝ) * x) 1 :=
  grow_mul (grow_nat p n) hx

theorem much_of_grow {p q x : Hy ℝ} (hp : W1.Grow p q 1) (hx : W1.Much p x 1) :
    W1.Much q x 1 := much_change hp hx

theorem grow_of_much {p x : Hy ℝ} (hx : W1.Much p x 1) : W1.Grow p x 1 := by
  by_contra hnot
  apply hx
  refine ⟨0, ?_⟩
  rw [pow_zero, one_mul, abs_one]
  by_contra hlt
  exact hnot ⟨0, by rw [pow_zero, abs_one, mul_one]; exact le_of_not_ge hlt⟩

private theorem coe_sq_le {G : Scale} {x y : G.R} (h : x ^ 2 ≤ y) : x.val * x.val ≤ y.val := by
  rw [pow_two] at h
  exact h

theorem grow_of_sq_le {p : Hy ℝ} {x y : G.R} (hsq : x ^ 2 ≤ y) (hy : W1.Grow p y.val 1) :
    W1.Grow p x.val 1 := by
  obtain ⟨n, hn⟩ := hy
  rw [abs_one, mul_one] at hn
  have h1 : (1 : Hy ℝ) ≤ max 2 |p| := le_trans (by norm_num) (le_max_left _ _)
  have hsq' : x.val * x.val ≤ y.val := coe_sq_le hsq
  refine ⟨n, ?_⟩
  rw [abs_one, mul_one]
  rcases le_total |x.val| 1 with hx1 | hx1
  · exact hx1.trans (one_le_pow₀ h1)
  · have h2 : |x.val| ≤ |x.val| * |x.val| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1 (abs_nonneg x.val)
    have h3 : |x.val| * |x.val| ≤ |y.val| := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg x.val)]
      exact hsq'.trans (le_abs_self _)
    exact h2.trans (h3.trans hn)

theorem much_of_sq_le {p : Hy ℝ} {x y : G.R} (hsq : x ^ 2 ≤ y) (hy : W1.Much p y.val 1) :
    W1.Much p x.val 1 := by
  have hsq' : x.val * x.val ≤ y.val := coe_sq_le hsq
  intro ⟨n, hn⟩
  rw [abs_one] at hn
  apply hy
  refine ⟨2 * n, ?_⟩
  rw [abs_one, pow_mul]
  have hnn : (0 : Hy ℝ) ≤ max 2 |p| ^ n * |x.val| :=
    mul_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) n) (abs_nonneg _)
  have h1 : (1 : Hy ℝ) ≤ (max 2 |p| ^ n * |x.val|) * (max 2 |p| ^ n * |x.val|) := by
    simpa only [mul_one] using mul_le_mul hn hn (by norm_num : (0 : Hy ℝ) ≤ 1) hnn
  have h2 : (max 2 |p| ^ n * |x.val|) * (max 2 |p| ^ n * |x.val|) =
      (max 2 |p| ^ 2) ^ n * (x.val * x.val) := by
    have ha : |x.val| * |x.val| = x.val * x.val := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg x.val)]
    have hp : (max 2 |p| ^ n) * (max 2 |p| ^ n) = (max 2 |p| ^ 2) ^ n := by
      rw [← pow_add, ← two_mul, pow_mul]
    calc
      (max 2 |p| ^ n * |x.val|) * (max 2 |p| ^ n * |x.val|)
          = (max 2 |p| ^ n * max 2 |p| ^ n) * (|x.val| * |x.val|) := by ring
      _ = (max 2 |p| ^ 2) ^ n * (x.val * x.val) := by rw [hp, ha]
  have h3 : x.val * x.val ≤ |y.val| := hsq'.trans (le_abs_self _)
  calc
    (1 : Hy ℝ) ≤ (max 2 |p| ^ 2) ^ n * (x.val * x.val) := h2 ▸ h1
    _ ≤ (max 2 |p| ^ 2) ^ n * |y.val| :=
      mul_le_mul_of_nonneg_left h3 (pow_nonneg (sq_nonneg _) n)

theorem much_mul_grow {p x y : Hy ℝ} (hx : W1.Much p x 1) (hy : W1.Grow p y 1) :
    W1.Much p (x * y) 1 := much_of_le_mul hx hy

theorem almostEq_of_le_le {p x y : Hy ℝ} (h1 : W1.AlmostLE p x y) (h2 : W1.AlmostLE p y x) :
    W1.AlmostEq p x y := by
  change W1.Much p (x - y) 1
  change W1.Much p (max (x - y) 0) 1 at h1
  change W1.Much p (max (y - x) 0) 1 at h2
  rcases le_total x y with h | h
  · have hmax : max (y - x) 0 = y - x := max_eq_left (sub_nonneg.mpr h)
    rw [hmax] at h2
    exact much_of_abs_le h2 (by rw [abs_sub_comm])
  · have hmax : max (x - y) 0 = x - y := max_eq_left (sub_nonneg.mpr h)
    rwa [hmax] at h1

theorem almostLE_of_almostEq {p x y : Hy ℝ} (h : W1.AlmostEq p x y) : W1.AlmostLE p x y := by
  change W1.Much p (max (x - y) 0) 1
  apply much_of_abs_le h
  rcases le_total (x - y) 0 with h0 | h0
  · rw [max_eq_right h0, abs_zero]; exact abs_nonneg _
  · rw [max_eq_left h0]

theorem much_of_le_add {p : Hy ℝ} {x a b : Hy ℝ} (hx : 0 ≤ x) (heq : x = a + b)
    (ha : W1.AlmostLE p a 0) (hb : W1.Much p b 1) : W1.Much p x 1 := by
  have ha' : W1.Much p (max a 0) 1 := by
    change W1.Much p (max (a - 0) 0) 1 at ha; rwa [sub_zero] at ha
  have hle : |x| ≤ abs (max a 0 + |b|) := by
    rw [abs_of_nonneg hx, abs_of_nonneg (add_nonneg (le_max_right _ _) (abs_nonneg _)), heq]
    exact add_le_add (le_max_left _ _) (le_abs_self _)
  exact much_of_abs_le (much_add ha' (much_of_abs_le hb (by rw [abs_abs]))) hle

theorem almostEq_of_eq_add {p : Hy ℝ} {a b c d : G.R}
    (hv : a + b = c + d) (ha : W1.AlmostEq p a.val 0) (hb : W1.AlmostEq p b.val 1) :
    W1.AlmostEq p (c + d).val 1 := by
  change W1.Much p ((c + d).val - 1) 1
  change W1.Much p (a.val - 0) 1 at ha
  change W1.Much p (b.val - 1) 1 at hb
  have heq : (c + d).val - 1 = (a.val - 0) + (b.val - 1) := by
    have hv' : a.val + b.val = c.val + d.val := congrArg Subtype.val hv
    change c.val + d.val - 1 = _
    linarith
  rw [heq]; exact much_add ha hb

theorem almostEq_sub_zero {p : Hy ℝ} {a b c d : G.R}
    (hv : a + b = c) (ha : W1.AlmostEq p a.val 0) (hb : W1.AlmostEq p b.val d.val) :
    W1.AlmostEq p c.val d.val := by
  change W1.Much p (c.val - d.val) 1
  change W1.Much p (a.val - 0) 1 at ha
  change W1.Much p (b.val - d.val) 1 at hb
  have heq : c.val - d.val = (a.val - 0) + (b.val - d.val) := by
    have hv' : a.val + b.val = c.val := congrArg Subtype.val hv
    linarith
  rw [heq]; exact much_add ha hb

theorem almostLE_of_almostEq_add {p : Hy ℝ} {a b c d : G.R}
    (hv : a + b = c) (ha : W1.AlmostEq p a.val 0) (hc : W1.AlmostEq p c.val d.val) :
    W1.AlmostLE p d.val b.val := by
  apply almostLE_of_almostEq
  change W1.Much p (d.val - b.val) 1
  change W1.Much p (a.val - 0) 1 at ha
  change W1.Much p (c.val - d.val) 1 at hc
  have heq : d.val - b.val = -(c.val - d.val) + (a.val - 0) := by
    have hv' : a.val + b.val = c.val := congrArg Subtype.val hv
    linarith
  rw [heq]; exact much_add (much_neg hc) ha

theorem much_of_tail_diff {p : Hy ℝ} {x y d : G.R} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hsq : (x - y) ^ 2 ≤ (2 * (x + y)) * d) (my : W1.Grow p y.val 1) (md : W1.Much p d.val 1) :
    W1.AlmostEq p x.val y.val := by
  have hsub : (x - y).val = x.val - y.val := rfl
  have hadd : (x + y).val = x.val + y.val := rfl
  have hsq' : (x.val - y.val) * (x.val - y.val) ≤ 2 * (x.val + y.val) * d.val := by
    have h1 := coe_sq_le hsq
    rw [hsub] at h1
    have hr : ((2 * (x + y)) * d).val = 2 * (x.val + y.val) * d.val := rfl
    rwa [hr] at h1
  have hgx : W1.Grow p x.val 1 := by
    have hle : x.val ≤ 2 * y.val + 6 * d.val := by
      have hy' : (0 : Hy ℝ) ≤ y.val := hy
      have hd' : (0 : Hy ℝ) ≤ d.val := hd
      by_contra hlt
      have hgt : 2 * y.val + 6 * d.val < x.val := lt_of_not_ge hlt
      have hpos : 0 < x.val - y.val := by linarith
      have h1 : 6 * d.val < x.val - y.val := by linarith
      have h2 : 2 * (x.val + y.val) ≤ 6 * (x.val - y.val) := by linarith
      have h3 : 2 * (x.val + y.val) * d.val ≤ 6 * (x.val - y.val) * d.val :=
        mul_le_mul_of_nonneg_right h2 hd'
      have h4 : 6 * (x.val - y.val) * d.val = (x.val - y.val) * (6 * d.val) := by
        rw [mul_comm (6 : Hy ℝ) (x.val - y.val), mul_assoc]
      have h5 : (x.val - y.val) * (6 * d.val) < (x.val - y.val) * (x.val - y.val) :=
        mul_lt_mul_of_pos_left h1 hpos
      linarith
    exact grow_of_abs_le
      (grow_add (grow_mul_nat 2 my) (grow_mul_nat 6 (grow_of_much md)))
      (by
        have hy' : (0 : Hy ℝ) ≤ y.val := hy
        have hd' : (0 : Hy ℝ) ≤ d.val := hd
        have hx' : (0 : Hy ℝ) ≤ x.val := hx
        rw [abs_of_nonneg hx', abs_of_nonneg (by push_cast; linarith)]
        push_cast; exact hle)
  have hgr : W1.Grow p (2 * (x + y)).val 1 := by
    have h1 := grow_mul_nat 2 (grow_add hgx my)
    have heq : ((2 : ℕ) : Hy ℝ) * (x.val + y.val) = (2 * (x + y)).val := by
      have hr : (2 * (x + y)).val = (2 : Hy ℝ) * (x.val + y.val) := rfl
      rw [hr]; norm_num
    exact heq ▸ h1
  have hrhs : W1.Much p ((2 * (x + y)) * d).val 1 := by
    have hr : ((2 * (x + y)) * d).val = (2 * (x + y)).val * d.val := rfl
    rw [hr, mul_comm]; exact much_mul_grow md hgr
  have hres := much_of_sq_le hsq hrhs
  rw [hsub] at hres
  exact hres

/-- Internal maximum attainment on any hyperfinite nonempty object. -/
theorem internal_max_attained {I : Obj.{0}} [fin : HFinite I] [ne : Nonempty I]
    (u : Arr I (fixed ℝ)) : ∃ i0 : I, ∀ i : I, ieval u i ≤ ieval u i0 := by
  obtain ⟨j, A, hI⟩ := obj_single_tok I
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok hI (fixedTok ℝ j)))
  have hI' := atStage hI r
  obtain ⟨x0⟩ := ne
  obtain ⟨q0, xs0, _⟩ := exists_pay ((tok_payload x0).trans hI')
  have hI0 := atStage hI' q0
  have hfin_ev : ∀ᶠ k in base q0.stage, Finite (A (r (q0 k))) := (finiteAt hI0).mp fin.out
  obtain ⟨q, _, hq⟩ := reindex_of_eventually hfin_ev
  let pick : ∀ k, A (r (q0 (q k))) := fun k => by
    haveI : Finite (A (r (q0 (q k)))) := hq k
    letI : Fintype (A (r (q0 (q k)))) := Fintype.ofFinite (A (r (q0 (q k))))
    have hne_s : (Finset.univ : Finset (A (r (q0 (q k))))).Nonempty := ⟨xs0 (q k), Finset.mem_univ _⟩
    exact (Finset.exists_max_image Finset.univ (us (q0 (q k))) hne_s).choose
  have hpick : ∀ k (a : A (r (q0 (q k)))), us (q0 (q k)) a ≤ us (q0 (q k)) (pick k) := fun k a => by
    haveI : Finite (A (r (q0 (q k)))) := hq k
    let _ : Fintype (A (r (q0 (q k)))) := Fintype.ofFinite (A (r (q0 (q k))))
    have hne_s : (Finset.univ : Finset (A (r (q0 (q k))))).Nonempty := ⟨xs0 (q k), Finset.mem_univ _⟩
    exact (Finset.exists_max_image Finset.univ (us (q0 (q k))) hne_s).choose_spec.2 a (Finset.mem_univ a)
  let i0 : I := pack (atStage hI0 q) pick
  have hi0_pay : payload i0 = pay q.stage pick := payPack _ _
  refine ⟨i0, fun i => ?_⟩
  obtain ⟨t, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hI0 q))
  have hv1 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt (payAt (payAt hus.symm q0) q) t) his.symm)
  have hv2 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt (payAt (payAt hus.symm q0) q) t) (payAt hi0_pay t))
  rw [hv1, hv2]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => hpick (t k) (is k))

/-- Internal array representation and bijectivity of `hpermApply g`. -/
def hpermArr {A : Obj.{0}} (g : HPerm A) : Arr A A := by
  let st := obj_single_tok A
  let j := st.choose
  let α := st.choose_spec.choose
  have hA : A.token = GermKit.g j α := st.choose_spec.choose_spec
  have hG : (HPerm A).token = GermKit.g j (fun k => Equiv (α k) (α k)) := by
    change (obj₂ Equiv A A).token = _
    rw [obj₂, Obj.token_ofToken, hA]; rfl
  let pg := exists_pay ((tok_payload g).trans hG)
  exact pack (arrTok (atStage hA pg.choose) (atStage hA pg.choose))
    (fun k a => pg.choose_spec.choose k a)

theorem hpermArr_eval {A : Obj.{0}} (g : HPerm A) (x : A) :
    ieval (hpermArr g) x = hpermApply g x := by
  apply payload_inj
  unfold hpermArr hpermApply
  set st := obj_single_tok A
  set j := st.choose
  set α := st.choose_spec.choose
  have hA : A.token = GermKit.g j α := st.choose_spec.choose_spec
  have hG : (HPerm A).token = GermKit.g j (fun k => Equiv (α k) (α k)) := by
    change (obj₂ Equiv A A).token = _
    rw [obj₂, Obj.token_ofToken, hA]; rfl
  set pg := exists_pay ((tok_payload g).trans hG)
  set px := exists_pay ((tok_payload x).trans (atStage hA pg.choose))
  have hpa_pay : payload (pack (arrTok (atStage hA pg.choose) (atStage hA pg.choose))
      (fun k a => pg.choose_spec.choose k a)) = pay pg.choose.stage (fun k a => pg.choose_spec.choose k a) := payPack _ _
  have h1 := evalPay (atStage (atStage hA pg.choose) px.choose) (payAt hpa_pay px.choose) px.choose_spec.choose_spec.symm
  have hd : GermKit.tok (pay px.choose.stage (fun k => pg.choose_spec.choose (px.choose k) (px.choose_spec.choose k))) = A.token :=
    (tok_pay px.choose.stage _).trans (by
      change GermKit.g px.choose.stage (fun k => α (pg.choose (px.choose k))) = A.token
      rw [g_reidx px.choose (fun k => α (pg.choose k)), g_reidx pg.choose α, hA])
  have h2 := payload_fromPayload A (pay px.choose.stage (fun k => pg.choose_spec.choose (px.choose k) (px.choose_spec.choose k))) hd
  exact h1.trans h2.symm

theorem hpermArr_internal {A : Obj.{0}} (g : HPerm A) :
    IsInternal (A := A) (B := A) (fun x => hpermApply g x) :=
  ⟨hpermArr g, funext fun x => (hpermArr_eval g x).symm⟩

theorem hpermApply_bijective {A : Obj.{0}} (g : HPerm A) :
    Function.Bijective (hpermApply g) := by
  let st := obj_single_tok A
  let j := st.choose
  let α := st.choose_spec.choose
  have hA : A.token = GermKit.g j α := st.choose_spec.choose_spec
  have hG : (HPerm A).token = GermKit.g j (fun k => Equiv (α k) (α k)) := by
    change (obj₂ Equiv A A).token = _
    rw [obj₂, Obj.token_ofToken, hA]; rfl
  let pg := exists_pay ((tok_payload g).trans hG)
  let hA' := atStage hA pg.choose
  let invArr : Arr A A := pack (arrTok hA' hA') (fun k a => (pg.choose_spec.choose k).symm a)
  have hinv_pay : payload invArr = pay pg.choose.stage (fun k a => (pg.choose_spec.choose k).symm a) := payPack _ _
  have hfwd_pay : payload (pack (arrTok hA' hA') (fun k a => pg.choose_spec.choose k a)) =
      pay pg.choose.stage (fun k a => pg.choose_spec.choose k a) := payPack _ _
  have hleft : ∀ x, ieval invArr (hpermApply g x) = x := fun x => by
    rw [← hpermArr_eval g x]
    apply payload_inj
    obtain ⟨rx, xs, hxs⟩ := exists_pay ((tok_payload x).trans hA')
    have h1 := evalPay (atStage hA' rx) (payAt hfwd_pay rx) hxs.symm
    have h2 := evalPay (atStage hA' rx) (payAt hinv_pay rx) h1
    refine h2.trans ((pay_eq.mpr (Eventually.of_forall fun k => (pg.choose_spec.choose (rx k)).symm_apply_apply (xs k))).trans hxs)
  have hright : ∀ y, hpermApply g (ieval invArr y) = y := fun y => by
    rw [← hpermArr_eval g (ieval invArr y)]
    apply payload_inj
    obtain ⟨ry, ys, hys⟩ := exists_pay ((tok_payload y).trans hA')
    have h1 := evalPay (atStage hA' ry) (payAt hinv_pay ry) hys.symm
    have h2 := evalPay (atStage hA' ry) (payAt hfwd_pay ry) h1
    refine h2.trans ((pay_eq.mpr (Eventually.of_forall fun k => (pg.choose_spec.choose (ry k)).apply_symm_apply (ys k))).trans hys)
  exact ⟨fun x y h => by rw [← hleft x, ← hleft y, h], fun y => ⟨ieval invArr y, hright y⟩⟩

end ScaleHelpers

/-! ## 3. `Lab`, `room`, `Cut`, `Wall`, `Ports`, `Curve`, `Ray`, and Metric -/

structure Lab {G : Scale} {κ : Sig G} (C : HXSysGlobal G κ) where
  Ω : Obj.{0}
  [fin : HFinite Ω]
  [test : Testable Ω]
  [ne : Nonempty Ω]
  V : Ω → C.Obj
  legal_wire : ∀ (Q : Probe) (u : Arr Q.obj Ω), Plot (I := Q) (fun q => (V (ieval u q)).wire)
  legal_num : LegalFam (fun w => (V w).num)
  legal_den : LegalFam (fun w => (V w).den)
  pos : 0 < ErXtrClean.ravg (fun w => (V w).dim)

instance {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} (E : Lab C) : HFinite E.Ω := E.fin
instance {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} (E : Lab C) : Testable E.Ω := E.test
instance {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} (E : Lab C) : Nonempty E.Ω := E.ne

namespace Lab
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] (E : Lab C)

theorem dim_approx : ∃ u, Approx (fun w => (E.V w).dim) u := by
  have hw : Plot (I := ⟨E.Ω, E.test⟩) (fun w => (E.V w).wire) := by
    have heq : (fun q => (E.V (ieval (iid E.Ω) q)).wire) = (fun w => (E.V w).wire) :=
      funext fun q => by rw [idEval]
    exact heq ▸ E.legal_wire ⟨E.Ω, E.test⟩ (iid E.Ω)
  have hn : C.zoneSpace.plot (I := ⟨E.Ω, E.test⟩) (fun w => Law.code (E.V w).num) := by
    have heq : (fun q => Law.code (E.V (ieval (iid E.Ω) q)).num) = (fun w => Law.code (E.V w).num) :=
      funext fun q => by rw [idEval]
    exact heq ▸ E.legal_num ⟨E.Ω, E.test⟩ (iid E.Ω)
  have hd : C.zoneSpace.plot (I := ⟨E.Ω, E.test⟩) (fun w => Law.code (E.V w).den) := by
    have heq : (fun q => Law.code (E.V (ieval (iid E.Ω) q)).den) = (fun w => Law.code (E.V w).den) :=
      funext fun q => by rw [idEval]
    exact heq ▸ E.legal_den ⟨E.Ω, E.test⟩ (iid E.Ω)
  obtain ⟨u1, hu1⟩ := C.legal_length (P := ⟨E.Ω, E.test⟩) (fun w => (E.V w).wire) (fun w => (E.V w).num) hw hn
  obtain ⟨u2, hu2⟩ := C.legal_length (P := ⟨E.Ω, E.test⟩) (fun w => (E.V w).wire) (fun w => (E.V w).den) hw hd
  exact approx_sub ⟨u1, hu1⟩ ⟨u2, hu2⟩

theorem legalFam_inf_var {I : Obj.{0}} {f : I → E.Ω} (hf : IsInternal (A := I) f)
    {U W : ∀ i, (E.V (f i)).Sub}
    (hU : LegalFam (fun i => (U i).zone)) (hW : LegalFam (fun i => (W i).zone)) :
    LegalFam (fun i => (U i ⊓ W i).zone) := by
  intro Q r
  obtain ⟨v, hv⟩ := internalComp hf ⟨r, rfl⟩
  have hw := E.legal_wire Q v
  have hwire : Plot (I := Q) (fun q => (E.V (f (ieval r q))).wire) := by
    have heq : (fun q => (E.V (ieval v q)).wire) = (fun q => (E.V (f (ieval r q))).wire) :=
      funext fun q => by rw [← congrFun hv q]
    exact heq ▸ hw
  have hprod := EnginePlot.Coherent.legal_prod hwire hwire
  have hfst := EnginePlot.Coherent.legal_fst hwire hwire
  have hsnd := EnginePlot.Coherent.legal_snd hwire hwire
  have hsub : Plot (I := Q) (fun q => Knobs.sub (E.V (f (ieval r q))).wire) :=
    EnginePlot.Coherent.legal_hsub hprod hwire hfst hsnd
  have hp := C.legal_prodZone (fun q => (E.V (f (ieval r q))).wire) (fun q => (E.V (f (ieval r q))).wire)
    _ _ hwire hwire (hU Q r) (hW Q r)
  have hc := C.legal_cutZone _ _ _ _ hprod hwire hp hsub
  exact C.legal_imageZone _ _ _ _ hprod hwire hc hfst

theorem legalFam_sup_var {I : Obj.{0}} {f : I → E.Ω} (hf : IsInternal (A := I) f)
    {U W : ∀ i, (E.V (f i)).Sub}
    (hU : LegalFam (fun i => (U i).zone)) (hW : LegalFam (fun i => (W i).zone)) :
    LegalFam (fun i => (U i ⊔ W i).zone) := by
  intro Q r
  obtain ⟨v, hv⟩ := internalComp hf ⟨r, rfl⟩
  have hw := E.legal_wire Q v
  have hwire : Plot (I := Q) (fun q => (E.V (f (ieval r q))).wire) := by
    have heq : (fun q => (E.V (ieval v q)).wire) = (fun q => (E.V (f (ieval r q))).wire) :=
      funext fun q => by rw [← congrFun hv q]
    exact heq ▸ hw
  have hprod := EnginePlot.Coherent.legal_prod hwire hwire
  have hfst := EnginePlot.Coherent.legal_fst hwire hwire
  have hsnd := EnginePlot.Coherent.legal_snd hwire hwire
  have hadd : Plot (I := Q) (fun q => Knobs.add (E.V (f (ieval r q))).wire) :=
    EnginePlot.Coherent.legal_hadd hprod hwire hfst hsnd
  have hp := C.legal_prodZone (fun q => (E.V (f (ieval r q))).wire) (fun q => (E.V (f (ieval r q))).wire)
    _ _ hwire hwire (hU Q r) (hW Q r)
  exact C.legal_imageZone _ _ _ _ hprod hwire hp hadd

def mass : G.R := ErXtrClean.ravg (fun w => (E.V w).dim)

theorem mass_pos : 0 < E.mass := E.pos

def mean (f : E.Ω → G.R) : G.R := ErXtrClean.ravg f / E.mass

theorem mean_add {f g : E.Ω → G.R} (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    E.mean (fun w => f w + g w) = E.mean f + E.mean g := by
  unfold mean; rw [ravg_add hf hg, add_div]

theorem mean_sub {f g : E.Ω → G.R} (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    E.mean (fun w => f w - g w) = E.mean f - E.mean g := by
  unfold mean; rw [ravg_sub hf hg, sub_div]

theorem mean_mul (c : G.R) {f : E.Ω → G.R} (hf : ∃ u, Approx f u) :
    E.mean (fun w => c * f w) = c * E.mean f := by
  unfold mean; rw [ravg_mul c hf, mul_div_assoc]

theorem mean_mono {f g : E.Ω → G.R} (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v)
    (h : ∀ w, f w ≤ g w) : E.mean f ≤ E.mean g :=
  div_le_div_of_nonneg_right (ravg_mono hf hg h) E.mass_pos.le

theorem mean_const_dim (a : G.R) : E.mean (fun w => a * (E.V w).dim) = a := by
  unfold mean
  rw [ravg_mul a (E.dim_approx), show ErXtrClean.ravg (fun w => (E.V w).dim) = E.mass from rfl,
    mul_div_cancel_right₀ a E.mass_pos.ne']

theorem mean_dim : E.mean (fun w => (E.V w).dim) = 1 := by
  simpa only [one_mul] using E.mean_const_dim 1

theorem mean_zero : E.mean (fun _ => (0 : G.R)) = 0 := by
  unfold mean; rw [ravg_const, zero_div]

/-- Constant-object `Lab` over a sample space `Ω`. -/
def room (Ω : Obj.{0}) [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    (pos : 0 < V.dim) : Lab C where
  Ω := Ω
  V _ := V
  legal_wire Q _ := κ.allWire.legal_all V.wire Q
  legal_num Q _ := (C.zoneAll V.wire).legal_all V.num Q
  legal_den Q _ := (C.zoneAll V.wire).legal_all V.den Q
  pos := by rwa [ravg_const]

theorem room_mass {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    (pos : 0 < V.dim) : (room Ω pos).mass = V.dim := ravg_const Ω V.dim

theorem room_perm {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    (pos : 0 < V.dim) (g : HPerm Ω) {f : Ω → G.R} (hf : ∃ u, Approx f u) :
    (room Ω pos).mean (fun w => f (hpermApply g w)) = (room Ω pos).mean f := by
  unfold mean
  have hbij : Function.Bijective (ieval (hpermArr g)) := by
    have heq : ieval (hpermArr g) = hpermApply g := funext (hpermArr_eval g)
    rw [heq]; exact hpermApply_bijective g
  have hfeq : (fun w : Ω => f (hpermApply g w)) = (fun w : Ω => f (ieval (hpermArr g) w)) :=
    funext fun w => by rw [hpermArr_eval g w]
  change ErXtrClean.ravg (fun w : Ω => f (hpermApply g w)) / _ = ErXtrClean.ravg f / _
  rw [hfeq]
  exact congrArg (· / _) (ravg_reindex (hpermArr g) hbij hf)

/-- Ensemble cut: a legal family of subspaces `w ↦ (E.V w).Sub`. -/
structure Cut (E : Lab C) where
  val : ∀ w, (E.V w).Sub
  legal : LegalFam (fun w => (val w).zone)

theorem cut_dim_approx (a : E.Cut) : ∃ u, Approx (fun w => (a.val w).dim) u := by
  have hw : Plot (I := ⟨E.Ω, E.test⟩) (fun w => (E.V w).wire) := by
    have heq : (fun q => (E.V (ieval (iid E.Ω) q)).wire) = (fun w => (E.V w).wire) :=
      funext fun q => by rw [idEval]
    exact heq ▸ E.legal_wire ⟨E.Ω, E.test⟩ (iid E.Ω)
  have ha : C.zoneSpace.plot (I := ⟨E.Ω, E.test⟩) (fun w => Law.code (a.val w).zone) := by
    have heq : (fun q => Law.code (a.val (ieval (iid E.Ω) q)).zone) = (fun w => Law.code (a.val w).zone) :=
      funext fun q => by rw [idEval]
    exact heq ▸ a.legal ⟨E.Ω, E.test⟩ (iid E.Ω)
  have hd : C.zoneSpace.plot (I := ⟨E.Ω, E.test⟩) (fun w => Law.code (E.V w).den) := by
    have heq : (fun q => Law.code (E.V (ieval (iid E.Ω) q)).den) = (fun w => Law.code (E.V w).den) :=
      funext fun q => by rw [idEval]
    exact heq ▸ E.legal_den ⟨E.Ω, E.test⟩ (iid E.Ω)
  obtain ⟨u1, hu1⟩ := C.legal_length (P := ⟨E.Ω, E.test⟩) (fun w => (E.V w).wire) (fun w => (a.val w).zone) hw ha
  obtain ⟨u2, hu2⟩ := C.legal_length (P := ⟨E.Ω, E.test⟩) (fun w => (E.V w).wire) (fun w => (E.V w).den) hw hd
  exact approx_sub ⟨u1, hu1⟩ ⟨u2, hu2⟩

theorem cut_leak_approx (a b : E.Cut) : ∃ u, Approx (fun w => subLeak (a.val w) (b.val w)) u := by
  have hinf : LegalFam (fun w => (a.val w ⊓ b.val w).zone) :=
    E.legalFam_inf_var (I := E.Ω) (f := fun w => w) ⟨iid E.Ω, funext fun x => (idEval E.Ω x).symm⟩ a.legal b.legal
  exact approx_sub (E.cut_dim_approx a) (E.cut_dim_approx ⟨fun w => a.val w ⊓ b.val w, hinf⟩)

theorem Cut.ext {x y : E.Cut} (h : ∀ w, x.val w = y.val w) : x = y := by
  cases x; cases y; congr; exact funext h

namespace Cut
variable {E}

instance : CoeFun E.Cut (fun _ => ∀ w, (E.V w).Sub) := ⟨val⟩

theorem val_injective : Function.Injective (val (E := E)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : Min E.Cut := ⟨fun x y => ⟨fun w => x w ⊓ y w,
  E.legalFam_inf_var (I := E.Ω) (f := fun w => w) ⟨iid E.Ω, funext fun x => (idEval E.Ω x).symm⟩ x.legal y.legal⟩⟩
instance : Max E.Cut := ⟨fun x y => ⟨fun w => x w ⊔ y w,
  E.legalFam_sup_var (I := E.Ω) (f := fun w => w) ⟨iid E.Ω, funext fun x => (idEval E.Ω x).symm⟩ x.legal y.legal⟩⟩
instance : LE E.Cut := ⟨fun x y => ∀ w, x w ≤ y w⟩
instance : LT E.Cut := ⟨fun x y => x ≤ y ∧ ¬ y ≤ x⟩

instance : Lattice E.Cut := val_injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder E.Cut where
  bot := ⟨fun w => ⊥, E.legal_den⟩
  top := ⟨fun w => ⊤, E.legal_num⟩
  bot_le _ _ := bot_le
  le_top _ _ := le_top

instance : IsModularLattice E.Cut where
  sup_inf_le_assoc_of_le {x} y {z} h w := by
    apply sub_le_iff_top.mpr; intro a ha
    obtain ⟨hsup, hz⟩ := Sub.mem_inf.mp ha
    obtain ⟨u, hu, v, hv, rfl⟩ := sub_mem_sup.mp hsup
    have huz : (z w).contains u := h w hu
    have hvz : (z w).contains v := by
      obtain ⟨pu, hpu, rfl⟩ := huz; obtain ⟨px, hpx, hxe⟩ := hz
      obtain ⟨pv, hpv, rfl⟩ := view_exists v
      have hdiff : pu + pv - px ∈ C.repr ⊤ (E.V w).den := view_eq_iff.mp hxe
      have hpv_eq : pv = (px - pu) + (pu + pv - px) := by abel
      exact ⟨pv, hpv_eq ▸ (C.repr ⊤ (z w).zone).add_mem
        ((C.repr ⊤ (z w).zone).sub_mem hpx hpu) ((z w).lo ⊤ hdiff), rfl⟩
    exact sub_mem_sup.mpr ⟨u, hu, v, Sub.mem_inf.mpr ⟨hv, hvz⟩, rfl⟩

@[simp] theorem sup_val (x y : E.Cut) (w) : (x ⊔ y) w = x w ⊔ y w := rfl
@[simp] theorem inf_val (x y : E.Cut) (w) : (x ⊓ y) w = x w ⊓ y w := rfl
@[simp] theorem bot_val (w) : (⊥ : E.Cut) w = ⊥ := rfl
@[simp] theorem top_val (w) : (⊤ : E.Cut) w = ⊤ := rfl

def dim (x : E.Cut) : G.R := E.mean (fun w => (x w).dim)

def leak (x y : E.Cut) : G.R := E.mean (fun w => subLeak (x w) (y w))

def gap (x y : E.Cut) : G.R := x.leak y + y.leak x

@[simp] theorem dim_top : (⊤ : E.Cut).dim = 1 := E.mean_dim

@[simp] theorem dim_bot : (⊥ : E.Cut).dim = 0 := by
  unfold dim
  have h : (fun w => ((⊥ : E.Cut) w).dim) = fun _ => 0 := funext fun w => sub_bot_dim (E.V w)
  rw [h]; exact E.mean_zero

theorem dim_mono {a b : E.Cut} (h : a ≤ b) : a.dim ≤ b.dim :=
  E.mean_mono (E.cut_dim_approx a) (E.cut_dim_approx b) (fun w => sub_dim_mono (h w))

theorem dim_nonneg (a : E.Cut) : 0 ≤ a.dim := dim_bot (E := E) ▸ dim_mono bot_le

theorem unit (a : E.Cut) : a.dim ≤ 1 := (dim_mono (le_top (a := a))).trans_eq dim_top

theorem leak_nonneg (a b : E.Cut) : 0 ≤ a.leak b := by
  rw [← E.mean_zero]
  exact E.mean_mono (approx_const E.Ω 0) (E.cut_leak_approx a b) (fun w => subLeak_nonneg _ _)

theorem valuation (a b : E.Cut) : (a ⊓ b).dim + (a ⊔ b).dim = a.dim + b.dim := by
  unfold dim
  rw [← E.mean_add (E.cut_dim_approx (a ⊓ b)) (E.cut_dim_approx (a ⊔ b)),
    ← E.mean_add (E.cut_dim_approx a) (E.cut_dim_approx b)]
  congr 1; funext w; exact sub_dim_inf_add_sup (a w) (b w)

theorem leak_def (a b : E.Cut) : a.leak b = a.dim - (a ⊓ b).dim := by
  unfold leak dim; rw [← E.mean_sub (E.cut_dim_approx a) (E.cut_dim_approx (a ⊓ b))]; rfl

theorem leak_eq (a b : E.Cut) : a.leak b = (a ⊔ b).dim - b.dim := by
  linarith [valuation a b, leak_def a b]

theorem leak_zero {a b : E.Cut} (h : a ≤ b) : a.leak b = 0 := by
  rw [leak_def, inf_eq_left.mpr h, sub_self]

theorem leak_dim (a b : E.Cut) : a.dim ≤ b.dim + a.leak b := by
  linarith [leak_def a b, dim_mono (inf_le_right : a ⊓ b ≤ b)]

theorem triangle (a b c : E.Cut) : a.leak c ≤ a.leak b + b.leak c := by
  unfold leak
  rw [← E.mean_add (E.cut_leak_approx a b) (E.cut_leak_approx b c)]
  exact E.mean_mono (E.cut_leak_approx a c) (approx_add (E.cut_leak_approx a b) (E.cut_leak_approx b c))
    (fun w => subLeak_triangle (a w) (b w) (c w))

theorem leak_inf (a b c d : E.Cut) : (a ⊓ b).leak (c ⊓ d) ≤ a.leak c + b.leak d := by
  unfold leak
  rw [← E.mean_add (E.cut_leak_approx a c) (E.cut_leak_approx b d)]
  exact E.mean_mono (E.cut_leak_approx (a ⊓ b) (c ⊓ d))
    (approx_add (E.cut_leak_approx a c) (E.cut_leak_approx b d))
    (fun w => subLeak_inf_le (a w) (b w) (c w) (d w))

theorem leak_sup (a b c d : E.Cut) : (a ⊔ b).leak (c ⊔ d) ≤ a.leak c + b.leak d := by
  unfold leak
  rw [← E.mean_add (E.cut_leak_approx a c) (E.cut_leak_approx b d)]
  exact E.mean_mono (E.cut_leak_approx (a ⊔ b) (c ⊔ d))
    (approx_add (E.cut_leak_approx a c) (E.cut_leak_approx b d))
    (fun w => subLeak_sup_le (a w) (b w) (c w) (d w))

theorem gap_nonneg (a b : E.Cut) : 0 ≤ a.gap b := by
  exact add_nonneg (leak_nonneg a b) (leak_nonneg b a)

theorem gap_inf (a b c d : E.Cut) : (a ⊓ b).gap (c ⊓ d) ≤ a.gap c + b.gap d := by
  unfold gap; linarith [leak_inf a b c d, leak_inf c d a b]

theorem gap_sup (a b c d : E.Cut) : (a ⊔ b).gap (c ⊔ d) ≤ a.gap c + b.gap d := by
  unfold gap; linarith [leak_sup a b c d, leak_sup c d a b]

/-- Coarse ordering of cuts modulo `p`-tiny leakage. -/
def Below (p : G.R) (a b : E.Cut) : Prop := W1.Much p.val (a.leak b).val 1

theorem below {p : G.R} {a b : E.Cut} (h : a ≤ b) : Below p a b := by
  unfold Below; rw [leak_zero h]; exact much_zero p.val

theorem Below.refl {p : G.R} (a : E.Cut) : Below p a a := below le_rfl

theorem Below.trans {p : G.R} {a b c : E.Cut} (h : Below p a b) (k : Below p b c) :
    Below p a c :=
  much_of_le (leak_nonneg a c) (a.triangle b c) (much_add h k)

theorem Below.inf {p : G.R} {a b c d : E.Cut} (h : Below p a c) (k : Below p b d) :
    Below p (a ⊓ b) (c ⊓ d) :=
  much_of_le (leak_nonneg _ _) (a.leak_inf b c d) (much_add h k)

theorem Below.sup {p : G.R} {a b c d : E.Cut} (h : Below p a c) (k : Below p b d) :
    Below p (a ⊔ b) (c ⊔ d) :=
  much_of_le (leak_nonneg _ _) (a.leak_sup b c d) (much_add h k)

def rough (E : Lab C) (p : G.R) : Setoid E.Cut where
  r a b := Below p a b ∧ Below p b a
  iseqv := ⟨fun _ => ⟨Below.refl _, Below.refl _⟩, fun h => h.symm,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

end Cut

/-- Modular lattice of ensemble cuts modulo `p`-tiny leakage in both directions. -/
def Wall (E : Lab C) (p : G.R) := Quotient (Cut.rough E p)

def wall {E : Lab C} (p : G.R) (a : E.Cut) : E.Wall p := Quotient.mk _ a

section WallOps
variable {E} {p : G.R}

theorem wall_eq {a b : E.Cut} : wall p a = wall p b ↔ Cut.Below p a b ∧ Cut.Below p b a :=
  Quotient.eq

instance : Lattice (E.Wall p) where
  le := Quotient.lift₂ (Cut.Below p) (fun _ _ _ _ h k => propext
    ⟨fun g => h.2.trans (g.trans k.1), fun g => h.1.trans (g.trans k.2)⟩)
  sup := Quotient.lift₂ (fun a b => wall p (a ⊔ b)) (fun _ _ _ _ h k =>
    wall_eq.mpr ⟨h.1.sup k.1, h.2.sup k.2⟩)
  inf := Quotient.lift₂ (fun a b => wall p (a ⊓ b)) (fun _ _ _ _ h k =>
    wall_eq.mpr ⟨h.1.inf k.1, h.2.inf k.2⟩)
  le_refl a := Quotient.inductionOn a fun _ => Cut.Below.refl _
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => wall_eq.mpr ⟨h, k⟩
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h k => Cut.Below.trans h k
  inf_le_left a b := Quotient.inductionOn₂ a b fun _ _ => Cut.below inf_le_left
  inf_le_right a b := Quotient.inductionOn₂ a b fun _ _ => Cut.below inf_le_right
  le_sup_left a b := Quotient.inductionOn₂ a b fun _ _ => Cut.below le_sup_left
  le_sup_right a b := Quotient.inductionOn₂ a b fun _ _ => Cut.below le_sup_right
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ h k => by
    change Cut.Below p _ _ at h k ⊢; simpa only [inf_idem] using h.inf k
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h k => by
    change Cut.Below p _ _ at h k ⊢; simpa only [sup_idem] using h.sup k

theorem wall_le {a b : E.Cut} : wall p a ≤ wall p b ↔ Cut.Below p a b := Iff.rfl

@[simp] theorem wall_inf (a b : E.Cut) : wall p (a ⊓ b) = wall p a ⊓ wall p b := rfl
@[simp] theorem wall_sup (a b : E.Cut) : wall p (a ⊔ b) = wall p a ⊔ wall p b := rfl

instance : BoundedOrder (E.Wall p) where
  top := wall p ⊤
  bot := wall p ⊥
  le_top a := Quotient.inductionOn a fun _ => wall_le.mpr (Cut.below le_top)
  bot_le a := Quotient.inductionOn a fun _ => wall_le.mpr (Cut.below bot_le)

@[simp] theorem wall_top : wall p (⊤ : E.Cut) = ⊤ := rfl
@[simp] theorem wall_bot : wall p (⊥ : E.Cut) = ⊥ := rfl

instance : IsModularLattice (E.Wall p) where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    have e (u v w : E.Wall p) : (u ⊔ v) ⊓ (u ⊔ w) ≤ u ⊔ (v ⊓ (u ⊔ w)) :=
      Quotient.inductionOn₃ u v w fun a b c => wall_le.mpr (Cut.below (sup_inf_le_assoc_of_le b le_sup_left))
    rw [← sup_eq_right.mpr h]; exact e x y z

theorem wall_mono (p : G.R) : Monotone (wall (E := E) p) :=
  fun _ _ h => wall_le.mpr (Cut.below h)

theorem wall_dim_le {a b : E.Cut} (h : wall p a ≤ wall p b) :
    W1.AlmostLE p.val a.dim.val b.dim.val := by
  have hlk : W1.Much p.val (a.leak b).val 1 := wall_le.mp h
  change W1.Much p.val (max (a.dim.val - b.dim.val) 0) 1
  have h1 : a.dim.val - b.dim.val ≤ (a.leak b).val :=
    sub_le_iff_le_add'.mpr (a.leak_dim b)
  apply much_of_abs_le hlk
  rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (show (0 : Hy ℝ) ≤ (a.leak b).val from a.leak_nonneg b)]
  exact max_le h1 (a.leak_nonneg b)

theorem wall_dim {a b : E.Cut} (h : wall p a = wall p b) :
    W1.AlmostEq p.val a.dim.val b.dim.val :=
  almostEq_of_le_le (wall_dim_le h.le) (wall_dim_le h.ge)

theorem wall_eq_of_dim {a b : E.Cut} (h : wall p a ≤ wall p b)
    (k : W1.AlmostLE p.val b.dim.val a.dim.val) : wall p a = wall p b := by
  apply le_antisymm h
  rw [wall_le]
  have h1 : b.leak a = (b.dim - a.dim) + a.leak b := by
    rw [b.leak_def a, a.leak_def b, inf_comm]; ring
  have hpos : 0 ≤ b.leak a := b.leak_nonneg a
  unfold Cut.Below
  have hsub : (b.leak a).val = (b.dim.val - a.dim.val) + (a.leak b).val := by
    exact congrArg Subtype.val h1
  exact much_of_le_add hpos hsub (by
    change W1.Much p.val (max ((b.dim.val - a.dim.val) - 0) 0) 1
    rw [sub_zero]; exact k) (wall_le.mp h)

theorem wall_eq_iff {a b : E.Cut} (h : wall p a ≤ wall p b) :
    wall p a = wall p b ↔ W1.AlmostEq p.val a.dim.val b.dim.val :=
  ⟨wall_dim, fun k => wall_eq_of_dim h (almostLE_of_almostEq (by
    change W1.Much p.val (b.dim.val - a.dim.val) 1
    rw [← neg_sub]; exact much_neg k))⟩

theorem wall_eq_bot {a : E.Cut} : wall p a = ⊥ ↔ W1.AlmostEq p.val a.dim.val 0 := by
  rw [eq_comm, ← wall_bot (E := E), wall_eq_iff (wall_mono (E := E) p bot_le), Cut.dim_bot (E := E)]
  change W1.Much p.val (0 - a.dim.val) 1 ↔ W1.Much p.val (a.dim.val - 0) 1
  exact ⟨fun h => by rw [← neg_sub]; exact much_neg h,
    fun h => by rw [← neg_sub]; exact much_neg h⟩

theorem wall_eq_top {a : E.Cut} : wall p a = ⊤ ↔ W1.AlmostEq p.val a.dim.val 1 := by
  have htop : wall p a ≤ wall p (⊤ : E.Cut) := wall_mono (E := E) p le_top
  rw [← wall_top (E := E), wall_eq_iff htop, Cut.dim_top (E := E)]
  rfl

theorem wall_compl_dim {a b : E.Cut} (h : IsCompl (wall p a) (wall p b)) :
    W1.AlmostEq p.val (a.dim + b.dim).val 1 := by
  have hi : W1.AlmostEq p.val (a ⊓ b).dim.val 0 :=
    (wall_eq_bot (E := E)).mp (by rw [wall_inf]; exact h.inf_eq_bot)
  have hs : W1.AlmostEq p.val (a ⊔ b).dim.val 1 :=
    (wall_eq_top (E := E)).mp (by rw [wall_sup]; exact h.sup_eq_top)
  have hv := a.valuation b
  exact almostEq_of_eq_add hv hi hs

theorem gap_wall {a b : E.Cut} :
    W1.Much p.val (a.gap b).val 1 ↔ wall p a = wall p b := by
  rw [wall_eq]
  constructor
  · intro h
    exact ⟨much_of_le (a.leak_nonneg b) (by unfold Cut.gap; linarith [b.leak_nonneg a]) h,
      much_of_le (b.leak_nonneg a) (by unfold Cut.gap; linarith [a.leak_nonneg b]) h⟩
  · rintro ⟨h1, h2⟩; exact much_add h1 h2

end WallOps

/-- Modular lattice `Ports` relation: `c ≤ (c ⊓ a) ⊔ (c ⊓ b)`. -/
def Ports {L : Type*} [Lattice L] (c a b : L) : Prop := c ≤ (c ⊓ a) ⊔ (c ⊓ b)

namespace Ports
variable {L : Type*} [Lattice L] {x y a b : L}

theorem symm (h : Ports x a b) : Ports x b a := by rwa [Ports, sup_comm]

theorem sup (h : Ports x a b) (k : Ports y a b) : Ports (x ⊔ y) a b :=
  sup_le (h.trans (sup_le_sup (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_left le_rfl)))
    (k.trans (sup_le_sup (inf_le_inf le_sup_right le_rfl) (inf_le_inf le_sup_right le_rfl)))

theorem sup_eq (h : Ports x a b) : x ⊔ b = (x ⊓ a) ⊔ b :=
  le_antisymm (sup_le (h.trans (sup_le_sup le_rfl inf_le_right)) le_sup_right)
    (sup_le_sup inf_le_left le_rfl)

variable [BoundedOrder L] [IsModularLattice L] (c : IsCompl a b)

theorem cancel (c : IsCompl a b) (e : x ≤ a) : (x ⊔ b) ⊓ a = x := by
  rw [sup_inf_assoc_of_le _ e, c.symm.inf_eq_bot, sup_bot_eq]

theorem inf_eq (c : IsCompl a b) (h : Ports x a b) : (x ⊔ b) ⊓ a = x ⊓ a := by
  rw [h.sup_eq, cancel c inf_le_right]

theorem sup_inf (c : IsCompl a b) (h : Ports x a b) (k : Ports y a b) :
    (x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a) := by
  rw [← (h.sup k).inf_eq c,
    show x ⊔ y ⊔ b = (x ⊓ a) ⊔ (y ⊓ a) ⊔ b by
      rw [sup_assoc, k.sup_eq, ← sup_assoc, sup_right_comm, h.sup_eq, sup_right_comm],
    cancel c (sup_le inf_le_right inf_le_right)]

theorem inf_sup (c : IsCompl a b) (h : Ports x a b) (k : Ports y a b) :
    (x ⊓ y) ⊔ a = (x ⊔ a) ⊓ (y ⊔ a) := by
  refine le_antisymm (le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)) ?_
  rw [h.symm.sup_eq, sup_comm (x ⊓ b), sup_inf_assoc_of_le _ le_sup_right,
    inf_assoc, inf_comm b, k.symm.inf_eq c.symm, ← inf_assoc, sup_comm a]
  exact sup_le_sup inf_le_left le_rfl

theorem inf (c : IsCompl a b) (h : Ports x a b) (k : Ports y a b) : Ports (x ⊓ y) a b := by
  let z := x ⊓ y
  have e : (z ⊔ b) ⊓ a ≤ z :=
    le_inf
      ((inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl).trans ((h.inf_eq c).le.trans inf_le_left))
      ((inf_le_inf (sup_le_sup inf_le_right le_rfl) le_rfl).trans ((k.inf_eq c).le.trans inf_le_left))
  have g : z ≤ z ⊓ a ⊔ b := by
    calc
      z ≤ (b ⊔ a) ⊓ (z ⊔ b) := le_inf (by rw [c.symm.sup_eq_top]; exact le_top) le_sup_left
      _ ≤ z ⊓ a ⊔ b := by
        rw [sup_inf_assoc_of_le _ le_sup_right, sup_comm b, inf_comm a]
        exact sup_le_sup (le_inf e inf_le_right) le_rfl
  exact (show z ≤ (z ⊓ a ⊔ b) ⊓ z from le_inf g le_rfl).trans (by
    rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm b])

end Ports

theorem ports_iff {E : Lab C} {p : G.R} {a b c : E.Cut}
    (h : Disjoint (wall p a) (wall p b)) :
    Ports (wall p c) (wall p a) (wall p b) ↔
      W1.AlmostEq p.val ((c ⊓ a).dim + (c ⊓ b).dim).val c.dim.val := by
  have hi : W1.AlmostEq p.val ((c ⊓ a) ⊓ (c ⊓ b)).dim.val 0 :=
    wall_eq_bot.mp (bot_unique (h (wall_mono p (inf_le_left.trans inf_le_right))
      (wall_mono p (inf_le_right.trans inf_le_right))))
  have hv := (c ⊓ a).valuation (c ⊓ b)
  rw [Ports, ← wall_inf, ← wall_inf, ← wall_sup]
  have hu : wall p (c ⊓ a ⊔ c ⊓ b) ≤ wall p c := wall_mono p (sup_le inf_le_left inf_le_left)
  constructor
  · intro hg
    have hd := wall_dim (le_antisymm hu hg)
    exact almostEq_sub_zero hv hi hd
  · intro hg
    exact (wall_eq_of_dim hu (almostLE_of_almostEq_add hv hi hg)).ge

/-- Monotone rescoring curve `Curve G`. -/
structure Curve (G : Scale) where
  run : Hy ℝ → Hy ℝ
  mono : Monotone run
  mod : ∀ ⦃x⦄, G.Mod x → G.Mod (run x)
  internal : ∀ (P : Probe) (u : P → fixed ℝ), IsInternal (A := P.obj) u →
    IsInternal (A := P.obj) (B := fixed ℝ) (fun p => run (u p))

instance : CoeFun (Curve G) (fun _ => Hy ℝ → Hy ℝ) := ⟨Curve.run⟩

end Lab
end LabCore

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
