import Conjectures.Bsd.S1P751XtrLiveScores.M06gGradeBins
import Conjectures.Bsd.S1P751XtrLiveScores.M07cPlayMeltTap

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Lookup/Activate, Launch/Skew, Launch/Stock, Launch/Rack, Launch/Bounce,
   Launch/Silent, and Launch/Anchor for S1P751XtrLiveScores. -/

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
open PlayerDials GradeOps GradeBins PlayDeck PlayBand
open scoped Classical

namespace LaunchCore

/-! ## 0. Scale & Residue Helpers -/

section Helpers

theorem grow_mul_one_L {p a b : Hy ℝ} (ha : W1.Grow p a 1) (hb : W1.Grow p b 1) :
    W1.Grow p (a * b) 1 := by
  simpa only [mul_one] using grow_mul ha hb

theorem grow_of_abs_le_L {p a b : Hy ℝ} (hb : W1.Grow p b 1) (hle : |a| ≤ |b|) :
    W1.Grow p a 1 := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨k, hle.trans hk⟩

theorem much_of_le_nonneg_L {p a b : Hy ℝ} (ha : 0 ≤ a) (hle : a ≤ b)
    (hb : W1.Much p b 1) : W1.Much p a 1 :=
  much_of_abs_le hb (by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hle)]; exact hle)

theorem much_of_res_le_L {G : Scale} {p : G.R} {a b : G.R} (ha : 0 ≤ a) (hle : a ≤ b)
    (hb : W1.Much p.val b.val 1) : W1.Much p.val a.val 1 :=
  much_of_le_nonneg_L ha hle hb

theorem grow_res_of_mod_L {G : Scale} {p : G.R} {x : Hy ℝ} (mx : G.Mod x)
    (h : W1.Grow p.val x 1) : W1.Grow p.val (res G x).val 1 :=
  grow_res_of_mod_PB mx h

theorem grow_val_res_L {G : Scale} {x : Hy ℝ} (mx : G.Mod x) :
    W1.Grow x (res G x).val 1 := by
  have hle1 : |x - (res G x).val| ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact res_approx mx ⟨0, by rw [pow_zero, one_mul, abs_one]; exact hgt.le⟩
  have habs : |(res G x).val| ≤ |x| + 1 := by
    have htri := abs_sub_abs_le_abs_sub (res G x).val x
    rw [abs_sub_comm] at htri
    linarith only [htri, hle1]
  refine ⟨2, ?_⟩
  rw [abs_one, mul_one]
  have h2 : (2 : Hy ℝ) ≤ max 2 |x| := le_max_left _ _
  have ha : |x| ≤ max 2 |x| := le_max_right _ _
  nlinarith only [habs, h2, ha]

theorem res_val_sub_tiny_L {G : Scale} {x : Hy ℝ} (mx : G.Mod x) :
    G.Tiny ((res G x).val - x) := by
  have h := tiny_neg (res_approx mx)
  rwa [neg_sub] at h

theorem much_res_val_L {G : Scale} {p : G.R} {x : Hy ℝ} (mx : G.Mod x)
    (h : W1.Much p.val x 1) : W1.Much p.val (res G x).val 1 := by
  have ht := much_of_tiny_mod (mod_mem p.property) (res_val_sub_tiny_L mx)
  have hsum := much_add ht h
  rwa [sub_add_cancel] at hsum

theorem almostEq_of_res_sub_L {G : Scale} {p : G.R} {a b : G.R}
    (h : W1.Much p.val (a - b).val 1) : W1.AlmostEq p.val a.val b.val := by
  change W1.Much p.val (a.val - b.val) 1
  exact h

theorem res_sub_of_almostEq_L {G : Scale} {p : G.R} {a b : G.R}
    (h : W1.AlmostEq p.val a.val b.val) : W1.Much p.val (a - b).val 1 := by
  change W1.Much p.val (a.val - b.val) 1
  exact h

theorem almostEq_symm_L {p a b : Hy ℝ} (h : W1.AlmostEq p a b) : W1.AlmostEq p b a := by
  change W1.Much p (b - a) 1
  have h1 := much_neg h; rwa [neg_sub] at h1

theorem almostEq_trans_L {p a b c : Hy ℝ}
    (h1 : W1.AlmostEq p a b) (h2 : W1.AlmostEq p b c) : W1.AlmostEq p a c := by
  change W1.Much p (a - c) 1
  have hs := much_add h1 h2; rwa [sub_add_sub_cancel] at hs

theorem much_of_sq_much_L {p x : Hy ℝ} (h : W1.Much p (x ^ 2) 1) : W1.Much p x 1 := by
  intro ⟨k, hk⟩
  apply h; refine ⟨2 * k, ?_⟩
  rw [abs_one] at hk ⊢
  rw [abs_pow]
  have h1 : (1 : Hy ℝ) ≤ (max 2 |p| ^ k * |x|) ^ 2 := by nlinarith only [hk]
  rw [mul_pow, ← pow_mul, mul_comm k 2] at h1
  exact h1

theorem grow_of_qscale_le {i j : ℕ} (hij : i ≤ j) :
    W1.Grow (Q j) (Q i) 1 :=
  q_grow_of_le_PB hij

theorem q_grow_res_L {G : Scale} [PlayerDials.Deep G] {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 510000000) :
    W1.Grow (res G (Q j)).val (Q i) 1 :=
  grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) hj)) (q_grow_of_le_PB hij)

theorem q_inv_much_res_L {G : Scale} [PlayerDials.Deep G] {i j : ℕ} (hij : i < j) (hj : j ≤ 510000000) :
    W1.Much (res G (Q i)).val (Q j)⁻¹ 1 :=
  much_change (grow_val_res_L (q_mod_deep (G := G) (hij.le.trans hj))) (q_inv_much_of_lt hij)

theorem res_grow_of_le_L {G : Scale} [PlayerDials.Deep G] {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 510000000) :
    W1.Grow (res G (Q j)).val (res G (Q i)).val 1 :=
  q_grow_res_PB hij (hij.trans hj) hj

theorem much_change_q_L {G : Scale} [PlayerDials.Deep G] {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 510000000)
    {x y : Hy ℝ} (h : W1.Much (res G (Q j)).val x y) : W1.Much (res G (Q i)).val x y :=
  fun hk => h (ErXtrClean.XTR.Lab.change_growth (res_grow_of_le_L hij hj) hk)

theorem much_of_qscale_tiny {G : Scale} [PlayerDials.Deep G] {i : ℕ} (hi : i ≤ 510000000)
    {x : Hy ℝ} (hx : (W3.XTR.qScale i hi).Tiny x) : W1.Much (res G (Q i)).val x 1 :=
  much_change (grow_changeBase (q_mod_of_le (hj := hi) le_rfl) (grow_val_res_L (q_mod_deep (G := G) hi))) hx

end Helpers

/-! ## 1. `Lookup/Activate`: Chain Criterion, `Keyed`, `Ray.word`, and Script Echoes -/

section LookupActivate
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

/-- Chain criterion insensitive to global size (`Lookup/Activate.lean`). -/
theorem ray_chain {p : G.R} {n : Hy ℕ} {f : Hy ℕ → E.Ray}
    (hf : LegalRayFam (I := HFin (n + 1)) (fun i => f (hval i)))
    (m : W1.Grow p.val (hnatToReal n) 1)
    (h : ∀ i : HFin n, Ray.Near p (f (hval i)) (f (hval i + 1))) :
    Ray.Near p (f 0) (f n) := by
  let d : G.R := (f 0).d2 (f n)
  have dd : 0 ≤ d := Ray.d2_nonneg _ _
  have h1d_ge1 : (1 : G.R) ≤ 1 + d := by linarith only [dd]
  have h1d_pos : 0 < (1 : G.R) + d := lt_of_lt_of_le zero_lt_one h1d_ge1
  let check (i : Hy ℕ) : G.R := ((f i).pair (f n) - (f i).pair (f 0)) / (1 + d)
  have mn : G.Mod (hnatToReal n) := mod_of_grow m (mod_mem p.property)
  have sm : G.Small (HFin n) := small_hFin mn
  obtain ⟨un, hun⟩ := hf.pair_approx_nat mn (f n)
  obtain ⟨u0, hu0⟩ := hf.pair_approx_nat mn (f 0)
  obtain ⟨udiff, hudiff⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨un, rfl⟩ ⟨u0, rfl⟩
  obtain ⟨ucheck, hucheck⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x / y)
    ⟨udiff, rfl⟩ (internalConst (fixed ℕ) (B := fixed ℝ) (1 + d).val)
  have h1d_inv_mod : G.Mod (1 + d).val⁻¹ := by
    have hge_half : (1 : Hy ℝ) / 2 < (1 + d).val := by
      have h1 : (1 : Hy ℝ) ≤ (1 + d).val := h1d_ge1
      linarith only [h1]
    have hinv_le : |(1 + d).val⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr (lt_trans (by norm_num) hge_half))]
      rw [inv_le_comm₀ (lt_trans (by norm_num) hge_half) (by norm_num : (0 : Hy ℝ) < 2)]
      linarith only [hge_half]
    exact mod_of_abs_le (mod_two G) (by rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2)]; exact hinv_le)
  have hcheck_app : ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval ucheck k) (check k).val := fun k hk => by
    have hsub : G.Tiny (ieval udiff k - ((f k).pair (f n) - (f k).pair (f 0)).val) := by
      have h1 : (ieval udiff k : Hy ℝ) = ieval un k - ieval u0 k := (congrFun hudiff k).symm
      rw [h1]
      change G.Tiny ((ieval un k - ieval u0 k) - (((f k).pair (f n)).val - ((f k).pair (f 0)).val))
      rw [show (ieval un k - ieval u0 k) - (((f k).pair (f n)).val - ((f k).pair (f 0)).val) =
          (ieval un k - ((f k).pair (f n)).val) + -(ieval u0 k - ((f k).pair (f 0)).val) by ring]
      exact tiny_add (hun k hk) (tiny_neg (hu0 k hk))
    have hdiv_eq : (ieval ucheck k : Hy ℝ) = ieval udiff k / (1 + d).val := (congrFun hucheck k).symm
    change G.Tiny (ieval ucheck k - (check k).val)
    rw [hdiv_eq]
    have hck : (check k).val = ((f k).pair (f n) - (f k).pair (f 0)).val / (1 + d).val := rfl
    rw [hck, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
    exact tiny_mul_mod hsub h1d_inv_mod
  have htel := hsum_hFin_step mn (f := check) hcheck_app
  have hstep_app : ∃ u, Approx (I := HFin n) (fun i => check (hval i + 1) - check (hval i)) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
      (hval_internal n) (internalConst (HFin n) (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨ucheck, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u2, hu2⟩ := internalComp ⟨ucheck, rfl⟩ (hval_internal n)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact hcheck_app _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u2, fun i => by rw [← congrFun hu2 i]; exact hcheck_app _ (hFin_val_lt i).le⟩
  have hstep_much (i : HFin n) : W1.Much p.val (check (hval i + 1) - check (hval i)).val 1 := by
    apply much_of_sq_much_L
    have hsq_le : (check (hval i + 1) - check (hval i)) ^ 2 ≤ (f (hval i)).d2 (f (hval i + 1)) := by
      have hnum : check (hval i + 1) - check (hval i) =
          ((f (hval i)).pair (f 0) + (f (hval i + 1)).pair (f n) - (f (hval i)).pair (f n) - (f (hval i + 1)).pair (f 0)) / (1 + d) := by
        unfold check; rw [← sub_div]; congr 1; ring
      rw [hnum, div_pow]
      have hcs := (f (hval i)).quad_cs (f (hval i + 1)) (f 0) (f n)
      have hden_ge : d ≤ (1 + d) ^ 2 := by nlinarith only [dd]
      have hdiv_le : (f (hval i)).d2 (f (hval i + 1)) * d / (1 + d) ^ 2 ≤ (f (hval i)).d2 (f (hval i + 1)) := by
        rw [div_le_iff₀ (pow_pos h1d_pos 2)]
        exact mul_le_mul_of_nonneg_left hden_ge (Ray.d2_nonneg _ _)
      exact (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans hdiv_le
    have hval_sq : ((check (hval i + 1) - check (hval i)) ^ 2).val = (check (hval i + 1) - check (hval i)).val ^ 2 := by
      have : (check (hval i + 1) - check (hval i)).val * (check (hval i + 1) - check (hval i)).val =
          ((check (hval i + 1) - check (hval i)) * (check (hval i + 1) - check (hval i))).val := rfl
      rw [sq, sq, this]
    rw [← hval_sq]
    exact much_of_res_le_L (sq_nonneg _) hsq_le (h i)
  have hcard_gr : W1.Grow p.val (res G (hnatToReal (hcard (HFin n)))).val 1 := by
    rw [card_fin]; exact grow_res_of_mod_L mn m
  have hsum_much : W1.Much p.val (check n - check 0).val 1 := by
    rw [← htel]
    exact PlayBand.hsum_much_of_pointwise sm hcard_gr hstep_app hstep_much
  have hdiff_eq : check n - check 0 = d / (1 + d) := by
    unfold check; rw [← sub_div]
    congr 1; unfold d
    rw [Ray.d2_formula, Ray.energy, Ray.energy, (f n).pair_comm (f 0)]; ring
  rw [hdiff_eq] at hsum_much
  have hd_le_of_mul : ∀ {x y : G.R}, 0 ≤ x → x ≤ y → W1.Much p.val y.val 1 → W1.Much p.val x.val 1 :=
    fun hx hxy hy => much_of_res_le_L hx hxy hy
  rcases le_total d 1 with hd1 | hd1
  · have h1d_le2 : 1 + d ≤ (2 : G.R) := by linarith only [hd1]
    have hge : d / 2 ≤ d / (1 + d) := div_le_div_of_nonneg_left dd h1d_pos h1d_le2
    have hhalf : W1.Much p.val (d / 2).val 1 := hd_le_of_mul (div_nonneg dd (by norm_num)) hge hsum_much
    have hm2 : W1.Much p.val (2 * (d / 2).val) 1 := by
      have hg2 : W1.Grow p.val 2 1 := by
        rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)
      rw [mul_comm]; exact much_mul_grow hhalf hg2
    have h2eq : (2 : G.R) * (d / 2) = d := by ring
    have h2eq' : (2 : G.R) * (d / 2) = res G (2 * (d / 2).val) := by
      calc (2 : G.R) * (d / 2) = res G 2 * res G (d / 2).val := by
            rw [res_val, show (2 : G.R) = res G 2 from by
              rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one G]; ring]
        _ = res G (2 * (d / 2).val) := (res_mul_of_mod (mod_two G) (mod_mem (d / 2).property)).symm
    change W1.Much p.val d.val 1
    rw [← h2eq, h2eq']
    exact much_res_val_L (mod_mul (mod_two G) (mod_mem (d / 2).property)) hm2
  · exfalso
    have h1d_le2d : 1 + d ≤ 2 * d := by linarith only [hd1]
    have hge : (1 : G.R) / 2 ≤ d / (1 + d) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : G.R) < 2) h1d_pos]; linarith only [h1d_le2d]
    have hhalf : W1.Much p.val ((1 : G.R) / 2).val 1 :=
      hd_le_of_mul (by norm_num) hge hsum_much
    have hm2 : W1.Much p.val (2 * ((1 : G.R) / 2).val) 1 := by
      have hg2 : W1.Grow p.val 2 1 := by
        rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]; exact grow_add (grow_one _) (grow_one _)
      rw [mul_comm]; exact much_mul_grow hhalf hg2
    have h1eq : (1 : G.R) = res G (2 * ((1 : G.R) / 2).val) := by
      calc (1 : G.R) = (2 : G.R) * ((1 : G.R) / 2) := by ring
        _ = res G 2 * res G ((1 : G.R) / 2).val := by
            rw [res_val, show (2 : G.R) = res G 2 from by
              rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one G]; ring]
        _ = res G (2 * ((1 : G.R) / 2).val) := (res_mul_of_mod (mod_two G) (mod_mem ((1 : G.R) / 2).property)).symm
    have hm1 : W1.Much p.val (1 : G.R).val 1 := by
      rw [h1eq]; exact much_res_val_L (mod_mul (mod_two G) (mod_mem ((1 : G.R) / 2).property)) hm2
    have ht1 : G.Tiny ((1 : Hy ℝ) - (1 : G.R).val) := by
      have := res_approx (mod_one G); rwa [res_one G] at this
    have hm1' := much_add (much_of_tiny_mod (mod_mem p.property) ht1) hm1
    rw [sub_add_cancel] at hm1'
    exact hm1' ⟨0, by rw [pow_zero, one_mul, abs_one]⟩

theorem align_apply {U R : Obj.{0}} (g : HPerm (Packet U)) (x : Tape U R) (r : R) :
    ieval (hpermApply (align g) x) r = hpermApply g (ieval x r) :=
  Reef.align_row g x r

theorem mem_himage {U : Obj.{0}} {σ : HPerm U} {S : HFinset U} {u : U} :
    HFinset.mem u (himage σ S) ↔ ∃ i : U, HFinset.mem i S ∧ hpermApply σ i = u := by
  let a := obj_single_tok U
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload σ).trans (permTok h))
  let r := t.choose; let q := t.choose_spec.choose
  have hσ : payload σ = pay r.stage q := t.choose_spec.choose_spec.symm
  let u0 := exists_pay ((tok_payload S).trans (finsetTok (atStage h r)))
  let v := u0.choose; let xs := u0.choose_spec.choose
  have hS : payload S = pay v.stage xs := u0.choose_spec.choose_spec.symm
  have him : payload (himage σ S) = pay v.stage (fun k => (xs k).map (q (v k)).toEmbedding) := by
    unfold himage; exact payPack _ _
  have hv := atStage (atStage h r) v
  constructor
  · intro hu
    obtain ⟨w, us, hus⟩ := exists_pay ((tok_payload u).trans hv)
    have hmem := (memPay hus.symm (payAt him w)).mp hu
    let i : U := pack (atStage hv w) (fun k => (q (v (w k))).symm (us k))
    have hi_pay : payload i = pay w.stage (fun k => (q (v (w k))).symm (us k)) := payPack _ _
    refine ⟨i, (memPay hi_pay (payAt hS w)).mpr ?_, payload_inj ?_⟩
    · filter_upwards [hmem] with k hk
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_map.mp hk
      have : (q (v (w k))).symm (us k) = j := by rw [← hjeq]; exact Equiv.symm_apply_apply _ _
      rwa [this]
    · exact (PlayBand.permPay (payAt (payAt hσ v) w) hi_pay).trans
        ((pay_eq.mpr (Eventually.of_forall fun k => Equiv.apply_symm_apply _ _)).trans hus)
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨w, is, his⟩ := exists_pay ((tok_payload i).trans hv)
    have hmem := (memPay his.symm (payAt hS w)).mp hi
    have happ := PlayBand.permPay (payAt (payAt hσ v) w) his.symm
    refine (memPay happ (payAt him w)).mpr ?_
    filter_upwards [hmem] with k hk
    exact Finset.mem_map.mpr ⟨is k, hk, rfl⟩

theorem sew_apply {U : Obj.{0}} (σ : HPerm U) (x : Packet U) (u : U) :
    ieval (hpermApply (sew σ) x) (hpermApply σ u) = ieval x u := by
  let a := obj_single_tok U
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload σ).trans (permTok h))
  let r := t.choose; let q := t.choose_spec.choose
  have hσ : payload σ = pay r.stage q := t.choose_spec.choose_spec.symm
  have hsew : payload (sew σ) = pay r.stage (fun k => Equiv.arrowCongr (q k) (Equiv.refl Bool)) := by
    unfold sew; exact payPack _ _
  have hr := atStage h r
  obtain ⟨w1, xs, hxs⟩ := exists_pay ((tok_payload x).trans (arrTok hr (fixedTok Bool r.stage)))
  obtain ⟨w2, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage hr w1))
  let w := w1.comp w2
  have hσu := PlayBand.permPay (payAt hσ w) hus.symm
  have hsewx := PlayBand.permPay (payAt hsew w) (payAt hxs.symm w2)
  have hev1 := evalPay (fixedTok Bool w.stage) hsewx hσu
  have hev2 := evalPay (fixedTok Bool w.stage) (payAt hxs.symm w2) hus.symm
  apply payload_inj
  refine hev1.trans ((pay_eq.mpr (Eventually.of_forall fun k => ?_)).trans hev2.symm)
  exact Local.here (q (w k)) (xs (w2 k)) (us k)

/-- Covariance on pure moves and on coordinate permutations (`Lookup/Activate.lean`). -/
structure Keyed {U R : Obj.{0}} [HFinite U] [HFinite R]
    [HFinite (Tape U R)] [Testable (Tape U R)] [Nonempty (Tape U R)]
    {V : C.Obj} {pos : 0 < V.dim}
    (p : G.R) (menu : Menu U) (X : HFinset U → (room (Tape U R) pos).Ray) : Prop where
  reads (S : HFinset U) (x y : Tape U R)
    (h : ∀ (r : R) (i : U), HFinset.mem i S → ieval (ieval x r) i = ieval (ieval y r) i) :
    X S x = X S y
  key (S : HFinset U) (g : HPerm (Packet U)) (hg : HFinset.mem g menu) (ok : Pure g S) :
    Ray.Near p ((X S).pull (align g)) (X S)
  perm (S : HFinset U) (σ : HPerm U) :
    Ray.Near p ((X (himage σ S)).pull (align (sew σ))) (X S)

private theorem align_mul {U R : Obj.{0}} (g h : HPerm (Packet U)) :
    align (R := R) (hpermMul g h) = hpermMul (align (R := R) g) (align (R := R) h) := by
  have hall : ∀ x : Tape U R, hpermApply (align (R := R) (hpermMul g h)) x =
      hpermApply (hpermMul (align (R := R) g) (align (R := R) h)) x := fun x => by
    apply arr_ext; intro r
    rw [align_apply, hpermApply_mul, hpermApply_mul, align_apply, align_apply]
  exact hperm_ext hall

private theorem align_one {U R : Obj.{0}} :
    align (R := R) (hpermOne (Packet U)) = hpermOne (Tape U R) := by
  apply hperm_ext; intro x; apply arr_ext; intro r
  rw [align_apply, hpermApply_one, hpermApply_one]

/-- Stage-level word invariance: if a word of length `n` has every letter preserving `X`,
    then the whole word preserves `X` (via `ray_chain`). -/
theorem ray_word_at {U R : Obj.{0}} [HFinite U] [HFinite R]
    [HFinite (Tape U R)] [Testable (Tape U R)] [Nonempty (Tape U R)]
    {V : C.Obj} {pos : 0 < V.dim} {p : G.R}
    {X : (room (Tape U R) pos).Ray}
    {j : Stage} {α : Sample → Type} {ns : Sample → ℕ}
    (hU : U.token = g j α) {n : Hy ℕ} (hn : n = germ j ns)
    (mn : W1.Grow p.val (hnatToReal n) 1)
    (ws : ∀ k, Fin (ns k) → Local.Op (α k))
    (step : ∀ (i : HFin n),
      let gi : HPerm (Packet U) :=
        let t := exists_pay ((tok_payload i).trans (fin_token hn))
        pack (permTok (arrTok (atStage hU t.choose) (fixedTok Bool t.choose.stage)))
          (fun k => ws (t.choose k) (t.choose_spec.choose k))
      Ray.Near p (X.pull (align gi)) X) :
    let gword : HPerm (Packet U) :=
      pack (permTok (arrTok hU (fixedTok Bool j))) (fun k => Lookup.word (ws k))
    Ray.Near p (X.pull (align gword)) X := by
  intro gword
  have hP := arrTok hU (fixedTok Bool j)
  -- Define suffix word `suf (m : Hy ℕ) : HPerm (Packet U)` applying `ws k` for indices `≥ m`!
  let sufFn (k : Sample) (m : ℕ) : Local.Op (α k) :=
    (List.ofFn (fun idx : Fin (ns k) => if m ≤ idx.val then ws k idx else 1)).prod
  have hsuf_zero (k : Sample) : sufFn k 0 = Lookup.word (ws k) := by
    simp only [sufFn, Lookup.word, Nat.zero_le, ite_true]
  have hsuf_end (k : Sample) : sufFn k (ns k) = 1 := by
    dsimp only [sufFn]
    have hconst : ∀ {n : ℕ}, (List.ofFn (fun _ : Fin n => (1 : Local.Op (α k)))).prod = 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [List.ofFn_succ, List.prod_cons, one_mul, ih]
    have h1 : (fun idx : Fin (ns k) => if ns k ≤ idx.val then ws k idx else 1) = fun _ => 1 := by
      funext idx; exact if_neg (not_le_of_gt idx.isLt)
    rw [h1]; exact hconst
  have hsuf_step (k : Sample) (i : Fin (ns k)) :
      sufFn k i.val = ws k i * sufFn k (i.val + 1) := by
    dsimp only [sufFn]
    have hgen : ∀ {n : ℕ} (f : Fin n → Local.Op (α k)) (i : Fin n),
        (List.ofFn (fun idx : Fin n => if i.val ≤ idx.val then f idx else 1)).prod =
        f i * (List.ofFn (fun idx : Fin n => if i.val + 1 ≤ idx.val then f idx else 1)).prod := by
      intro n
      induction n with
      | zero => intro f i; exact i.elim0
      | succ n ih =>
        intro f i
        rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.val_zero, Nat.zero_le, ite_true, Fin.val_succ,
            show ¬ (0 + 1 ≤ 0) by omega, ite_false, one_mul]
          congr 1
        · intro j
          have h1 : (fun idx : Fin n => if j.succ.val ≤ idx.succ.val then f idx.succ else 1) =
              (fun idx : Fin n => if j.val ≤ idx.val then f idx.succ else 1) := by
            funext idx; simp
          have h2 : (fun idx : Fin n => if j.succ.val + 1 ≤ idx.succ.val then f idx.succ else 1) =
              (fun idx : Fin n => if j.val + 1 ≤ idx.val then f idx.succ else 1) := by
            funext idx; simp
          rw [if_neg (by simp [Fin.val_succ]), if_neg (by simp [Fin.val_succ]), one_mul, one_mul, h1, h2]
          exact ih (fun idx => f idx.succ) j
    exact hgen (ws k) i
  let sufArr : Arr (fixed ℕ) (HPerm (Packet U)) :=
    pack (arrTok (fixedTok ℕ j) (permTok hP)) sufFn
  have hsuf_pay : payload sufArr = pay j sufFn := payPack _ _
  let suf (m : Hy ℕ) : HPerm (Packet U) := ieval sufArr m
  let fam (m : Hy ℕ) : (room (Tape U R) pos).Ray := X.pull (align (suf m))
  have hfam_leg : LegalRayFam (I := HFin (n + 1)) (fun i => fam (hval i)) := by
    have hact_int : IsInternal (A := ProdObj (HFin (n + 1)) (Tape U R)) (B := Tape U R)
        (fun q => hpermApply (align (suf (hval (ifst q)))) (isnd q)) := by
      obtain ⟨j3, B3, hR3⟩ := obj_single_tok R
      let r1 := Reidx.grow (Stage.le_joint_left j j3)
      let r2 := Reidx.grow (Stage.le_joint_right j j3)
      have hU' := atStage hU r1
      have hR' := atStage hR3 r2
      have hP' := arrTok hU' (fixedTok Bool r1.stage)
      have hT' := arrTok hR' hP'
      have hn1 : n + 1 = germ r1.stage (fun k => ns (r1 k) + 1) := by
        rw [reindexNat hn r1, show (1 : Hy ℕ) = germ r1.stage (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
        exact hyMap₂_germ (· + ·) _ _ _
      let actFn (k : Sample) (p : Fin (ns (r1 k) + 1) × (B3 (r2 k) → α (r1 k) → Bool))
          (r : B3 (r2 k)) : α (r1 k) → Bool := sufFn (r1 k) p.1.val (p.2 r)
      let actArr : Arr (ProdObj (HFin (n + 1)) (Tape U R)) (Tape U R) :=
        pack (arrTok (prodTok (fin_token hn1) hT') hT') actFn
      have hact_pay : payload actArr = pay r1.stage actFn := payPack _ _
      refine ⟨actArr, funext fun q => ?_⟩
      apply arr_ext; intro r0
      rw [align_apply]
      obtain ⟨q1, i1, hi1⟩ := exists_pay ((tok_payload (ifst q)).trans (fin_token hn1))
      obtain ⟨q2, x2, hx2⟩ := exists_pay ((tok_payload (isnd q)).trans (atStage hT' q1))
      obtain ⟨q3, r3, hr3⟩ := exists_pay ((tok_payload r0).trans (atStage (atStage hR' q1) q2))
      let qc := (q1.comp q2).comp q3
      have hq_pay : payload q = pay qc.stage (fun k => (i1 (q2 (q3 k)), x2 (q3 k))) := by
        rw [← ipair_eta q]
        exact ipair_pay (payAt (payAt hi1.symm q2) q3) (payAt hx2.symm q3)
      have hev_act := evalPay (atStage hT' qc) (payAt hact_pay qc) hq_pay
      have hev_act_r := evalPay (atStage hP' qc) hev_act hr3.symm
      have hv_i : hval (ifst q) = germ qc.stage (fun k => (i1 (q2 (q3 k))).val) :=
        valPay (reindexNat hn1 qc) (payAt (payAt hi1.symm q2) q3)
      have hsuf_ev := evalPay (permTok (atStage hP' qc)) (payAt (payAt hsuf_pay r1) qc)
        (payFixed (hval (ifst q)) hv_i)
      have hxr := evalPay (atStage hP' qc) (payAt hx2.symm q3) hr3.symm
      have hperm_xr := PlayBand.permPay hsuf_ev hxr
      exact payload_inj (hperm_xr.trans hev_act_r.symm)
    intro Q v l hv hl
    dsimp only [room] at l hl
    obtain ⟨w, hw⟩ := StackOps.internal_ipair hv hl
    have hcomp := internalComp hact_int ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := hcomp
    have hEq (q : Q) : hpermApply (align (suf (hval (v q)))) (l q) = ieval u q := by
      have hwq : ieval w q = ipair (v q) (l q) := (congrFun hw q).symm
      rw [← congrFun hu q, hwq, ifst_ipair, isnd_ipair]
    have hX := X.legal Q u
    refine ⟨?_, fun q => hX.2.choose q, hX.2.choose_spec.1, fun q => ?_⟩
    · intro P wP tP htP
      have h1 := hX.1 P wP tP htP
      have heq : (fun p => Law.code ((fam (hval (v (ieval wP p))) (l (ieval wP p))).cut (tP p)).zone) =
          fun p => Law.code ((X (ieval u (ieval wP p))).cut (tP p)).zone := by
        funext p
        change Law.code ((X (hpermApply (align (suf (hval (v (ieval wP p))))) (l (ieval wP p)))).cut (tP p)).zone = _
        have heq1 : (hpermApply (align (suf (hval (v (ieval wP p))))) (l (ieval wP p)) : Tape U R) = ieval u (ieval wP p) :=
          hEq (ieval wP p)
        exact congrArg (fun x : Tape U R => Law.code ((X x).cut (tP p)).zone) heq1
      change C.zoneSpace.plot (I := P) (fun p => Law.code ((fam (hval (v (ieval wP p))) (l (ieval wP p))).cut (tP p)).zone)
      rw [heq]; exact h1
    · change Grained (X (hpermApply (align (suf (hval (v q)))) (l q))).cut _
      have heq1 : (hpermApply (align (suf (hval (v q)))) (l q) : Tape U R) = ieval u q := hEq q
      exact (congrArg (fun x : Tape U R => R12EngineLift.Grained (X x).cut (hX.2.choose q)) heq1).mpr (hX.2.choose_spec.2 q)
  have hchain : Ray.Near p (fam 0) (fam n) := by
    refine ray_chain hfam_leg mn fun i => ?_
    let t := exists_pay ((tok_payload i).trans (fin_token hn))
    let gi : HPerm (Packet U) :=
      pack (permTok (arrTok (atStage hU t.choose) (fixedTok Bool t.choose.stage)))
        (fun k => ws (t.choose k) (t.choose_spec.choose k))
    have hgi_pay : payload gi = pay t.choose.stage (fun k => ws (t.choose k) (t.choose_spec.choose k)) :=
      payPack _ _
    have hs_eq : suf (hval i) = hpermMul gi (suf (hval i + 1)) := by
      have hi_pay : payload i = pay t.choose.stage t.choose_spec.choose := t.choose_spec.choose_spec.symm
      have hv1 : hval i = germ t.choose.stage (fun k => (t.choose_spec.choose k).val) :=
        valPay (reindexNat hn t.choose) hi_pay
      have hv2 : hval i + 1 = germ t.choose.stage (fun k => (t.choose_spec.choose k).val + 1) := by
        rw [hv1, show (1 : Hy ℕ) = germ t.choose.stage (fun _ => (1 : ℕ)) from (germ_const _ _).symm]
        exact hyMap₂_germ (· + ·) _ _ _
      have he1 := evalPay (permTok (atStage hP t.choose)) (payAt hsuf_pay t.choose) (payFixed (hval i) hv1)
      have he2 := evalPay (permTok (atStage hP t.choose)) (payAt hsuf_pay t.choose) (payFixed (hval i + 1) hv2)
      apply hperm_ext; intro x
      obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans (atStage hP t.choose))
      have hl := PlayBand.permPay (payAt he1 q) hxs.symm
      have hr1 := PlayBand.permPay (payAt he2 q) hxs.symm
      have hr2 := PlayBand.permPay (payAt hgi_pay q) hr1
      rw [hpermApply_mul]
      apply payload_inj
      refine hl.trans ((pay_eq.mpr (Eventually.of_forall fun k => ?_)).trans hr2.symm)
      rw [hsuf_step (t.choose (q k)) (t.choose_spec.choose (q k))]; rfl
    change Ray.Near p (X.pull (align (suf (hval i)))) (X.pull (align (suf (hval i + 1))))
    rw [hs_eq, align_mul, Ray.pull_mul]
    exact (step i).pull (align (suf (hval i + 1)))
  have h0 : suf 0 = gword := by
    have h0_eq : (0 : Hy ℕ) = germ j (fun _ => (0 : ℕ)) := (germ_const _ _).symm
    have he := evalPay (permTok hP) hsuf_pay (payFixed (0 : Hy ℕ) h0_eq)
    have hgword_pay : payload gword = pay j (fun k => Lookup.word (ws k)) := payPack _ _
    exact payload_inj (he.trans ((pay_eq.mpr (Eventually.of_forall fun k => hsuf_zero k)).trans hgword_pay.symm))
  have hn_eq : suf n = hpermOne (Packet U) := by
    have he := evalPay (permTok hP) hsuf_pay (payFixed n hn)
    apply hperm_ext; intro x
    obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans hP)
    rw [hpermApply_one]
    exact payload_inj ((PlayBand.permPay (payAt he q) hxs.symm).trans
      ((pay_eq.mpr (Eventually.of_forall fun k => by rw [hsuf_end]; rfl)).trans hxs))
  change Ray.Near p (X.pull (align (suf 0))) (X.pull (align (suf n))) at hchain
  rwa [h0, hn_eq, align_one, Ray.pull_one] at hchain

private theorem scriptAt_transfer {X1 X2 Y1 Y2 : Type} (hX : X1 = X2) (hY : Y1 = Y2) {m : ℕ}
    {src1 : Finset (Local.Op X1)} {src2 : Finset (Local.Op X2)}
    {dst1 : Finset (Local.Op Y1)} {dst2 : Finset (Local.Op Y2)}
    (hs : (⟨Finset (Local.Op X1), src1⟩ : GermKit.D.{0}) = ⟨Finset (Local.Op X2), src2⟩)
    (hd : (⟨Finset (Local.Op Y1), dst1⟩ : GermKit.D.{0}) = ⟨Finset (Local.Op Y2), dst2⟩)
    (h : ScriptAt src2 dst2 m) : ScriptAt src1 dst1 m := by
  subst hX; subst hY
  cases hs; cases hd; exact h

private theorem mem_finset_pay_iff {U : Obj.{0}} {j : Stage} {B : Sample → Type}
    (_hU : U.token = g j B) {u : U} {us : ∀ k, B k} (hu : payload u = pay j us)
    {r : HFinset U} {rs : ∀ k, Finset (B k)} (hr : payload r = pay j rs) :
    HFinset.mem u r ↔ ∀ᶠ k in base j, us k ∈ rs k :=
  memPay hu hr

private theorem preserves_pay_iff {I : Obj.{0}} {j : Stage} {A : Sample → Type}
    (hI : I.token = g j A) {gOp : HPerm (Packet I)} {gs : ∀ k, Local.Op (A k)}
    (hg : payload gOp = pay j gs) {s : HFinset I} {ss : ∀ k, Finset (A k)}
    (hs : payload s = pay j ss) :
    Preserves gOp s ↔ ∀ᶠ k in base j, Local.Pres (ss k) (gs k) := by
  have hfwd : ∀ (f : HPerm (Packet I)) (fs : ∀ k, Local.Op (A k)),
      payload f = pay j fs →
      ((∀ x y : Packet I, (∀ i : I, HFinset.mem i s → ieval x i = ieval y i) →
        ∀ i : I, HFinset.mem i s → ieval (hpermApply f x) i = ieval (hpermApply f y) i) ↔
      (∀ᶠ k in base j, ∀ x y : Local.Bits (A k), (∀ i ∈ ss k, x i = y i) →
        ∀ i ∈ ss k, fs k x i = fs k y i)) := by
    intro f fs hf
    constructor
    · intro hpres
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun k => Classical.em
          (∀ x y : Local.Bits (A k), (∀ i ∈ ss k, x i = y i) → ∀ i ∈ ss k, fs k x i = fs k y i))
      apply hor.resolve_right
      intro hbad
      obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
      have hex (k : Sample) : ∃ (x y : Local.Bits (A (q k))),
          (∀ i ∈ ss (q k), x i = y i) ∧ ∃ i ∈ ss (q k), fs (q k) x i ≠ fs (q k) y i := by
        have hk := hq k; push Not at hk; exact hk
      choose xs ys hxy_eq is his hneq using hex
      let x : Packet I := pack (arrTok (atStage hI q) (fixedTok Bool q.stage)) xs
      let y : Packet I := pack (arrTok (atStage hI q) (fixedTok Bool q.stage)) ys
      have hx_pay : payload x = pay q.stage xs := payPack _ _
      have hy_pay : payload y = pay q.stage ys := payPack _ _
      have hagree : ∀ i : I, HFinset.mem i s → ieval x i = ieval y i := by
        intro i hi
        obtain ⟨r, is', his'⟩ := exists_pay ((tok_payload i).trans (atStage hI q))
        have hmem := (memPay his'.symm (payAt (payAt hs q) r)).mp hi
        apply payload_inj
        exact (evalPay (fixedTok Bool r.stage) (payAt hx_pay r) his'.symm).trans
          ((pay_eq.mpr (hmem.mono fun k hk => hxy_eq (r k) _ hk)).trans
            (evalPay (fixedTok Bool r.stage) (payAt hy_pay r) his'.symm).symm)
      have hres := hpres x y hagree
      let i0 : I := pack (atStage hI q) is
      have hi0_pay : payload i0 = pay q.stage is := payPack _ _
      have hi0_mem : HFinset.mem i0 s := (memPay hi0_pay (payAt hs q)).mpr (Eventually.of_forall his)
      have heq := hres i0 hi0_mem
      have hev1 := evalPay (fixedTok Bool q.stage) (PlayBand.permPay (payAt hf q) hx_pay) hi0_pay
      have hev2 := evalPay (fixedTok Bool q.stage) (PlayBand.permPay (payAt hf q) hy_pay) hi0_pay
      have hsame := pay_eq.mp (hev1.symm.trans ((congrArg payload heq).trans hev2))
      obtain ⟨k, hk⟩ := hsame.exists
      exact hneq k hk
    · intro hev x y hagree i hi
      obtain ⟨q1, xs, hxs⟩ := exists_pay ((tok_payload x).trans (arrTok hI (fixedTok Bool j)))
      obtain ⟨q2, ys, hys⟩ := exists_pay ((tok_payload y).trans (arrTok (atStage hI q1) (fixedTok Bool q1.stage)))
      obtain ⟨q3, is, his⟩ := exists_pay ((tok_payload i).trans (atStage (atStage hI q1) q2))
      let q := (q1.comp q2).comp q3
      have hx_q : payload x = pay q.stage (fun k => xs (q2 (q3 k))) := payAt (payAt hxs.symm q2) q3
      have hy_q : payload y = pay q.stage (fun k => ys (q3 k)) := payAt hys.symm q3
      have hi_q : payload i = pay q.stage is := his.symm
      have hmem_i : ∀ᶠ k in base q.stage, is k ∈ ss (q k) := (memPay hi_q (payAt hs q)).mp hi
      have hag_ev : ∀ᶠ k in base q.stage, ∀ a ∈ ss (q k), xs (q2 (q3 k)) a = ys (q3 k) a := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun k => Classical.em (∀ a ∈ ss (q k), xs (q2 (q3 k)) a = ys (q3 k) a))
        apply hor.resolve_right
        intro hbad
        obtain ⟨r, _, hr⟩ := reindex_of_eventually hbad
        have hex (k : Sample) : ∃ a ∈ ss (q (r k)), xs (q2 (q3 (r k))) a ≠ ys (q3 (r k)) a := by
          have hk := hr k; push Not at hk; exact hk
        choose as has hne using hex
        let a0 : I := pack (atStage (atStage hI q) r) as
        have ha0_pay : payload a0 = pay r.stage as := payPack _ _
        have ha0_mem : HFinset.mem a0 s := (memPay ha0_pay (payAt (payAt hs q) r)).mpr (Eventually.of_forall has)
        have heq := hagree a0 ha0_mem
        have h1 := evalPay (fixedTok Bool r.stage) (payAt hx_q r) ha0_pay
        have h2 := evalPay (fixedTok Bool r.stage) (payAt hy_q r) ha0_pay
        have hsame := pay_eq.mp (h1.symm.trans ((congrArg payload heq).trans h2))
        obtain ⟨k, hk⟩ := hsame.exists
        exact hne k hk
      have hpres_q := (reidx_ev q).mpr hev
      have hev1 := evalPay (fixedTok Bool q.stage) (PlayBand.permPay (payAt hf q) hx_q) hi_q
      have hev2 := evalPay (fixedTok Bool q.stage) (PlayBand.permPay (payAt hf q) hy_q) hi_q
      apply payload_inj
      refine hev1.trans ((pay_eq.mpr ?_).trans hev2.symm)
      filter_upwards [hpres_q, hag_ev, hmem_i] with k hp ha hm
      exact hp _ _ ha _ hm
  -- Also characterize `hpermInv gOp` at stage `j`!
  have hinv_pay : payload (hpermInv gOp) = pay j (fun k => (gs k).symm) := by
    let gInv : HPerm (Packet I) := pack (packetTok hI) (fun k => (gs k).symm)
    have hmul : hpermMul gOp gInv = hpermOne (Packet I) := by
      apply hperm_ext; intro x
      obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans (arrTok hI (fixedTok Bool j)))
      rw [hpermApply_mul, hpermApply_one]
      have h1 := PlayBand.permPay (payAt (payPack (packetTok hI) (fun k => (gs k).symm)) q) hxs.symm
      have h2 := PlayBand.permPay (payAt hg q) h1
      exact payload_inj (h2.trans ((pay_eq.mpr (Eventually.of_forall fun k => Equiv.apply_symm_apply _ _)).trans hxs))
    have heq : hpermInv gOp = gInv := by
      calc hpermInv gOp = hpermMul (hpermInv gOp) (hpermOne (Packet I)) := (hperm_mul_one _).symm
        _ = hpermMul (hpermInv gOp) (hpermMul gOp gInv) := by rw [hmul]
        _ = hpermMul (hpermMul (hpermInv gOp) gOp) gInv := (hperm_mul_assoc _ _ _).symm
        _ = hpermMul (hpermOne (Packet I)) gInv := by rw [hperm_inv_mul]
        _ = gInv := hperm_one_mul _
    rw [heq]; exact payPack _ _
  have h1 := hfwd gOp gs hg
  have h2 := hfwd (hpermInv gOp) (fun k => (gs k).symm) hinv_pay
  constructor
  · intro hp
    have hp1 : ∀ x y : Packet I, (∀ i, HFinset.mem i s → ieval x i = ieval y i) →
        ∀ i, HFinset.mem i s → ieval (hpermApply gOp x) i = ieval (hpermApply gOp y) i :=
      fun x y h => (hp x y).mpr h
    have hp2 : ∀ x y : Packet I, (∀ i, HFinset.mem i s → ieval x i = ieval y i) →
        ∀ i, HFinset.mem i s → ieval (hpermApply (hpermInv gOp) x) i = ieval (hpermApply (hpermInv gOp) y) i :=
      fun x y h => (hp (hpermApply (hpermInv gOp) x) (hpermApply (hpermInv gOp) y)).mp (by
        intro i hi; rw [← hpermApply_mul, ← hpermApply_mul, hperm_mul_inv, hpermApply_one, hpermApply_one]; exact h i hi)
    filter_upwards [h1.mp hp1, h2.mp hp2] with k hk1 hk2 x y
    constructor
    · intro hxy i hi
      have h' := hk2 (gs k x) (gs k y) hxy i hi
      simpa only [Equiv.symm_apply_apply] using h'
    · exact hk1 x y
  · intro hev x y
    have h1' : ∀ᶠ k in base j, ∀ a b : Local.Bits (A k), (∀ i ∈ ss k, a i = b i) → ∀ i ∈ ss k, gs k a i = gs k b i :=
      hev.mono fun k hk a b h => (hk a b).mpr h
    have h2' : ∀ᶠ k in base j, ∀ a b : Local.Bits (A k), (∀ i ∈ ss k, a i = b i) → ∀ i ∈ ss k, (gs k).symm a i = (gs k).symm b i :=
      hev.mono fun k hk a b h => (hk ((gs k).symm a) ((gs k).symm b)).mp (by simpa only [Equiv.apply_symm_apply] using h)
    constructor
    · intro hxy i hi
      have h' := h2.mpr h2' (hpermApply gOp x) (hpermApply gOp y) hxy i hi
      rwa [← hpermApply_mul, ← hpermApply_mul, hperm_inv_mul, hpermApply_one, hpermApply_one] at h'
    · exact h1.mpr h1' x y

/-- Stage-level echo invariance from `RepresentativeScripts` (`Lookup/Activate.lean`). -/
theorem Keyed.echo_at_stage {U R I : Obj.{0}} [fi : HFinite I] [fu : HFinite U] [HFinite R]
    [HFinite (Tape U R)] [Testable (Tape U R)] [Nonempty (Tape U R)] {V : C.Obj} {pos : 0 < V.dim}
    {p : G.R} {source : Menu I} {menu : Menu U} {m n : Hy ℕ}
    {X : HFinset U → (room (Tape U R) pos).Ray}
    (k : Keyed p menu X) (scripts : RepresentativeScripts source menu m)
    (short : W1.Grow p.val (hnatToReal (hlength m (hcard I))) 1)
    {j : Stage} {A B : Sample → Type} {ns : Sample → ℕ}
    (hI : I.token = g j A) (hU : U.token = g j B) (hn : n = germ j ns)
    (e : ∀ a, Fin (ns a) × A a ↪ B a)
    (slot : Arr (ProdObj (HFin n) I) U) (hslot : payload slot = pay j (fun a p => e a p))
    (many : m * (m + 1) + hcard I ≤ n) (small : W1.Grow p.val (hnatToReal n) 1)
    {gOp : HPerm (Packet I)} {gs : ∀ a, Local.Op (A a)} (hgOp : payload gOp = pay j gs)
    (req : HFinset.mem gOp source)
    (r : HFinset U) (s : HFinset I)
    (hit : ∀ (j0 : HFin n) (i : I), HFinset.mem (ieval slot (ipair j0 i)) r ↔ HFinset.mem i s)
    (pres : Preserves gOp s) :
    let echoOp : HPerm (Packet U) := pack (packetTok hU) (fun a => Local.echo (e a) (gs a))
    Ray.Near p ((X r).pull (align echoOp)) (X r) := by
  intro echoOp
  by_cases hne : ∃ i : I, HFinset.mem i s
  · -- Nonempty `s`: combine `scripts` stage with `j` and apply `ray_word_at` twice (outer over `n`, inner over `hlength m |I|`)!
    rcases scripts with ⟨_, jS, AS, BS, msS, srcS, dstS, hIS, hUS, hmS, hsrcS, hdstS, hscrS⟩
    let q1 := Reidx.grow (Stage.le_joint_left j jS)
    let q2 := Reidx.grow (Stage.le_joint_right j jS)
    have hI_eq : ∀ᶠ a in base q1.stage, A (q1 a) = AS (q2 a) :=
      GermKit.geq.mp ((atStage hI q1).symm.trans (atStage hIS q2))
    have hU_eq : ∀ᶠ a in base q1.stage, B (q1 a) = BS (q2 a) :=
      GermKit.geq.mp ((atStage hU q1).symm.trans (atStage hUS q2))
    have hI1 := atStage hI q1
    have hU1 := atStage hU q1
    have hn1 := reindexNat hn q1
    obtain ⟨rR, rs, hrs⟩ := exists_pay ((tok_payload r).trans (finsetTok hU1))
    obtain ⟨rS, ss, hss⟩ := exists_pay ((tok_payload s).trans (finsetTok (atStage hI1 rR)))
    obtain ⟨rSrc, src1, hsrc1⟩ := exists_pay ((tok_payload source).trans (finsetTok (packetTok (atStage (atStage hI1 rR) rS))))
    obtain ⟨rDst, dst1, hdst1⟩ := exists_pay ((tok_payload menu).trans (finsetTok (packetTok (atStage (atStage (atStage hU1 rR) rS) rSrc))))
    let qc := ((rR.comp rS).comp rSrc).comp rDst
    let qA := q1.comp qc
    let qB := q2.comp qc
    have hIq := atStage hI qA
    have hUq := atStage hU qA
    have hnq := reindexNat hn qA
    have hmq : m = germ qc.stage (fun a => msS (qB a)) := reindexNat hmS qB
    have hgs_q : payload gOp = pay qc.stage (fun a => gs (qA a)) := payAt hgOp qA
    have hslot_q : payload slot = pay qc.stage (fun a p => e (qA a) p) := payAt hslot qA
    have hrs_q : payload r = pay qc.stage (fun a => rs (rS (rSrc (rDst a)))) := payAt (payAt (payAt hrs.symm rS) rSrc) rDst
    have hss_q : payload s = pay qc.stage (fun a => ss (rSrc (rDst a))) := payAt (payAt hss.symm rSrc) rDst
    have hsrc_q : payload source = pay qc.stage (fun a => src1 (rDst a)) := payAt hsrc1.symm rDst
    have hdst_q : payload menu = pay qc.stage dst1 := hdst1.symm
    have hsrc_eq : ∀ᶠ a in base qc.stage,
        (⟨Finset (Local.Op (A (qA a))), src1 (rDst a)⟩ : D.{0}) = ⟨Finset (Local.Op (AS (qB a))), srcS (qB a)⟩ :=
      GermKit.geq.mp (hsrc_q.symm.trans (payAt hsrcS qB))
    have hdst_eq : ∀ᶠ a in base qc.stage,
        (⟨Finset (Local.Op (B (qA a))), dst1 a⟩ : D.{0}) = ⟨Finset (Local.Op (BS (qB a))), dstS (qB a)⟩ :=
      GermKit.geq.mp (hdst_q.symm.trans (payAt hdstS qB))
    have hmem_src : ∀ᶠ a in base qc.stage, gs (qA a) ∈ src1 (rDst a) := (memPay hgs_q hsrc_q).mp req
    have hpres_ev : ∀ᶠ a in base qc.stage, Local.Pres (ss (rSrc (rDst a))) (gs (qA a)) :=
      (preserves_pay_iff hIq hgs_q hss_q).mp pres
    have hhit_ev : ∀ᶠ a in base qc.stage,
        ∀ (j0 : Fin (ns (qA a))) (i0 : A (qA a)), e (qA a) (j0, i0) ∈ rs (rS (rSrc (rDst a))) ↔ i0 ∈ ss (rSrc (rDst a)) := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim qc.stage))).mp
        (Eventually.of_forall fun a => Classical.em
          (∀ (j0 : Fin (ns (qA a))) (i0 : A (qA a)), e (qA a) (j0, i0) ∈ rs (rS (rSrc (rDst a))) ↔ i0 ∈ ss (rSrc (rDst a))))
      apply hor.resolve_right
      intro hbad
      obtain ⟨rB, _, hrB⟩ := reindex_of_eventually hbad
      have hex (a : Sample) : ∃ (j0 : Fin (ns (qA (rB a)))) (i0 : A (qA (rB a))),
          ¬ (e (qA (rB a)) (j0, i0) ∈ rs (rS (rSrc (rDst (rB a)))) ↔ i0 ∈ ss (rSrc (rDst (rB a)))) := by
        have ha := hrB a
        rw [not_forall] at ha
        obtain ⟨j0, hj0⟩ := ha
        rw [not_forall] at hj0
        exact ⟨j0, hj0⟩
      choose j0s i0s hnot using hex
      let j0 : HFin n := pack (fin_token (reindexNat hnq rB)) j0s
      let i0 : I := pack (atStage hIq rB) i0s
      have hj0_pay : payload j0 = pay rB.stage j0s := payPack _ _
      have hi0_pay : payload i0 = pay rB.stage i0s := payPack _ _
      have hzip : payload (ipair j0 i0) = pay rB.stage (fun a => (j0s a, i0s a)) :=
        ipair_pay hj0_pay hi0_pay
      have hev := evalPay (atStage hUq rB) (payAt hslot_q rB) hzip
      have hl : HFinset.mem (ieval slot (ipair j0 i0)) r ↔ ∀ᶠ a in base rB.stage, e (qA (rB a)) (j0s a, i0s a) ∈ rs (rS (rSrc (rDst (rB a)))) :=
        memPay hev (payAt hrs_q rB)
      have hr : HFinset.mem i0 s ↔ ∀ᶠ a in base rB.stage, i0s a ∈ ss (rSrc (rDst (rB a))) :=
        memPay hi0_pay (payAt hss_q rB)
      have hiff := hit j0 i0
      rw [hl, hr] at hiff
      -- Split on whether `HFinset.mem i0 s` holds via ultrafilter!
      by_cases hi0 : ∀ᶠ a in base rB.stage, i0s a ∈ ss (rSrc (rDst (rB a)))
      · have he_in := hiff.mpr hi0
        obtain ⟨a, ha1, ha2⟩ := (hi0.and he_in).exists
        exact hnot a (iff_of_true ha2 ha1)
      · have hi0_not : ∀ᶠ a in base rB.stage, i0s a ∉ ss (rSrc (rDst (rB a))) :=
          ((Ultrafilter.eventually_or (f := uf.map (trim rB.stage))).mp
            (Eventually.of_forall fun a => Classical.em (i0s a ∈ ss (rSrc (rDst (rB a)))))).resolve_left hi0
        have he_not : ∀ᶠ a in base rB.stage, e (qA (rB a)) (j0s a, i0s a) ∉ rs (rS (rSrc (rDst (rB a)))) :=
          ((Ultrafilter.eventually_or (f := uf.map (trim rB.stage))).mp
            (Eventually.of_forall fun a => Classical.em (e (qA (rB a)) (j0s a, i0s a) ∈ rs (rS (rSrc (rDst (rB a))))))).resolve_left
              (fun h => hi0 (hiff.mp h))
        obtain ⟨a, ha1, ha2⟩ := (hi0_not.and he_not).exists
        exact hnot a (iff_of_false ha2 ha1)
    have hne_ev : ∀ᶠ a in base qc.stage, (ss (rSrc (rDst a))).Nonempty := by
      obtain ⟨i0, hi0⟩ := hne
      obtain ⟨rI, i0s, hi0s⟩ := exists_pay ((tok_payload i0).trans hIq)
      have hm := (memPay hi0s.symm (payAt hss_q rI)).mp hi0
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim qc.stage))).mp
        (Eventually.of_forall fun a => Classical.em (ss (rSrc (rDst a))).Nonempty)
      apply hor.resolve_right
      intro hemp
      have hbad := ((reidx_ev rI).mpr hemp).and hm
      obtain ⟨a, ha1, ha2⟩ := hbad.exists
      exact ha1 ⟨i0s a, ha2⟩
    have hmany_ev : ∀ᶠ a in base qc.stage, msS (qB a) * (msS (qB a) + 1) + Nat.card (A (qA a)) ≤ ns (qA a) := by
      have hm1 := many
      have hcard_q : hcard I = germ qc.stage (fun i => Nat.card (A (qA i))) := cardAt hIq
      have hnq' : n = germ qc.stage (fun k => ns (qA k)) := hnq
      rw [hmq, hcard_q, hnq'] at hm1
      have h1 : (1 : Hy ℕ) = germ qc.stage (fun _ => 1) := (germ_const _ _).symm
      rw [h1] at hm1
      change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) (hyMap₂ (· * ·) _ (hyMap₂ (· + ·) _ _)) _) _ at hm1
      simp only [hyMap₂_germ] at hm1
      exact (hyPred₂_iff (· ≤ ·)).mp hm1
    have hfinA : ∀ᶠ a in base qc.stage, Finite (A (qA a)) := (finiteAt hIq).mp fi.out
    have hfinB : ∀ᶠ a in base qc.stage, Finite (B (qA a)) := (finiteAt hUq).mp fu.out
    have hcard_r_ev : ∀ᶠ a in base qc.stage, msS (qB a) * (msS (qB a) + 1) + Nat.card (A (qA a)) ≤ (rs (rS (rSrc (rDst a)))).card := by
      filter_upwards [hmany_ev, hne_ev, hhit_ev] with a hma ⟨i0, hi0⟩ hhi
      refine hma.trans ?_
      have hinj : Function.Injective (fun j0 : Fin (ns (qA a)) =>
          (⟨e (qA a) (j0, i0), (hhi j0 i0).mpr hi0⟩ : {x // x ∈ rs (rS (rSrc (rDst a)))})) :=
        fun j1 j2 heq => congrArg Prod.fst ((e (qA a)).injective (congrArg Subtype.val heq))
      have hc := Fintype.card_le_of_injective _ hinj
      simpa only [Fintype.card_fin, Fintype.card_coe] using hc
    have hscr_ev : ∀ᶠ a in base qc.stage, ScriptAt (src1 (rDst a)) (dst1 a) (msS (qB a)) := by
      filter_upwards [(reidx_ev qc).mpr hI_eq, (reidx_ev qc).mpr hU_eq, hsrc_eq, hdst_eq] with a hA hB hs1 hd1
      exact scriptAt_transfer hA hB hs1 hd1 (hscrS (qB a))
    have hall_ev := hscr_ev.and (hmem_src.and (hhit_ev.and (hcard_r_ev.and hpres_ev)))
    obtain ⟨qF, _, hqF⟩ := reindex_of_eventually hall_ev
    -- Now at stage `qF.stage`, `Local.echo (e (qA (qF a))) (gs (qA (qF a)))` is literally
    -- `Lookup.word (fun j0 => Local.localize (slotEmb a j0) (gs (qA (qF a))))`!
    let qTot := qA.comp qF
    have hIT := atStage hI qTot
    have hUT := atStage hU qTot
    have hnT := reindexNat hn qTot
    have hmT : m = germ qF.stage (fun a => msS (qB (qF a))) := reindexNat hmq qF
    let slotEmb (a : Sample) (j0 : Fin (ns (qTot a))) : A (qTot a) ↪ B (qTot a) :=
      ⟨fun i0 => e (qTot a) (j0, i0), fun _ _ heq => congrArg Prod.snd ((e (qTot a)).injective heq)⟩
    have hword_eq : echoOp = pack (packetTok hUT)
        (fun a => Lookup.word (fun j0 : Fin (ns (qTot a)) => Local.localize (slotEmb a j0) (gs (qTot a)))) := by
      apply payload_inj
      exact (payAt (payPack _ _) qTot).trans (payPack _ _).symm
    rw [hword_eq]
    refine ray_word_at hUT hnT small (fun a j0 => Local.localize (slotEmb a j0) (gs (qTot a))) ?_
    intro j0
    -- For each `j0 : HFin n`, unpack its stage representation and apply `ScriptAt`!
    let t := exists_pay ((tok_payload j0).trans (fin_token hnT))
    let qJ := t.choose
    let j0s := t.choose_spec.choose
    have hstep_all (a : Sample) :
        ∃ (σ : Equiv.Perm (B (qTot (qJ a))))
          (w : Fin (Lookup.length (msS (qB (qF (qJ a)))) (Nat.card (A (qTot (qJ a))))) → Local.Op (B (qTot (qJ a)))),
          (∀ idx, w idx ∈ dst1 (qF (qJ a)) ∧
            Local.Pres ((rs (rS (rSrc (rDst (qF (qJ a)))))).map σ.toEmbedding) (w idx) ∧
            ∀ x u, u ∉ (rs (rS (rSrc (rDst (qF (qJ a)))))).map σ.toEmbedding → w idx x u = x u) ∧
          ∀ x u, u ∈ rs (rS (rSrc (rDst (qF (qJ a))))) →
            Lookup.word w (Local.move σ x) (σ u) = Local.localize (slotEmb (qJ a) (j0s a)) (gs (qTot (qJ a))) x u := by
      obtain ⟨hscr, hmem, hhit, hcard, hpr⟩ := hqF (qJ a)
      exact hscr (gs (qTot (qJ a))) hmem (slotEmb (qJ a) (j0s a))
        (rs (rS (rSrc (rDst (qF (qJ a)))))) (ss (rSrc (rDst (qF (qJ a)))))
        (fun i0 => hhit (j0s a) i0) hcard hpr
    choose σs ws hws_ok hws_eq using hstep_all
    let hUJ := atStage hUT qJ
    let hIJ := atStage hIT qJ
    let σ : HPerm U := pack (permTok hUJ) σs
    have hσ_pay : payload σ = pay qJ.stage σs := payPack _ _
    let L : Hy ℕ := hlength m (hcard I)
    have hL : L = germ qJ.stage (fun a => Lookup.length (msS (qB (qF (qJ a)))) (Nat.card (A (qTot (qJ a))))) := by
      unfold L hlength
      rw [reindexNat hmT qJ, cardAt hIJ]
      exact hyMap₂_germ Lookup.length _ _ _
    let wWord : HPerm (Packet U) := pack (packetTok hUJ) (fun a => Lookup.word (ws a))
    have hw_near : Ray.Near p ((X (himage σ r)).pull (align wWord)) (X (himage σ r)) := by
      refine ray_word_at hUJ hL short ws fun idx => ?_
      let tW := exists_pay ((tok_payload idx).trans (fin_token hL))
      let qW := tW.choose
      let idxs := tW.choose_spec.choose
      let gIdx : HPerm (Packet U) := pack (packetTok (atStage hUJ qW)) (fun a => ws (qW a) (idxs a))
      have hgIdx_pay : payload gIdx = pay qW.stage (fun a => ws (qW a) (idxs a)) := payPack _ _
      have hgIdx_mem : HFinset.mem gIdx menu :=
        (memPay hgIdx_pay (payAt (payAt hdst_q (qF.comp qJ)) qW)).mpr
          (Eventually.of_forall fun a => (hws_ok (qW a) (idxs a)).1)
      have him_pay : payload (himage σ r) =
          pay qW.stage (fun a => (rs (rS (rSrc (rDst (qF (qJ (qW a))))))).map (σs (qW a)).toEmbedding) := by
        -- Prove `himage σ r = pack (finsetTok (atStage hUJ qW)) (...)` via `HFinset.ext` + `mem_himage`!
        let rIm : HFinset U := pack (finsetTok (atStage hUJ qW))
          (fun a => (rs (rS (rSrc (rDst (qF (qJ (qW a))))))).map (σs (qW a)).toEmbedding)
        have hrIm_pay : payload rIm = pay qW.stage
            (fun a => (rs (rS (rSrc (rDst (qF (qJ (qW a))))))).map (σs (qW a)).toEmbedding) := payPack _ _
        have hEq_im : himage σ r = rIm := by
          apply hfinset_ext (ieval slot (ipair j0 hne.choose)); intro u
          rw [mem_himage]
          obtain ⟨qU, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage hUJ qW))
          rw [memPay hus.symm (payAt hrIm_pay qU)]
          constructor
          · rintro ⟨i0, hi0, rfl⟩
            obtain ⟨qI, i0s, hi0s⟩ := exists_pay ((tok_payload i0).trans (atStage (atStage hUJ qW) qU))
            have hmem0 := (memPay hi0s.symm (payAt (payAt (payAt hrs_q (qF.comp qJ)) qW) (qU.comp qI))).mp hi0
            have hσi0 := PlayBand.permPay (payAt (payAt hσ_pay qW) (qU.comp qI)) hi0s.symm
            have hsame := pay_eq.mp (hσi0.symm.trans (payAt hus.symm qI))
            have h1 : ∀ᶠ a in base qI.stage, us (qI a) ∈
                (rs (rS (rSrc (rDst (qF (qJ (qW (qU (qI a))))))))).map (σs (qW (qU (qI a)))).toEmbedding := by
              filter_upwards [hmem0, hsame] with a hm hs'
              exact Finset.mem_map.mpr ⟨i0s a, hm, hs'⟩
            have hor := (Ultrafilter.eventually_or (f := uf.map (trim qU.stage))).mp
              (Eventually.of_forall fun a => Classical.em
                (us a ∈ (rs (rS (rSrc (rDst (qF (qJ (qW (qU a)))))))).map (σs (qW (qU a))).toEmbedding))
            refine hor.resolve_right fun hbad => ?_
            obtain ⟨a, ha1, ha2⟩ := (((reidx_ev qI).mpr hbad).and h1).exists
            exact ha1 ha2
          · intro hmem
            let i0 : U := pack (atStage (atStage hUJ qW) qU) (fun a => (σs (qW (qU a))).symm (us a))
            have hi0_pay : payload i0 = pay qU.stage (fun a => (σs (qW (qU a))).symm (us a)) := payPack _ _
            refine ⟨i0, (memPay hi0_pay (payAt (payAt hrs_q (qF.comp qJ)) (qW.comp qU))).mpr ?_, payload_inj ?_⟩
            · filter_upwards [hmem] with a ha
              obtain ⟨j, hj, hjeq⟩ := Finset.mem_map.mp ha
              have : (σs (qW (qU a))).symm (us a) = j := by rw [← hjeq]; exact Equiv.symm_apply_apply _ _
              rwa [this]
            · exact (PlayBand.permPay (payAt hσ_pay (qW.comp qU)) hi0_pay).trans
                ((pay_eq.mpr (Eventually.of_forall fun a => Equiv.apply_symm_apply _ _)).trans hus)
        rw [hEq_im]; exact hrIm_pay
      have hgIdx_pure : Pure gIdx (himage σ r) := by
        refine ⟨(preserves_pay_iff (atStage hUJ qW) hgIdx_pay him_pay).mpr
          (Eventually.of_forall fun a => (hws_ok (qW a) (idxs a)).2.1), Or.inr ?_⟩
        intro x u hu
        obtain ⟨qX, xs, hxs⟩ := exists_pay ((tok_payload x).trans (arrTok (atStage hUJ qW) (fixedTok Bool qW.stage)))
        obtain ⟨qU, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage (atStage hUJ qW) qX))
        let qXU := qX.comp qU
        have hnot_mem : ∀ᶠ a in base qXU.stage,
            us a ∉ (rs (rS (rSrc (rDst (qF (qJ (qW (qXU a)))))))).map (σs (qW (qXU a))).toEmbedding := by
          have hor := (Ultrafilter.eventually_or (f := uf.map (trim qXU.stage))).mp
            (Eventually.of_forall fun a => Classical.em
              (us a ∈ (rs (rS (rSrc (rDst (qF (qJ (qW (qXU a)))))))).map (σs (qW (qXU a))).toEmbedding))
          exact hor.resolve_left fun hm => hu ((memPay hus.symm (payAt him_pay qXU)).mpr hm)
        have h1 := evalPay (fixedTok Bool qXU.stage) (PlayBand.permPay (payAt hgIdx_pay qXU) (payAt hxs.symm qU)) hus.symm
        have h2 := evalPay (fixedTok Bool qXU.stage) (payAt hxs.symm qU) hus.symm
        apply payload_inj
        refine h1.trans ((pay_eq.mpr (hnot_mem.mono fun a ha => ?_)).trans h2.symm)
        exact (hws_ok (qW (qXU a)) (idxs (qXU a))).2.2 (xs (qU a)) (us a) ha
      exact k.key (himage σ r) gIdx hgIdx_mem hgIdx_pure
    -- Combine `k.perm r σ` with `hw_near` and `k.reads r`!
    let gLoc : HPerm (Packet U) :=
      pack (packetTok hUJ) (fun a => Local.localize (slotEmb (qJ a) (j0s a)) (gs (qTot (qJ a))))
    have hLoc_eq : ((X (himage σ r)).pull (align (sew σ))).pull (align gLoc) =
        ((X (himage σ r)).pull (align wWord)).pull (align (sew σ)) := by
      apply Ray.ext; intro (x : Tape U R)
      apply k.reads (himage σ r)
      intro z u hu
      obtain ⟨u0, hu0, rfl⟩ := mem_himage.mp hu
      dsimp only [room]
      rw [align_apply, align_apply, align_apply, align_apply, sew_apply]
      obtain ⟨qX, xs, hxs⟩ := exists_pay ((tok_payload (ieval x z)).trans (arrTok hUJ (fixedTok Bool qJ.stage)))
      obtain ⟨qU, us, hus⟩ := exists_pay ((tok_payload u0).trans (atStage hUJ qX))
      let qXU := qX.comp qU
      have hmem_u0 : ∀ᶠ a in base qXU.stage, us a ∈ rs (rS (rSrc (rDst (qF (qJ (qXU a)))))) :=
        (memPay hus.symm (payAt (payAt hrs_q (qF.comp qJ)) qXU)).mp hu0
      have hsew_eq : payload (hpermApply (sew σ) (ieval x z)) = pay qXU.stage (fun a => Local.move (σs (qXU a)) (xs (qU a))) := by
        let pMove : Packet U :=
          pack (arrTok (atStage hUJ qXU) (fixedTok Bool qXU.stage)) (fun a => Local.move (σs (qXU a)) (xs (qU a)))
        have hpMove : payload pMove = pay qXU.stage (fun a => Local.move (σs (qXU a)) (xs (qU a))) := payPack _ _
        have hall : ∀ v : U, ieval (hpermApply (sew σ) (ieval x z)) v = ieval pMove v := by
          intro v
          have hv : v = hpermApply σ (hpermApply (hpermInv σ) v) := by rw [← hpermApply_mul, hperm_mul_inv, hpermApply_one]
          rw [hv, sew_apply]
          obtain ⟨qV, vs, hvs⟩ := exists_pay ((tok_payload (hpermApply (hpermInv σ) v)).trans (atStage hUJ qXU))
          have hσv := PlayBand.permPay (payAt (payAt hσ_pay qXU) qV) hvs.symm
          have h1 := evalPay (fixedTok Bool qV.stage) (payAt (payAt hxs.symm qU) qV) hvs.symm
          have h2 := evalPay (fixedTok Bool qV.stage) (payAt hpMove qV) hσv
          apply payload_inj
          refine h1.trans ((pay_eq.mpr (Eventually.of_forall fun a => ?_)).trans h2.symm)
          exact (Local.here (σs (qXU (qV a))) (xs (qU (qV a))) (vs a)).symm
        exact (congrArg payload (arr_ext hall)).trans hpMove
      have h1 := evalPay (fixedTok Bool qXU.stage)
        (PlayBand.permPay (payAt (payPack (packetTok hUJ) (fun a => Local.localize (slotEmb (qJ a) (j0s a)) (gs (qTot (qJ a))))) qXU) (payAt hxs.symm qU))
        hus.symm
      have h2 := evalPay (fixedTok Bool qXU.stage)
        (PlayBand.permPay (payAt (payPack (packetTok hUJ) (fun a => Lookup.word (ws a))) qXU) hsew_eq)
        (PlayBand.permPay (payAt hσ_pay qXU) hus.symm)
      apply payload_inj
      refine h1.trans ((pay_eq.mpr (hmem_u0.mono fun a ha => (hws_eq (qXU a) (xs (qU a)) (us a) ha).symm)).trans h2.symm)
    refine (((k.perm r σ).symm.pull (align gLoc)).trans ?_).trans ((hw_near.pull (align (sew σ))).trans (k.perm r σ))
    rw [hLoc_eq]
    exact Ray.Near.refl _
  · -- Empty `s`: `echoOp` acts trivially on every coordinate in `r`, so `(X r).pull (align echoOp) = X r`!
    have hEq : (X r).pull (align echoOp) = X r := by
      apply Ray.ext; intro (x : Tape U R)
      apply k.reads r
      intro z u hu
      dsimp only [room]
      rw [align_apply]
      obtain ⟨qX, xs, hxs⟩ := exists_pay ((tok_payload (ieval x z)).trans (arrTok hU (fixedTok Bool j)))
      obtain ⟨qU, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage hU qX))
      let qXU := qX.comp qU
      have hev1 := evalPay (fixedTok Bool qXU.stage)
        (PlayBand.permPay (payAt (payPack (packetTok hU) (fun a => Local.echo (e a) (gs a))) qXU) (payAt hxs.symm qU))
        hus.symm
      have hev2 := evalPay (fixedTok Bool qXU.stage) (payAt hxs.symm qU) hus.symm
      have hnot_hit : ∀ᶠ a in base qXU.stage,
          ∀ (j0 : Fin (ns (qXU a))) (i0 : A (qXU a)), e (qXU a) (j0, i0) ≠ us a := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim qXU.stage))).mp
          (Eventually.of_forall fun a => Classical.em
            (∀ (j0 : Fin (ns (qXU a))) (i0 : A (qXU a)), e (qXU a) (j0, i0) ≠ us a))
        apply hor.resolve_right
        intro hbad
        obtain ⟨qB, _, hqB⟩ := reindex_of_eventually hbad
        have hex (a : Sample) : ∃ (j0 : Fin (ns (qXU (qB a)))) (i0 : A (qXU (qB a))),
            e (qXU (qB a)) (j0, i0) = us (qB a) := by
          have := hqB a; push Not at this; exact this
        choose j0s i0s hej using hex
        let j0 : HFin n := pack (fin_token (reindexNat hn (qXU.comp qB))) j0s
        let i0 : I := pack (atStage hI (qXU.comp qB)) i0s
        have hj0_pay : payload j0 = pay qB.stage j0s := payPack _ _
        have hi0_pay : payload i0 = pay qB.stage i0s := payPack _ _
        exfalso; apply hne; refine ⟨i0, (hit j0 i0).mp ?_⟩
        have hzip : payload (ipair j0 i0) = pay qB.stage (fun a => (j0s a, i0s a)) :=
          ipair_pay hj0_pay hi0_pay
        have hslot_ev := evalPay (atStage hU (qXU.comp qB)) (payAt hslot (qXU.comp qB)) hzip
        have hu_eq : ieval slot (ipair j0 i0) = u := payload_inj
          (hslot_ev.trans ((pay_eq.mpr (Eventually.of_forall hej)).trans (payAt hus.symm qB).symm))
        rwa [hu_eq]
      apply payload_inj
      refine hev1.trans ((pay_eq.mpr (hnot_hit.mono fun a ha => ?_)).trans hev2.symm)
      exact Local.echo_off (e (qXU a)) (gs (qXU a)) (xs (qU a)) (us a) (fun j0 i0 h => ha j0 i0 h.symm)
    rw [hEq]
    exact Ray.Near.refl _

end LookupActivate

/-! ## 2. `Launch/Skew`: `gap`, `Thin`, and `smoke` -/

section LaunchSkew
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def gap (X Y Z W : E.Ray) : G.R :=
  X.d2 Y + Y.d2 Z + Z.d2 W + W.d2 X - X.d2 Z - Y.d2 W

structure Thin (p : G.R) (X Y Z W : E.Ray) : Prop where
  cheap : W1.Much p.val (gap X Y Z W).val 1

theorem gap_split (X Y Z W : E.Ray) :
    (X + Z).d2 (Y + W) + 2 * (Y.pair (X + Z) - Y.pair X - Y.pair Z) ≤ gap X Y Z W := by
  have a := (X + Z).super Y W
  have b := W.super X Z
  rw [Ray.pair_comm (X + Z) Y, (X + Z).pair_comm W] at a
  unfold gap
  simp only [Ray.d2_formula, Ray.energy_add, X.pair_comm Y, Z.pair_comm W]
  linarith only [a, b]

theorem gap_sq (X Y Z W : E.Ray) : (X + Z).d2 (Y + W) ≤ gap X Y Z W := by
  linarith only [gap_split X Y Z W, Y.super X Z]

theorem gap_nn (X Y Z W : E.Ray) : 0 ≤ gap X Y Z W :=
  le_trans (Ray.d2_nonneg _ _) (gap_sq X Y Z W)

theorem Thin.near {p : G.R} {X Y Z W : E.Ray} (h : Thin p X Y Z W) :
    Ray.Near p (X + Z) (Y + W) :=
  much_of_res_le_L (Ray.d2_nonneg _ _) (gap_sq X Y Z W) h.cheap

theorem Thin.pair {p : G.R} {X Y Z W : E.Ray} (h : Thin p X Y Z W) :
    W1.AlmostEq p.val (Y.pair (X + Z)).val (Y.pair X + Y.pair Z).val := by
  have hnn : 0 ≤ Y.pair (X + Z) - Y.pair X - Y.pair Z := by linarith only [Y.super X Z]
  have hle : 2 * (Y.pair (X + Z) - Y.pair X - Y.pair Z) ≤ gap X Y Z W := by
    linarith only [gap_split X Y Z W, Ray.d2_nonneg (X + Z) (Y + W)]
  have hm2 : W1.Much p.val (2 * (Y.pair (X + Z) - Y.pair X - Y.pair Z)).val 1 :=
    much_of_res_le_L (by linarith only [hnn]) hle h.cheap
  have hm : W1.Much p.val (Y.pair (X + Z) - (Y.pair X + Y.pair Z)).val 1 := by
    have h1 : Y.pair (X + Z) - (Y.pair X + Y.pair Z) = Y.pair (X + Z) - Y.pair X - Y.pair Z := by ring
    rw [h1]
    exact much_of_res_le_L hnn (by linarith only [hnn]) hm2
  exact almostEq_of_res_sub_L hm

theorem gap_eq (X Y Z W : E.Ray) :
    gap X Y Z W = E.mean (fun w => (X w).quadGap (Y w) (Z w) (W w)) := by
  unfold gap Ray.d2 Lab.mean R12EngineLift.Flag.quadGap
  have aXY := E.ray_d2_approx X Y
  have aYZ := E.ray_d2_approx Y Z
  have aZW := E.ray_d2_approx Z W
  have aWX := E.ray_d2_approx W X
  have aXZ := E.ray_d2_approx X Z
  have aYW := E.ray_d2_approx Y W
  rw [← add_div, ← add_div, ← add_div, ← sub_div, ← sub_div,
    ← ravg_add aXY aYZ, ← ravg_add (approx_add aXY aYZ) aZW,
    ← ravg_add (approx_add (approx_add aXY aYZ) aZW) aWX,
    ← ravg_sub (approx_add (approx_add (approx_add aXY aYZ) aZW) aWX) aXZ,
    ← ravg_sub (approx_sub (approx_add (approx_add (approx_add aXY aYZ) aZW) aWX) aXZ) aYW]

/-- Normalized integrated squared excess outside radius `b` (`Launch/Skew.lean`). -/
def smoke (X : E.Ray) (b : Hy ℝ) : G.R :=
  E.mean (fun w => (X w).excess (flagZero (E.V w)) (res G b))

theorem ray_excess_approx (X : E.Ray) (r : G.R) :
    ∃ u, Approx (I := E.Ω) (fun w => (X w).excess (flagZero (E.V w)) r) u := by
  let hShPos (s : G.R) : E.Ray :=
    let Xs : E.Ray := ⟨fun w => flagShift (X w) s.val (mod_mem s.property), legal_ray_shift E X s.val (mod_mem s.property)⟩
    ⟨fun w => flagSup (Xs w) (flagZero (E.V w)), legal_ray_sup E Xs 0⟩
  let hShNeg (s : G.R) : E.Ray :=
    let Zs : E.Ray := ⟨fun w => flagShift (flagZero (E.V w)) s.val (mod_mem s.property), legal_ray_shift E 0 s.val (mod_mem s.property)⟩
    ⟨fun w => flagSup (Zs w) (X w), legal_ray_sup E Zs X⟩
  obtain ⟨u1, hu1⟩ := E.ray_d2_approx (hShPos (-r)) 0
  obtain ⟨u2, hu2⟩ := E.ray_d2_approx (hShNeg (-r)) X
  obtain ⟨u, hu⟩ := approx_add ⟨u1, hu1⟩ ⟨u2, hu2⟩
  refine ⟨u, fun w => ?_⟩
  have hw := hu w; dsimp only at hw ⊢
  have heq : (X w).excess (flagZero (E.V w)) r =
      ((hShPos (-r)) w).d ((0 : E.Ray) w) ^ 2 + ((hShNeg (-r)) w).d (X w) ^ 2 := by
    unfold R12EngineLift.Flag.excess
    rw [flag_tail_eq, flag_tail_eq]; rfl
  rwa [heq]

theorem smoke_nn (X : E.Ray) (b : Hy ℝ) : 0 ≤ smoke X b := by
  unfold smoke Lab.mean
  exact div_nonneg (ravg_nonneg (ray_excess_approx X (res G b)) fun w => by
    unfold R12EngineLift.Flag.excess; positivity) E.pos.le

end LaunchSkew

/-! ## 3. `Launch/Stock`: `Block`, `ink`, `full`, `Stock`, and `farm` -/

section LaunchStock

abbrev Block := HFin repeats

def first : Block :=
  (hFin_of_lt (qn_pos 509700000)).choose

theorem first_val : hval first = 0 :=
  (hFin_of_lt (qn_pos 509700000)).choose_spec

def dot (u : Pairing) : Dot := ipair first u

theorem internal_dot : IsInternal (A := Pairing) (B := Dot) dot :=
  StackOps.internal_ipair (internalConst Pairing first) (internalId Pairing)

/-- Read from first block (`Launch/Stock.lean`). -/
def ink (r : Reads) : HFinset Dot := by
  let aP := obj_single_tok Pairing
  let aB := obj_single_tok Block
  let hP := aP.choose_spec.choose_spec
  let hB := aB.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left aB.choose aP.choose)
  let q2 := Reidx.grow (Stage.le_joint_right aB.choose aP.choose)
  let hB' := atStage hB q1
  let hP' := atStage hP q2
  let t1 := exists_pay ((tok_payload first).trans hB')
  let t2 := exists_pay ((tok_payload r).trans (finsetTok (atStage hP' t1.choose)))
  let q := t1.choose.comp t2.choose
  exact pack (finsetTok (prodTok (atStage hB' q) (atStage hP' q)))
    (fun k => Finset.map
      (⟨fun u => (t1.choose_spec.choose (t2.choose k), u), fun _ _ e => congrArg Prod.snd e⟩ :
        aP.choose_spec.choose (q2 (q k)) ↪ aB.choose_spec.choose (q1 (q k)) × aP.choose_spec.choose (q2 (q k)))
      (t2.choose_spec.choose k))

theorem mem_ink_iff (r : Reads) (d : Dot) :
    HFinset.mem d (ink r) ↔ ∃ u : Pairing, HFinset.mem u r ∧ dot u = d := by
  unfold ink; dsimp only
  let aP := obj_single_tok Pairing
  let aB := obj_single_tok Block
  let hP0 := aP.choose_spec.choose_spec
  let hB0 := aB.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left aB.choose aP.choose)
  let q2 := Reidx.grow (Stage.le_joint_right aB.choose aP.choose)
  let hB1 := atStage hB0 q1
  let hP1 := atStage hP0 q2
  let t1 := exists_pay ((tok_payload first).trans hB1)
  let t2 := exists_pay ((tok_payload r).trans (finsetTok (atStage hP1 t1.choose)))
  let q := t1.choose.comp t2.choose
  obtain ⟨qD, ds, hds⟩ := exists_pay ((tok_payload d).trans (prodTok (atStage hB1 q) (atStage hP1 q)))
  rw [memPay hds.symm (payAt (payPack _ _) qD)]
  constructor
  · intro hm
    let u : Pairing := pack (atStage (atStage hP1 q) qD) (fun k => (ds k).2)
    have hu_p : payload u = pay qD.stage (fun k => (ds k).2) := payPack _ _
    refine ⟨u, (memPay hu_p (payAt t2.choose_spec.choose_spec.symm qD)).mpr ?_, ?_⟩
    · filter_upwards [hm] with k hk
      obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hk
      have : x = (ds k).2 := congrArg Prod.snd hxe
      rwa [← this]
    · have hd1 : ifst d = first := by
        apply payload_inj
        have hif := fstPay (atStage (atStage hB1 q) qD) (atStage (atStage hP1 q) qD) hds.symm
        refine hif.trans ((pay_eq.mpr ?_).trans (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) qD).symm)
        filter_upwards [hm] with k hk
        obtain ⟨x, _, hxe⟩ := Finset.mem_map.mp hk
        exact (congrArg Prod.fst hxe).symm
      have hd2 : isnd d = u := by
        apply payload_inj
        exact (sndPay (atStage (atStage hB1 q) qD) (atStage (atStage hP1 q) qD) hds.symm).trans hu_p.symm
      unfold dot; rw [← hd1, ← hd2, ipair_eta]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨qU, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage (atStage hP1 q) qD))
    have hmemu := (memPay hus.symm (payAt t2.choose_spec.choose_spec.symm (qD.comp qU))).mp hu
    have hdot_pay : payload (dot u) = pay qU.stage (fun k => (t1.choose_spec.choose (t2.choose (qD (qU k))), us k)) :=
      ipair_pay (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) (qD.comp qU)) hus.symm
    have hsame := pay_eq.mp (hdot_pay.symm.trans (payAt hds.symm qU))
    have hor := (Ultrafilter.eventually_or (f := uf.map (trim qD.stage))).mp
      (Eventually.of_forall fun k => Classical.em
        (ds k ∈ (t2.choose_spec.choose (qD k)).map
          ⟨fun x => (t1.choose_spec.choose (t2.choose (qD k)), x), fun _ _ e => congrArg Prod.snd e⟩))
    refine hor.resolve_right fun hbad => ?_
    obtain ⟨k, hk1, hk2, hk3⟩ := (((reidx_ev qU).mpr hbad).and (hmemu.and hsame)).exists
    exact hk1 (Finset.mem_map.mpr ⟨us k, hk2, hk3⟩)

theorem internal_ink : IsInternal (A := Reads) (B := HFinset Dot) ink := by
  obtain ⟨j, B0, P0, hB, hP⟩ := obj_pair_tok Block Pairing
  obtain ⟨qF, fs, hfs⟩ := exists_pay ((tok_payload first).trans hB)
  have hB' := atStage hB qF
  have hP' := atStage hP qF
  let emb (k : Sample) : P0 (qF k) ↪ B0 (qF k) × P0 (qF k) :=
    ⟨fun u => (fs k, u), fun _ _ e => congrArg Prod.snd e⟩
  let uFn (k : Sample) (s : Finset (P0 (qF k))) : Finset (B0 (qF k) × P0 (qF k)) := s.map (emb k)
  let uArr : Arr Reads (HFinset Dot) :=
    pack (arrTok (finsetTok hP') (finsetTok (prodTok hB' hP'))) uFn
  have hu_pay : payload uArr = pay qF.stage uFn := payPack _ _
  refine ⟨uArr, funext fun r => ?_⟩
  apply hfinset_ext (dot (ipair plus (hFin_of_lt (qn_pos 506000000)).choose)); intro d
  have hmem_u : HFinset.mem d (ieval uArr r) ↔ ∃ u : Pairing, HFinset.mem u r ∧ dot u = d := by
    obtain ⟨qR, rs, hrs⟩ := exists_pay ((tok_payload r).trans (finsetTok hP'))
    have hev := evalPay (finsetTok (prodTok (atStage hB' qR) (atStage hP' qR))) (payAt hu_pay qR) hrs.symm
    obtain ⟨qD, ds, hds⟩ := exists_pay ((tok_payload d).trans (prodTok (atStage hB' qR) (atStage hP' qR)))
    rw [memPay hds.symm (payAt hev qD)]
    constructor
    · intro hm
      let u : Pairing := pack (atStage (atStage hP' qR) qD) (fun k => (ds k).2)
      have hu_p : payload u = pay qD.stage (fun k => (ds k).2) := payPack _ _
      refine ⟨u, (memPay hu_p (payAt hrs.symm qD)).mpr ?_, ?_⟩
      · filter_upwards [hm] with k hk
        obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hk
        have : x = (ds k).2 := congrArg Prod.snd hxe
        rwa [← this]
      · have hd1 : ifst d = first := by
          apply payload_inj
          have hif := fstPay (atStage (atStage hB' qR) qD) (atStage (atStage hP' qR) qD) hds.symm
          refine hif.trans ((pay_eq.mpr ?_).trans (payAt (payAt hfs.symm qR) qD).symm)
          filter_upwards [hm] with k hk
          obtain ⟨x, _, hxe⟩ := Finset.mem_map.mp hk
          exact (congrArg Prod.fst hxe).symm
        have hd2 : isnd d = u := by
          apply payload_inj
          exact (sndPay (atStage (atStage hB' qR) qD) (atStage (atStage hP' qR) qD) hds.symm).trans hu_p.symm
        unfold dot; rw [← hd1, ← hd2, ipair_eta]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨qU, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage (atStage hP' qR) qD))
      have hmemu := (memPay hus.symm (payAt hrs.symm (qD.comp qU))).mp hu
      have hdot_pay : payload (dot u) = pay qU.stage (fun k => (fs (qR (qD (qU k))), us k)) :=
        ipair_pay (payAt hfs.symm ((qR.comp qD).comp qU)) hus.symm
      have hsame := pay_eq.mp (hdot_pay.symm.trans (payAt hds.symm qU))
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim qD.stage))).mp
        (Eventually.of_forall fun k => Classical.em (ds k ∈ (rs (qD k)).map (emb (qR (qD k)))))
      refine hor.resolve_right fun hbad => ?_
      obtain ⟨k, hk1, hk2, hk3⟩ := (((reidx_ev qU).mpr hbad).and (hmemu.and hsame)).exists
      exact hk1 (Finset.mem_map.mpr ⟨us k, hk2, hk3⟩)
  exact (mem_ink_iff r d).trans hmem_u.symm

def full : Reads := oppSet (emptySet Pairing)

theorem mem_emptySet {U : Obj.{0}} (u : U) : ¬ HFinset.mem u (emptySet U) := by
  unfold emptySet; dsimp only
  let a := obj_single_tok U
  obtain ⟨q, us, hus⟩ := exists_pay ((tok_payload u).trans a.choose_spec.choose_spec)
  intro hm
  have h := (memPay hus.symm (payAt (payPack _ _) q)).mp hm
  obtain ⟨k, hk⟩ := h.exists
  exact Finset.notMem_empty _ hk

theorem mem_oneSet {U : Obj.{0}} (u v : U) : HFinset.mem v (oneSet u) ↔ v = u := by
  unfold oneSet; dsimp only
  let a := obj_single_tok U
  let h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload u).trans h)
  obtain ⟨q, vs, hvs⟩ := exists_pay ((tok_payload v).trans (atStage h t.choose))
  rw [memPay hvs.symm (payAt (payPack _ _) q)]
  constructor
  · intro hm
    apply payload_inj
    exact hvs.symm.trans ((pay_eq.mpr (hm.mono fun k hk => Finset.mem_singleton.mp hk)).trans
      (payAt t.choose_spec.choose_spec.symm q).symm)
  · rintro rfl
    have hs := pay_eq.mp (hvs.trans (payAt t.choose_spec.choose_spec.symm q))
    exact hs.mono fun k hk => Finset.mem_singleton.mpr hk

theorem mem_oppSet_iff {U : Obj.{0}} [f : HFinite U] (s : HFinset U) (u : U) :
    HFinset.mem u (oppSet s) ↔ ¬ HFinset.mem u s := by
  unfold oppSet; dsimp only
  let a := obj_single_tok U
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload s).trans (finsetTok h))
  let r := t.choose
  let xs := t.choose_spec.choose
  obtain ⟨q, us, hus⟩ := exists_pay ((tok_payload u).trans (atStage h r))
  rw [memPay hus.symm (payAt (payPack _ _) q), memPay hus.symm (payAt t.choose_spec.choose_spec.symm q)]
  have hfin := (finiteAt (atStage (atStage h r) q)).mp f.out
  constructor
  · intro hm1 hm2
    obtain ⟨k, hfk, hk1, hk2⟩ := (hfin.and (hm1.and hm2)).exists
    have hcomp : ∀ (A : Type) [Finite A] (S : Finset A) (x : A),
        x ∈ (if h : Finite A then (letI := h; ((S : Set A)ᶜ).toFinite.toFinset) else ∅) → x ∉ S := by
      intro A hA S x hx
      rw [dite_eq_left hA, Set.Finite.mem_toFinset] at hx
      exact hx
    exact hcomp _ (xs (q k)) (us k) hk1 hk2
  · intro hnot
    have hnot_ev : ∀ᶠ k in base q.stage, us k ∉ xs (q k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
        (Eventually.of_forall fun k => Classical.em (us k ∈ xs (q k)))).resolve_left hnot
    filter_upwards [hfin, hnot_ev] with k hfk hnk
    have hcomp : ∀ (A : Type) (hA : Finite A) (S : Finset A) (x : A),
        x ∉ S → x ∈ (if h : Finite A then (letI := h; ((S : Set A)ᶜ).toFinite.toFinset) else ∅) := by
      intro A hA S x hx
      rw [dite_eq_left hA, Set.Finite.mem_toFinset]
      exact hx
    exact hcomp _ hfk (xs (q k)) (us k) hnk

theorem mem_ink (u : Pairing) (r : Reads) : HFinset.mem (dot u) (ink r) ↔ HFinset.mem u r := by
  rw [mem_ink_iff]
  constructor
  · rintro ⟨v, hv, heq⟩
    have huv : v = u := by
      have := congrArg isnd heq
      simpa only [dot, isnd_ipair] using this
    rwa [← huv]
  · intro hu; exact ⟨u, hu, rfl⟩

theorem ink_empty : ink (emptySet Pairing) = emptySet Dot := by
  apply hfinset_ext (dot (ipair plus (hFin_of_lt (qn_pos 506000000)).choose)); intro d
  rw [mem_ink_iff]
  constructor
  · rintro ⟨u, hu, _⟩; exact (mem_emptySet u hu).elim
  · intro hd; exact (mem_emptySet d hd).elim

theorem mem_full (u : Pairing) : HFinset.mem u full := by
  have : HFinite Pairing := finite_prod
  rw [full, mem_oppSet_iff]
  exact mem_emptySet u

theorem ink_singleton (u : Pairing) : ink (oneSet u) = oneSet (dot u) := by
  apply hfinset_ext (dot u); intro d
  rw [mem_ink_iff, mem_oneSet]
  constructor
  · rintro ⟨v, hv, rfl⟩; rw [(mem_oneSet u v).mp hv]
  · rintro rfl; exact ⟨u, (mem_oneSet u u).mpr rfl, rfl⟩

theorem ink_card (r : Reads) : HFinset.card (ink r) = HFinset.card r := by
  unfold ink; dsimp only
  let aP := obj_single_tok Pairing
  let aB := obj_single_tok Block
  let hP0 := aP.choose_spec.choose_spec
  let hB0 := aB.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left aB.choose aP.choose)
  let q2 := Reidx.grow (Stage.le_joint_right aB.choose aP.choose)
  let hB1 := atStage hB0 q1
  let hP1 := atStage hP0 q2
  let t1 := exists_pay ((tok_payload first).trans hB1)
  let t2 := exists_pay ((tok_payload r).trans (finsetTok (atStage hP1 t1.choose)))
  let q := t1.choose.comp t2.choose
  rw [cardPay (prodTok (atStage hB1 q) (atStage hP1 q)) (payPack _ _),
    cardPay (atStage (atStage hP1 t1.choose) t2.choose) t2.choose_spec.choose_spec.symm]
  exact germ_eq.mpr (Eventually.of_forall fun k => Finset.card_map _)

theorem reads_bound (r : Reads) : hnatToReal (HFinset.card r) ≤ 2 * hnatToReal N := by
  have hcb : hnatToReal (hcard (fixed Bool)) = 2 := by
    rw [cardAt (fixedTok Bool Stage.first), hnatToReal, hyMap_germ]
    simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat, germ_const]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, show (2 : Hy ℝ) = 1 + 1 by norm_num]
    exact (hyMap₂_std (· + ·) (1 : ℝ) 1).symm
  have hle : HFinset.card r ≤ hcard Pairing := by
    have : HFinite Pairing := finite_prod
    let a := obj_single_tok Pairing
    have h := a.choose_spec.choose_spec
    obtain ⟨q, rs, hrs⟩ := exists_pay ((tok_payload r).trans (finsetTok h))
    rw [cardPay (atStage h q) hrs.symm, cardAt (atStage h q)]
    refine (hyPred₂_iff (· ≤ ·)).mpr (((finiteAt (atStage h q)).mp ‹HFinite Pairing›.out).mono fun k hk => ?_)
    let _ := Fintype.ofFinite (a.choose_spec.choose (q k))
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ (rs k)
  have hP_card : hnatToReal (hcard Pairing) = 2 * hnatToReal N := by
    rw [Pairing, Bank, card_prod, card_fin, real_mul_nat, hcb]
  rw [← hP_card]
  exact real_le_iff.mpr hle

theorem rect_oppSet {U : Obj.{0}} [HFinite U] (a b : HFinset U) :
    Rect a b (oppSet a) (oppSet b) := by
  intro i
  rw [mem_oppSet_iff, mem_oppSet_iff]
  tauto

theorem ink_rect {a b c d : Reads} (h : Rect a b c d) :
    Rect (ink a) (ink b) (ink c) (ink d) := by
  intro x
  rw [mem_ink_iff, mem_ink_iff, mem_ink_iff, mem_ink_iff]
  by_cases hfst : ifst x = first
  · have hx : x = dot (isnd x) := by unfold dot; rw [← hfst, ipair_eta]
    have hiff (r : Reads) : (∃ u, HFinset.mem u r ∧ dot u = x) ↔ HFinset.mem (isnd x) r := by
      constructor
      · rintro ⟨u, hu, heq⟩
        have : u = isnd x := by simpa only [dot, isnd_ipair] using congrArg isnd heq
        rwa [← this]
      · intro hm; exact ⟨isnd x, hm, hx.symm⟩
    simp only [hiff]
    exact h (isnd x)
  · have hno (r : Reads) : ¬ ∃ u, HFinset.mem u r ∧ dot u = x := by
      rintro ⟨u, _, rfl⟩; exact hfst (by unfold dot; exact ifst_ipair _ _)
    left; exact ⟨by simp [hno], by simp [hno]⟩

abbrev rich (G : Scale) := res G locTier.v
abbrev pearl (G : Scale) := res G (Q 509100000)
abbrev ruby (G : Scale) := res G (Q 509300000)
abbrev spark : Hy ℝ := Q 509300002

/-- Launch stock under a located cube (`Launch/Stock.lean`). -/
structure Stock {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    (T : Obj.{0}) [HFinite T] [Testable T] [Nonempty T] {V : C.Obj} (pos : 0 < V.dim) where
  pool : HFinset Dot → (room T pos).Ray
  legal_pool : LegalRayFam pool
  perm (p : HPerm Dot) (S : HFinset Dot) :
    ∃ g : HPerm T, Ray.Near (rich G) ((pool (himage p S)).pull g) (pool S)
  none : pool (emptySet Dot) = 0
  skew {a b c d : HFinset Dot} (h : Rect a b c d) :
    Thin (rich G) (pool a) (pool b) (pool c) (pool d)
  hot (u : Dot) : ¬ W1.Much (price G).val (pool (oneSet u)).energy.val 1
  rise (s : HFinset Dot) :
    W1.Grow locPrice.v ((pool s).energy.val ^ 2) ((hnatToReal (HFinset.card s) + 1) ^ 3)
  soot (s : HFinset Dot) {i : ℕ} (l : 100 ≤ i) (h : i ≤ 509999900)
      (k : (W3.XTR.qScale i (h.trans (by omega))).Mod (hnatToReal (HFinset.card s))) :
    W1.Much (res G (Q i)).val (smoke (pool s) (Q (i + 2))).val 1

namespace Stock
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T] {V : C.Obj} {pos : 0 < V.dim}
variable (z : Stock T pos)

def X (r : Reads) : (room T pos).Ray := z.pool (ink r)

theorem legal_X : LegalRayFam z.X := z.legal_pool.comp internal_ink

theorem empty : z.X (emptySet Pairing) = 0 := by rw [X, ink_empty, z.none]

theorem thin {a b c d : Reads} (h : Rect a b c d) :
    Thin (rich G) (z.X a) (z.X b) (z.X c) (z.X d) :=
  z.skew (ink_rect h)

theorem growth (r : Reads) :
    W1.Grow locPrice.v ((z.X r).energy.val ^ 2) ((hnatToReal (HFinset.card r) + 1) ^ 3) := by
  simpa only [X, ink_card] using z.rise (ink r)

theorem smoke_spark [PlayerDials.Deep G] (r : Reads) :
    W1.Much (ruby G).val (smoke (z.X r) spark).val 1 := by
  refine z.soot (ink r) (i := 509300000) (by omega) (by omega) ?_
  rw [ink_card]
  have hle := reads_bound r
  have hmod : (W3.XTR.qScale 509300000 (by omega)).Mod (2 * hnatToReal N) :=
    mod_mul (mod_two _) (q_mod (i := 506000000) (by omega))
  exact mod_of_abs_le hmod (by
    rw [abs_of_nonneg (real_nat_nn _), abs_of_nonneg (mul_nonneg (by norm_num) (real_nat_nn _))]
    exact hle)

theorem mild [PlayerDials.Deep G] (r : Reads) : (z.X r).Mild (nGoal G) := by
  have hgr := z.growth r
  obtain ⟨k, hk⟩ := hgr
  have hle_r : hnatToReal (HFinset.card r) + 1 ≤ 3 * Q 506000000 := by
    have hb := reads_bound r
    have hq2 := q_ge_two 506000000
    change hnatToReal (HFinset.card r) ≤ 2 * Q 506000000 at hb
    linarith only [hb, hq2]
  have hq100_self : W1.Grow (Q 100) locPrice.v 1 :=
    (scaleOf_mod (W3.XTR.qBelow 100 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate locPrice)
  have hq100 : W1.Grow (Q 506000000) locPrice.v 1 :=
    grow_changeBase (q_grow_of_le_PB (by omega)) hq100_self
  have hbase : W1.Grow (nGoal G).val (Q 506000000) 1 := q_grow_res_L le_rfl (by omega)
  have hq100_n : W1.Grow (nGoal G).val locPrice.v 1 := grow_changeBase hbase hq100
  have h3q : W1.Grow (nGoal G).val (3 * Q 506000000) 1 := by
    rw [show (3 : Hy ℝ) = (1 + 1) + 1 by norm_num]
    exact grow_mul_one_L (grow_add (grow_add (grow_one _) (grow_one _)) (grow_one _)) hbase
  have hpow3 : W1.Grow (nGoal G).val ((hnatToReal (HFinset.card r) + 1) ^ 3) 1 := by
    have h1 := grow_mul_one_L h3q (grow_mul_one_L h3q h3q)
    refine grow_of_abs_le_L h1 ?_
    have hnn1 : 0 ≤ hnatToReal (HFinset.card r) + 1 := by linarith only [real_nat_nn (HFinset.card r)]
    have hnn2 : 0 ≤ 3 * Q 506000000 := by linarith only [q_ge_two 506000000]
    rw [abs_of_nonneg (pow_nonneg hnn1 3), abs_of_nonneg (mul_nonneg hnn2 (mul_nonneg hnn2 hnn2)),
      show (3 * Q 506000000) * (3 * Q 506000000 * (3 * Q 506000000)) = (3 * Q 506000000) ^ 3 by ring]
    exact pow_le_pow_left₀ hnn1 hle_r 3
  have hsq : W1.Grow (nGoal G).val ((z.X r).energy.val ^ 2) 1 := by
    obtain ⟨m1, hm1⟩ := hq100_n
    obtain ⟨m2, hm2⟩ := hpow3
    rw [abs_one, mul_one] at hm1 hm2
    have hmax_le : max 2 |locPrice.v| ≤ max 2 |(nGoal G).val| ^ max 1 m1 := by
      apply max_le
      · exact le_trans (le_max_left 2 |(nGoal G).val|) (le_self_pow₀ (le_trans (by norm_num) (le_max_left _ _)) (by omega))
      · exact hm1.trans (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (le_max_right 1 m1))
    refine ⟨max 1 m1 * k + m2, ?_⟩
    rw [abs_one, mul_one, pow_add, pow_mul]
    calc |(z.X r).energy.val ^ 2|
        ≤ max 2 |locPrice.v| ^ k * |(hnatToReal (HFinset.card r) + 1) ^ 3| := hk
      _ ≤ (max 2 |(nGoal G).val| ^ max 1 m1) ^ k * max 2 |(nGoal G).val| ^ m2 :=
          mul_le_mul (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmax_le k) hm2 (abs_nonneg _)
            (pow_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _) _)
  have hle_sq : |(z.X r).energy.val| ≤ |(z.X r).energy.val ^ 2| + 1 := by
    rw [abs_pow]
    nlinarith only [sq_nonneg (|(z.X r).energy.val| - 1), abs_nonneg (z.X r).energy.val]
  exact grow_of_abs_le_L (grow_add (grow_of_abs_le_L hsq (by rw [abs_abs])) (grow_one _)) (by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg ((z.X r).energy.val ^ 2)) zero_le_one)]; exact hle_sq)

end Stock

/-- Obtain `Stock` and `Keyed` from `Located` (`Launch/Stock.lean`). -/
theorem farm {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {R : Obj.{0}} [HFinite R] [Testable (Tape Dot R)]
    {V : C.Obj} {pos : 0 < V.dim}
    {m : Menu Dot} {X : HFinset Dot → Tape Dot R → Flag V}
    (l : R12EngineLift.XTR.Located ledgerD locPrice locTier LocStep V m X) :
    let _ : HFinite Dot := dot_finite
    let _ : HFinite (Tape Dot R) := tape_finite
    let _ : Nonempty (Tape Dot R) := Reef.tape_inhabited Dot R
    ∃ z : Stock (Tape Dot R) pos, Keyed (rich G) m z.pool := by
  have : HFinite Dot := dot_finite
  have : HFinite (Tape Dot R) := tape_finite
  have : Nonempty (Tape Dot R) := Reef.tape_inhabited Dot R
  have hlocTier_mod : G.Mod locTier.v :=
    mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 509999900) (j := 510000000) (by decide))
        (ErXtrClean.XTR.Lab.scale_moderate _))
  have hlocPrice_mod : G.Mod locPrice.v :=
    mod_of_scale_le PlayerDials.Deep.high
      (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 510000000) (by decide))
        (ErXtrClean.XTR.Lab.scale_moderate _))
  have hLeg : LegalRayFam (E := room (Tape Dot R) pos) (I := HFinset Dot)
      (fun s => ⟨X s, fun Q u => l.legal_X Q (fun _ => s) (fun p => ieval u p) (internalConst Q.obj s) ⟨u, rfl⟩⟩) := by
    intro Q v w hv hw
    exact l.legal_X Q v w hv hw
  let P (s : HFinset Dot) : (room (Tape Dot R) pos).Ray :=
    ⟨X s, fun Q u => l.legal_X Q (fun _ => s) (fun p => ieval u p) (internalConst Q.obj s) ⟨u, rfl⟩⟩
  have h0_eq (x : Tape Dot R) : X (emptySet Dot) x = flagZero V :=
    R12EngineLift.Flag.ext fun t => (l.zero x t).trans (flagZero_isZero V t).symm
  have hP0 : P (emptySet Dot) = 0 := by apply Ray.ext; exact h0_eq
  have hKey : Keyed (rich G) m P := by
    refine ⟨l.reads, ?_, ?_⟩
    · intro S g hg ok
      rw [Ray.Near, Ray.d2_comm, Ray.d2, Lab.mean, room_mass]
      exact much_change (grow_val_res_L hlocTier_mod) (l.gate S g hg ok)
    · intro S p
      rw [Ray.Near, Ray.d2_comm, Ray.d2, Lab.mean, room_mass]
      exact much_change (grow_val_res_L hlocTier_mod) (l.perm S p)
  refine ⟨⟨P, hLeg, fun p S => ⟨align (sew p), hKey.perm S p⟩, hP0, ?_, ?_, ?_, ?_⟩, hKey⟩
  · intro a b c d h
    refine ⟨?_⟩
    rw [gap_eq, Lab.mean, room_mass]
    exact much_change (grow_val_res_L hlocTier_mod) (l.flat h)
  · intro u
    have hsig := l.signal u
    have heq : (P (oneSet u)).energy =
        ErXtrClean.ravg (fun x => (X (oneSet u) x).d (X (emptySet Dot) x) ^ 2) / V.dim := by
      rw [← Ray.d2_zero, Ray.d2, Lab.mean, room_mass]
      congr 1; exact congrArg ErXtrClean.ravg (funext fun x => by change _ = _; rw [h0_eq x]; rfl)
    rw [heq]
    intro hm
    exact hsig (much_change (grow_res_base_PB hlocPrice_mod) hm)
  · intro s
    have heq : (P s).energy =
        ErXtrClean.ravg (fun x => (X s x).d (X (emptySet Dot) x) ^ 2) / V.dim := by
      rw [← Ray.d2_zero, Ray.d2, Lab.mean, room_mass]
      congr 1; exact congrArg ErXtrClean.ravg (funext fun x => by change _ = _; rw [h0_eq x]; rfl)
    rw [heq]
    exact l.growth s
  · intro s i lo hi k
    have ht := l.tails s (LocStep.two i lo hi) k
    have h1 := much_of_qscale_tiny (G := G) (i := i) (hi.trans (by omega)) ht
    have heq : smoke (P s) (Q (i + 2)) =
        ErXtrClean.ravg (fun x => R12EngineLift.Flag.excess (X s x) (X (emptySet Dot) x) (res G (Q (i + 2)))) / V.dim := by
      rw [smoke, Lab.mean, room_mass]
      exact congrArg (· / V.dim) (congrArg ErXtrClean.ravg (funext fun x =>
        congrArg (fun f : Flag V => R12EngineLift.Flag.excess (X s x) f (res G (Q (i + 2)))) (h0_eq x).symm))
    rw [heq]; exact h1

end LaunchStock

end LaunchCore
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
