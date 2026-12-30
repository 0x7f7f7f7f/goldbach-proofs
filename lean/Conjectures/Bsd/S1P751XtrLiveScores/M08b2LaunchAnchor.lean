import Conjectures.Bsd.S1P751XtrLiveScores.M08b1LaunchBounce

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Launch/Silent and Launch/Anchor for S1P751XtrLiveScores. -/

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
section LaunchAnchor
namespace Stock
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T] {V : C.Obj} {pos : 0 < V.dim}
variable (z : Stock T pos)

/-! ## 6. `Launch/Silent` & `Launch/Anchor`: `queue`, `silent`, `mix`, and `packed` -/

def queue (j : Hy ℕ) : HFinset Dot := by
  let a := obj_single_tok Dot
  have h := a.choose_spec.choose_spec
  -- Build on the joint stage of `repeats` and `Pairing`!
  let hB := fin_token (j := Stage.first) (qn_repr_at 509700000)
  let aP := obj_single_tok Pairing
  let hP := aP.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left Stage.first aP.choose)
  let q2 := Reidx.grow (Stage.le_joint_right Stage.first aP.choose)
  let hB1 := atStage hB q1
  let hP1 := atStage hP q2
  let tJ := exists_pay ((tok_payload (I := fixed ℕ) j).trans (fixedTok ℕ q1.stage))
  let hB2 := atStage hB1 tJ.choose
  let hP2 := atStage hP1 tJ.choose
  let hfin : ∀ᶠ k in base tJ.choose.stage, Finite (aP.choose_spec.choose (q2 (tJ.choose k))) :=
    (finiteAt hP2).mp (finite_prod (I := fixed Bool) (J := Bank)).out
  exact pack (finsetTok (prodTok hB2 hP2))
    (fun k =>
      if hf : Finite (aP.choose_spec.choose (q2 (tJ.choose k))) then
        letI := hf
        letI := Fintype.ofFinite (aP.choose_spec.choose (q2 (tJ.choose k)))
        Finset.univ.filter (fun w => w.1.val < tJ.choose_spec.choose k)
      else ∅)

theorem mem_queue_iff (j : Hy ℕ) (d : Dot) :
    HFinset.mem d (queue j) ↔ hval (ifst d) < j := by
  unfold queue; dsimp only
  let hB := fin_token (j := Stage.first) (qn_repr_at 509700000)
  let aP := obj_single_tok Pairing
  let hP := aP.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left Stage.first aP.choose)
  let q2 := Reidx.grow (Stage.le_joint_right Stage.first aP.choose)
  let hB1 := atStage hB q1
  let hP1 := atStage hP q2
  let tJ := exists_pay ((tok_payload (I := fixed ℕ) j).trans (fixedTok ℕ q1.stage))
  let hB2 := atStage hB1 tJ.choose
  let hP2 := atStage hP1 tJ.choose
  obtain ⟨qD, ds, hds⟩ := exists_pay ((tok_payload d).trans (prodTok hB2 hP2))
  rw [memPay hds.symm (payAt (payPack _ _) qD)]
  have hfin := (finiteAt (atStage hP2 qD)).mp (finite_prod (I := fixed Bool) (J := Bank)).out
  have hfst := fstPay (atStage hB2 qD) (atStage hP2 qD) hds.symm
  have hval_d := valPay (reindexNat (qn_repr_at 509700000) ((q1.comp tJ.choose).comp qD)) hfst
  have hj_eq : j = germ qD.stage (fun k => tJ.choose_spec.choose (qD k)) :=
    reindexNat (fixedPay (x := (j : fixed ℕ)) tJ.choose_spec.choose_spec.symm) qD
  suffices h : (∀ᶠ k in base qD.stage, ds k ∈
      if hf : Finite (aP.choose_spec.choose (q2 (tJ.choose (qD k)))) then
        letI := hf
        letI := Fintype.ofFinite (aP.choose_spec.choose (q2 (tJ.choose (qD k))))
        Finset.univ.filter (fun w => w.1.val < tJ.choose_spec.choose (qD k))
      else ∅) ↔ (∀ᶠ k in base qD.stage, (ds k).1.val < tJ.choose_spec.choose (qD k)) by
    refine h.trans ?_
    have hlt_eq : (hval (ifst d) < j) =
        (germ qD.stage (fun k => (ds k).1.val) < germ qD.stage (fun k => tJ.choose_spec.choose (qD k))) :=
      congrArg₂ (· < ·) hval_d hj_eq
    rw [hlt_eq]
    exact (hyPred₂_iff (· < ·)).symm
  constructor
  · intro hm
    filter_upwards [hm, hfin] with k hmk hfk
    let _ := hfk
    let _ := Fintype.ofFinite (aP.choose_spec.choose (q2 (tJ.choose (qD k))))
    rw [dite_eq_left hfk, Finset.mem_filter] at hmk
    exact hmk.2
  · intro hlt
    filter_upwards [hlt, hfin] with k hk hfk
    let _ := hfk
    let _ := Fintype.ofFinite (aP.choose_spec.choose (q2 (tJ.choose (qD k))))
    rw [dite_eq_left hfk, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hk⟩

theorem internal_queue : IsInternal (A := fixed ℕ) (B := HFinset Dot) queue := by
  let hB := fin_token (j := Stage.first) (qn_repr_at 509700000)
  let aP := obj_single_tok Pairing
  let hP := aP.choose_spec.choose_spec
  let q1 := Reidx.grow (Stage.le_joint_left Stage.first aP.choose)
  let q2 := Reidx.grow (Stage.le_joint_right Stage.first aP.choose)
  let hB1 := atStage hB q1
  let hP1 := atStage hP q2
  let uArr : Arr (fixed ℕ) (HFinset Dot) :=
    pack (arrTok (fixedTok ℕ q1.stage) (finsetTok (prodTok hB1 hP1)))
      (fun k n =>
        if hf : Finite (aP.choose_spec.choose (q2 k)) then
          letI := hf
          letI := Fintype.ofFinite (aP.choose_spec.choose (q2 k))
          (Finset.univ : Finset (Fin (2 ^ 2 ^ (q1 k).idx ^ (509700000 + 1)) × aP.choose_spec.choose (q2 k))).filter
            (fun w => w.1.val < n)
        else ∅)
  have hu_pay : payload uArr = pay q1.stage (fun k n =>
      if hf : Finite (aP.choose_spec.choose (q2 k)) then
        letI := hf
        letI := Fintype.ofFinite (aP.choose_spec.choose (q2 k))
        (Finset.univ : Finset (Fin (2 ^ 2 ^ (q1 k).idx ^ (509700000 + 1)) × aP.choose_spec.choose (q2 k))).filter
          (fun w => w.1.val < n)
      else ∅) := payPack _ _
  refine ⟨uArr, funext fun j => ?_⟩
  apply hfinset_ext (dot (ipair plus (hFin_of_lt (qn_pos 506000000)).choose)); intro d
  rw [mem_queue_iff]
  obtain ⟨qJ, js, hjs⟩ := exists_pay ((tok_payload (I := fixed ℕ) j).trans (fixedTok ℕ q1.stage))
  have hev := evalPay (finsetTok (prodTok (atStage hB1 qJ) (atStage hP1 qJ))) (payAt hu_pay qJ) hjs.symm
  obtain ⟨qD, ds, hds⟩ := exists_pay ((tok_payload d).trans (prodTok (atStage hB1 qJ) (atStage hP1 qJ)))
  rw [memPay hds.symm (payAt hev qD)]
  have hfin := (finiteAt (atStage (atStage hP1 qJ) qD)).mp (finite_prod (I := fixed Bool) (J := Bank)).out
  have hfst := fstPay (atStage (atStage hB1 qJ) qD) (atStage (atStage hP1 qJ) qD) hds.symm
  have hval_d := valPay (reindexNat (qn_repr_at 509700000) ((q1.comp qJ).comp qD)) hfst
  have hj_eq : j = germ qD.stage (fun k => js (qD k)) :=
    reindexNat (fixedPay (x := (j : fixed ℕ)) hjs.symm) qD
  rw [hval_d, hj_eq]
  change hyPred₂ (· < ·) (germ qD.stage (fun k => (ds k).1.val)) (germ qD.stage (fun k => js (qD k))) ↔ _
  rw [hyPred₂_iff]
  constructor
  · intro hlt
    filter_upwards [hlt, hfin] with k hk hfk
    let _ := hfk
    let _ := Fintype.ofFinite (aP.choose_spec.choose (q2 (qJ (qD k))))
    rw [dite_eq_left hfk, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hk⟩
  · intro hm
    filter_upwards [hm, hfin] with k hmk hfk
    let _ := hfk
    let _ := Fintype.ofFinite (aP.choose_spec.choose (q2 (qJ (qD k))))
    rw [dite_eq_left hfk, Finset.mem_filter] at hmk
    exact hmk.2

theorem queue_zero : queue 0 = emptySet Dot := by
  apply hfinset_ext (dot (ipair plus (hFin_of_lt (qn_pos 506000000)).choose)); intro d
  rw [mem_queue_iff]
  constructor
  · intro h; exfalso
    obtain ⟨st, fx, hfx⟩ := hy_single_germ (hval (ifst d))
    rw [← hfx, show (0 : Hy ℕ) = germ st (fun _ => 0) from (germ_const _ _).symm] at h
    obtain ⟨k, hk⟩ := ((hyPred₂_iff (· < ·)).mp h).exists
    exact Nat.not_lt_zero (fx k) hk
  · intro h; exact (mem_emptySet d h).elim

theorem append (j : Block) :
    ∃ p : HPerm Dot, Rect (queue (hval j)) (queue (hval j + 1)) (himage p (ink full)) (emptySet Dot) := by
  obtain ⟨st, B0, P0, hB, hP⟩ := obj_pair_tok Block Pairing
  obtain ⟨q1, fs, hfs⟩ := exists_pay ((tok_payload first).trans hB)
  obtain ⟨q2, js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage hB q1))
  let q := q1.comp q2
  let hBq := atStage hB q
  let hPq := atStage hP q
  let p : HPerm Dot := pack (permTok (prodTok hBq hPq))
    (fun k => Equiv.prodCongr (Equiv.swap (fs (q2 k)) (js k)) (Equiv.refl (P0 (q k))))
  have hp_pay : payload p = pay q.stage (fun k => Equiv.prodCongr (Equiv.swap (fs (q2 k)) (js k)) (Equiv.refl (P0 (q k)))) :=
    payPack _ _
  refine ⟨p, fun d => ?_⟩
  rw [mem_queue_iff, mem_queue_iff, mem_himage]
  -- Compute `∃ i ∈ ink full, hpermApply p i = d`: equivalent to `ifst d = j`!
  have hmem_im : (∃ i : Dot, HFinset.mem i (ink full) ∧ hpermApply p i = d) ↔ ifst d = j := by
    have hp_first : ∀ u : Pairing, hpermApply p (dot u) = ipair j u := by
      intro u
      obtain ⟨qU, us, hus⟩ := exists_pay ((tok_payload u).trans hPq)
      have hdot : payload (dot u) = pay qU.stage (fun k => (fs (q2 (qU k)), us k)) :=
        ipair_pay (payAt (payAt hfs.symm q2) qU) hus.symm
      have hres := XTR.permPay (payAt hp_pay qU) hdot
      have hju : payload (ipair j u) = pay qU.stage (fun k => (js (qU k), us k)) :=
        ipair_pay (payAt hjs.symm qU) hus.symm
      apply payload_inj
      refine hres.trans ((pay_eq.mpr (Eventually.of_forall fun k => ?_)).trans hju.symm)
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.swap_apply_left, Equiv.refl_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, _, rfl⟩ := (mem_ink_iff full i).mp hi
      rw [hp_first u, ifst_ipair]
    · intro hdj
      refine ⟨dot (isnd d), (mem_ink (isnd d) full).mpr (mem_full (isnd d)), ?_⟩
      rw [hp_first (isnd d), ← hdj, ipair_eta]
  rw [hmem_im]
  have hnot_emp : ¬ HFinset.mem d (emptySet Dot) := mem_emptySet d
  by_cases he : ifst d = j
  · right
    have hlt_false : ¬ hval (ifst d) < hval j := by rw [he]; exact lt_irrefl _
    have hlt_true : hval (ifst d) < hval j + 1 := by
      rw [he]
      obtain ⟨s, fx, hfx⟩ := hy_single_germ (hval j)
      rw [← hfx, show (1 : Hy ℕ) = germ s (fun _ => 1) from (germ_const _ _).symm]
      change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _)
      rw [hyMap₂_germ]
      exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => Nat.lt_succ_self (fx k))
    rw [he] at hlt_true
    exact ⟨by simp [hlt_false, hnot_emp], by simp [he, hlt_true]⟩
  · left
    have hlt_iff : hval (ifst d) < hval j ↔ hval (ifst d) < hval j + 1 := by
      have hne_val : hval (ifst d) ≠ hval j := fun hv => he (hFin_val_inj hv)
      have hle_iff : hval (ifst d) < hval j + 1 ↔ hval (ifst d) ≤ hval j := by
        obtain ⟨s, fa, fb, hfa, hfb⟩ := hy_pair_germ (hval (ifst d)) (hval j)
        rw [← hfa, ← hfb, show (1 : Hy ℕ) = germ s (fun _ => 1) from (germ_const _ _).symm]
        change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _) ↔ hyPred₂ (· ≤ ·) _ _
        rw [hyMap₂_germ, hyPred₂_iff, hyPred₂_iff]
        exact ⟨fun h => h.mono fun _ hk => Nat.lt_succ_iff.mp hk,
          fun h => h.mono fun _ hk => Nat.lt_succ_iff.mpr hk⟩
      rw [hle_iff, le_iff_lt_or_eq]
      exact ⟨Or.inl, fun h => h.resolve_right hne_val⟩
    exact ⟨hlt_iff, by simp [he, hnot_emp]⟩

theorem card_bound (s : HFinset Dot) :
    hnatToReal (HFinset.card s) ≤ hnatToReal repeats * (2 * hnatToReal N) := by
  let _ : HFinite Dot := dot_finite
  have hle : HFinset.card s ≤ hcard Dot := by
    let a := obj_single_tok Dot
    have h := a.choose_spec.choose_spec
    obtain ⟨q, ss, hss⟩ := exists_pay ((tok_payload s).trans (finsetTok h))
    rw [cardPay (atStage h q) hss.symm, cardAt (atStage h q)]
    refine (hyPred₂_iff (· ≤ ·)).mpr (((finiteAt (atStage h q)).mp dot_finite.out).mono fun k hk => ?_)
    let _ := Fintype.ofFinite (a.choose_spec.choose (q k))
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ (ss k)
  have h1 := real_le_iff.mpr hle
  rwa [dot_card] at h1

private theorem almostLE_of_res_le_add {G : Scale} {p A B e : G.R}
    (hle : A - B ≤ e) (he : W1.Much p.val e.val 1) :
    W1.AlmostLE p.val A.val B.val := by
  have mA : G.Mod A.val := mod_mem A.property
  have mB : G.Mod B.val := mod_mem B.property
  have me : G.Mod e.val := mod_mem e.property
  have mAB : G.Mod (A - B).val := mod_mem (A - B).property
  have mp : G.Mod p.val := mod_mem p.property
  have hAB_eq : res G (A.val - B.val) = A - B :=
    (res_sub_of_mod mA mB).trans (congrArg₂ (· - ·) (res_val A) (res_val B))
  have hABe_eq : res G ((A - B).val - e.val) = (A - B) - e :=
    (res_sub_of_mod mAB me).trans (congrArg₂ (· - ·) (res_val (A - B)) (res_val e))
  have ht1 : G.Tiny (A.val - B.val - (A - B).val) := by
    have h := res_approx (mod_sub mA mB); rwa [hAB_eq] at h
  have ht2 : G.Tiny ((A - B).val - e.val - ((A - B) - e).val) := by
    have h := res_approx (mod_sub mAB me); rwa [hABe_eq] at h
  have hle_val : A.val - B.val ≤
      e.val + (A.val - B.val - (A - B).val) + ((A - B).val - e.val - ((A - B) - e).val) + max ((A - B) - e).val 0 := by
    linarith [le_max_left ((A - B) - e).val (0 : Hy ℝ)]
  have hnp : (A - B) - e ≤ 0 := sub_nonpos.mpr hle
  have hm_np : W1.Much p.val (max ((A - B) - e).val 0) 1 := by
    rcases le_total 0 ((A - B) - e).val with h | h
    · rw [max_eq_left h]
      have h0 : (A - B) - e = 0 := le_antisymm hnp
        (by rw [← res_val ((A - B) - e), ← res_zero]; exact res_mono (mod_zero G) (mod_mem ((A - B) - e).property) h)
      rw [h0]; exact much_zero _
    · rw [max_eq_right h]; exact much_zero _
  have hm_rhs := much_add (much_add (much_add he (much_of_tiny_mod mp ht1)) (much_of_tiny_mod mp ht2)) hm_np
  change W1.Much p.val (max (A.val - B.val) 0) 1
  rcases le_total 0 (A.val - B.val) with h | h
  · rw [max_eq_left h]; exact much_of_le_nonneg_L h hle_val hm_rhs
  · rw [max_eq_right h]; exact much_zero _

private theorem much_max_sub_zero_of_almostLE {G : Scale} {p A B : G.R}
    (hsi : W1.AlmostLE p.val A.val B.val) :
    W1.Much p.val (max (A - B) 0).val 1 := by
  have mA : G.Mod A.val := mod_mem A.property
  have mB : G.Mod B.val := mod_mem B.property
  have mp : G.Mod p.val := mod_mem p.property
  have hAB_eq : res G (A.val - B.val) = A - B :=
    (res_sub_of_mod mA mB).trans (congrArg₂ (· - ·) (res_val A) (res_val B))
  have ht : G.Tiny ((A - B).val - (A.val - B.val)) := by
    have h := tiny_neg (res_approx (mod_sub mA mB))
    rw [hAB_eq] at h; simpa only [neg_sub] using h
  change W1.Much p.val (max (A.val - B.val) 0) 1 at hsi
  rcases le_total 0 (A - B) with h | h
  · rw [max_eq_left h]
    have hle : (A - B).val ≤ max (A.val - B.val) 0 + ((A - B).val - (A.val - B.val)) := by
      linarith [le_max_left (A.val - B.val) (0 : Hy ℝ)]
    exact much_of_abs_le (much_add hsi (much_of_tiny_mod mp ht)) (by
      by_cases hval_nn : 0 ≤ (A - B).val
      · rw [abs_of_nonneg hval_nn, abs_of_nonneg (hval_nn.trans hle)]; exact hle
      · push Not at hval_nn
        have h0 : A - B = 0 := le_antisymm
          (by rw [← res_val (A - B), ← res_zero]; exact res_mono (mod_mem (A - B).property) (mod_zero G) hval_nn.le) h
        rw [h0] at hval_nn
        exact (lt_irrefl (0 : Hy ℝ) hval_nn).elim)
  · rw [max_eq_right h]; exact much_zero _

theorem silent_step (Z : (room T pos).Ray) (fixed : ∀ p : HPerm T, Z.pull p = Z)
    (m : Z.Mild (nGoal G)) (i : Block) :
    W1.AlmostLE (rich G).val (Z.pair (z.X full)).val
      (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i)))).val := by
  obtain ⟨p, r⟩ := append i
  have a := (z.skew r).near
  rw [z.none, Ray.plus_zero] at a
  have hZ : Z.Mild (rich G) := grow_changeBase (res_grow_rich (i := 506000000) (by omega)) m
  obtain ⟨g, b⟩ := z.perm p (ink full)
  have c := b.pair_r hZ
  have d := Z.pull_pair (z.pool (himage p (ink full))) g
  rw [fixed] at d; rw [d] at c
  have ha := a.pair_r hZ
  have hsup := Z.super (z.pool (queue (hval i))) (z.pool (himage p (ink full)))
  have heq_diff : Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i)))) ≤
      (Z.pair (z.X full) - Z.pair (z.pool (himage p (ink full)))) +
      (Z.pair (z.pool (queue (hval i)) + z.pool (himage p (ink full))) - Z.pair (z.pool (queue (hval i + 1)))) := by
    linarith only [hsup]
  have hm1 : W1.Much (rich G).val (Z.pair (z.X full) - Z.pair (z.pool (himage p (ink full)))).val 1 :=
    res_sub_of_almostEq_L (almostEq_symm_L c)
  have hm2 : W1.Much (rich G).val (Z.pair (z.pool (queue (hval i)) + z.pool (himage p (ink full))) - Z.pair (z.pool (queue (hval i + 1)))).val 1 :=
    res_sub_of_almostEq_L ha
  exact almostLE_of_res_le_add heq_diff (much_add_res_L hm1 hm2)

private theorem silent_term1 (Z : (room T pos).Ray) (m : Z.Mild (nGoal G)) :
    W1.Much (ruby G).val (Z.pair (z.pool (queue repeats)) / res G (hnatToReal repeats)).val 1 := by
  have mRep : G.Mod (hnatToReal repeats) := q_mod_deep (by omega)
  have hrep_pos : (0 : G.R) < res G (hnatToReal repeats) := by
    have h2 : (2 : G.R) ≤ res G (hnatToReal repeats) := by
      rw [show (2 : G.R) = res G 2 from by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring]
      exact res_mono (mod_two G) mRep (q_ge_two 509700000)
    linarith
  have hrep_inv_eq : (res G (hnatToReal repeats))⁻¹ = res G (Q 509700000)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    change res G (Q 509700000) * res G (Q 509700000)⁻¹ = 1
    rw [← res_mul_of_mod (q_mod_deep (by omega)) (q_inv_mod_deep G 509700000),
      mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509700000)).ne', res_one]
  have hmul_val_much {p : G.R} {a b : G.R} (ha : W1.Much p.val (a * b).val 1) (hb_eq : a = b) :
      W1.Much p.val a.val 1 := by
    subst hb_eq
    apply much_of_sq_much_L
    have ma : G.Mod a.val := mod_mem a.property
    have mp : G.Mod p.val := mod_mem p.property
    have ht := res_approx (mod_mul ma ma)
    have haa : res G (a.val * a.val) = a * a :=
      (res_mul_of_mod ma ma).trans (congrArg₂ (· * ·) (res_val a) (res_val a))
    rw [haa] at ht
    have hm := much_add (much_of_tiny_mod mp ht) ha
    rw [sq]
    simpa only [sub_add_cancel] using hm
  refine hmul_val_much (hmul_val_much ?_ rfl) rfl
  set x := Z.pair (z.pool (queue repeats)) / res G (hnatToReal repeats)
  have hcs := Z.cs (z.pool (queue repeats))
  have hcs4 : (x * x) * (x * x) ≤ (Z.energy ^ 2 * (z.pool (queue repeats)).energy ^ 2) * (res G (hnatToReal repeats))⁻¹ ^ 4 := by
    have hx : (x * x) * (x * x) = (Z.pair (z.pool (queue repeats)) ^ 2) ^ 2 * (res G (hnatToReal repeats))⁻¹ ^ 4 := by
      unfold x; rw [div_eq_mul_inv]; ring
    rw [hx]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr hrep_pos.le) 4)
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
    rwa [mul_pow] at h1
  refine much_of_res_le_L (mul_nonneg (mul_self_nonneg x) (mul_self_nonneg x)) hcs4 ?_
  have hW_rise := z.rise (queue repeats)
  have hcb := card_bound (queue repeats)
  have hcard_le : hnatToReal (HFinset.card (queue repeats)) + 1 ≤ 3 * Q 509700000 * Q 506000000 := by
    let qa : Hy ℝ := Q 509700000
    let qb : Hy ℝ := Q 506000000
    have hq1 : 2 ≤ qa := q_ge_two 509700000
    have hq2 : 2 ≤ qb := q_ge_two 506000000
    have hcb' : hnatToReal (HFinset.card (queue repeats)) ≤ qa * (2 * qb) := hcb
    change hnatToReal (HFinset.card (queue repeats)) + 1 ≤ 3 * qa * qb
    nlinarith only [hcb', hq1, hq2]
  have hW_div3 : W1.Grow (ruby G).val ((z.pool (queue repeats)).energy.val ^ 2 * ((Q 509700000)⁻¹) ^ 3) 1 := by
    obtain ⟨k, hk⟩ := hW_rise
    have hq100 : W1.Grow (ruby G).val locPrice.v 1 := by
      have hq100_self : W1.Grow (Q 100) locPrice.v 1 :=
        (scaleOf_mod (W3.XTR.qBelow 100 (by decide))).mp (ErXtrClean.XTR.Lab.scale_moderate locPrice)
      exact grow_changeBase (q_grow_res_L (i := 100) (j := 509300000) (by omega) (by omega)) hq100_self
    have hN_gr : W1.Grow (ruby G).val (3 * Q 506000000) 1 := by
      rw [show (3 : Hy ℝ) = 1 + 1 + 1 by norm_num]
      exact grow_mul_one_L (grow_add (grow_add (grow_one _) (grow_one _)) (grow_one _)) (q_grow_res_L (by omega) (by omega))
    have h3N3 : W1.Grow (ruby G).val ((3 * Q 506000000) ^ 3) 1 := by
      rw [pow_succ, pow_succ, pow_one]; exact grow_mul_one_L (grow_mul_one_L hN_gr hN_gr) hN_gr
    obtain ⟨m1, hm1⟩ := hq100
    obtain ⟨m2, hm2⟩ := h3N3
    rw [abs_one, mul_one] at hm1 hm2
    have hmax_le : max 2 |locPrice.v| ≤ max 2 |(ruby G).val| ^ max 1 m1 := by
      apply max_le
      · exact le_trans (le_max_left _ _) (le_self_pow₀ (le_trans (by norm_num) (le_max_left _ _)) (by omega))
      · exact hm1.trans (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) (le_max_right 1 m1))
    refine ⟨max 1 m1 * k + m2, ?_⟩
    rw [abs_one, mul_one, pow_add, pow_mul]
    have hqpos : (0 : Hy ℝ) < Q 509700000 := lt_of_lt_of_le (by norm_num) (q_ge_two 509700000)
    have hratio : |(hnatToReal (HFinset.card (queue repeats)) + 1) ^ 3| * ((Q 509700000)⁻¹) ^ 3 ≤ |(3 * Q 506000000) ^ 3| := by
      have hnn1 : 0 ≤ hnatToReal (HFinset.card (queue repeats)) + 1 := by linarith [real_nat_nn (HFinset.card (queue repeats))]
      have hnn2 : 0 ≤ 3 * Q 506000000 := by linarith [q_ge_two 506000000]
      rw [abs_of_nonneg (pow_nonneg hnn1 3), abs_of_nonneg (pow_nonneg hnn2 3), ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg hnn1 (inv_nonneg.mpr hqpos.le)) ?_ 3
      rw [mul_inv_le_iff₀ hqpos]; linarith
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hqpos.le) 3)]
    calc |(z.pool (queue repeats)).energy.val ^ 2| * ((Q 509700000)⁻¹) ^ 3
        ≤ (max 2 |locPrice.v| ^ k * |(hnatToReal (HFinset.card (queue repeats)) + 1) ^ 3|) * ((Q 509700000)⁻¹) ^ 3 :=
          mul_le_mul_of_nonneg_right hk (pow_nonneg (inv_nonneg.mpr hqpos.le) 3)
      _ = max 2 |locPrice.v| ^ k * (|(hnatToReal (HFinset.card (queue repeats)) + 1) ^ 3| * ((Q 509700000)⁻¹) ^ 3) := by ring
      _ ≤ (max 2 |(ruby G).val| ^ max 1 m1) ^ k * max 2 |(ruby G).val| ^ m2 :=
          mul_le_mul (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmax_le k) (hratio.trans hm2)
            (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hqpos.le) 3))
            (pow_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _) _)
  have hZ2 : W1.Grow (ruby G).val (Z.energy.val ^ 2) 1 := by
    have hm_r := grow_changeBase (res_grow_of_le_L (G := G) (i := 506000000) (j := 509300000) (by omega) (by omega)) m
    rw [sq]; exact grow_mul_one_L hm_r hm_r
  have htot_gr : W1.Grow (ruby G).val (Z.energy.val ^ 2 * ((z.pool (queue repeats)).energy.val ^ 2 * ((Q 509700000)⁻¹) ^ 3)) 1 :=
    grow_mul_one_L hZ2 hW_div3
  have htot_m : W1.Much (ruby G).val ((Q 509700000)⁻¹ * (Z.energy.val ^ 2 * ((z.pool (queue repeats)).energy.val ^ 2 * ((Q 509700000)⁻¹) ^ 3))) 1 :=
    much_mul_grow (q_inv_much_res_L (by omega) (by omega)) htot_gr
  have mZ : G.Mod Z.energy.val := mod_mem Z.energy.property
  have mW : G.Mod (z.pool (queue repeats)).energy.val := mod_mem (z.pool (queue repeats)).energy.property
  have mR : G.Mod (Q 509700000)⁻¹ := q_inv_mod_deep G 509700000
  have mZ2 : G.Mod (Z.energy.val ^ 2) := by rw [sq]; exact mod_mul mZ mZ
  have mW2 : G.Mod ((z.pool (queue repeats)).energy.val ^ 2) := by rw [sq]; exact mod_mul mW mW
  have mR2 : G.Mod ((Q 509700000)⁻¹ * (Q 509700000)⁻¹) := mod_mul mR mR
  have mR3 : G.Mod (((Q 509700000)⁻¹) ^ 3) := by
    rw [show ((Q 509700000)⁻¹ : Hy ℝ) ^ 3 = ((Q 509700000)⁻¹ * (Q 509700000)⁻¹) * (Q 509700000)⁻¹ by ring]
    exact mod_mul mR2 mR
  have hres_eq : (Z.energy ^ 2 * (z.pool (queue repeats)).energy ^ 2) * (res G (hnatToReal repeats))⁻¹ ^ 4 =
      res G ((Q 509700000)⁻¹ * (Z.energy.val ^ 2 * ((z.pool (queue repeats)).energy.val ^ 2 * ((Q 509700000)⁻¹) ^ 3))) := by
    rw [hrep_inv_eq, res_mul_of_mod mR (mod_mul mZ2 (mod_mul mW2 mR3)), res_mul_of_mod mZ2 (mod_mul mW2 mR3), res_mul_of_mod mW2 mR3]
    have hsqZ : res G (Z.energy.val ^ 2) = Z.energy ^ 2 := by
      rw [sq, res_mul_of_mod mZ mZ, res_val Z.energy, sq]
    have hsqW : res G ((z.pool (queue repeats)).energy.val ^ 2) = (z.pool (queue repeats)).energy ^ 2 := by
      rw [sq, res_mul_of_mod mW mW, res_val (z.pool (queue repeats)).energy, sq]
    have hcuR : res G (((Q 509700000)⁻¹) ^ 3) = res G (Q 509700000)⁻¹ ^ 3 := by
      rw [show ((Q 509700000)⁻¹ : Hy ℝ) ^ 3 = ((Q 509700000)⁻¹ * (Q 509700000)⁻¹) * (Q 509700000)⁻¹ by ring,
        res_mul_of_mod mR2 mR, res_mul_of_mod mR mR]; ring
    rw [hsqZ, hsqW, hcuR]; ring
  rw [hres_eq]
  exact much_res_val_L (mod_mul mR (mod_mul mZ2 (mod_mul mW2 mR3))) htot_m

private theorem approx_max_zero_L {G : Scale} {I : Obj.{0}} {f : I → G.R}
    (hf : ∃ u, Approx (I := I) f u) :
    ∃ w, Approx (I := I) (fun i => max (f i) 0) w := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (max : ℝ → ℝ → ℝ) ⟨u, rfl⟩
    (internalConst I (B := fixed ℝ) 0)
  refine ⟨w, fun i => ?_⟩
  rw [← congrFun hw i]
  have h1 : G.Tiny (ieval u i - (f i).val) := hu i
  have h0_val : (0 : G.R).val = 0 := rfl
  change G.Tiny (max (ieval u i) 0 - (max (f i) 0).val)
  rcases le_total (f i) 0 with hle | hge
  · rw [max_eq_right hle, h0_val, sub_zero]
    rcases le_total (ieval u i) 0 with hu0 | hu0
    · rw [max_eq_right hu0]; exact tiny_of_abs_le h1 (by rw [abs_zero]; exact abs_nonneg _)
    · rw [max_eq_left hu0]
      have hfi_np : (f i).val ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hf0 : f i = 0 := le_antisymm hle
          (by rw [← res_val (f i), ← res_zero]; exact res_mono (mod_zero G) (mod_mem (f i).property) hgt.le)
        rw [hf0] at hgt; exact lt_irrefl (0 : Hy ℝ) hgt
      exact tiny_of_abs_le h1 (by rw [abs_of_nonneg hu0, abs_of_nonneg (by linarith)]; linarith)
  · rw [max_eq_left hge]
    rcases le_total 0 (ieval u i) with hu0 | hu0
    · rw [max_eq_left hu0]; exact h1
    · rw [max_eq_right hu0, zero_sub]
      have hfi_nn : 0 ≤ (f i).val := by
        by_contra hlt; push Not at hlt
        have hf0 : f i = 0 := le_antisymm
          (by rw [← res_val (f i), ← res_zero]; exact res_mono (mod_mem (f i).property) (mod_zero G) hlt.le) hge
        rw [hf0] at hlt; exact lt_irrefl (0 : Hy ℝ) hlt
      exact tiny_of_abs_le h1 (by rw [abs_neg, abs_of_nonneg hfi_nn, abs_of_nonpos (by linarith)]; linarith)

theorem silent (Z : (room T pos).Ray) (hfixed : ∀ p : HPerm T, Z.pull p = Z)
    (m : Z.Mild (nGoal G)) :
    W1.AlmostLE (ruby G).val (Z.pair (z.X full)).val 0 := by
  have smB : G.Small Block := small_hFin (q_mod_deep (by omega))
  have mRep : G.Mod (hnatToReal repeats) := q_mod_deep (by omega)
  have lQ : LegalRayFam (I := HFin (repeats + 1)) (fun j => z.pool (queue (hval j))) :=
    z.legal_pool.comp (internalComp internal_queue (hval_internal (repeats + 1)))
  obtain ⟨uQ, huQ0⟩ := lQ.pair_approx_nat (path := fun k => z.pool (queue k)) mRep Z
  have huQ : ∀ k : Hy ℕ, k ≤ repeats → G.EqMod (ieval uQ k) (Z.pair (z.pool (queue k))).val :=
    fun k hk => by rw [Ray.pair_comm]; exact huQ0 k hk
  have htel := hsum_hFin_step mRep (f := fun j => Z.pair (z.pool (queue j))) huQ
  have hstep_app : ∃ u, Approx (I := Block) (fun i => Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i)))) u := by
    obtain ⟨us, hus⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
      (hval_internal repeats) (internalConst Block (B := fixed ℕ) 1)
    obtain ⟨u1, hu1⟩ := internalComp ⟨uQ, rfl⟩ ⟨us, rfl⟩
    obtain ⟨u2, hu2⟩ := internalComp ⟨uQ, rfl⟩ (hval_internal repeats)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i, ← congrFun hus i]; exact huQ _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u2, fun i => by rw [← congrFun hu2 i]; exact huQ _ (hFin_val_lt i).le⟩
  have hdiff_app : ∃ u, Approx (I := Block) (fun i => Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) u :=
    approx_sub (approx_const Block _) hstep_app
  have hmax_app : ∃ u, Approx (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0) u :=
    approx_max_zero_L hdiff_app
  have hmax_pt (i : Block) : W1.Much (rich G).val (max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0).val 1 :=
    much_max_sub_zero_of_almostLE (z.silent_step Z hfixed m i)
  have hcard_gr : W1.Grow (rich G).val (res G (hnatToReal (hcard Block))).val 1 := by
    rw [card_fin]; exact grow_res_of_mod_L mRep (q_grow_rich (i := 509700000) (by omega))
  have hsum_max_m : W1.Much (rich G).val (hsum (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0)).val 1 :=
    PlayBand.hsum_much_of_pointwise smB hcard_gr hmax_app hmax_pt
  have hsum_le_max : res G (hnatToReal repeats) * Z.pair (z.X full) - Z.pair (z.pool (queue repeats)) ≤
      hsum (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0) := by
    have heq : res G (hnatToReal repeats) * Z.pair (z.X full) - Z.pair (z.pool (queue repeats)) =
        hsum (I := Block) (fun i => Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) := by
      rw [hsum_sub smB (approx_const Block _) hstep_app, hsum_const smB, card_fin, htel, queue_zero, z.none, Ray.pair_zero, sub_zero]
    rw [heq]
    exact hsum_le smB hdiff_app hmax_app fun i => le_max_left _ _
  have hrep_pos : (0 : G.R) < res G (hnatToReal repeats) := by
    have h2 : (2 : G.R) ≤ res G (hnatToReal repeats) := by
      rw [show (2 : G.R) = res G 2 from by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring]
      exact res_mono (mod_two G) mRep (q_ge_two 509700000)
    linarith
  have hdiv_le : Z.pair (z.X full) ≤ (Z.pair (z.pool (queue repeats)) +
      hsum (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0)) / res G (hnatToReal repeats) := by
    rw [le_div_iff₀ hrep_pos, mul_comm]
    linarith only [hsum_le_max]
  have hterm1 : W1.Much (ruby G).val (Z.pair (z.pool (queue repeats)) / res G (hnatToReal repeats)).val 1 :=
    z.silent_term1 Z m
  have hterm2 : W1.Much (ruby G).val (hsum (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0) / res G (hnatToReal repeats)).val 1 := by
    have hnn : 0 ≤ hsum (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0) :=
      (hsum_zero smB).symm.trans_le (hsum_le smB (approx_const Block 0) hmax_app fun i => le_max_right _ _)
    have hge1 : (1 : G.R) ≤ res G (hnatToReal repeats) := by
      rw [← res_one]; exact res_mono (mod_one G) mRep (le_trans (by norm_num) (q_ge_two 509700000))
    have hle : hsum (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0) / res G (hnatToReal repeats) ≤
        hsum (I := Block) (fun i => max (Z.pair (z.X full) - (Z.pair (z.pool (queue (hval i + 1))) - Z.pair (z.pool (queue (hval i))))) 0) :=
      div_le_self hnn hge1
    exact much_of_res_le_L (div_nonneg hnn hrep_pos.le) hle (much_of_rich_L (i := 509300000) (by omega) hsum_max_m)
  rw [add_div] at hdiv_le
  have h0_val : (0 : G.R).val = (0 : Hy ℝ) := rfl
  rw [← h0_val]
  exact almostLE_of_res_le_add (by rw [sub_zero]; exact hdiv_le) (much_add_res_L hterm1 hterm2)

private theorem low_mark :
    -2 * res G (bins G).a = (bins G).ht * (countR G - 1) := by
  have h1 : (bins G).a = -depth := rfl
  have hm_c : G.Mod (hnatToReal courses) := (bins G).mn
  have hm_t : G.Mod tread := (bins G).mh
  have hm_2 : G.Mod (2 : Hy ℝ) := mod_two G
  have hm_half : G.Mod (2 : Hy ℝ)⁻¹ := mod_of_abs_le (mod_one G) (by norm_num)
  have h2_eq : res G (2 : Hy ℝ) = 2 := by
    rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
  have hhalf_eq : res G (2 : Hy ℝ)⁻¹ = (2 : G.R)⁻¹ := by
    symm; apply inv_eq_of_mul_eq_one_right
    rw [← h2_eq, ← res_mul_of_mod hm_2 hm_half, mul_inv_cancel₀ (by norm_num), res_one]
  rw [h1, depth, div_eq_mul_inv, res_neg_of_mod (mod_mul (mod_mul hm_c hm_t) hm_half),
    res_mul_of_mod (mod_mul hm_c hm_t) hm_half, res_mul_of_mod hm_c hm_t, hhalf_eq, cast_courses,
    res_sub_of_mod (q_mod_deep (by omega)) (mod_one G), res_one, bins_ht, countR]
  ring

omit [EngineHxLaws C] in
private theorem bins_post_legal_param {I : Obj.{0}} {fp : I → Throw} {fj : I → Hy ℕ}
    (x : Flag V) (hfp : IsInternal (A := I) fp) (hfj : IsInternal (A := I) (B := fixed ℕ) fj) :
    LegalFam (fun w : I => ((bins G).post (fp w) x (fj w)).zone) := by
  have hle := DpConstruct.internal_nat_le hfj (internalConst I (B := fixed ℕ) courses)
  have h0 : ∃ v : Arr I (fixed Prop), ∀ w, Truth (ieval v w) ↔ fj w = 0 := by
    obtain ⟨v, hv⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a = b) hfj (internalConst I (B := fixed ℕ) 0)
    refine ⟨v, fun w => ?_⟩
    rw [← congrFun hv w]
    obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (fj w) (0 : Hy ℕ)
    rw [← h1, ← h2]
    rw [hyMap₂_germ]
    have htr : Truth (germ j (fun k => fa k = fb k)) ↔ ∀ᶠ k in base j, fa k = fb k := by
      have h1' : Truth (germ j (fun k => fa k = fb k)) ↔
          germ j (fun k => fa k = fb k) = germ j (fun _ => True) := by
        unfold Truth; rw [germ_const j True]
        exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
          fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
      rw [h1', germ_eq]
      exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
    rw [htr]; exact germ_eq.symm
  have hkm1 : IsInternal (A := I) (B := fixed ℕ) (fun w => fj w - 1) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a - b) hfj (internalConst I (B := fixed ℕ) 1)
  have hline_int : IsInternal (A := I) (B := fixed ℝ) (fun w => (bins G).line (fp w) (fj w - 1)) :=
    (bins G).line_internal_param hfp hkm1
  have hcut : LegalFam (I := I) (fun w => (x.cut ((bins G).line (fp w) (fj w - 1))).zone) := fun P u => by
    obtain ⟨w, hw⟩ := internalComp hline_int ⟨u, rfl⟩
    have heq : (fun p => Law.code (x.cut ((bins G).line (fp (ieval u p)) (fj (ieval u p) - 1))).zone) =
        fun p => Law.code (x.cut (ieval w p)).zone :=
      funext fun p => congrArg Law.code (congrArg Sub.zone (congrArg x.cut (congrFun hw p)))
    rw [heq]; exact ErXtrClean.legal_iff.mp x.legal P w
  have hite := legalFam_ite_sub h0 (legalFam_const_sub (⊤ : V.Sub))
    (legalFam_ite_sub hle hcut (legalFam_const_sub (⊥ : V.Sub)))
  intro P u
  convert hite P u using 1; funext p; dsimp only; unfold Bins.post
  by_cases h1 : fj (ieval u p) = 0
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : fj (ieval u p) ≤ courses
    · simp only [h1, h2, ↓reduceIte, bins]
    · simp only [h1, h2, ↓reduceIte, bins]

private theorem page (x : Flag V) (A : V.Sub) :
    |(bins G).ht *
      (ErXtrClean.ravg (fun i : Throw => hsum (I := Level) (fun j : Level =>
        (((bins G).part i x j).lo ⊓ A).dim + (((bins G).part i x j).hi ⊓ A).dim))
        - countR G * A.dim) -
      2 * R12EngineLift.Flag.pairCuts (subFlag A).cut ((bins G).trim x).cut| ≤
      2 * ((bins G).err * A.dim) := by
  rw [GradeOps.subFlag_pair]
  let partT (i : Throw) (j : Level) : Sector V := (bins G).part i x j
  have h : |(bins G).ht * ErXtrClean.ravg (I := Throw) (fun i => hsum (I := Level) (fun j => ((partT i j).lo ⊓ A).dim)) -
      (flagMoment ((bins G).trim x) A - res G (bins G).a * A.dim)| ≤ (bins G).err * A.dim :=
    (bins G).incidence x A
  have he :
      ErXtrClean.ravg (I := Throw) (fun i : Throw => hsum (I := Level) (fun j : Level =>
        ((partT i j).lo ⊓ A).dim + ((partT i j).hi ⊓ A).dim)) -
      2 * ErXtrClean.ravg (I := Throw) (fun i : Throw => hsum (I := Level) (fun j : Level => ((partT i j).lo ⊓ A).dim)) =
      A.dim := by
    have hlo_app : ∃ u, Approx (I := Throw) (fun i => hsum (I := Level) (fun j => ((partT i j).lo ⊓ A).dim)) u := by
      have hsr : ∃ u, Approx (I := ProdObj Throw Level) (fun p => ((partT (left p) (right p)).lo ⊓ A).dim) u :=
        legalSubVal_dim (testable_prod instTestableThrow instTestableLevel)
          (legalFam_inf_sub (bins_post_legal_param x in_left
            (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (internalComp (hval_internal (courses + 1)) in_right) (internalConst _ (B := fixed ℕ) 1)))
            (legalFam_const_sub A))
      obtain ⟨u, hu⟩ := approx_hsum (small_level G) hsr
      exact ⟨u, fun i => by
        have hi := hu i; dsimp only at hi ⊢
        have hq : (fun j : Level => ((partT (left (zip i j)) (right (zip i j))).lo ⊓ A).dim) =
            fun j : Level => ((partT i j).lo ⊓ A).dim := funext fun j => by rw [left_zip, right_zip]
        rwa [hq] at hi⟩
    have hhi_app : ∃ u, Approx (I := Throw) (fun i => hsum (I := Level) (fun j => ((partT i j).hi ⊓ A).dim)) u := by
      have hsr : ∃ u, Approx (I := ProdObj Throw Level) (fun p => ((partT (left p) (right p)).hi ⊓ A).dim) u :=
        legalSubVal_dim (testable_prod instTestableThrow instTestableLevel)
          (legalFam_inf_sub (bins_post_legal_param x in_left (internalComp (hval_internal (courses + 1)) in_right))
            (legalFam_const_sub A))
      obtain ⟨u, hu⟩ := approx_hsum (small_level G) hsr
      exact ⟨u, fun i => by
        have hi := hu i; dsimp only at hi ⊢
        have hq : (fun j : Level => ((partT (left (zip i j)) (right (zip i j))).hi ⊓ A).dim) =
            fun j : Level => ((partT i j).hi ⊓ A).dim := funext fun j => by rw [left_zip, right_zip]
        rwa [hq] at hi⟩
    have hli_f (i : Throw) : ∃ a, Approx (I := Level) (fun j => ((partT i j).lo ⊓ A).dim) a :=
      legalSubVal_dim instTestableLevel (legalFam_inf_sub (bins_post_legal_param x (internalConst Level i)
        (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal (courses + 1)) (internalConst Level (B := fixed ℕ) 1))) (legalFam_const_sub A))
    have hhi_f (i : Throw) : ∃ a, Approx (I := Level) (fun j => ((partT i j).hi ⊓ A).dim) a :=
      legalSubVal_dim instTestableLevel (legalFam_inf_sub (bins_post_legal_param x (internalConst Level i)
        (hval_internal (courses + 1))) (legalFam_const_sub A))
    have hsum_app : ∃ u, Approx (I := Throw) (fun i => hsum (I := Level) (fun j =>
        ((partT i j).lo ⊓ A).dim + ((partT i j).hi ⊓ A).dim)) u := by
      obtain ⟨u, hu⟩ := approx_add hlo_app hhi_app
      exact ⟨u, fun i => by
        have hi := hu i; dsimp only at hi ⊢
        rwa [← hsum_add (small_level G) (hli_f i) (hhi_f i)] at hi⟩
    rw [← ravg_mul 2 hlo_app, ← ravg_sub hsum_app (approx_mul 2 hlo_app)]
    have hrow (i : Throw) :
        hsum (I := Level) (fun j => ((partT i j).lo ⊓ A).dim + ((partT i j).hi ⊓ A).dim) -
        2 * hsum (I := Level) (fun j => ((partT i j).lo ⊓ A).dim) = A.dim := by
      have hinf_val : LegalSubVal (V := V) (fun b => (b ⊓ A).dim) := by
        have h0 : LegalSubVal (V := V) (fun b => (A ⊓ b).dim) := FrameMetric.legalSubVal_inf_dim A
        have heq_f : (fun b : V.Sub => (b ⊓ A).dim) = fun b => (A ⊓ b).dim := funext fun b => by rw [inf_comm]
        rwa [heq_f]
      have k : hsum (I := Level) (fun j => ((partT i j).hi ⊓ A).dim - ((partT i j).lo ⊓ A).dim) = A.dim := by
        have k0 := ((bins G).slices i x).sum_drop (bins G).mn1 (f := fun b => (b ⊓ A).dim) hinf_val
        simp only [top_inf_eq, bot_inf_eq, sub_bot_dim, sub_zero] at k0
        exact k0
      rw [hsum_add (small_level G) (hli_f i) (hhi_f i), ← k, hsum_sub (small_level G) (hhi_f i) (hli_f i)]
      ring
    simp_rw [hrow, ErXtrClean.ravg_const]
  change |(bins G).ht *
      (ErXtrClean.ravg (I := Throw) (fun i => hsum (I := Level) (fun j =>
        ((partT i j).lo ⊓ A).dim + ((partT i j).hi ⊓ A).dim))
        - countR G * A.dim) -
      2 * flagMoment ((bins G).trim x) A| ≤ 2 * ((bins G).err * A.dim)
  apply abs_le.mpr
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hlm := congrArg (fun a => a * A.dim) (low_mark (G := G))
  have hhe := congrArg (fun a => (bins G).ht * a) he
  constructor <;> linarith only [hlm, hhe, h₁, h₂]

private def fixedBit {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    (pos : 0 < V.dim) (A : V.Sub) : (room Ω pos).Ray where
  val _ := subFlag A
  legal Q _ := by
    refine ⟨fun P _ t ht => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := ht
      change C.zoneSpace.plot (I := P) (fun p => Law.code ((subFlag A).cut (t p)).zone)
      have heq : (fun p => Law.code ((subFlag A).cut (t p)).zone) =
          fun p => Law.code ((subFlag A).cut (ieval w p)).zone :=
        funext fun p => congrArg Law.code (congrArg Sub.zone (congrArg (subFlag A).cut (congrFun hw p)))
      rw [heq]; exact ErXtrClean.legal_iff.mp (subFlag A).legal P w
    · obtain ⟨s, hs⟩ := (subFlag A).support
      exact ⟨fun _ => s, internalConst Q.obj (B := HFinset (fixed ℝ)) s.points, fun _ => hs⟩

/-- Expected normalized sum of endpoint intersections with fixed cut (`Launch/Anchor.lean`). -/
def mix (A : V.Sub) : G.R :=
  (z.tray.lo ⊓ fixedCut (Ω := Samples T) pos A).dim + (z.tray.hi ⊓ fixedCut (Ω := Samples T) pos A).dim

theorem mix_error (A : V.Sub) :
    |(bins G).ht * (countR G * z.mix A - countR G * (fixedCut (Ω := T) pos A).dim) -
      2 * (fixedBit (Ω := T) pos A).pair z.trim| ≤ 2 * ((bins G).err * (fixedCut (Ω := T) pos A).dim) := by
  have hmix_eq : z.mix A = (room (Samples T) pos).mean (At (fun t i j (_ : Jog) =>
      ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)) := by
    unfold mix Cut.dim Lab.mean
    have ha := (room (Samples T) pos).cut_dim_approx (z.tray.lo ⊓ fixedCut (Ω := Samples T) pos A)
    have hb := (room (Samples T) pos).cut_dim_approx (z.tray.hi ⊓ fixedCut (Ω := Samples T) pos A)
    rw [← add_div, ← ravg_add ha hb]; rfl
  have happ : ∃ u, Approx (At (fun t i j (_ : Jog) => ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)) u :=
    approx_add ((room (Samples T) pos).cut_dim_approx (z.tray.lo ⊓ fixedCut (Ω := Samples T) pos A))
      ((room (Samples T) pos).cut_dim_approx (z.tray.hi ⊓ fixedCut (Ω := Samples T) pos A))
  rw [hmix_eq, pay_room (pos := pos) _ happ]
  simp only [ErXtrClean.ravg_const]
  have hFC_dim : (fixedCut (Ω := T) pos A).dim = A.dim / V.dim := by
    unfold Cut.dim Lab.mean; rw [room_mass pos]; change ErXtrClean.ravg (fun _ : T => A.dim) / V.dim = _; rw [ErXtrClean.ravg_const]
  have h1 : ∃ u, Approx (I := T) (fun t => ErXtrClean.ravg (fun i : Throw =>
      hsum (I := Level) (fun j : Level => ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim))) u := by
    have h3 : ∃ u, Approx (fun p : ProdObj (ProdObj T Throw) Level =>
        ((z.part (left (left p)) (right (left p)) (right p)).lo ⊓ A).dim +
        ((z.part (left (left p)) (right (left p)) (right p)).hi ⊓ A).dim) u := by
      obtain ⟨u0, hu0⟩ := happ
      let k0 : Jog := Classical.choice instNonemptyJog
      obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
        (StackOps.internal_ipair (internalComp in_left in_left)
          (StackOps.internal_ipair (internalComp in_right in_left) (StackOps.internal_ipair in_right (internalConst _ k0))))
      exact ⟨v, fun p => by
        rw [← congrFun hv p]
        simpa only [At, ifst_ipair, isnd_ipair] using hu0 (ipair (left (left p)) (ipair (right (left p)) (ipair (right p) k0)))⟩
    obtain ⟨u4, hu4⟩ := approx_hsum (small_level G) h3
    exact approx_ravg_of_pair (f := fun t i => hsum (I := Level) (fun j =>
      ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)) ⟨u4, fun p => by
      have hp := hu4 p; dsimp only at hp ⊢
      have hq : (fun j : Level => ((z.part (left (left (zip p j))) (right (left (zip p j))) (right (zip p j))).lo ⊓ A).dim +
          ((z.part (left (left (zip p j))) (right (left (zip p j))) (right (zip p j))).hi ⊓ A).dim) =
        fun j : Level => ((z.part (left p) (right p) j).lo ⊓ A).dim + ((z.part (left p) (right p) j).hi ⊓ A).dim :=
        funext fun j => by simp only [left_zip, right_zip]
      rwa [hq] at hp⟩
  have h2 : ∃ u, Approx (I := T) (fun t => R12EngineLift.Flag.pairCuts (subFlag A).cut ((bins G).trim (z.X full t)).cut) u :=
    (room T pos).ray_pair_approx (fixedBit (Ω := T) pos A) z.trim
  have hLHS_app : ∃ u, Approx (I := T) (fun t =>
      (bins G).ht * (ErXtrClean.ravg (fun i : Throw => hsum (I := Level) (fun j : Level =>
        ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)) - countR G * A.dim) -
      2 * R12EngineLift.Flag.pairCuts (subFlag A).cut ((bins G).trim (z.X full t)).cut) u :=
    approx_sub (approx_mul (bins G).ht (approx_sub h1 (approx_const T (countR G * A.dim)))) (approx_mul 2 h2)
  have hL_eq : (bins G).ht * ((room T pos).mean (fun t => ErXtrClean.ravg (fun i =>
      hsum (I := Level) (fun j => ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim))) -
      countR G * (fixedCut (Ω := T) pos A).dim) -
      2 * (fixedBit (Ω := T) pos A).pair z.trim =
      ErXtrClean.ravg (fun t =>
        (bins G).ht * (ErXtrClean.ravg (fun i : Throw => hsum (I := Level) (fun j : Level =>
          ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)) - countR G * A.dim) -
        2 * R12EngineLift.Flag.pairCuts (subFlag A).cut ((bins G).trim (z.X full t)).cut) / V.dim := by
    rw [ravg_sub (approx_mul (bins G).ht (approx_sub h1 (approx_const T (countR G * A.dim)))) (approx_mul 2 h2),
      ravg_mul (bins G).ht (approx_sub h1 (approx_const T (countR G * A.dim))),
      ravg_sub h1 (approx_const T (countR G * A.dim)), ErXtrClean.ravg_const, ravg_mul 2 h2]
    unfold Ray.pair Lab.mean; rw [room_mass pos, hFC_dim]
    have hne : V.dim ≠ 0 := pos.ne'
    change (bins G).ht * (ErXtrClean.ravg _ / V.dim - countR G * (A.dim / V.dim)) - 2 * (ErXtrClean.ravg _ / V.dim) = _
    field_simp [hne]; rfl
  rw [hL_eq, abs_div, abs_of_pos pos, hFC_dim, show 2 * ((bins G).err * (A.dim / V.dim)) = (2 * ((bins G).err * A.dim)) / V.dim by ring]
  refine div_le_div_of_nonneg_right ?_ pos.le
  rw [abs_le]
  constructor
  · have h := ravg_mono (approx_const T (-(2 * ((bins G).err * A.dim)))) hLHS_app fun t => (abs_le.mp (page (z.X full t) A)).1
    rwa [ErXtrClean.ravg_const] at h
  · have h := ravg_mono hLHS_app (approx_const T (2 * ((bins G).err * A.dim))) fun t => (abs_le.mp (page (z.X full t) A)).2
    rwa [ErXtrClean.ravg_const] at h

omit [PlayerDials.Deep G] in
private theorem grow_of_mem_Icc_G {p x : G.R} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    W1.Grow p.val x.val 1 := by
  have hle2 : x.val ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h2 : (2 : G.R) ≤ x := by
      rw [show (2 : G.R) = res G 2 from by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring,
        ← res_val x]
      exact res_mono (mod_two G) (mod_mem x.property) hgt.le
    linarith
  have hge_neg1 : -1 ≤ x.val := by
    by_contra hlt; push Not at hlt
    have hn1 : x ≤ -1 := by
      rw [← res_val x, show (-1 : G.R) = res G (-1) from by rw [res_neg_of_mod (mod_one G), res_one]]
      exact res_mono (mod_mem x.property) (mod_neg (mod_one G)) hlt.le
    linarith
  have habs : |x.val| ≤ 2 := abs_le.mpr ⟨by linarith, hle2⟩
  exact ⟨1, by rw [abs_one, mul_one, pow_one]; exact habs.trans (le_max_left _ _)⟩

theorem trim_pair_le (A : V.Sub) :
    W1.AlmostLE (ruby G).val ((fixedBit (Ω := T) pos A).pair z.trim).val 0 := by
  have he : (fixedBit (Ω := T) pos A).energy = (fixedCut (Ω := T) pos A).dim := by
    unfold Ray.energy Ray.pair Cut.dim Lab.mean; rw [room_mass pos]
    exact congrArg (· / V.dim) (congrArg ErXtrClean.ravg (funext fun _ => by
      change R12EngineLift.Flag.pairCuts (subFlag A).cut (subFlag A).cut = A.dim
      rw [GradeOps.subFlag_pair, GradeOps.subFlag_moment, inf_idem]))
  have hm_r : (fixedBit (Ω := T) pos A).Mild (ruby G) := by
    unfold Ray.Mild; rw [he]
    exact grow_of_mem_Icc_G (Cut.dim_nonneg _) (Cut.unit _)
  have hm_n : (fixedBit (Ω := T) pos A).Mild (nGoal G) := by
    unfold Ray.Mild; rw [he]
    exact grow_of_mem_Icc_G (Cut.dim_nonneg _) (Cut.unit _)
  have hs := z.silent (fixedBit (Ω := T) pos A) (fun _ => Ray.ext (room T pos) (fun _ => rfl)) hm_n
  have hnr := z.trim_near.pair_r hm_r
  -- `pair (trim) ≈ pair (X full) ≤ₐ 0`!
  change W1.Much (ruby G).val (max (((fixedBit (Ω := T) pos A).pair (z.X full)).val - 0) 0) 1 at hs
  change W1.Much (ruby G).val (max (((fixedBit (Ω := T) pos A).pair z.trim).val - 0) 0) 1
  rw [sub_zero] at hs ⊢
  have hle : max ((fixedBit (Ω := T) pos A).pair z.trim).val 0 ≤
      |((fixedBit (Ω := T) pos A).pair z.trim).val - ((fixedBit (Ω := T) pos A).pair (z.X full)).val| +
      max ((fixedBit (Ω := T) pos A).pair (z.X full)).val 0 := by
    rcases le_total 0 ((fixedBit (Ω := T) pos A).pair z.trim).val with h | h
    · rw [max_eq_left h]; linarith [le_abs_self (((fixedBit (Ω := T) pos A).pair z.trim).val - ((fixedBit (Ω := T) pos A).pair (z.X full)).val),
        le_max_left ((fixedBit (Ω := T) pos A).pair (z.X full)).val (0 : Hy ℝ)]
    · rw [max_eq_right h]; exact add_nonneg (abs_nonneg _) (le_max_right _ _)
  exact much_of_le_nonneg_L (le_max_right _ _) hle (much_add (much_of_abs_le (almostEq_symm_L hnr) (abs_abs _).le) hs)

theorem trim_pair_ge :
    W1.AlmostLE (ruby G).val 0 ((fixedBit (Ω := T) pos ⊤).pair z.trim).val := by
  let Z : (room T pos).Ray :=
    ⟨fun _ => flagShift (flagZero V) (-1 : Hy ℝ) (mod_neg (mod_one G)),
      legal_ray_shift (room T pos) 0 (-1 : Hy ℝ) (mod_neg (mod_one G))⟩
  have hZ_en : Z.energy = 1 := by
    unfold Ray.energy Ray.pair Lab.mean; rw [room_mass pos]
    have hpt : R12EngineLift.Flag.pairCuts (flagShift (flagZero V) (-1 : Hy ℝ) (mod_neg (mod_one G))).cut
        (flagShift (flagZero V) (-1 : Hy ℝ) (mod_neg (mod_one G))).cut = V.dim := by
      obtain ⟨Fr, _, _⟩ := FrameMetric.flagOrderedFrame (flagZero V)
      let c0 : Fr.Code (flagZero V) := Frame.Code.zero Fr
      let c1 : Fr.Code (flagShift (flagZero V) (-1 : Hy ℝ) (mod_neg (mod_one G))) :=
        c0.shift (-1) (mod_neg (mod_one G))
      rw [c1.pair c1, ← Fr.sum_mass]
      refine congrArg (hsum (I := Fr.index)) (funext fun i => ?_)
      have hc1 : c1.res i = -1 := by
        change res G (c0.val i + (-1)) = -1
        have h0 : c0.res i = 0 := res_zero G
        rw [res_add_of_mod (c0.mod i) (mod_neg (mod_one G)), show res G (c0.val i) = 0 from h0, zero_add, res_neg_of_mod (mod_one G), res_one]
      rw [hc1]; ring
    change ErXtrClean.ravg (fun _ : T => R12EngineLift.Flag.pairCuts (flagShift (flagZero V) (-1 : Hy ℝ) (mod_neg (mod_one G))).cut
      (flagShift (flagZero V) (-1 : Hy ℝ) (mod_neg (mod_one G))).cut) / V.dim = 1
    simp_rw [hpt, ErXtrClean.ravg_const]; exact div_self pos.ne'
  have hZ_neg : Z.pair z.trim + (fixedBit (Ω := T) pos ⊤).pair z.trim = 0 := by
    unfold Ray.pair Lab.mean
    rw [← add_div, ← ravg_add ((room T pos).ray_pair_approx Z z.trim) ((room T pos).ray_pair_approx (fixedBit (Ω := T) pos ⊤) z.trim)]
    have hpt (t : T) : R12EngineLift.Flag.pairCuts (Z.val t).cut (z.trim.val t).cut +
        R12EngineLift.Flag.pairCuts ((fixedBit (Ω := T) pos ⊤).val t).cut (z.trim.val t).cut = 0 := by
      let Zt : Flag V := Z.val t
      let Tt : Flag V := z.trim.val t
      change R12EngineLift.Flag.pairCuts Zt.cut Tt.cut + R12EngineLift.Flag.pairCuts (subFlag (⊤ : V.Sub)).cut Tt.cut = 0
      rw [GradeOps.subFlag_pair, GradeOps.flagMoment_top]
      obtain ⟨Fr, _, cT, _⟩ := FrameMetric.flagFrame (flagZero V) Tt
      let c0 : Fr.Code (flagZero V) := Frame.Code.zero Fr
      let c1 : Fr.Code Zt := c0.shift (-1) (mod_neg (mod_one G))
      rw [c1.pair cT]; unfold flagTr; rw [cT.tr]
      have ha1 := frame_code_pair_approx c1 cT
      have ha2 : ∃ u, Approx (I := Fr.index) (fun i => cT.res i * Fr.mass i) u :=
        frame_res_mul_mass_approx Fr cT.val cT.internal cT.mod
      rw [← hsum_add Fr.small ha1 ha2]
      have h0_fn : (fun i => c1.res i * cT.res i * Fr.mass i + cT.res i * Fr.mass i) = fun _ => 0 := funext fun i => by
        have hc1 : c1.res i = -1 := by
          change res G (c0.val i + (-1)) = -1
          have h0 : c0.res i = 0 := res_zero G
          rw [res_add_of_mod (c0.mod i) (mod_neg (mod_one G)), show res G (c0.val i) = 0 from h0, zero_add, res_neg_of_mod (mod_one G), res_one]
        rw [hc1]; ring
      rw [h0_fn, hsum_zero Fr.small]
    change ErXtrClean.ravg (I := T) (fun t => R12EngineLift.Flag.pairCuts (Z.val t).cut (z.trim.val t).cut +
        R12EngineLift.Flag.pairCuts ((fixedBit (Ω := T) pos ⊤).val t).cut (z.trim.val t).cut) / (room T pos).mass = 0
    simp_rw [hpt, ErXtrClean.ravg_const, zero_div]
  have hmZ_r : Z.Mild (ruby G) := by unfold Ray.Mild; rw [hZ_en]; exact grow_one _
  have hmZ_n : Z.Mild (nGoal G) := by unfold Ray.Mild; rw [hZ_en]; exact grow_one _
  have hs := z.silent Z (fun _ => Ray.ext (room T pos) (fun _ => rfl)) hmZ_n
  have hnr := z.trim_near.pair_r hmZ_r
  have hZ_le : W1.AlmostLE (ruby G).val (Z.pair z.trim).val 0 := by
    change W1.Much (ruby G).val (max ((Z.pair (z.X full)).val - 0) 0) 1 at hs
    change W1.Much (ruby G).val (max ((Z.pair z.trim).val - 0) 0) 1
    rw [sub_zero] at hs ⊢
    have hle : max (Z.pair z.trim).val 0 ≤ |(Z.pair z.trim).val - (Z.pair (z.X full)).val| + max (Z.pair (z.X full)).val 0 := by
      rcases le_total 0 (Z.pair z.trim).val with h | h
      · rw [max_eq_left h]; linarith [le_abs_self ((Z.pair z.trim).val - (Z.pair (z.X full)).val), le_max_left (Z.pair (z.X full)).val (0 : Hy ℝ)]
      · rw [max_eq_right h]; exact add_nonneg (abs_nonneg _) (le_max_right _ _)
    exact much_of_le_nonneg_L (le_max_right _ _) hle (much_add (much_of_abs_le (almostEq_symm_L hnr) (abs_abs _).le) hs)
  have hval_eq : (Z.pair z.trim) = -((fixedBit (Ω := T) pos ⊤).pair z.trim) := eq_neg_of_add_eq_zero_left hZ_neg
  rw [hval_eq] at hZ_le
  -- `(-a).val` differs from `-a.val` by `G.Tiny`!
  let x := (fixedBit (Ω := T) pos ⊤).pair z.trim
  have mx : G.Mod x.val := mod_mem x.property
  have ht : G.Tiny (-x.val - (-x).val) := by
    have h := res_approx (mod_neg mx)
    have hne : res G (-x.val) = -x := (res_neg_of_mod mx).trans (congrArg Neg.neg (res_val x))
    rwa [hne] at h
  change W1.Much (ruby G).val (max ((-x).val - 0) 0) 1 at hZ_le
  change W1.Much (ruby G).val (max (0 - x.val) 0) 1
  rw [sub_zero] at hZ_le; rw [zero_sub]
  have hle : max (-x.val) 0 ≤ |-x.val - (-x).val| + max (-x).val 0 := by
    rcases le_total 0 (-x.val) with h | h
    · rw [max_eq_left h]; linarith [le_abs_self (-x.val - (-x).val), le_max_left (-x).val (0 : Hy ℝ)]
    · rw [max_eq_right h]; exact add_nonneg (abs_nonneg _) (le_max_right _ _)
  exact much_of_le_nonneg_L (le_max_right _ _) hle
    (much_add (much_of_abs_le (much_of_tiny_mod (mod_mem (ruby G).property) ht) (abs_abs _).le) hZ_le)

private theorem pearl_inv_pos : (0 : G.R) < (pearl G)⁻¹ := by
  have h2 : (2 : G.R) ≤ pearl G := by
    rw [show (2 : G.R) = res G 2 from by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring]
    exact res_mono (mod_two G) (q_mod_deep (by omega)) (q_ge_two 509100000)
  exact inv_pos.mpr (by linarith)

private theorem err_div_ht_le_quarter_pearl_inv :
    2 * ((bins G).err / (bins G).ht) ≤ (pearl G)⁻¹ / 2 := by
  have hht_inv : (bins G).ht⁻¹ = res G (Q 509200000) := by
    apply inv_eq_of_mul_eq_one_right
    change res G (Q 509200000)⁻¹ * res G (Q 509200000) = 1
    rw [← res_mul_of_mod (q_inv_mod_deep G 509200000) (q_mod_deep (by omega)),
      inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne', res_one]
  have herr_div : (bins G).err / (bins G).ht = res G (Q 509600000)⁻¹ := by
    rw [div_eq_mul_inv, hht_inv, bins_err, div_eq_mul_inv,
      ← res_mul_of_mod (mod_mul (q_inv_mod_deep G 509200000) (q_inv_mod_deep G 509600000)) (q_mod_deep (by omega))]
    congr 1
    have hne : (Q 509200000 : Hy ℝ) ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 509200000)).ne'
    field_simp [hne]
  have hp_inv : (pearl G)⁻¹ = res G (Q 509100000)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    change res G (Q 509100000) * res G (Q 509100000)⁻¹ = 1
    rw [← res_mul_of_mod (q_mod_deep (by omega)) (q_inv_mod_deep G 509100000),
      mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509100000)).ne', res_one]
  rw [herr_div, hp_inv, le_div_iff₀ (by norm_num : (0 : G.R) < 2)]
  have h4 : (4 : G.R) = res G 4 := by
    rw [show (4 : Hy ℝ) = (1 + 1) + (1 + 1) by norm_num, res_add_of_mod (mod_add (mod_one G) (mod_one G)) (mod_add (mod_one G) (mod_one G)),
      res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
  have m4 : G.Mod (4 : Hy ℝ) := by rw [show (4 : Hy ℝ) = 2 + 2 by norm_num]; exact mod_add (mod_two G) (mod_two G)
  rw [show 2 * res G (Q 509600000)⁻¹ * 2 = 4 * res G (Q 509600000)⁻¹ by ring, h4, ← res_mul_of_mod m4 (q_inv_mod_deep G 509600000)]
  refine res_mono (mod_mul m4 (q_inv_mod_deep G 509600000)) (q_inv_mod_deep G 509100000) ?_
  have hq1 : (0 : Hy ℝ) < Q 509100000 := lt_of_lt_of_le (by norm_num) (q_ge_two 509100000)
  have hq2 : (0 : Hy ℝ) < Q 509600000 := lt_of_lt_of_le (by norm_num) (q_ge_two 509600000)
  rw [mul_inv_le_iff₀ hq2, ← div_eq_inv_mul, le_div_iff₀ hq1]
  have hm : (W3.XTR.qScale 509100001 (by omega)).Mod (4 * Q 509100000) :=
    mod_mul (by rw [show (4 : Hy ℝ) = 2 + 2 by norm_num]; exact mod_add (mod_two _) (mod_two _)) (q_mod (by omega))
  have hbd := (le_abs_self _).trans (q_bound (i := 509100001) (j := 509600000) (hi := by omega) (by omega) hm)
  linarith

private theorem pair_div_ht_le_half_pearl_inv {x : G.R} (hx : W1.AlmostLE (ruby G).val x.val 0) :
    2 * x / (bins G).ht ≤ (pearl G)⁻¹ / 2 := by
  rcases le_total x 0 with hnp | hpos
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (bins_ht_pos G).le) (div_nonneg pearl_inv_pos.le (by norm_num))
  · have hht_inv : (bins G).ht⁻¹ = res G (Q 509200000) := by
      apply inv_eq_of_mul_eq_one_right
      change res G (Q 509200000)⁻¹ * res G (Q 509200000) = 1
      rw [← res_mul_of_mod (q_inv_mod_deep G 509200000) (q_mod_deep (by omega)),
        inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne', res_one]
    have h4x_m : W1.Much (ruby G).val (4 * (pearl G).val * (Q 509200000) * max x.val 0) 1 := by
      change W1.Much (ruby G).val (max (x.val - 0) 0) 1 at hx; rw [sub_zero] at hx
      have hgr1 : W1.Grow (ruby G).val (4 * (pearl G).val) 1 := by
        have h4 : W1.Grow (ruby G).val 4 1 := by
          rw [show (4 : Hy ℝ) = (1 + 1) + (1 + 1) by norm_num]
          exact grow_add (grow_add (grow_one _) (grow_one _)) (grow_add (grow_one _) (grow_one _))
        exact grow_mul_one_L h4 (res_grow_of_le_L (by omega) (by omega))
      have hgr2 : W1.Grow (ruby G).val (4 * (pearl G).val * Q 509200000) 1 :=
        grow_mul_one_L hgr1 (q_grow_res_L (by omega) (by omega))
      rw [mul_comm]
      exact much_mul_grow hx hgr2
    have hp_nn : (0 : Hy ℝ) ≤ (pearl G).val := by
      have hp0 : (0 : G.R) ≤ pearl G := (inv_pos.mp pearl_inv_pos).le
      by_contra hlt; push Not at hlt
      have h0 : pearl G = 0 := le_antisymm (by rw [← res_val (pearl G), ← res_zero]; exact res_mono (mod_mem (pearl G).property) (mod_zero G) hlt.le) hp0
      exact (inv_pos.mp pearl_inv_pos).ne' h0
    have hlt1 : 4 * (pearl G).val * Q 509200000 * max x.val 0 < 1 := by
      by_contra hge; push Not at hge
      have hnn : 0 ≤ 4 * (pearl G).val * Q 509200000 * max x.val 0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp_nn) (le_trans (by norm_num) (q_ge_two 509200000))) (le_max_right _ _)
      exact h4x_m ⟨0, by rw [pow_zero, one_mul, abs_one, abs_of_nonneg hnn]; exact hge⟩
    have hle_prod : 4 * pearl G * res G (Q 509200000) * x ≤ 1 := by
      have m4 : G.Mod (4 : Hy ℝ) := by rw [show (4 : Hy ℝ) = 2 + 2 by norm_num]; exact mod_add (mod_two G) (mod_two G)
      have mP : G.Mod (pearl G).val := mod_mem (pearl G).property
      have mQ : G.Mod (Q 509200000) := q_mod_deep (by omega)
      have mX : G.Mod x.val := mod_mem x.property
      have h4 : (4 : G.R) = res G 4 := by
        rw [show (4 : Hy ℝ) = (1 + 1) + (1 + 1) by norm_num, res_add_of_mod (mod_add (mod_one G) (mod_one G)) (mod_add (mod_one G) (mod_one G)),
          res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
      have hprod_eq : 4 * pearl G * res G (Q 509200000) * x =
          res G (4 * (pearl G).val * Q 509200000 * x.val) := by
        rw [res_mul_of_mod (mod_mul (mod_mul m4 mP) mQ) mX, res_mul_of_mod (mod_mul m4 mP) mQ,
          res_mul_of_mod m4 mP, ← h4, res_val (pearl G), res_val x]
      rw [hprod_eq, ← res_one]
      refine res_mono (mod_mul (mod_mul (mod_mul m4 mP) mQ) mX) (mod_one G) ?_
      have hle_max : 4 * (pearl G).val * Q 509200000 * x.val ≤ 4 * (pearl G).val * Q 509200000 * max x.val 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (mul_nonneg (by norm_num) hp_nn) (le_trans (by norm_num) (q_ge_two 509200000)))
      exact hle_max.trans hlt1.le
    rw [div_eq_mul_inv, hht_inv, le_div_iff₀ (by norm_num : (0 : G.R) < 2)]
    have hp_pos : (0 : G.R) < pearl G := inv_pos.mp pearl_inv_pos
    rw [← mul_le_mul_iff_right₀ hp_pos, mul_inv_cancel₀ hp_pos.ne']
    linarith only [hle_prod]

theorem high_mix (A : V.Sub) :
    z.mix A ≤ (fixedCut (Ω := Samples T) pos A).dim + (pearl G)⁻¹ * z.tray.share := by
  have he : (fixedCut (Ω := Samples T) pos A).dim = (fixedCut (Ω := T) pos A).dim := by
    unfold Cut.dim Lab.mean; rw [room_mass pos, room_mass pos]
    change ErXtrClean.ravg (fun _ : Samples T => A.dim) / V.dim = ErXtrClean.ravg (fun _ : T => A.dim) / V.dim
    rw [ErXtrClean.ravg_const, ErXtrClean.ravg_const]
  rw [he, z.share]
  have h := (abs_le.mp (z.mix_error A)).2
  have hmul_pos : 0 < (bins G).ht * countR G := mul_pos (bins_ht_pos G) (countR_pos G)
  have h1 : (bins G).ht * countR G * (z.mix A - (fixedCut (Ω := T) pos A).dim) ≤
      2 * (fixedBit (Ω := T) pos A).pair z.trim + 2 * ((bins G).err * (fixedCut (Ω := T) pos A).dim) := by
    linarith only [h]
  have h2 : z.mix A - (fixedCut (Ω := T) pos A).dim ≤
      (2 * (fixedBit (Ω := T) pos A).pair z.trim / (bins G).ht +
        2 * ((bins G).err / (bins G).ht) * (fixedCut (Ω := T) pos A).dim) * (countR G)⁻¹ := by
    have hdiv := (le_div_iff₀' hmul_pos).mpr h1
    have hrhs : (2 * (fixedBit (Ω := T) pos A).pair z.trim + 2 * ((bins G).err * (fixedCut (Ω := T) pos A).dim)) / ((bins G).ht * countR G) =
        (2 * (fixedBit (Ω := T) pos A).pair z.trim / (bins G).ht + 2 * ((bins G).err / (bins G).ht) * (fixedCut (Ω := T) pos A).dim) * (countR G)⁻¹ := by
      have hne1 := (bins_ht_pos G).ne'; have hne2 := countR_ne_zero G
      field_simp [hne1, hne2]
    rwa [hrhs] at hdiv
  have hp1 := pair_div_ht_le_half_pearl_inv (z.trim_pair_le A)
  have hp2 : 2 * ((bins G).err / (bins G).ht) * (fixedCut (Ω := T) pos A).dim ≤ (pearl G)⁻¹ / 2 := by
    calc 2 * ((bins G).err / (bins G).ht) * (fixedCut (Ω := T) pos A).dim
        ≤ 2 * ((bins G).err / (bins G).ht) * 1 :=
          mul_le_mul_of_nonneg_left (Cut.unit _) (mul_nonneg (by norm_num) (div_nonneg (bins G).err_nn (bins_ht_pos G).le))
      _ = 2 * ((bins G).err / (bins G).ht) := mul_one _
      _ ≤ (pearl G)⁻¹ / 2 := err_div_ht_le_quarter_pearl_inv
  have hsum_le : 2 * (fixedBit (Ω := T) pos A).pair z.trim / (bins G).ht +
      2 * ((bins G).err / (bins G).ht) * (fixedCut (Ω := T) pos A).dim ≤ (pearl G)⁻¹ := by
    linarith only [hp1, hp2]
  have h3 := mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr (countR_pos G).le)
  linarith only [h2, h3]

theorem low_mix :
    1 - (pearl G)⁻¹ * z.tray.share ≤ z.tray.lo.dim + z.tray.hi.dim := by
  have he : z.mix ⊤ = z.tray.lo.dim + z.tray.hi.dim := by
    unfold mix
    have htop : fixedCut (Ω := Samples T) pos ⊤ = ⊤ := Cut.ext (room (Samples T) pos) (fun _ => rfl)
    rw [htop, inf_top_eq, inf_top_eq]
  have hd : (fixedCut (Ω := T) pos ⊤).dim = 1 := by
    unfold Cut.dim Lab.mean; rw [room_mass pos]
    change ErXtrClean.ravg (fun _ : T => (⊤ : V.Sub).dim) / V.dim = 1
    rw [sub_top_dim, ErXtrClean.ravg_const, div_self pos.ne']
  have h := (abs_le.mp (z.mix_error ⊤)).1
  rw [he, hd, mul_one, mul_one] at h
  rw [z.share]
  have hmul_pos : 0 < (bins G).ht * countR G := mul_pos (bins_ht_pos G) (countR_pos G)
  have h1 : (bins G).ht * countR G * (1 - (z.tray.lo.dim + z.tray.hi.dim)) ≤
      2 * (-((fixedBit (Ω := T) pos ⊤).pair z.trim)) + 2 * (bins G).err := by
    linarith only [h]
  have h2 : 1 - (z.tray.lo.dim + z.tray.hi.dim) ≤
      (2 * (-((fixedBit (Ω := T) pos ⊤).pair z.trim)) / (bins G).ht + 2 * ((bins G).err / (bins G).ht)) * (countR G)⁻¹ := by
    have hdiv := (le_div_iff₀' hmul_pos).mpr h1
    have hrhs : (2 * (-((fixedBit (Ω := T) pos ⊤).pair z.trim)) + 2 * (bins G).err) / ((bins G).ht * countR G) =
        (2 * (-((fixedBit (Ω := T) pos ⊤).pair z.trim)) / (bins G).ht + 2 * ((bins G).err / (bins G).ht)) * (countR G)⁻¹ := by
      have hne1 := (bins_ht_pos G).ne'; have hne2 := countR_ne_zero G
      field_simp [hne1, hne2]
    rwa [hrhs] at hdiv
  have hge := z.trim_pair_ge
  have hneg_le : W1.AlmostLE (ruby G).val (-((fixedBit (Ω := T) pos ⊤).pair z.trim)).val 0 := by
    let x := (fixedBit (Ω := T) pos ⊤).pair z.trim
    have mx : G.Mod x.val := mod_mem x.property
    have ht' : G.Tiny ((-x).val - (-x.val)) := by
      have h := tiny_neg (res_approx (mod_neg mx))
      have hne : res G (-x.val) = -x := (res_neg_of_mod mx).trans (congrArg Neg.neg (res_val x))
      rw [hne] at h; simpa only [neg_sub] using h
    change W1.Much (ruby G).val (max (0 - x.val) 0) 1 at hge
    change W1.Much (ruby G).val (max ((-x).val - 0) 0) 1
    rw [zero_sub] at hge; rw [sub_zero]
    have hle : max (-x).val 0 ≤ |(-x).val - (-x.val)| + max (-x.val) 0 := by
      rcases le_total 0 (-x).val with h3 | h3
      · rw [max_eq_left h3]; linarith [le_abs_self ((-x).val - (-x.val)), le_max_left (-x.val) (0 : Hy ℝ)]
      · rw [max_eq_right h3]; exact add_nonneg (abs_nonneg _) (le_max_right _ _)
    exact much_of_le_nonneg_L (le_max_right _ _) hle
      (much_add (much_of_abs_le (much_of_tiny_mod (mod_mem (ruby G).property) ht') (abs_abs _).le) hge)
  have hp1 := pair_div_ht_le_half_pearl_inv hneg_le
  have hp2 := err_div_ht_le_quarter_pearl_inv (G := G)
  have h3 := mul_le_mul_of_nonneg_right (show 2 * (-((fixedBit (Ω := T) pos ⊤).pair z.trim)) / (bins G).ht +
      2 * ((bins G).err / (bins G).ht) ≤ (pearl G)⁻¹ by linarith only [hp1, hp2]) (inv_nonneg.mpr (countR_pos G).le)
  linarith only [h2, h3]

/-- Pad with same endpoints (`Launch/Anchor.lean`). -/
theorem packed : trayPacked z.tray (peak G) := by
  refine ⟨z.tray.lo, z.tray.hi, (pearl G)⁻¹ * z.tray.share, ?_, fun w => (z.piece w).le, ?_, ⟨z.low_mix, z.high_mix⟩⟩
  · -- `W1.Much (peak G).val ((pearl G)⁻¹ * z.tray.share).val z.tray.share.val`!
    have hp_inv : (pearl G)⁻¹ = res G (Q 509100000)⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      change res G (Q 509100000) * res G (Q 509100000)⁻¹ = 1
      rw [← res_mul_of_mod (q_mod_deep (by omega)) (q_inv_mod_deep G 509100000),
        mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509100000)).ne', res_one]
    have hsh_pos : (0 : Hy ℝ) < z.tray.share.val := by
      rw [z.share]
      have hpos : (0 : G.R) < (countR G)⁻¹ := inv_pos.mpr (countR_pos G)
      by_contra hle; push Not at hle
      exact hpos.ne' (le_antisymm (by rw [← res_val (countR G)⁻¹, ← res_zero]; exact res_mono (mod_mem (countR G)⁻¹.property) (mod_zero G) hle) hpos.le)
    have hdiff : G.Tiny (((pearl G)⁻¹ * z.tray.share).val - (Q 509100000)⁻¹ * z.tray.share.val) := by
      rw [hp_inv]
      have msh : G.Mod z.tray.share.val := mod_mem z.tray.share.property
      have ht1 := tiny_neg (res_approx (mod_mul (q_inv_mod_deep G 509100000) msh))
      have heq : res G (Q 509100000)⁻¹ * z.tray.share = res G ((Q 509100000)⁻¹ * z.tray.share.val) :=
        ((res_mul_of_mod (q_inv_mod_deep G 509100000) msh).trans (congrArg (res G (Q 509100000)⁻¹ * ·) (res_val z.tray.share))).symm
      rw [heq]; simpa only [neg_sub] using ht1
    have hsh_mod : G.Mod z.tray.share.val⁻¹ := by
      rw [z.share]
      have hsh_eq : (countR G)⁻¹ = res G (Q 509400000)⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        change res G (Q 509400000) * res G (Q 509400000)⁻¹ = 1
        rw [← res_mul_of_mod (q_mod_deep (by omega)) (q_inv_mod_deep G 509400000),
          mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509400000)).ne', res_one]
      rw [hsh_eq]
      have ht := res_approx (q_inv_mod_deep G 509400000)
      have hm := tiny_mul_mod ht (mod_mul (mod_two G) (q_mod_deep (i := 509400000) (by omega)))
      have hlt := ScaleExt.tiny_iff.mp hm 0; rw [pow_zero, inv_one] at hlt
      have hqpos : (0 : Hy ℝ) < 2 * Q 509400000 := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (q_ge_two 509400000))
      rw [abs_mul, abs_of_pos hqpos] at hlt
      have hge : (2 * Q 509400000)⁻¹ ≤ (res G (Q 509400000)⁻¹).val := by
        have hsub : |(Q 509400000)⁻¹ - (res G (Q 509400000)⁻¹).val| ≤ (2 * Q 509400000)⁻¹ := by
          rw [show (2 * Q 509400000)⁻¹ = 1 / (2 * Q 509400000) from (one_div _).symm, le_div_iff₀ hqpos]; linarith
        linarith [(abs_le.mp hsub).2, show (Q 509400000 : Hy ℝ)⁻¹ - (2 * Q 509400000)⁻¹ = (2 * Q 509400000)⁻¹ by
          have hne : (Q 509400000 : Hy ℝ) ≠ 0 := (lt_of_lt_of_le (by norm_num) (q_ge_two 509400000)).ne'
          field_simp [hne]; ring]
      refine mod_of_abs_le (mod_mul (mod_two G) (q_mod_deep (i := 509400000) (by omega))) ?_
      rw [abs_of_pos hqpos, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (inv_pos.mpr hqpos) hge))]
      exact (inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hqpos) hge) hqpos).mpr hge
    have mPk : G.Mod (peak G).val := mod_mem (peak G).property
    have ht_prod : W1.Much (peak G).val ((((pearl G)⁻¹ * z.tray.share).val - (Q 509100000)⁻¹ * z.tray.share.val) * z.tray.share.val⁻¹) 1 :=
      much_of_tiny_mod mPk (tiny_mul_mod hdiff hsh_mod)
    have hm0 : W1.Much (peak G).val (Q 509100000)⁻¹ 1 := much_peak_of_lt (G := G) (j := 509100000) (by omega)
    have hsum1 : W1.Much (peak G).val (((pearl G)⁻¹ * z.tray.share).val * z.tray.share.val⁻¹) 1 := by
      have heq1 : (((pearl G)⁻¹ * z.tray.share).val - (Q 509100000)⁻¹ * z.tray.share.val) * z.tray.share.val⁻¹ + (Q 509100000)⁻¹ =
          ((pearl G)⁻¹ * z.tray.share).val * z.tray.share.val⁻¹ := by
        field_simp [hsh_pos.ne']; ring
      rw [← heq1]; exact much_add ht_prod hm0
    intro ⟨k, hk⟩
    apply hsum1; refine ⟨k, ?_⟩
    rw [abs_one, abs_mul, abs_of_pos (inv_pos.mpr hsh_pos)]
    rw [← mul_le_mul_iff_left₀ hsh_pos, one_mul, mul_assoc (max 2 |(peak G).val| ^ k), mul_assoc,
      inv_mul_cancel₀ hsh_pos.ne', mul_one]
    rwa [abs_of_pos hsh_pos] at hk
  · exact ⟨by rw [add_comm z.tray.hi.dim]; exact z.low_mix, fun A => by dsimp only; rw [add_comm]; exact z.high_mix A⟩

end Stock
end LaunchAnchor
end LaunchCore
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
