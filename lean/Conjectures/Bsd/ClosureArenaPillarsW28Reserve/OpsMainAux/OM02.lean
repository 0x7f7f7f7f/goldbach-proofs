import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM01
import Conjectures.Bsd.ShaAvTapeP457RegisterColors.OpProps

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM02: concatenation of OpsDelayAndGate, OpsCompactExact. -/

/-! ### Begin original module OpsDelayAndGate -/
section

/-!
`ShaOpsV2MainAux.OpsDelayAndGate`:
Self-contained, reusable lemmas over `p653` (`ClosureShaOpsExactSupportsV2`):
1. `Op.gate` properties: `op_good_gate`, `op_cost_gate`, `op_pure_conj_gate` (via `FR01OpCore`).
2. `RIso` / `Meter` helpers: `cut_push_riso`, `meter_law_eval_aux`, `anchor_mono_local`.
3. `Delay.Good` calculus: `delay_opt_leader`, `delay_leader_mono`, `delay_leader_right`.
4. `TapeFull.Valid` helpers: `histCost`, `tape_ht_nonneg`, `tape_deg_bot`, `tape_deg_le_neg_ht`,
   `tape_opt_bot`, `tape_opt_top`, `tape_hn_top`, `tape_hn_bot`, `isFil_hn_tape`, `cut_tapePrice_eq`.
5. `FoldedSqFull` helpers: `sq_good_mem`, `sq_good_of_mem`, `sq_inv_of_mem`, `sq_motion_val`,
   `sq_good_wholeBin`, `sq_rate_state`, `sqExactPrice`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology Set MeasureTheory
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaAvTapeP457RegColors
open scoped ENNReal

/-! ## 1. `Op.gate` Good / Cost / Conjugation Purity -/

section OpGateHelpers

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.FsRebuildFixed.OpExt

theorem op_good_gate_and_cost {D : Script} (g₀ : Gate) :
    Op.Good D.n (Op.gate g₀ : D.R) ∧ Op.cost D.n (Op.gate g₀ : D.R) = 0 := by
  obtain ⟨r, fv, dv, _, _, hpay⟩ := op_gate_pay (S := D.S) (K := D.K) g₀
  let α : Sample → Type := fun k => (obj_single_tok D.S).choose_spec.choose (r k)
  let mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate) := fun k =>
    letI := dv k
    Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : D.K))
  have hα : D.S.token = g r.stage α :=
    (obj_single_tok D.S).choose_spec.choose_spec.trans (g_reidx r _).symm
  have hbin : ∀ᶠ k in base r.stage, ∀ i j' g',
      (mv k i j').coeff g' = 0 ∨ (mv k i j').coeff g' = 1 ∧ g' = g₀ := by
    refine .of_forall fun k i j' g' => ?_
    dsimp only [mv]
    letI := dv k
    by_cases hij : i = j'
    · subst hij; rw [Matrix.diagonal_apply_eq]
      by_cases hg : g₀ = g'
      · right; subst hg; exact ⟨by simp, rfl⟩
      · left; exact Finsupp.single_eq_of_ne (Ne.symm hg)
    · left; rw [Matrix.diagonal_apply_ne _ hij]; rfl
  have hs : Op.FiniteSupport (Op.gate g₀ : D.R) := ⟨{g₀}, Set.finite_singleton g₀,
    (op_supported_iff (Op.gate g₀) {g₀} hα mv hpay).mpr (hbin.mono fun k hk i j' g' hne => by
      rcases hk i j' g' with h0 | ⟨_, hg⟩
      · exact (hne h0).elim
      · exact hg)⟩
  have hi : Op.Integral (Op.gate g₀ : D.R) :=
    (op_integral_iff (Op.gate g₀) hα mv hpay).mpr (hbin.mono fun k hk i j' g' => by
      rcases hk i j' g' with h0 | ⟨h1, _⟩
      · rw [h0]; exact isIntegral_zero
      · rw [h1]; exact isIntegral_one)
  have hb : Op.logHouse (Op.gate g₀ : D.R) = 0 := by
    rw [op_logHouse_eq (Op.gate g₀) hα mv hpay,
      show (0 : Hy ℝ) = germ r.stage (fun _ => (0 : ℝ)) from (germ_const r.stage 0).symm]
    refine hy_eq_iff_ev.mpr (((op_finite_ev hα).and hbin).mono fun k ⟨_, hk⟩ => ?_)
    refine le_antisymm (matLogHouse_le _ le_rfl fun i j' g' v => ?_) (matLogHouse_spec _).1
    rcases hk i j' g' with h0 | ⟨h1, _⟩
    · simp [h0]
    · simp [h1]
  exact op_good_of_mat_bdd_zero hs hi hb

theorem op_good_gate {D : Script} (g₀ : Gate) : Op.Good D.n (Op.gate g₀ : D.R) :=
  (op_good_gate_and_cost g₀).1

theorem op_cost_gate {D : Script} (g₀ : Gate) : Op.cost D.n (Op.gate g₀ : D.R) = 0 :=
  (op_good_gate_and_cost g₀).2

theorem op_pure_conj_gate {D : Script} (g₀ : Gate) {f : D.R} (hp : Op.Pure f) :
    Op.Pure (Op.gate g₀⁻¹ * f * Op.gate g₀ : D.R) := by
  have hcomm : Commute f (Op.gate g₀) := Pure.commute hp g₀
  rw [mul_assoc, hcomm.eq, ← mul_assoc, ← gate_mul, inv_mul_cancel, gate_one, one_mul]
  exact hp

end OpGateHelpers

/-! ## 2. `RIso` / `Meter` / `Delay.Good` Helpers -/

section DelayHelpers

theorem anchor_mono_local [FlagTheory.{1}] {X : Type 1} [Flags X] {a b : ℝ} (h : a ≤ b) :
    (anchor a : X) ≤ anchor b := by
  rw [le_iff_cut]
  intro t
  rw [cut_anchor_aux, cut_anchor_aux]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact bot_le
  · exact le_rfl

theorem cut_push_riso {X : Type 1} [Flags X] (σ : RIso (Obj X) (Obj X)) (x : X) (t : ℝ) :
    cut (push σ x) t = σ (cut x t) := by
  have hfil : IsFil (fun s => σ (cut x s)) := by
    refine ⟨fun a b hab => σ.toOrderIso.monotone ((isFil_cut x).anti hab), fun s => ?_, ?_⟩
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp ((isFil_cut x).left s)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [dist_comm, dist_comm (σ _),
        dist_rank_of_le ((isFil_cut x).anti hu),
        dist_rank_of_le (σ.toOrderIso.monotone ((isFil_cut x).anti hu)),
        σ.len_eq, σ.len_eq]
    · have ht : tailLen (fun s => σ (cut x s)) = tailLen (cut x) := by
        funext s; simp [tailLen, σ.len_eq]
      rw [ht]; exact (isFil_cut x).tail
  exact congrFun (cut_assemble_aux hfil) t

theorem meter_law_eval_aux [FlagTheory.{1}] {X : Type 1} [Flags X] (m : Meter X) (z : Chamber) :
    displ 0 (m.eval z) =
      ENNReal.ofReal (rate X) • ProbabilityTheory.gaussianReal 0 (varianceBits z.vec).toNNReal := by
  have hmarg : displ 0 (m.eval z) = displ 0 (m.dial z.vec) := by
    apply Measure.ext_of_Ici
    intro t
    have h1 : (displ 0 (m.eval z)).real (Ici t) = (displ 0 (m.dial z.vec)).real (Ici t) := by
      rw [CutTheory.tail_displ, CutTheory.tail_displ]
      change len (cut (push (m.action z.gate) (m.dial z.vec)) t) = _
      rw [cut_push_riso (m.action z.gate), (m.action z.gate).len_eq]
    have hne1 : displ 0 (m.eval z) (Ici t) ≠ ⊤ := measure_ne_top _ _
    have hne2 : displ 0 (m.dial z.vec) (Ici t) ≠ ⊤ := measure_ne_top _ _
    have hr := congrArg ENNReal.ofReal h1
    simpa [Measure.real, ENNReal.ofReal_toReal hne1, ENNReal.ofReal_toReal hne2] using hr
  rw [hmarg, m.dial_law z.vec]

variable {L : Type*} [RankLat L]

theorem delay_le_leader {D : Delay L} {s : ℝ} {X : L} (hX : D.Opt s X) :
    X ≤ D.leader s :=
  le_sSup (s := {Z | D.Opt s Z}) hX

theorem delay_gap_le {D : Delay L} (h : D.Good) {X Y : L}
    (hX : D.Small X) (hY : D.Small Y) (s t : ℝ) :
    (t - s) * (AR.len X - AR.len (X ⊓ Y)) ≤
      D.value s - (D.deg X + s * AR.len X) + (D.value t - (D.deg Y + t * AR.len Y)) := by
  have hsup := h.super hX hY
  have hb1 := h.bound (h.inf hX hY) s
  have hb2 := h.bound (h.sup hX hY) t
  have hv := AR.len_val X Y
  have h1 : (t - s) * (AR.len X - AR.len (X ⊓ Y)) =
      t * (AR.len (X ⊔ Y) - AR.len Y) - s * (AR.len X - AR.len (X ⊓ Y)) := by
    have : AR.len X - AR.len (X ⊓ Y) = AR.len (X ⊔ Y) - AR.len Y := by linarith
    rw [sub_mul, this]
  linarith

theorem delay_opt_mono {D : Delay L} (h : D.Good) {X Y : L} {s t : ℝ}
    (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y := by
  have q := delay_gap_le h hX.1 hY.1 s t
  rw [hX.2, hY.2, sub_self, sub_self, add_zero] at q
  have hle : AR.len X - AR.len (X ⊓ Y) ≤ 0 := nonpos_of_mul_nonpos_right q (sub_pos.mpr hlt)
  have heq : AR.len (X ⊓ Y) = AR.len X :=
    le_antisymm (AR.len_mono inf_le_left) (by linarith)
  exact eq_of_len_eq inf_le_left heq ▸ inf_le_right

theorem delay_right_limit {D : Delay L} (h : D.Good) {s : ℝ} {f : ℝ → L}
    (hf : ∀ t, s < t → D.Opt t (f t)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s)) := by
  let X := ⨅ t : Ioi s, f t
  have hm : Monotone fun t : Ioi s => f t := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hl
    · exact le_rfl
    exact delay_opt_mono h (hf a a.property) (hf b b.property) hl
  have hlim : Tendsto f (𝓝[>] s) (𝓝 X) := by
    rw [← map_coe_Ioi_atBot, tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  have hX : D.Opt s X := by
    obtain ⟨Y, hY⟩ := h.attain s
    have hr : Tendsto (fun t => t) (𝓝[>] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlen_lim : Tendsto (fun t => AR.len (f t)) (𝓝[>] s) (𝓝 (AR.len X)) :=
      (AR.continuous_len.tendsto X).comp hlim
    have hbound := h.closed.mem_of_tendsto
      (hlim.prodMk_nhds
        (((tendsto_const_nhds (x := D.deg Y)).add (hr.mul_const (AR.len Y))).sub
          (hr.mul hlen_lim))) (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact ⟨(hf _ ht).1,
              sub_le_iff_le_add.mpr ((h.bound hY.1 t).trans_eq (hf _ ht).2.symm)⟩)
    exact ⟨hbound.1, le_antisymm (h.bound hbound.1 s)
      (hY.2 ▸ sub_le_iff_le_add.mp hbound.2)⟩
  have he : D.leader s = X :=
    le_antisymm
      (sSup_le fun _ hY => le_iInf fun t => delay_opt_mono h hY (hf _ t.property) t.property)
      (delay_le_leader hX)
  rw [he]
  exact ⟨hX, hlim⟩

theorem delay_opt_leader {D : Delay L} (h : D.Good) (s : ℝ) :
    D.Opt s (D.leader s) := by
  choose f hf using h.attain
  exact (delay_right_limit h (s := s) fun t _ => hf t).1

theorem delay_leader_mono {D : Delay L} (h : D.Good) : Monotone D.leader := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hl
  · exact le_rfl
  exact delay_opt_mono h (delay_opt_leader h _) (delay_opt_leader h _) hl

theorem delay_leader_right {D : Delay L} (h : D.Good) (s : ℝ) :
    Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (delay_right_limit h fun t _ => delay_opt_leader h t).2

end DelayHelpers

/-! ## 3. `TapeFull.Valid` Helpers -/

section TapeHelpers

variable {D : Script} {S0 : SquareFull D} (t : TapeFull S0) (ht : t.Valid)
include ht

def moveCost (m : Move D.K t.Cut) : ℝ := VPlaceWeight m.v.2 * m.d

def histCost : t.Hist → ℝ
  | [] => 0
  | m :: B => moveCost t m + histCost B

omit ht in
theorem histCost_nonneg (B : t.Hist) : 0 ≤ histCost t B := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih => exact add_nonneg (mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg) ih

theorem tape_adm_bot : t.Adm ⊥ := subset_closure ht.cheap_bot.1
theorem tape_adm_top : t.Adm ⊤ := subset_closure ht.cheap_top.1

omit ht in
theorem tape_deg_nil (X : t.Cut) : t.deg [] X = -t.ht X := by
  simp [TapeFull.deg, TapeFull.loss, TapeFull.lat, Tower.Sub.idx_self]

theorem tape_ht_nonneg {X : t.Cut} (hX : t.Small X) : 0 ≤ t.ht X := by
  have hsol : ∀ w : ℝ, t.sec [] X w = t.sat X w := fun w => by
    simp [TapeFull.sec, ht.sol_nil]
  have hle : ∀ w : ℝ, 0 ≤ w → AR.len (t.sec [] X w) ≤ w * AR.len X := fun w hw => by
    rw [hsol w]
    exact (ht.len_le_generic (ht.module_sat X) hw).trans
      (mul_le_mul_of_nonneg_left (AR.len_mono (ht.generic_sat_le X)) hw)
  have hdeg : t.deg [] X ≤ 0 :=
    le_of_tendsto (ht.sec_growth [] hX) <| (eventually_ge_atTop (0 : ℝ)).mono fun w hw => by
      linarith [hle w hw]
  rw [tape_deg_nil t X] at hdeg
  linarith

theorem tape_red_bot (v : AllVPlace D.K) : t.red v ⊥ = ⊥ :=
  (Tower.Sub.eq_of_rank bot_le (by
    rw [ht.rank_red v (tape_adm_bot t ht), len_bot, Tower.Sub.rank_bot])).symm

theorem tape_red_top (v : AllVPlace D.K) : t.red v ⊤ = ⊤ :=
  Tower.Sub.eq_of_rank le_top (by
    rw [ht.rank_red v (tape_adm_top t ht), show AR.len (⊤ : t.Cut) = total t.Cut from rfl,
      ht.total_cut, Tower.Sub.rank_top, ht.vert_rank])

theorem tape_deg_bot (B : t.Hist) : t.deg B ⊥ = 0 := by
  simp only [TapeFull.deg, ht.cheap_bot.2, neg_zero, zero_sub, TapeFull.loss, tape_red_bot t ht,
    Tower.Sub.idx_bot, mul_zero, finsum_zero]

omit ht in
theorem tape_lat_le_zero (B : t.Hist) (v : AllVPlace D.K) : t.lat B v ≤ 0 := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih =>
    simp only [TapeFull.lat, List.foldr_cons]
    split_ifs
    · exact (subMove_le _ m.nonneg _).trans ih
    · exact ih

omit ht in
theorem tape_deg_le_neg_ht (B : t.Hist) (X : t.Cut) :
    t.deg B X ≤ -t.ht X := by
  have hloss : ∀ v, 0 ≤ VPlaceWeight v.2 * t.loss B v X := fun v => by
    apply mul_nonneg (VPlaceWeight_pos v.2).le
    have h1 := (t.red v X).idx_anti_right 0 (tape_lat_le_zero t B v)
    simpa [TapeFull.loss, Tower.Sub.idx_self] using h1
  unfold TapeFull.deg
  have hsum : 0 ≤ ∑ᶠ v, VPlaceWeight v.2 * t.loss B v X := finsum_nonneg hloss
  linarith

omit ht in
private theorem tape_lat_eq_zero_of_not_mem (C : t.Hist) (v : AllVPlace D.K)
    (h : ∀ m ∈ C, m.v ≠ v) : t.lat C v = 0 := by
  induction C with
  | nil => rfl
  | cons m C ih =>
    simp only [TapeFull.lat, List.foldr_cons, if_neg (h m List.mem_cons_self)]
    exact ih fun m' hm' => h m' (List.mem_cons_of_mem m hm')

omit ht in
private theorem tape_loss_support_finite (C : t.Hist) :
    (Function.support fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss C v ⊤).Finite := by
  classical
  refine (C.map Move.v).toFinset.finite_toSet.subset ?_
  intro v hv
  simp only [Function.mem_support, ne_eq] at hv
  by_contra hnv
  have hnot : ∀ m ∈ C, m.v ≠ v := fun m hm he =>
    hnv (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, he⟩))
  exact hv (by simp [TapeFull.loss, tape_lat_eq_zero_of_not_mem t C v hnot, Tower.Sub.idx_self])

theorem tape_deg_top_lower (B : t.Hist) : -histCost t B ≤ t.deg B ⊤ := by
  classical
  have hstep : ∀ A : t.Hist, ∑ᶠ v, VPlaceWeight v.2 * t.loss A v ⊤ ≤ histCost t A := by
    intro A
    induction A with
    | nil => simp [histCost, TapeFull.loss, TapeFull.lat, Tower.Sub.idx_self]
    | cons m A ih =>
      have hfin := tape_loss_support_finite t A
      have hfin' := tape_loss_support_finite t (m :: A)
      let S : Finset (AllVPlace D.K) := insert m.v (hfin.toFinset ∪ hfin'.toFinset)
      have he1 : (∑ᶠ v, VPlaceWeight v.2 * t.loss A v ⊤) =
          ∑ v ∈ S, VPlaceWeight v.2 * t.loss A v ⊤ :=
        finsum_eq_sum_of_support_subset _ fun v hv =>
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hv))
      have he2 : (∑ᶠ v, VPlaceWeight v.2 * t.loss (m :: A) v ⊤) =
          ∑ v ∈ S, VPlaceWeight v.2 * t.loss (m :: A) v ⊤ :=
        finsum_eq_sum_of_support_subset _ fun v hv =>
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin'.mem_toFinset.mpr hv))
      rw [he2, histCost]
      have hdiff : ∀ v ∈ S,
          VPlaceWeight v.2 * t.loss (m :: A) v ⊤ - VPlaceWeight v.2 * t.loss A v ⊤ ≤
            if v = m.v then moveCost t m else 0 := by
        intro v _
        split_ifs with hv
        · subst hv
          rw [← mul_sub]
          have hlat_eq : t.lat (m :: A) m.v = subMove (t.red m.v m.X) m.d (t.lat A m.v) := by
            simp [TapeFull.lat, TapeFull.step, subMove]
          have hadd := (t.red m.v ⊤).idx_add 0 (t.lat A m.v) (t.lat (m :: A) m.v)
          have hsub : t.loss (m :: A) m.v ⊤ - t.loss A m.v ⊤ =
              (t.red m.v ⊤).idx (t.lat A m.v) (t.lat (m :: A) m.v) := by
            unfold TapeFull.loss; linarith
          rw [hsub, hlat_eq, tape_red_top t ht m.v,
            idx_subMove (show t.red m.v m.X ≤ ⊤ from le_top) m.nonneg,
            Tower.Sub.rank_top, ht.vert_rank]
          have hrank_nn : 0 ≤ (t.red m.v m.X).rank := by
            rw [← Tower.Sub.rank_bot (T := t.vert m.v)]
            exact Tower.Sub.rank_mono bot_le
          have hsub_le : (1 - (t.red m.v m.X).rank) * m.d ≤ m.d := by
            nlinarith [m.nonneg, hrank_nn]
          exact (mul_le_mul_of_nonneg_left hsub_le (VPlaceWeight_pos m.v.2).le).trans_eq rfl
        · have hlat_eq : t.lat (m :: A) v = t.lat A v := by
            simp [TapeFull.lat, ite_eq_right (Ne.symm hv)]
          simp [TapeFull.loss, hlat_eq]
      have hsum := Finset.sum_le_sum hdiff
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' S m.v,
        ite_eq_left (Finset.mem_insert_self _ _), ← he1] at hsum
      linarith
  unfold TapeFull.deg
  rw [ht.cheap_top.2, neg_zero, zero_sub]
  linarith [hstep B]

theorem tape_opt_bot (B : t.Hist) : t.Opt B 0 ⊥ := by
  have hgood := ht.delay_good B
  obtain ⟨Y, hY⟩ := hgood.attain 0
  have h1 : t.deg B Y + 0 * AR.len Y ≤ 0 := by
    rw [zero_mul, add_zero]
    exact (tape_deg_le_neg_ht t B Y).trans (neg_nonpos.mpr (tape_ht_nonneg t ht hY.1))
  have hv : len (t.sol B 0) = t.deg B Y + 0 * AR.len Y := hY.2.symm
  refine ⟨ht.cheap_bot.1, le_antisymm (hgood.bound ht.cheap_bot.1 0) ?_⟩
  change len (t.sol B 0) ≤ t.deg B ⊥ + 0 * AR.len ⊥
  rw [tape_deg_bot t ht B, zero_mul, add_zero, hv]
  exact h1

theorem tape_deg_cons (B : t.Hist) (m : Move D.K t.Cut) (X : t.Cut) :
    t.deg (m :: B) X = t.deg B X -
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v) (t.lat (m :: B) m.v) := by
  classical
  have hfin : ∀ C : t.Hist,
      (Function.support fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss C v X).Finite := by
    intro C
    refine (C.map Move.v).toFinset.finite_toSet.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    by_contra hnv
    have hnot : ∀ m' ∈ C, m'.v ≠ v := fun m' hm' he =>
      hnv (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m', hm', he⟩))
    exact hv (by simp [TapeFull.loss, tape_lat_eq_zero_of_not_mem t C v hnot, Tower.Sub.idx_self])
  let S : Finset (AllVPlace D.K) := insert m.v ((hfin B).toFinset ∪ (hfin (m :: B)).toFinset)
  have heB : (∑ᶠ v, VPlaceWeight v.2 * t.loss B v X) =
      ∑ v ∈ S, VPlaceWeight v.2 * t.loss B v X :=
    finsum_eq_sum_of_support_subset _ fun v hv =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hfin B).mem_toFinset.mpr hv))
  have heM : (∑ᶠ v, VPlaceWeight v.2 * t.loss (m :: B) v X) =
      ∑ v ∈ S, VPlaceWeight v.2 * t.loss (m :: B) v X :=
    finsum_eq_sum_of_support_subset _ fun v hv =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hfin (m :: B)).mem_toFinset.mpr hv))
  have hdiff : ∑ v ∈ S, (VPlaceWeight v.2 * t.loss (m :: B) v X - VPlaceWeight v.2 * t.loss B v X) =
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v) (t.lat (m :: B) m.v) := by
    have hterm : ∀ v ∈ S,
        VPlaceWeight v.2 * t.loss (m :: B) v X - VPlaceWeight v.2 * t.loss B v X =
          if v = m.v then VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v) (t.lat (m :: B) m.v) else 0 := by
      intro v _
      split_ifs with hv
      · subst hv; rw [← mul_sub]; congr 1; unfold TapeFull.loss
        linarith [(t.red m.v X).idx_add 0 (t.lat B m.v) (t.lat (m :: B) m.v)]
      · have hl : t.lat (m :: B) v = t.lat B v := by
          simp [TapeFull.lat, ite_eq_right (Ne.symm hv)]
        simp [TapeFull.loss, hl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S m.v, ite_eq_left (Finset.mem_insert_self _ _)]
  rw [Finset.sum_sub_distrib] at hdiff
  unfold TapeFull.deg
  rw [heB, heM]
  linarith [hdiff]

theorem tape_le_rel_deg_cons {X Y : t.Cut} (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y)
    (m : Move D.K t.Cut) (B : t.Hist) :
    t.deg B Y - t.deg B X - moveCost t m * (len Y - len X) ≤
      t.deg (m :: B) Y - t.deg (m :: B) X := by
  let L := t.lat B m.v
  let K := subMove (t.red m.v m.X) m.d L
  let U := t.red m.v X
  let V := t.red m.v Y
  have hlat : t.lat (m :: B) m.v = K := by simp [TapeFull.lat, TapeFull.step, K, L, subMove]
  have k := Tower.Sub.idx_mono (ht.red_mono m.v hx hy hxy)
    (down_le_subMove (t.red m.v m.X) m.d L)
  have a := U.idx_add L K (L.down m.d)
  have b := V.idx_add L K (L.down m.d)
  rw [U.idx_down, ht.rank_red m.v hx] at a
  rw [V.idx_down, ht.rank_red m.v hy] at b
  rw [tape_deg_cons t ht B m X, tape_deg_cons t ht B m Y, hlat]
  unfold moveCost
  have hw := (VPlaceWeight_pos m.v.2).le
  have hstep : -m.d * (len Y - len X) ≤ U.idx L K - V.idx L K := by
    linarith [k, a, b]
  nlinarith [hw, hstep]

theorem tape_loss_diff_le (B : t.Hist) {Y : t.Cut} (hY : t.Small Y) :
    t.deg B Y - t.deg B ⊤ ≤ histCost t B * (1 - len Y) := by
  have happ : ∀ A : t.Hist,
      t.deg [] ⊤ - t.deg [] Y - histCost t A * (len (⊤ : t.Cut) - len Y) ≤
        t.deg A ⊤ - t.deg A Y := by
    intro A
    induction A with
    | nil => simp [histCost]
    | cons m A ih =>
      have hc := tape_le_rel_deg_cons t ht (subset_closure hY) (tape_adm_top t ht) le_top m A
      rw [histCost, add_mul]
      linarith [ih, hc]
  have h1 := happ B
  rw [tape_deg_nil t ⊤, tape_deg_nil t Y, ht.cheap_top.2,
    show len (⊤ : t.Cut) = total t.Cut from rfl, ht.total_cut] at h1
  linarith [h1, tape_ht_nonneg t ht hY]

theorem tape_opt_top (B : t.Hist) : t.Opt B (histCost t B) ⊤ := by
  have hgood := ht.delay_good B
  obtain ⟨Y, hY⟩ := hgood.attain (histCost t B)
  have hlenT : AR.len (⊤ : t.Cut) = 1 := by
    change total t.Cut = 1; exact ht.total_cut
  have hdiff := tape_loss_diff_le t ht B hY.1
  have hv : len (t.sol B (histCost t B)) = t.deg B Y + histCost t B * len Y := hY.2.symm
  refine ⟨ht.cheap_top.1, le_antisymm (hgood.bound ht.cheap_top.1 (histCost t B)) ?_⟩
  change len (t.sol B (histCost t B)) ≤ t.deg B ⊤ + histCost t B * AR.len ⊤
  rw [hlenT, mul_one, hv]
  linarith [hdiff]

omit ht in
theorem tape_hn_top (ht' : t.Valid) (B : t.Hist) {s : ℝ} (h : histCost t B ≤ s) :
    t.hn B s = ⊤ :=
  top_unique <| (delay_le_leader (D := t.delay B) (tape_opt_top t ht' B)).trans
    (delay_leader_mono (ht'.delay_good B) h)

omit ht in
theorem tape_hn_bot (ht' : t.Valid) (B : t.Hist) {s : ℝ} (h : s < 0) :
    t.hn B s = ⊥ :=
  bot_unique <| delay_opt_mono (ht'.delay_good B)
    (delay_opt_leader (ht'.delay_good B) s) (tape_opt_bot t ht' B) h

theorem tape_sat_top (w : ℝ) : t.sat ⊤ w = ⊤ :=
  top_unique (ht.le_sat_of_small (T := fun _ => ⊤) (fun _ _ _ _ _ _ => le_top) ht.cheap_top.1 le_top w)

theorem tape_sat_bot (w : ℝ) : t.sat ⊥ w = ⊥ := by
  rcases le_total 0 w with hw | hw
  · have h := ht.len_le_generic (ht.module_sat ⊥) hw
    have hg : t.generic (t.sat ⊥) = ⊥ := le_bot_iff.mp (ht.generic_sat_le ⊥)
    rw [hg, len_bot, mul_zero] at h
    exact (eq_of_len_eq bot_le (by rw [len_bot]; exact le_antisymm (len_nonneg _) h)).symm
  · have hvol : (S0.V w).obj.vol = 0 := by rw [S0.V_vol w]; exact max_eq_right hw
    have hle : AR.len (t.sat ⊥ w) ≤ 0 := (len_le_total (t.sat ⊥ w)).trans_eq hvol
    exact (eq_of_len_eq bot_le (by rw [len_bot]; exact le_antisymm (len_nonneg _) hle)).symm

theorem isFil_hn_tape (B : t.Hist) [FlagTheory.{1}] :
    IsFil (fun s => t.hn B (-s)) := by
  have hgood := ht.delay_good B
  refine CutTheory.isFil_bounded (X := F t.Cut) (fun s => t.hn B (-s))
    (fun a b hab => delay_leader_mono hgood (neg_le_neg hab))
    (fun s => ?_) (-histCost t B) 1
    (fun s hs => tape_hn_top t ht B (s := -s) (by linarith))
    (fun s hs => tape_hn_bot t ht B (s := -s) (by linarith))
  have e : Set.Iic s = insert s (Set.Iio s) := by
    ext x; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_eq_or_lt]
  rw [e, continuousWithinAt_insert_self]
  have hr : Tendsto (t.hn B) (𝓝[>] (-s)) (𝓝 (t.hn B (-s))) :=
    delay_leader_right hgood (-s)
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝[<] s) (𝓝[>] (-s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto s).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hu => Set.mem_Ioi.mpr (neg_lt_neg (Set.mem_Iio.mp hu)))
  exact hr.comp hneg

omit ht in
theorem cut_tapePrice_eq_aux [TapeTheoryFull] [FlagTheory.{1}] (ht' : t.Valid) (B : t.Hist) (s : ℝ) :
    cut (tapePrice t B) s = t.hn B (-s) := by
  unfold tapePrice
  exact congrFun (cut_assemble_aux (isFil_hn_tape t ht' B)) s

theorem cut_tapePrice_eq [TapeTheoryFull] [FlagTheory.{1}] (B : t.Hist) (s : ℝ) :
    cut (tapePrice t B) s = t.hn B (-s) :=
  cut_tapePrice_eq_aux t ht B s

end TapeHelpers

/-! ## 4. `FoldedSqFull` Helpers -/

section SqHelpers

variable {D : Script} [TapeTheoryFull]

theorem sq_good_mem (S : FoldedSqFull D) {X : S.tape.Cut} (hX : S.Nice X) :
    X ∈ FoldedSqFull.states S := by
  have h : ∀ L : CompleteSublattice S.tape.Cut,
      ((∀ ⦃Y⦄, S.Nice Y → Y ∈ L) ∧
        (∀ g ⦃Y⦄, Y ∈ L → (S.tape.act (Op.gate g)).map Y ∈ L)) → X ∈ L :=
    fun _ hL => hL.1 hX
  simpa [FoldedSqFull.states] using h

private def completeSublatticeOfClosed (L : Type*) [RankLat L]
    (s : Set L) (hb : ⊥ ∈ s) (ht : ⊤ ∈ s)
    (hsup : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s)
    (hinf : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s)
    (hcl : IsClosed s) : CompleteSublattice L where
  carrier := s
  supClosed' := fun _ ha _ hb => hsup ha hb
  infClosed' := fun _ ha _ hb => hinf ha hb
  sSupClosed' := by
    classical
    intro A hA
    by_cases hne : A.Nonempty
    · have hfin : ∀ F : Finset L, (↑F : Set L) ⊆ A → F.sup id ∈ s := by
        intro F hF
        induction F using Finset.induction_on with
        | empty => simpa using hb
        | insert a F _ ih =>
          rw [Finset.sup_insert]
          exact hsup (hA (hF (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
            (ih fun x hx => hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
      letI : SemilatticeSup {F : Finset L // (↑F : Set L) ⊆ A} := {
        le := fun F₁ F₂ => F₁.1 ⊆ F₂.1
        le_refl := fun _ => Finset.Subset.rfl
        le_trans := fun _ _ _ h1 h2 => h1.trans h2
        le_antisymm := fun _ _ h1 h2 => Subtype.ext (Finset.Subset.antisymm h1 h2)
        sup := fun F₁ F₂ => ⟨F₁.1 ∪ F₂.1, by rw [Finset.coe_union]; exact Set.union_subset F₁.2 F₂.2⟩
        le_sup_left := fun _ _ => Finset.subset_union_left
        le_sup_right := fun _ _ => Finset.subset_union_right
        sup_le := fun _ _ _ h1 h2 => Finset.union_subset h1 h2
      }
      haveI : Nonempty {F : Finset L // (↑F : Set L) ⊆ A} := ⟨⟨∅, by simp⟩⟩
      have hsup_eq : sSup A = ⨆ F : {F : Finset L // (↑F : Set L) ⊆ A}, F.1.sup id :=
        le_antisymm
          (sSup_le fun a ha => le_iSup_of_le ⟨{a}, by simpa⟩ (by simp))
          (iSup_le fun F => Finset.sup_le fun a ha => le_sSup (F.2 ha))
      have hlim : Tendsto (fun F : {F : Finset L // (↑F : Set L) ⊆ A} => F.1.sup id)
          atTop (𝓝 (sSup A)) := by
        rw [hsup_eq]
        exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
      exact hcl.mem_of_tendsto hlim (.of_forall fun F => hfin F.1 F.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]; exact hb
  sInfClosed' := by
    classical
    intro A hA
    by_cases hne : A.Nonempty
    · have hfin : ∀ F : Finset L, (↑F : Set L) ⊆ A → F.inf id ∈ s := by
        intro F hF
        induction F using Finset.induction_on with
        | empty => simpa using ht
        | insert a F _ ih =>
          rw [Finset.inf_insert]
          exact hinf (hA (hF (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
            (ih fun x hx => hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
      letI : SemilatticeSup {F : Finset L // (↑F : Set L) ⊆ A} := {
        le := fun F₁ F₂ => F₁.1 ⊆ F₂.1
        le_refl := fun _ => Finset.Subset.rfl
        le_trans := fun _ _ _ h1 h2 => h1.trans h2
        le_antisymm := fun _ _ h1 h2 => Subtype.ext (Finset.Subset.antisymm h1 h2)
        sup := fun F₁ F₂ => ⟨F₁.1 ∪ F₂.1, by rw [Finset.coe_union]; exact Set.union_subset F₁.2 F₂.2⟩
        le_sup_left := fun _ _ => Finset.subset_union_left
        le_sup_right := fun _ _ => Finset.subset_union_right
        sup_le := fun _ _ _ h1 h2 => Finset.union_subset h1 h2
      }
      haveI : Nonempty {F : Finset L // (↑F : Set L) ⊆ A} := ⟨⟨∅, by simp⟩⟩
      have hinf_eq : sInf A = ⨅ F : {F : Finset L // (↑F : Set L) ⊆ A}, F.1.inf id :=
        le_antisymm
          (le_iInf fun F => Finset.le_inf fun a ha => sInf_le (F.2 ha))
          (le_sInf fun a ha => iInf_le_of_le ⟨{a}, by simpa⟩ (by simp))
      have hlim : Tendsto (fun F : {F : Finset L // (↑F : Set L) ⊆ A} => F.1.inf id)
          atTop (𝓝 (sInf A)) := by
        rw [hinf_eq]
        exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)
      exact hcl.mem_of_tendsto hlim (.of_forall fun F => hfin F.1 F.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty]; exact ht

theorem sq_good_of_mem (S : FoldedSqFull D) (X : FoldedSqFull.states S) :
    S.Good X.val := by
  let L : CompleteSublattice S.tape.Cut :=
    completeSublatticeOfClosed S.tape.Cut {Y : S.tape.Cut | S.Good Y}
      S.tie.bot S.tie.top
      (fun {a b} ha hb => by
        have h := (S.tie.grade ha hb (op_good_one (D := D))).2
        rw [S.tape_valid.act_one, Stage.Obj.Hom.one_map] at h
        exact h)
      (fun {a b} ha hb => by
        have h := (S.tie.grade ha hb (op_good_one (D := D))).1
        rw [S.tape_valid.act_one, Stage.Obj.Hom.one_comap] at h
        exact h)
      S.tie.closed
  have hle : FoldedSqFull.states S ≤ L :=
    sInf_le ⟨fun _ h => h.good, fun g _ h => by
      have h' := (S.tie.grade h S.tie.bot (op_good_gate g)).2
      rw [sup_bot_eq] at h'
      exact h'⟩
  exact hle X.property

theorem sq_inv_of_mem (S : FoldedSqFull D) (X : FoldedSqFull.states S) :
    S.tape.Sp X.val := by
  have hclosed : IsClosed {Y : S.tape.Cut | S.tape.Sp Y} := by
    have heq : {Y : S.tape.Cut | S.tape.Sp Y} =
        ⋂ (f : D.R), ⋂ (_ : Op.Good D.n f), ⋂ (_ : Op.Pure f),
          {Y : S.tape.Cut | (S.tape.act f).map Y ≤ Y} := by
      ext Y; simp only [Set.mem_setOf_eq, Set.mem_iInter]; rfl
    rw [heq]
    exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (S.tape.act f).continuous_map continuous_id
  let L : CompleteSublattice S.tape.Cut :=
    completeSublatticeOfClosed S.tape.Cut {Y : S.tape.Cut | S.tape.Sp Y}
      (fun _ _ _ => by unfold TapeFull.Stable; rw [Stage.Obj.Hom.map_bot])
      (fun _ _ _ => le_top)
      (fun {a b} ha hb f hf hp => by
        unfold TapeFull.Stable
        have hm : (S.tape.act f).map (a ⊔ b) = (S.tape.act f).map a ⊔ (S.tape.act f).map b :=
          (S.tape.act f).map_sup a b
        rw [hm]
        exact sup_le_sup (ha hf hp) (hb hf hp))
      (fun {a b} ha hb f hf hp => by
        unfold TapeFull.Stable
        exact le_inf (((S.tape.act f).map_mono inf_le_left).trans (ha hf hp))
          (((S.tape.act f).map_mono inf_le_right).trans (hb hf hp)))
      hclosed
  have hle : FoldedSqFull.states S ≤ L :=
    sInf_le ⟨fun _ h => h.inv, fun g Y hY f hf hp => by
      have hconj_good : Op.Good D.n (Op.gate g⁻¹ * f * Op.gate g) :=
        op_good_mul (op_good_mul (op_good_gate g⁻¹) hf) (op_good_gate g)
      have hconj_pure : Op.Pure (Op.gate g⁻¹ * f * Op.gate g) :=
        op_pure_conj_gate g hp
      have h1 := hY hconj_good hconj_pure
      have hact : S.tape.act f * S.tape.act (Op.gate g) =
          S.tape.act (Op.gate g) * S.tape.act (Op.gate g⁻¹ * f * Op.gate g) := by
        rw [← S.tape_valid.act_mul (op_good_rat hf) (op_good_rat (op_good_gate g)),
          ← S.tape_valid.act_mul (op_good_rat (op_good_gate g)) (op_good_rat hconj_good)]
        congr 1
        rw [← mul_assoc, ← mul_assoc, ← Conjectures.Bsd.FsRebuildFixed.OpExt.gate_mul,
          mul_inv_cancel, Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one, one_mul]
      calc (S.tape.act f).map ((S.tape.act (Op.gate g)).map Y)
          = (S.tape.act f * S.tape.act (Op.gate g)).map Y := (Stage.Obj.Hom.mul_map ..).symm
        _ = (S.tape.act (Op.gate g) * S.tape.act (Op.gate g⁻¹ * f * Op.gate g)).map Y := by rw [hact]
        _ = (S.tape.act (Op.gate g)).map ((S.tape.act (Op.gate g⁻¹ * f * Op.gate g)).map Y) :=
            Stage.Obj.Hom.mul_map ..
        _ ≤ (S.tape.act (Op.gate g)).map Y := (S.tape.act (Op.gate g)).map_mono h1⟩
  exact hle X.property

theorem sq_motion_val (S : FoldedSqFull D) (g : Gate) (X : FoldedSqFull.states S) :
    (FoldedSqFull.motion S g X).val = (S.tape.act (Op.gate g)).map X.val := by
  have hmem : ∀ (k : Gate) (Y : FoldedSqFull.states S),
      (S.tape.act (Op.gate k)).map Y.val ∈ FoldedSqFull.states S := fun k Y => by
    have h : ∀ L : CompleteSublattice S.tape.Cut,
        ((∀ ⦃Z⦄, S.Nice Z → Z ∈ L) ∧
          (∀ j ⦃Z⦄, Z ∈ L → (S.tape.act (Op.gate j)).map Z ∈ L)) →
          (S.tape.act (Op.gate k)).map Y.val ∈ L :=
      fun L hL => hL.2 k (SetLike.le_def.mp (sInf_le hL) Y.property)
    simpa [FoldedSqFull.states] using h
  have hmul : ∀ (g₁ g₂ : Gate),
      S.tape.act (Op.gate (g₁ * g₂)) = S.tape.act (Op.gate g₁) * S.tape.act (Op.gate g₂) :=
    fun g₁ g₂ => by
      rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_mul,
        S.tape_valid.act_mul (op_good_rat (op_good_gate g₁)) (op_good_rat (op_good_gate g₂))]
  have hone : S.tape.act (Op.gate (1 : Gate)) = 1 := by
    rw [Conjectures.Bsd.FsRebuildFixed.OpExt.gate_one, S.tape_valid.act_one]
  let iso : Gate → RIso (FoldedSqFull.states S) (FoldedSqFull.states S) := fun k => {
    toOrderIso := {
      toFun := fun Y => ⟨(S.tape.act (Op.gate k)).map Y.val, hmem k Y⟩
      invFun := fun Y => ⟨(S.tape.act (Op.gate k⁻¹)).map Y.val, hmem k⁻¹ Y⟩
      left_inv := fun Y => Subtype.ext (by
        dsimp only
        rw [← Stage.Obj.Hom.mul_map, ← hmul, inv_mul_cancel, hone, Stage.Obj.Hom.one_map])
      right_inv := fun Y => Subtype.ext (by
        dsimp only
        rw [← Stage.Obj.Hom.mul_map, ← hmul, mul_inv_cancel, hone, Stage.Obj.Hom.one_map])
      map_rel_iff' := fun {Y Z} => by
        constructor
        · intro h
          have h1 := (S.tape.act (Op.gate k⁻¹)).map_mono h
          change (S.tape.act (Op.gate k⁻¹)).map ((S.tape.act (Op.gate k)).map Y.val) ≤
            (S.tape.act (Op.gate k⁻¹)).map ((S.tape.act (Op.gate k)).map Z.val) at h1
          rw [← Stage.Obj.Hom.mul_map, ← Stage.Obj.Hom.mul_map, ← hmul,
            inv_mul_cancel, hone, Stage.Obj.Hom.one_map, Stage.Obj.Hom.one_map] at h1
          exact h1
        · exact fun h => (S.tape.act (Op.gate k)).map_mono h
    }
    len_eq := fun Y => by
      have hlen : ∀ (m : Gate) (W : S.tape.Cut), len ((S.tape.act (Op.gate m)).map W) ≤ len W :=
        fun m W => (S.tape.act (Op.gate m)).len_map_le W
      exact le_antisymm (hlen k Y.val) (by
        have h1 := hlen k⁻¹ ((S.tape.act (Op.gate k)).map Y.val)
        rw [← Stage.Obj.Hom.mul_map, ← hmul, inv_mul_cancel, hone, Stage.Obj.Hom.one_map] at h1
        exact h1)
  }
  let ρ : GateAction (FoldedSqFull.states S) := {
    toFun := iso
    map_one' := RIso.ext fun Y => Subtype.ext (by
      show (S.tape.act (Op.gate 1)).map Y.val = Y.val
      rw [hone, Stage.Obj.Hom.one_map])
    map_mul' := fun g₁ g₂ => RIso.ext fun Y => Subtype.ext (by
      show (S.tape.act (Op.gate (g₁ * g₂))).map Y.val =
        (S.tape.act (Op.gate g₁)).map ((S.tape.act (Op.gate g₂)).map Y.val)
      rw [hmul, Stage.Obj.Hom.mul_map])
  }
  exact Classical.epsilon_spec
    (p := fun σ : GateAction (FoldedSqFull.states S) =>
      ∀ k (Y : FoldedSqFull.states S), (σ k Y).val = (S.tape.act (Op.gate k)).map Y.val)
    ⟨ρ, fun _ _ => rfl⟩ g X

theorem sq_good_wholeBin (S : FoldedSqFull D) {X : S.tape.Cut} (hX : S.Good X) :
    (wholeBinFixed S).Good X := ⟨bot_le, le_top, hX⟩

theorem sq_rate_state [FlagTheory.{1}] (S : FoldedSqFull D) :
    rate (FoldedSqFull.State S) = 1 := by
  rw [← CutTheory.total_obj (X := FoldedSqFull.State S)]
  exact FoldedSqFull.total_cut S

def sqExactPrice [FlagTheory.{1}] [PriceTheoryExact]
    (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p) :
    (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S :=
  (BasicPriceTheoryExact.has S hp).choose

theorem sqExactPrice_spec [FlagTheory.{1}] [PriceTheoryExact]
    (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p) :
    PricingExact S p (sqExactPrice S hp) :=
  (BasicPriceTheoryExact.has S hp).choose_spec

end SqHelpers

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsDelayAndGate -/

/-! ### Begin original module OpsCompactExact -/
section

/-!
`ShaOpsV2MainAux.OpsCompactExact`:
Proves `blockOpsCompactExact : Conjectures.Bsd.ShaOpsExactSupportsFull.BlockOpsCompactExact`
over `p653` (`SupportsExact` verbatim from `OAI/NumberTheory/ShaFiniteness/Flags/Levels.lean:94-96`,
`exactPrice` pinned to `gridPrice`, zero `Classical.choose`, zero `gridConflict`!).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology Set MeasureTheory
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaAvTapeP457RegColors
open scoped ENNReal

/-! ## 1. `LevelsC` Approximation and `dist_round_congr` -/

namespace LevelsC

theorem StrongSupports.ext_grid [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} {x y : X} (hx : StrongSupports g x) (hy : StrongSupports g y)
    (h : ∀ i : Fin g.n, cut x (g.val i.succ) = cut y (g.val i.succ)) : x = y := by
  apply cut_ext_aux
  intro t
  cases t using cases_grid g with
  | hlo ht => rw [StrongSupports.lo_eq hx ht, StrongSupports.lo_eq hy ht]
  | hhi ht => rw [StrongSupports.hi_eq hx ht, StrongSupports.hi_eq hy ht]
  | hgap i hl hr => rw [StrongSupports.gap hx i hl hr, StrongSupports.gap hy i hl hr, h i]

theorem exists_uniform {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, lo g = a ∧ hi g = b ∧ mesh g ≤ ε := by
  rcases h.eq_or_lt with rfl | hab
  · let g := uniform 0 a ε he
    refine ⟨g, uniform_lo .., ?_, mesh_le g he.le fun i => Fin.elim0 i⟩
    simp [g, hi, uniform]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  have ha : 0 < b - a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := (div_pos ha he).trans hn
  let d := (b - a) / n
  have hd : 0 < d := div_pos ha hn'
  let g := uniform n a d hd
  have hm : mesh g ≤ d := mesh_le g hd.le fun i => (uniform_jump ..).le
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  refine ⟨g, uniform_lo .., ?_, hm.trans hme.le⟩
  change a + (n : ℝ) * ((b - a) / n) = b
  field_simp
  ring

theorem exists_approx (n : ℕ) :
    ∃ g : Levels, lo g = -n ∧ hi g = n ∧ mesh g ≤ 1 / (n + 1 : ℝ) :=
  exists_uniform (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

def approx (n : ℕ) : Levels := (exists_approx n).choose

theorem approx_lo (n : ℕ) : lo (approx n) = -n := (exists_approx n).choose_spec.1
theorem approx_hi (n : ℕ) : hi (approx n) = n := (exists_approx n).choose_spec.2.1
theorem approx_mesh (n : ℕ) : mesh (approx n) ≤ 1 / (n + 1 : ℝ) := (exists_approx n).choose_spec.2.2

theorem tendsto_approx_mesh : Tendsto (fun n => mesh (approx n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mesh_nonneg _) approx_mesh tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_avoiding (a b : ℝ) {S : Set ℝ} (hS : S.Countable)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Levels, lo g ≤ a ∧ b ≤ hi g ∧ mesh g ≤ ε ∧ ∀ i, g.val i ∉ S := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  let E : Set ℝ := ⋃ i : ℕ, (fun y : ℝ => y - i * ε) '' S
  have hE : E.Countable := countable_iUnion fun _ => hS.image _
  have hlt : b - n * ε < a := by linarith [(div_lt_iff₀ he).mp hn]
  have hdense : Dense Eᶜ := by
    refine dense_iff_inter_open.mpr fun U hU hne => ?_
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hpos : 0 < (volume : Measure ℝ) (Metric.ball x r) := by
      rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hzero : (volume : Measure ℝ) E = 0 := hE.measure_zero volume
    have hne' : (Metric.ball x r \ E).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, diff_eq_empty] at hempty
      have := measure_mono (μ := (volume : Measure ℝ)) hempty
      rw [hzero, nonpos_iff_eq_zero] at this
      exact hpos.ne' this
    obtain ⟨y, hy1, hy2⟩ := hne'
    exact ⟨y, hball hy1, hy2⟩
  obtain ⟨x, hxE, hx1, hx2⟩ := hdense.exists_between hlt
  refine ⟨uniform n x ε he, (uniform_lo ..).trans_le hx2.le, ?_,
    mesh_le _ he.le (fun i => (uniform_jump ..).le), fun i hi => hxE ?_⟩
  · rw [uniform_hi]; linarith
  · exact mem_iUnion.mpr ⟨i.val, (uniform n x ε he).val i, hi, by simp [uniform]⟩

theorem round_le [FlagTheory.{1}] {X : Type 1} [Flags X]
    (g : Levels) {x : X} (h : anchor (lo g) ≤ x) : round g x ≤ x := by
  apply le_iff_cut.mpr
  intro t
  cases t using cases_grid g with
  | hlo ht =>
    have htop : cut x (lo g) = ⊤ := (anchor_le_iff_aux (lo g) x).mp h
    have hle : cut x (lo g) ≤ cut x t := (isFil_cut x).anti ht
    rw [htop] at hle
    rw [top_le_iff.mp hle]
    exact le_top
  | hhi ht => rw [(strongSupports_round g x).hi_eq ht]; exact bot_le
  | hgap i hl hr =>
    rw [(strongSupports_round g x).gap i hl hr, cut_round_eq]
    exact (isFil_cut x).anti hr

theorem le_shift_round [FlagTheory.{1}] {X : Type 1} [Flags X]
    (g : Levels) {x : X} (h : x ≤ anchor (hi g)) : x ≤ shift (round g x) (mesh g) := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift]
  cases ht : (t - mesh g) using cases_grid g with
  | hlo hk => rw [(strongSupports_round g x).lo_eq hk]; exact le_top
  | hhi hk =>
    have hgt : hi g < t := by linarith [mesh_nonneg g]
    rw [(le_anchor_iff_aux x (hi g)).mp h t hgt]
    exact bot_le
  | hgap i hl hr =>
    rw [(strongSupports_round g x).gap i hl hr, cut_round_eq]
    apply (isFil_cut x).anti
    have hm := jump_le_mesh g i
    unfold jump at hm
    linarith

theorem round_clip [FlagTheory.{1}] {X : Type 1} [Flags X]
    (g : Levels) (x : X) : round g (clip x (lo g) (hi g)) = round g x := by
  apply StrongSupports.ext_grid (strongSupports_round g _) (strongSupports_round g x)
  intro i
  rw [cut_round_eq, cut_round_eq, CutTheory.cut_clip,
    ite_eq_right (not_le.mpr ((lo_le g _).trans_lt (lt_succ g i))),
    ite_eq_left (le_hi g _)]

theorem dist_round_cap [FlagTheory.{1}] {X : Type 1} [Flags X]
    (g : Levels) {x : X} (h1 : anchor (lo g) ≤ x) (h2 : x ≤ anchor (hi g)) :
    dist (round g x) x ≤ √(rate X) * mesh g := by
  have hd : dist (round g x) x ≤ dist (round g x) (shift (round g x) (mesh g)) :=
    dist_mono_left (round_le g h1) (le_shift_round g h2)
  refine hd.trans_eq ?_
  rw [dist_comm, dist_to_shift, abs_of_nonneg (mesh_nonneg g)]

theorem dist_round_unit [FlagTheory.{1}] {X : Type 1} [Flags X]
    (g : Levels) {x : X} (h1 : anchor (lo g) ≤ x) (h2 : x ≤ anchor (hi g)) (hr : rate X = 1) :
    dist (round g x) x ≤ mesh g := by
  simpa only [hr, Real.sqrt_one, one_mul] using dist_round_cap g h1 h2

theorem dist_round_clip [FlagTheory.{1}] {X : Type 1} [Flags X]
    (g : Levels) (x : X) :
    dist (round g x) (clip x (lo g) (hi g)) ≤ √(rate X) * mesh g := by
  have h1 : anchor (lo g) ≤ clip x (lo g) (hi g) := by
    rw [anchor_le_iff_aux, CutTheory.cut_clip, ite_eq_left le_rfl]
  have h2 : clip x (lo g) (hi g) ≤ anchor (hi g) := by
    rw [le_anchor_iff_aux]
    intro t ht
    rw [CutTheory.cut_clip, ite_eq_right (not_le.mpr ((lo_le_hi g).trans_lt ht)),
      ite_eq_right (not_le.mpr ht)]
  simpa only [round_clip] using dist_round_cap g h1 h2

theorem tendsto_round_approx [FlagTheory.{1}] {X : Type 1} [Flags X] (x : X) :
    Tendsto (fun n => round (approx n) x) atTop (𝓝 x) := by
  have hclip : Tendsto (fun n => clip x (lo (approx n)) (hi (approx n))) atTop (𝓝 x) := by
    simp only [approx_lo, approx_hi]
    exact (bt_tight x).tendsto_clip.comp tendsto_natCast_atTop_atTop
  refine hclip.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm ..).trans_le (dist_round_clip (approx n) x)) ?_)
  simpa only [mul_zero] using tendsto_approx_mesh.const_mul (√(rate X))

private theorem pair_ind_cut_eq_of_displ [FlagTheory.{1}] {X Y : Type 1} [Flags X] [Flags Y]
    {x : X} {y : Y} (h : displ 0 x = displ 0 y) (s : ℝ) :
    pair (ind (cut x s)) x = pair (ind (cut y s)) y := by
  have hcut : ∀ u : ℝ, AR.len (cut x u) = AR.len (cut y u) := fun u => by
    rw [← CutTheory.tail_displ, ← CutTheory.tail_displ, h]
  have hlayer : ∀ (Z : Type 1) [Flags Z] (z : Z) (t : ℝ),
      layer (fun U => pair (ind U) (ind (cut z s))) z t =
        AR.len (cut z (max s t)) - if t ≤ 0 then AR.len (cut z s) else 0 := by
    intro Z _ z t
    unfold layer
    dsimp only
    have htop : pair (ind (⊤ : Obj Z)) (ind (cut z s)) = AR.len (cut z s) := by
      rw [CutTheory.pair_ind, top_inf_eq]
    have hinf : cut z t ⊓ cut z s = cut z (max s t) := by
      rcases le_total s t with hst | hts
      · rw [max_eq_right hst, inf_eq_left.mpr ((isFil_cut z).anti hst)]
      · rw [max_eq_left hts, inf_eq_right.mpr ((isFil_cut z).anti hts)]
    rw [CutTheory.pair_ind, htop, hinf]
  rw [AR.pair_comm, ← ScoreTheory.integral_layer_pair x (ind (cut x s)),
    AR.pair_comm (ind (cut y s)) y, ← ScoreTheory.integral_layer_pair y (ind (cut y s))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  rw [hlayer X x t, hlayer Y y t, hcut (max s t), hcut s]

theorem dist_round_congr [FlagTheory.{1}] {X Y : Type 1} [Flags X] [Flags Y]
    (g : Levels) {x : X} {y : Y} (h : displ 0 x = displ 0 y) :
    dist (round g x) x = dist (round g y) y := by
  have hcut : ∀ u : ℝ, AR.len (cut x u) = AR.len (cut y u) := fun u => by
    rw [← CutTheory.tail_displ, ← CutTheory.tail_displ, h]
  have hrate : rate X = rate Y := by
    have := congrArg (fun μ : Measure ℝ => μ.real univ) h
    rwa [LawTheory.displ_mass, LawTheory.displ_mass] at this
  have hlen : AR.len x = AR.len y := by
    have hx : (∫ t, t ∂displ (0 : X) x) = AR.len x - AR.len (0 : X) := LawTheory.displ_mean 0 x
    have hy : (∫ t, t ∂displ (0 : Y) y) = AR.len y - AR.len (0 : Y) := LawTheory.displ_mean 0 y
    rw [len_zero, sub_zero] at hx hy
    rw [← hx, ← hy, h]
  have hsz_sq : size x ^ 2 = size y ^ 2 := by
    have ax := (LawTheory.area_eq_iff (tight_zero (X := X))).mpr (bt_tight x)
    have ay := (LawTheory.area_eq_iff (tight_zero (X := Y))).mpr (bt_tight y)
    rw [dist_comm, ← size, ← LawTheory.displ_area] at ax ay
    rw [← ax, ← ay, h]
  have hpair : pair (round g x) x = pair (round g y) y := by
    rw [(strongSupports_round g x).pair_eq x, (strongSupports_round g y).pair_eq y, hlen]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [cut_round_eq, cut_round_eq, pair_ind_cut_eq_of_displ h]
  have hsz_r : size (round g x) ^ 2 = size (round g y) ^ 2 := by
    rw [← pair_self, ← pair_self]
    rw [(strongSupports_round g x).pair_eq (round g x),
      (strongSupports_round g y).pair_eq (round g y)]
    have hlen_r : AR.len (round g x) = AR.len (round g y) := by
      rw [(strongSupports_round g x).len_eq, (strongSupports_round g y).len_eq, hrate]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [cut_round_eq, cut_round_eq, hcut]
    rw [hlen_r]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [cut_round_eq, cut_round_eq, AR.pair_comm, AR.pair_comm (ind _)]
    rw [(strongSupports_round g x).pair_ind_eq, (strongSupports_round g y).pair_ind_eq, hcut]
    congr 1; refine congrArg (lo g * AR.len (cut y (g.val i.succ)) + ·) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cut_round_eq, cut_round_eq]
    have hx_inf : cut x (g.val j.succ) ⊓ cut x (g.val i.succ) =
        cut x (max (g.val i.succ) (g.val j.succ)) := by
      rcases le_total (g.val i.succ) (g.val j.succ) with h1 | h1
      · rw [max_eq_right h1, inf_eq_left.mpr ((isFil_cut x).anti h1)]
      · rw [max_eq_left h1, inf_eq_right.mpr ((isFil_cut x).anti h1)]
    have hy_inf : cut y (g.val j.succ) ⊓ cut y (g.val i.succ) =
        cut y (max (g.val i.succ) (g.val j.succ)) := by
      rcases le_total (g.val i.succ) (g.val j.succ) with h1 | h1
      · rw [max_eq_right h1, inf_eq_left.mpr ((isFil_cut y).anti h1)]
      · rw [max_eq_left h1, inf_eq_right.mpr ((isFil_cut y).anti h1)]
    rw [hx_inf, hy_inf, hcut]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have hd : ∀ {Z : Type 1} [Flags Z] (u v : Z),
      dist u v ^ 2 = size u ^ 2 + size v ^ 2 - 2 * pair u v := fun u v => by
    unfold pair; ring
  rw [hd, hd, hsz_r, hsz_sq, hpair]

end LevelsC

/-! ## 2. `CutMatch` Approximation and `exists_meter` -/

namespace CutMatch

variable {ι : Type*} {l : Filter ι} {X : ι → Type 1} {Y : Type 1}
  [FlagTheory.{1}] [∀ i, Flags (X i)] [Flags Y]
  (M : CutMatch l X Y)

theorem lim_of_common_law {x : ∀ i, X i} {y : Y}
    (h : ∀ t, M.Rel (fun i => cut (x i) t) (cut y t))
    (k : ∀ i, displ 0 (x i) = displ 0 y) :
    M.Lim x y := by
  intro ε he
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (LevelsC.tendsto_round_approx y) ε he).exists
  exact ⟨_, _, M.step_round (LevelsC.approx n) (fun _ => h _),
    fun i => (LevelsC.dist_round_congr _ (k i)).trans_lt hn, hn⟩

theorem lim_of_cap {x : ∀ i, X i} {y : Y} {a b : ℝ}
    (r : ∀ i, rate (X i) = 1) (s : rate Y = 1)
    (px1 : ∀ i, anchor a ≤ x i) (px2 : ∀ i, x i ≤ anchor b)
    (py1 : anchor a ≤ y) (py2 : y ≤ anchor b)
    (h : ∀ t, ContinuousAt (cut y) t → M.Rel (fun i => cut (x i) t) (cut y t)) :
    M.Lim x y := by
  intro ε he
  obtain ⟨g, hl, hu, hm, havoid⟩ :=
    LevelsC.exists_avoiding a b (CutTheory.countable_cut y) (half_pos he)
  have hlt := hm.trans_lt (half_lt_self he)
  exact ⟨_, _, M.step_round g (fun j => h _ (not_not.mp (havoid _))),
    fun i => (LevelsC.dist_round_unit g ((anchor_mono_local hl).trans (px1 i))
      ((px2 i).trans (anchor_mono_local hu)) (r i)).trans_lt hlt,
    (LevelsC.dist_round_unit g ((anchor_mono_local hl).trans py1)
      (py2.trans (anchor_mono_local hu)) s).trans_lt hlt⟩

theorem exists_common_law [l.NeBot] (x : ∀ i, X i) (r : ∀ i, rate (X i) = rate Y)
    (μ : Measure ℝ) (k : ∀ i, displ 0 (x i) = μ)
    (h : ∀ t, ∃ a, M.Rel (fun i => cut (x i) t) a) :
    ∃ y : Y, M.Lim x y ∧ (∀ t, M.Rel (fun i => cut (x i) t) (cut y t)) ∧ displ 0 y = μ := by
  choose A hA using h
  have hanti : Antitone A :=
    fun _ _ hst => M.le (hA _) (hA _) fun i => (isFil_cut (x i)).anti hst
  obtain ⟨i0⟩ := Filter.nonempty_of_neBot l
  have htr : ∀ t : ℝ, AR.len (A t) = AR.len (cut (x i0) t) := fun t =>
    tendsto_nhds_unique (M.trace (hA t)) (tendsto_const_nhds.congr fun j => by
      rw [← CutTheory.tail_displ, ← CutTheory.tail_displ, k j, k i0])
  have hfil : IsFil A := by
    refine ⟨hanti, fun t => ?_, ?_⟩
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp ((isFil_cut (x i0)).left t)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [dist_comm, dist_comm (A s), dist_rank_of_le ((isFil_cut (x i0)).anti hs),
        dist_rank_of_le (hanti hs), htr, htr]
    · have he : tailLen A = tailLen (cut (x i0)) :=
        funext fun t => by simp only [tailLen, htr, CutTheory.total_obj, r i0]
      rw [he]
      exact (isFil_cut (x i0)).tail
  let y : Y := assemble Y A
  have hy : cut y = A := cut_assemble_aux hfil
  have hlaw : displ 0 y = μ := by
    rw [← k i0]
    apply Measure.ext_of_Ici
    intro t
    have h1 : (displ 0 y).real (Ici t) = (displ 0 (x i0)).real (Ici t) := by
      rw [CutTheory.tail_displ, CutTheory.tail_displ, hy, htr t]
    have hne1 : displ 0 y (Ici t) ≠ ⊤ := measure_ne_top _ _
    have hne2 : displ 0 (x i0) (Ici t) ≠ ⊤ := measure_ne_top _ _
    have hr := congrArg ENNReal.ofReal h1
    simpa [Measure.real, ENNReal.ofReal_toReal hne1, ENNReal.ofReal_toReal hne2] using hr
  refine ⟨y, M.lim_of_common_law (by simpa [hy] using hA) (fun j => (k j).trans hlaw.symm),
    by simpa [hy] using hA, hlaw⟩

theorem exists_meter [l.NeBot] (m : ∀ i, Meter (X i)) (ρ : GateAction (Obj Y))
    (r : ∀ i, rate (X i) = rate Y)
    (motion : ∀ g {A a}, M.Rel A a → M.Rel (fun i => (m i).action g (A i)) (ρ g a))
    (levels : ∀ v t, ∃ a, M.Rel (fun i => cut ((m i).dial v) t) a) :
    ∃ b : Meter Y, b.action = ρ ∧
      ∀ v t, M.Rel (fun i => cut ((m i).dial v) t) (cut (b.dial v) t) := by
  choose y hlim hcuts hlaw using fun v =>
    M.exists_common_law (fun i => (m i).dial v) r
      (ENNReal.ofReal (rate Y) • ProbabilityTheory.gaussianReal 0 (varianceBits v).toNNReal)
      (fun i => ((m i).dial_law v).trans (by rw [r i])) (levels v)
  have hgate : ∀ (g : Gate) (v w : Vec),
      (∀ i, (m i).act g ((m i).dial v) = (m i).dial w) →
      gateAct ρ g (y v) = y w := fun g v w hh => by
    apply cut_ext_aux
    intro t
    rw [show cut (gateAct ρ g (y v)) t = ρ g (cut (y v) t) from cut_push_riso (ρ g) (y v) t]
    exact M.eq (motion g (hcuts v t)) (hcuts w t) fun i => by
      rw [← cut_push_riso ((m i).action g) ((m i).dial v) t]
      exact congrArg (fun z => cut z t) (hh i)
  refine ⟨{
    action := ρ
    dial := y
    dial_zero := cut_ext_aux fun t => M.eq (hcuts 0 t) (M.step_zero.match_cut t)
      fun i => by rw [(m i).dial_zero]
    dial_dist_sq := fun v w => tendsto_nhds_unique (((hlim v).tendsto_dist (hlim w)).pow 2)
      (tendsto_const_nhds.congr fun i => by rw [(m i).dial_dist_sq, r i])
    dial_law := hlaw
    pos := fun S T g h => hgate g _ _ fun i => (m i).pos S T g h
    neg := fun S T g h => hgate g _ _ fun i => (m i).neg S T g h
  }, rfl, hcuts⟩

end CutMatch

/-! ## 3. Exact `PricingExact` Price Helpers (Verbatim `SupportsExact`, ZERO `addTop`!) -/

section ExactPrice

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]
  (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p)

theorem sqPrice_zero : sqExactPrice S hp 0 = 0 :=
  (sqExactPrice_spec S hp).zero

theorem sqPrice_mono : Monotone (sqExactPrice S hp) :=
  fun _ _ => (sqExactPrice_spec S hp).law.mono (fun _ => trivial) (fun _ => trivial)

theorem sqPrice_shift (Q : VPlace D.K p → FoldedSqFull.State S) (r : VPlace D.K p → ℝ) :
    sqExactPrice S hp (fun v => shift (Q v) (r v)) =
      shift (sqExactPrice S hp Q) (∑ v, VPlaceWeight v * r v) :=
  (sqExactPrice_spec S hp).law.cash (fun _ => trivial) r

theorem sqPrice_const_anchor (a : ℝ) :
    sqExactPrice S hp (fun _ => anchor a) = anchor a := by
  have h := sqPrice_shift S hp 0 (fun _ => a)
  rw [sqPrice_zero S hp, ← Finset.sum_mul, sum_VPlaceWeight, one_mul] at h
  exact h

theorem sqPrice_cap {a b : ℝ} {Q : VPlace D.K p → FoldedSqFull.State S}
    (h1 : ∀ v, anchor a ≤ Q v) (h2 : ∀ v, Q v ≤ anchor b) :
    anchor a ≤ sqExactPrice S hp Q ∧ sqExactPrice S hp Q ≤ anchor b :=
  ⟨(sqPrice_const_anchor S hp a).symm.trans_le (sqPrice_mono S hp h1),
    (sqPrice_mono S hp h2).trans_eq (sqPrice_const_anchor S hp b)⟩

theorem sqPrice_lip (Q R : VPlace D.K p → FoldedSqFull.State S) :
    dist (sqExactPrice S hp Q) (sqExactPrice S hp R) ≤
      ∑ v, VPlaceWeight v * dist (Q v) (R v) :=
  (sqExactPrice_spec S hp).law.dist_le (fun _ => trivial) (fun _ => trivial)

theorem raw_quoteFlag_exact (B : S.tape.Hist) (hB : Stored S B) :
    ∀ t : ℝ, (cut (quoteFlag S B) t).val = cut (tapePrice S.tape B) t := by
  have hmem : ∀ t : ℝ, cut (tapePrice S.tape B) t ∈ FoldedSqFull.states S := by
    intro t
    rw [cut_tapePrice_eq S.tape S.tape_valid B t]
    have hgood : B.On S.Good := fun m hm => sq_good_of_mem S ⟨m.X, hB.on_states m hm⟩
    have hinv : B.On S.tape.Sp := fun m hm => sq_inv_of_mem S ⟨m.X, hB.on_states m hm⟩
    exact sq_good_mem S ⟨⟨S.tie.good_hn hB.active hgood (-t),
      (delay_opt_leader (S.tape_valid.delay_good B) (-t)).1⟩, S.tape_valid.sp_hn hinv (-t)⟩
  let A : ℝ → FoldedSqFull.states S := fun t => ⟨cut (tapePrice S.tape B) t, hmem t⟩
  have hfil : IsFil A := by
    refine ⟨fun a b hab => (isFil_cut (tapePrice S.tape B)).anti hab, fun t => ?_, ?_⟩
    · exact tendsto_subtype_rng.mpr ((isFil_cut (tapePrice S.tape B)).left t)
    · have : tailLen A = tailLen (cut (tapePrice S.tape B)) := by
        funext t
        have htot : total (FoldedSqFull.states S) = total S.tape.Cut := by
          rw [FoldedSqFull.total_cut, S.tape_valid.total_cut]
        simp only [tailLen, A, htot]; rfl
      rw [this]
      exact (isFil_cut (tapePrice S.tape B)).tail
  have hex : ∃ y : FoldedSqFull.State S,
      ∀ t : ℝ, (cut y t).val = cut (tapePrice S.tape B) t :=
    ⟨assemble (FoldedSqFull.State S) A, fun t => by
      have hc := congrFun (cut_assemble_aux (X := FoldedSqFull.State S) hfil) t
      exact congrArg Subtype.val hc⟩
  unfold quoteFlag
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem stored_charges_exact {p : Nat.Primes} (hp : Unram D.K p)
    (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) :
    Stored S (charges S g Q) where
  active := fun m hm => by
    unfold charges History.instCut levelsRounds levelsBurst at hm
    rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
    rcases List.mem_flatten.mp hm' with ⟨l, hl, hml⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hml with ⟨v, _, rfl⟩
    exact hp
  on_states := fun m hm => by
    unfold charges History.instCut levelsRounds levelsBurst levelsSample at hm
    rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
    rcases List.mem_flatten.mp hm' with ⟨l, hl, hml⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hml with ⟨v, _, rfl⟩
    exact (cut (Q v) (g.val i.succ)).property

theorem cut_sqPrice_grid {p : Nat.Primes} (hp : Unram D.K p)
    {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
    (h : ∀ v, SupportsExact g (Q v)) (t : ℝ) :
    (cut (sqExactPrice S hp Q) t).val = S.tape.hn (charges S g Q) (g.hi - t) := by
  rw [(sqExactPrice_spec S hp).grid h, gridPrice, cut_shift,
    raw_quoteFlag_exact S (charges S g Q) (stored_charges_exact S hp g Q) _,
    cut_tapePrice_eq S.tape S.tape_valid, neg_sub]

theorem opt_cut_sqPrice {p : Nat.Primes} (hp : Unram D.K p)
    {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
    (h : ∀ v, SupportsExact g (Q v)) (t : ℝ) :
    S.tape.Opt (charges S g Q) (g.hi - t) (cut (sqExactPrice S hp Q) t).val := by
  rw [cut_sqPrice_grid S hp h t]
  exact delay_opt_leader (S.tape_valid.delay_good (charges S g Q)) (g.hi - t)

theorem eq_cut_sqPrice {p : Nat.Primes} (hp : Unram D.K p)
    {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
    (h : ∀ v, SupportsExact g (Q v)) {t : ℝ}
    (ht : ContinuousAt (cut (sqExactPrice S hp Q)) t)
    {X : S.tape.Cut} (hx : S.tape.Opt (charges S g Q) (g.hi - t) X) :
    X = (cut (sqExactPrice S hp Q) t).val := by
  apply le_antisymm
  · rw [cut_sqPrice_grid S hp h t]
    exact delay_le_leader hx
  have hlim : Tendsto (fun u => (cut (sqExactPrice S hp Q) u).val)
      (𝓝[>] t) (𝓝 (cut (sqExactPrice S hp Q) t).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (ht.tendsto.mono_left nhdsWithin_le_nhds)
  exact le_of_tendsto hlim <| eventually_mem_nhdsWithin.mono fun _ hu =>
    delay_opt_mono (S.tape_valid.delay_good _) (opt_cut_sqPrice S hp h _) hx
      (sub_lt_sub_left hu _)

end ExactPrice

/-! ## 4. `RelimitExact` and `blockOpsCompactExact` -/

section CompactExact

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}]

structure RelimitExact (l : Filter ℕ) (S : ℕ → ModelFull D) (T : FoldedSqFull D)
    [PriceTheoryExact] where
  m : CutMatch l (fun n => FoldedSqFull.State (S n).toFoldedSqFull)
    (FoldedSqFull.State T)
  move (g : Gate) {A a} :
    m.Rel A a → m.Rel (fun n => (S n).toFoldedSqFull.motion g (A n)) (T.motion g a)
  cheap (A) :
    (∀ n, (S n).toFoldedSqFull.tape.Cheap (A n).val) →
      ∃ a : FoldedSqFull.states T, m.Rel A a ∧ T.tape.Cheap a.val
  optimizer {p : Nat.Primes} (hp : Unram D.K p) (g : Levels)
      (x : (n : ℕ) → VPlace D.K p → FoldedSqFull.State (S n).toFoldedSqFull)
      (y : VPlace D.K p → FoldedSqFull.State T)
      (hx : ∀ n v, SupportsExact g (x n v)) (hy : ∀ v, SupportsExact g (y v))
      (match_levels : ∀ v (i : Fin g.n), m.Rel
        (fun n => cut (x n v) (g.val i.succ)) (cut (y v) (g.val i.succ)))
      (free : ∀ n v (i : Fin g.n), (S n).toFoldedSqFull.tape.Cheap (cut (x n v) (g.val i.succ)).val)
      (t : ℝ) (ht : ContinuousAt (cut (sqExactPrice T hp y)) t) :
    m.Rel (fun n => cut (sqExactPrice (S n).toFoldedSqFull hp (x n)) t)
      (cut (sqExactPrice T hp y) t)

private theorem relimit_exists_meter {l : Filter ℕ} [l.NeBot] [PriceTheoryExact]
    {S : ℕ → ModelFull D} {T : FoldedSqFull D} (r : RelimitExact l S T) :
    ∃ b : Meter (FoldedSqFull.State T), b.action = FoldedSqFull.motion T ∧
      (∀ v t, T.tape.Cheap (cut (b.dial v) t).val) ∧
      ∀ z t, r.m.Rel (fun n => cut ((S n).meter.eval z) t) (cut (b.eval z) t) := by
  choose A hA hC using fun v t => r.cheap _ fun n => (S n).cheap_dial v t
  obtain ⟨b, he, h⟩ := r.m.exists_meter (fun n => (S n).meter) (FoldedSqFull.motion T)
    (fun n => (sq_rate_state (S n).toFoldedSqFull).trans (sq_rate_state T).symm)
    (fun g _ _ k => by
      have ha : ∀ n, (S n).meter.action g = (S n).toFoldedSqFull.motion g :=
        fun n => congrFun (congrArg DFunLike.coe (S n).action) g
      simp_rw [ha]
      exact r.move g k)
    (fun v t => ⟨_, hA v t⟩)
  refine ⟨b, he, fun v t => ?_, fun z t => ?_⟩
  · rw [r.m.eq (h v t) (hA v t) (fun _ => rfl)]
    exact hC v t
  · change r.m.Rel (fun n => cut (gateAct (S n).meter.action z.gate ((S n).meter.dial z.vec)) t)
      (cut (gateAct b.action z.gate (b.dial z.vec)) t)
    have ha : ∀ n, (S n).meter.action z.gate = (S n).toFoldedSqFull.motion z.gate :=
      fun n => congrFun (congrArg DFunLike.coe (S n).action) z.gate
    simp_rw [gateAct, cut_push_riso, ha, he]
    exact r.move z.gate (h z.vec t)

private theorem relimit_lim_price {l : Filter ℕ} [PriceTheoryExact]
    {S : ℕ → ModelFull D} {T : FoldedSqFull D} (r : RelimitExact l S T)
    {p : Nat.Primes} (hp : Unram D.K p)
    (x : (n : ℕ) → VPlace D.K p → FoldedSqFull.State (S n).toFoldedSqFull)
    (y : VPlace D.K p → FoldedSqFull.State T)
    (h : ∀ v t, r.m.Rel (fun n => cut (x n v) t) (cut (y v) t))
    (cheap : ∀ n v t, (S n).toFoldedSqFull.tape.Cheap (cut (x n v) t).val)
    (law : ∀ n v, displ 0 (x n v) = displ 0 (y v)) :
    r.m.Lim (fun n => sqExactPrice (S n).toFoldedSqFull hp (x n))
      (sqExactPrice T hp y) := by
  apply r.m.lim_of_approx
  intro ε hε
  obtain ⟨i, hi⟩ := (eventually_all.mpr fun v =>
    Metric.tendsto_nhds.mp (LevelsC.tendsto_round_approx (y v)) ε hε).exists
  let g := LevelsC.approx i
  have hdist_le : ∀ (F : FoldedSqFull D)
      (Q R : VPlace D.K p → FoldedSqFull.State F),
      (∀ v, dist (Q v) (R v) < ε) →
      dist (sqExactPrice F hp Q) (sqExactPrice F hp R) < ε := by
    intro F Q R hd
    refine (sqPrice_lip F hp Q R).trans_lt ?_
    calc ∑ v, VPlaceWeight v * dist (Q v) (R v)
        < ∑ v, VPlaceWeight v * ε := by
          refine Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (hd v).le (VPlaceWeight_pos v).le) ?_
          have hne : (Finset.univ : Finset (VPlace D.K p)).Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            have := sum_VPlaceWeight (K := D.K) (p := p)
            rw [he, Finset.sum_empty] at this
            norm_num at this
          obtain ⟨v0, hv0⟩ := hne
          exact ⟨v0, hv0, mul_lt_mul_of_pos_left (hd v0) (VPlaceWeight_pos v0)⟩
      _ = ε := by rw [← Finset.sum_mul, sum_VPlaceWeight, one_mul]
  refine ⟨fun n => sqExactPrice (S n).toFoldedSqFull hp (fun v => LevelsC.round g (x n v)),
    sqExactPrice T hp (fun v => LevelsC.round g (y v)),
    ?_, fun n => hdist_le (S n).toFoldedSqFull _ _ fun v =>
      (LevelsC.dist_round_congr g (law n v)).trans_lt (hi v),
    hdist_le T _ _ hi⟩
  refine r.m.lim_of_cap
    (fun n => sq_rate_state (S n).toFoldedSqFull) (sq_rate_state T)
    (fun n => (sqPrice_cap (S n).toFoldedSqFull hp
      (fun v => ((LevelsC.strongSupports_round g _).cap).1)
      (fun v => ((LevelsC.strongSupports_round g _).cap).2)).1)
    (fun n => (sqPrice_cap (S n).toFoldedSqFull hp
      (fun v => ((LevelsC.strongSupports_round g _).cap).1)
      (fun v => ((LevelsC.strongSupports_round g _).cap).2)).2)
    (sqPrice_cap T hp
      (fun v => ((LevelsC.strongSupports_round g _).cap).1)
      (fun v => ((LevelsC.strongSupports_round g _).cap).2)).1
    (sqPrice_cap T hp
      (fun v => ((LevelsC.strongSupports_round g _).cap).1)
      (fun v => ((LevelsC.strongSupports_round g _).cap).2)).2
    (fun t ht => r.optimizer hp g _ _
      (fun _ _ => LevelsC.strongSupports_round g _)
      (fun _ => LevelsC.strongSupports_round g _)
      (fun v j => by simp only [LevelsC.cut_round_eq]; exact h v _)
      (fun n v j => by rw [LevelsC.cut_round_eq]; exact cheap n v _) t ht)

theorem compact_of_relimit {l : Filter ℕ} [l.NeBot] [PriceTheoryExact]
    {S : ℕ → ModelFull D} {T : FoldedSqFull D} (r : RelimitExact l S T)
    {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hmenu : M ≤ T.menu)
    (fees : ∀ b : Fee D, b.Valid M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, T.fee b ≤ (S n).fee b + ε) :
    ∃ t : RequestedModelFull D M,
      Nonempty (Ops.Transfer l (fun n => ModelFullExact.exactSite (S n) hp M)
        (ModelFullExact.exactSite t.val hp M)) := by
  obtain ⟨b, ha, hc, hrel⟩ := relimit_exists_meter r
  have hce : ∀ (z : Chamber) (t : ℝ), T.tape.Cheap (cut (b.eval z) t).val := by
    intro z t
    change T.tape.Cheap (cut (push (b.action z.gate) (b.dial z.vec)) t).val
    rw [cut_push_riso (b.action z.gate)]
    have hcg : ((b.action z.gate) (cut (b.dial z.vec) t)).val =
        (T.tape.act (Op.gate z.gate)).map (cut (b.dial z.vec) t).val := by
      rw [ha]; exact sq_motion_val T z.gate (cut (b.dial z.vec) t)
    rw [hcg]
    have hs := T.tape_valid.small_map (op_good_gate z.gate) (hc z.vec t).1
    refine ⟨hs, le_antisymm ?_ (tape_ht_nonneg T.tape T.tape_valid hs)⟩
    have hdg := T.tape_valid.deg_grade (B := []) (op_good_gate z.gate) (fun _ hm => by cases hm)
      (hc z.vec t).1 T.tape_valid.cheap_bot.1
    dsimp only at hdg
    rw [sup_bot_eq, tape_deg_nil T.tape, tape_deg_nil T.tape,
      tape_deg_nil T.tape, tape_deg_nil T.tape,
      (hc z.vec t).2, T.tape_valid.cheap_bot.2, op_cost_gate, zero_mul, add_zero] at hdg
    have hnn := tape_ht_nonneg T.tape T.tape_valid
      ((T.tape_valid.delay_good []).inf (hc z.vec t).1
        (T.tape_valid.small_comap (op_good_gate z.gate) T.tape_valid.cheap_bot.1))
    linarith [hdg, hnn]
  let out : ModelFull D := ⟨T, b, ha, hc, hce⟩
  refine ⟨⟨out, hmenu⟩, ⟨{
    budget := fun f ε hε => by
      change ∀ᶠ n in l, out.budget M f ≤ (S n).budget M f + ε
      by_cases hf : f.Valid M
      · simp only [ModelFull.budget, ite_eq_left hf]
        exact fees f hf ε hε
      · simp only [ModelFull.budget, ite_eq_right hf, zero_add]
        exact .of_forall fun _ => hε.le
    Rel := r.m.Lim
    atom := fun z => relimit_lim_price r hp
      (fun n v => (S n).meter.eval (z v)) (fun v => b.eval (z v))
      (fun v => hrel (z v)) (fun n v t => (S n).cheap_eval (z v) t)
      (fun n v => by
        rw [meter_law_eval_aux (S n).meter (z v), meter_law_eval_aux b (z v),
          sq_rate_state (S n).toFoldedSqFull, sq_rate_state T])
    zero := r.m.lim_zero
    shift := CutMatch.Lim.shift
    dil := CutMatch.Lim.dil
    sup := CutMatch.Lim.sup
    inf := CutMatch.Lim.inf
    trace := CutMatch.Lim.trace
    size_limit := CutMatch.Lim.tendsto_size
  }⟩⟩

private theorem whole_score_eq' (S : FoldedSqFull D) (B : S.tape.Hist) (X : S.tape.Cut) :
    (wholeBinFixed S).score B X = S.tape.deg B X := by
  simp only [wholeBinFixed, BinFull.score, List.append_nil,
    tape_deg_bot S.tape S.tape_valid, sub_zero, zero_mul, add_zero]

private theorem whole_value_eq' (S : FoldedSqFull D) (B : S.tape.Hist) (w : ℝ) :
    (wholeBinFixed S).value B w = AR.len (S.tape.sol B w) := by
  unfold wholeBinFixed BinFull.value BinFull.count
  dsimp only
  rw [List.append_nil, zero_add,
    show S.tape.sec B ⊤ w = S.tape.sol B w by
      simp [TapeFull.sec, tape_sat_top S.tape S.tape_valid, inf_top_eq],
    show S.tape.sec B ⊥ w = ⊥ by
      simp [TapeFull.sec, tape_sat_bot S.tape S.tape_valid, inf_bot_eq],
    len_bot, sub_zero]

private def matchCutsExact {S : ℕ → ModelFull D} {T : FoldedSqFull D}
    (r : (wholePackFixed (fun n => (S n).toFoldedSqFull)).Transfer T) :
    CutMatch PackFull.ultra (fun n => FoldedSqFull.State (S n).toFoldedSqFull)
      (FoldedSqFull.State T) where
  Rel X x := r.lift (fun i => (X i.1).val) = x.val
  bot := r.lift_lo
  top := r.lift_hi
  sup {X _ Y _} h k :=
    (r.lift_sup (fun i => sq_good_wholeBin _ (sq_good_of_mem _ (X i.1)))
      (fun i => sq_good_wholeBin _ (sq_good_of_mem _ (Y i.1)))).trans (congrArg₂ _ h k)
  inf {X _ Y _} h k :=
    (r.lift_inf (fun i => sq_good_wholeBin _ (sq_good_of_mem _ (X i.1)))
      (fun i => sq_good_wholeBin _ (sq_good_of_mem _ (Y i.1)))).trans (congrArg₂ _ h k)
  trace {X _} h := by
    have t := r.len_lift (fun i => sq_good_wholeBin _ (sq_good_of_mem _ (X i.1)))
    rw [h, show (wholePackFixed (fun n => (S n).toFoldedSqFull)).m = 1 from rfl, one_mul] at t
    refine t.congr fun n => ?_
    change (∑ _ : Unit, (wholeBinFixed (S n).toFoldedSqFull).wt (X n).val) = AR.len (X n)
    simp [wt_wholeFixed]
    rfl

private theorem lift_optimizer_exact {S : ℕ → ModelFull D} {T : FoldedSqFull D}
    (r : (wholePackFixed (fun n => (S n).toFoldedSqFull)).Transfer T)
    {B : (wholePackFixed (fun n => (S n).toFoldedSqFull)).Hist}
    (k : (wholePackFixed (fun n => (S n).toFoldedSqFull)).Valid B)
    (w : ℝ) (X : ∀ n, FoldedSqFull.states (S n).toFoldedSqFull)
    (h : ∀ n, (S n).toFoldedSqFull.tape.Opt
      ((wholePackFixed (fun n => (S n).toFoldedSqFull)).run B ⟨n, ()⟩) w (X n).val) :
    T.tape.Opt (B.instCut r.lift) w (r.lift (fun i => (X i.1).val)) := by
  let P := wholePackFixed (fun n => (S n).toFoldedSqFull)
  have hx : P.Bounded (fun i => (X i.1).val) := {
    fine := fun i => ⟨bot_le, le_top, ⟨sq_good_of_mem _ (X i.1), (h i.1).1⟩⟩
    bound := ⟨-|w|, .of_forall fun m_idx => by
      change -|w| ≤ ∑ _ : Unit, (wholeBinFixed (S m_idx).toFoldedSqFull).score (P.run [] ⟨m_idx, ()⟩) (X m_idx).val
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      have hrun : P.run [] ⟨m_idx, ()⟩ = [] := rfl
      rw [hrun]
      change -|w| ≤ (wholeBinFixed (S m_idx).toFoldedSqFull).score [] (X m_idx).val
      unfold wholeBinFixed BinFull.score
      dsimp only
      rw [List.append_nil, tape_deg_bot _ (S m_idx).toFoldedSqFull.tape_valid,
        sub_zero, zero_mul, add_zero, deg_nil_fixed]
      have hlen : AR.len (X m_idx).val ≤ 1 := by
        simpa [(S m_idx).toFoldedSqFull.tape_valid.total_cut] using len_le_total (X m_idx).val
      have h1 : w * len (X m_idx).val ≤ |w| :=
        (mul_le_mul (le_abs_self _) hlen (len_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
      have h2 := tape_deg_le_neg_ht (S m_idx).toFoldedSqFull.tape (P.run B ⟨m_idx, ()⟩) (X m_idx).val
      have hopt : (S m_idx).toFoldedSqFull.tape.deg (P.run B ⟨m_idx, ()⟩) (X m_idx).val +
          w * len (X m_idx).val =
          len ((S m_idx).toFoldedSqFull.tape.sol (P.run B ⟨m_idx, ()⟩) w) := (h m_idx).2
      have hsol_nn : 0 ≤ len ((S m_idx).toFoldedSqFull.tape.sol (P.run B ⟨m_idx, ()⟩) w) :=
        len_nonneg _
      linarith [h1, h2, hopt, hsol_nn]⟩ }
  refine optimizer_of_limit r k hx w (tendsto_const_nhds.congr fun m_idx => ?_)
  change 0 = (∑ _ : Unit, (wholeBinFixed (S m_idx).toFoldedSqFull).value (P.run B ⟨m_idx, ()⟩) w) -
      ((∑ _ : Unit, (wholeBinFixed (S m_idx).toFoldedSqFull).score (P.run B ⟨m_idx, ()⟩) (X m_idx).val) +
        w * (∑ _ : Unit, (wholeBinFixed (S m_idx).toFoldedSqFull).wt (X m_idx).val))
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hs : (wholeBinFixed (S m_idx).toFoldedSqFull).score (P.run B ⟨m_idx, ()⟩) (X m_idx).val =
      (S m_idx).toFoldedSqFull.tape.deg (P.run B ⟨m_idx, ()⟩) (X m_idx).val := by
    unfold wholeBinFixed BinFull.score
    dsimp only
    rw [tape_deg_bot _ (S m_idx).toFoldedSqFull.tape_valid, sub_zero, zero_mul, add_zero]
    exact congrArg (fun h : (S m_idx).toFoldedSqFull.tape.Hist =>
      (S m_idx).toFoldedSqFull.tape.deg h (X m_idx).val) (List.append_nil _)
  have hv : (wholeBinFixed (S m_idx).toFoldedSqFull).value (P.run B ⟨m_idx, ()⟩) w =
      AR.len ((S m_idx).toFoldedSqFull.tape.sol (P.run B ⟨m_idx, ()⟩) w) :=
    whole_value_eq' (S m_idx).toFoldedSqFull (P.run B ⟨m_idx, ()⟩) w
  have hwt : (wholeBinFixed (S m_idx).toFoldedSqFull).wt (X m_idx).val = AR.len (X m_idx).val :=
    wt_wholeFixed (S m_idx).toFoldedSqFull (X m_idx).val
  rw [hs, hwt, hv]
  have hopt : (S m_idx).toFoldedSqFull.tape.deg (P.run B ⟨m_idx, ()⟩) (X m_idx).val +
      w * AR.len (X m_idx).val =
      AR.len ((S m_idx).toFoldedSqFull.tape.sol (P.run B ⟨m_idx, ()⟩) w) := (h m_idx).2
  linarith [hopt]

private def relimitExact [PriceTheoryExact] {S : ℕ → ModelFull D} {T : FoldedSqFull D}
    (r : (wholePackFixed (fun n => (S n).toFoldedSqFull)).Transfer T) :
    RelimitExact PackFull.ultra S T where
  m := matchCutsExact r
  move g {X x} h := by
    have hg := r.lift_gate (fun i => sq_good_wholeBin _ (sq_good_of_mem _ (X i.1))) g
    have heq : r.lift (fun i => (X i.1).val) = x.val := h
    rw [heq] at hg
    change r.lift (fun i => ((S i.1).toFoldedSqFull.motion g (X i.1)).val) = (T.motion g x).val
    simp_rw [sq_motion_val]
    simpa [wholePackFixed] using hg
  cheap X h := by
    let P := wholePackFixed (fun n => (S n).toFoldedSqFull)
    have hk : P.Bounded (fun i => (X i.1).val) := {
      fine := fun i => ⟨bot_le, le_top, ⟨sq_good_of_mem _ (X i.1), (h i.1).1⟩⟩
      bound := ⟨0, .of_forall fun m_idx => by
        change 0 ≤ ∑ _ : Unit, (wholeBinFixed (S m_idx).toFoldedSqFull).score (P.run [] ⟨m_idx, ()⟩) (X m_idx).val
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        have hrun : P.run [] ⟨m_idx, ()⟩ = [] := rfl
        change 0 ≤ (wholeBinFixed (S m_idx).toFoldedSqFull).score [] (X m_idx).val
        unfold wholeBinFixed BinFull.score; dsimp only
        rw [List.append_nil, tape_deg_bot _ (S m_idx).toFoldedSqFull.tape_valid,
          sub_zero, zero_mul, add_zero, deg_nil_fixed, (h m_idx).2, neg_zero]⟩ }
    have hsp := r.sp (bounded_good hk) (fun i => sq_inv_of_mem _ (X i.1))
    have hmem : r.lift (fun i => (X i.1).val) ∈ FoldedSqFull.states T :=
      sq_good_mem T ⟨r.fine hk, hsp⟩
    refine ⟨⟨_, hmem⟩, rfl, cheap_lift_fixed r hk ?_⟩
    refine tendsto_const_nhds.congr fun m_idx => ?_
    change 0 = ∑ _ : Unit, (wholeBinFixed (S m_idx).toFoldedSqFull).score (P.run [] ⟨m_idx, ()⟩) (X m_idx).val
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    change 0 = (wholeBinFixed (S m_idx).toFoldedSqFull).score [] (X m_idx).val
    unfold wholeBinFixed BinFull.score; dsimp only
    rw [List.append_nil, tape_deg_bot _ (S m_idx).toFoldedSqFull.tape_valid,
      sub_zero, zero_mul, add_zero, deg_nil_fixed, (h m_idx).2, neg_zero]
  optimizer {p} hp g x y hx hy hmatch hfree t ht := by
    let P := wholePackFixed (fun n => (S n).toFoldedSqFull)
    let a : VPlace D.K p → Fin g.n → P.Cuts :=
      fun v i j => (cut (x j.1 v) (g.val i.succ)).val
    have hvalid : P.Valid (levelsRounds g a) := by
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · unfold levelsRounds levelsBurst at hm
        rcases List.mem_flatten.mp hm with ⟨l, hl, hml⟩
        rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hml with ⟨v, _, rfl⟩
        exact hp
      · unfold levelsRounds levelsBurst at hm
        rcases List.mem_flatten.mp hm with ⟨l, hl, hml⟩
        rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hml with ⟨v, _, rfl⟩
        refine ⟨fun j => ⟨bot_le, le_top, ⟨sq_good_of_mem _ (cut (x j.1 v) (g.val i.succ)),
            (hfree j.1 v i).1⟩⟩, ⟨0, .of_forall fun m_idx => ?_⟩⟩
        change 0 ≤ ∑ _ : Unit, (wholeBinFixed (S m_idx).toFoldedSqFull).score
          (P.run [] ⟨m_idx, ()⟩) (cut (x m_idx v) (g.val i.succ)).val
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        have hrun : P.run [] ⟨m_idx, ()⟩ = [] := rfl
        change 0 ≤ (wholeBinFixed (S m_idx).toFoldedSqFull).score [] (cut (x m_idx v) (g.val i.succ)).val
        unfold wholeBinFixed BinFull.score; dsimp only
        rw [List.append_nil, tape_deg_bot _ (S m_idx).toFoldedSqFull.tape_valid,
          sub_zero, zero_mul, add_zero, deg_nil_fixed, (hfree m_idx v i).2, neg_zero]
    change r.lift (fun j => (cut (sqExactPrice (S j.1).toFoldedSqFull hp (x j.1)) t).val) =
      (cut (sqExactPrice T hp y) t).val
    apply eq_cut_sqPrice T hp hy ht
    have hlift_B : (levelsRounds g a).instCut r.lift = charges T g y := by
      rw [instCut_levelsRounds_eq]
      unfold charges
      rw [instCut_levelsRounds_eq]
      congr 1; funext v i
      exact hmatch v i
    rw [← hlift_B]
    refine lift_optimizer_exact r hvalid (g.hi - t)
      (fun n => cut (sqExactPrice (S n).toFoldedSqFull hp (x n)) t) fun n => ?_
    have hrun : P.run (levelsRounds g a) ⟨n, ()⟩ = charges (S n).toFoldedSqFull g (x n) := by
      unfold PackFull.run charges
      rw [instCut_levelsRounds_eq, instCut_levelsRounds_eq]
      rfl
    rw [hrun]
    exact opt_cut_sqPrice (S n).toFoldedSqFull hp (hx n) t

theorem blockOpsCompactExact : BlockOpsCompactExact := by
  intro _ _ _ _ D p hp M hc
  let req : M → Fee D := fun a => .ordinary a.val
  refine ⟨Set.range req, Set.countable_range _, ?_⟩
  intro m hbound
  let S n := (m n).val
  have hfits : (wholePackFixed (fun n => (S n).toFoldedSqFull)).Fits M := by
    refine ⟨fun n => (m n).property, fun a => ?_⟩
    obtain ⟨C, hC⟩ := hbound _ (Set.mem_range_self a)
    refine ⟨C, hC.mono fun n hn => (credits_le_whole _ _ n).trans ?_⟩
    have hv : (Fee.ordinary a.val : Fee D).Valid M := fee_valid_ordinary a.property
    change (S n).fee _ ≤ C
    simpa only [ModelFullExact.exactSite, ModelFull.budget, req, hv, ite_true] using hn
  obtain ⟨T, he, ⟨r⟩⟩ := RebuildTheoryFull.rebuild _ hfits
  obtain ⟨t, ⟨tr⟩⟩ := compact_of_relimit (relimitExact r) hp he.ge fun f hf ε hε => by
    filter_upwards [r.fee (fee_valid_mono hf he.ge) ε hε] with n hn
    change 1 * T.fee f ≤ _ at hn
    rw [one_mul] at hn
    exact hn.trans (add_le_add (credits_le_whole _ f n) le_rfl)
  exact ⟨t, ⟨tr⟩⟩

end CompactExact

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsCompactExact -/
