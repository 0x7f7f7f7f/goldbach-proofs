import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaFiniteness/Gauge/Short, using the V2 block operators. -/

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsAccessProof
open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.FsRebuildFixed.FeeProbeFixed
open Conjectures.Bsd.FsRebuildFixed.PlateCab
open Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaAccessExact.SceneVExact
open Conjectures.Bsd.ArenaTopClean.RackRank
open Conjectures.Bsd.ArenaTopClean.RackProbe

set_option maxHeartbeats 400000 in
theorem Conjectures.Bsd.ShaAvArenaGaugeWebShorten : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (hm : S.menu = ⊤) (s : S.menu) {N : ℕ} (b : Conjectures.Bsd.ShaAvArenaV2.NSA.Arr D.S (Conjectures.Bsd.ShaAvArenaV2.NSA.HFin (Conjectures.Bsd.ShaAvArenaV2.NSA.std N))) {δ : ℝ} (hd : 0 ≤ δ) {t : Fin N → Option Conjectures.Bsd.ShaAvImpossibleV1.Stamp} (h : ∀ i v, t i = some v → v.Thin s.val), Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.web S.toCabinetFull s b t ≤ Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.web S.toCabinetFull s b (Conjectures.Bsd.ShaWearFixed.shorten δ ∘ t) ∧ Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len (Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.web S.toCabinetFull s b (Conjectures.Bsd.ShaWearFixed.shorten δ ∘ t)) - Conjectures.Bsd.ShaAvImpossibleV1.AR.Len.len (Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.web S.toCabinetFull s b t) ≤ δ * s.val.toBand.ell)) := by
  classical
  intro D S hm s N b δ hd t h
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  have fullmem (v : Stamp) : v ∈ S.menu := by rw [hm]; trivial
  have sl (v : Stamp) (hv : v.Thin s.val) :
      len (S.suffix s (some v)) = s.val.width - v.width := by
    let u : S.menu := ⟨v, fullmem v⟩
    have hu : u.val.Thin s.val := hv
    rw [suffix_some S s u hu]
    have a := (S.res s u).rank ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr (cabinet_res_surjective S.toCabinetFull
      (s := s) (t := u) hu), top_inf_eq, len_top, len_top, S.slot_vol, S.slot_vol] at a
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans a)
  have sh (v : Option Stamp) (hv : ∀ a, v = some a → a.Thin s.val) :
      S.suffix s v ≤ S.suffix s (shorten δ v) ∧
        len (S.suffix s (shorten δ v)) - len (S.suffix s v) ≤ δ * s.val.toBand.ell := by
    cases v with
    | none => exact ⟨le_rfl, (sub_self _).le.trans (mul_nonneg hd s.val.toBand.ell_pos.le)⟩
    | some a =>
      have ha := hv a rfl
      rw [shorten, sl a ha]
      split
      · let u : S.menu := ⟨a,fullmem _⟩
        let w : S.menu := ⟨{a with t := a.t - δ, t_pos := by linarith},fullmem _⟩
        have k : w.val.Thin u.val := ⟨rfl, sub_le_self _ hd⟩
        refine ⟨suffix_anti S (s := s) (t := u) (v := w) k ha, ?_⟩
        rw [sl w.val (StampFacts.thin_trans k ha)]
        unfold Stamp.width
        simp only [w, ha.1]
        exact le_of_eq (by ring)
      · refine ⟨le_top, ?_⟩
        change len (⊤ : (S.slot s).obj.Cut) - _ ≤ _
        rw [len_top, S.slot_vol, sub_sub_cancel, Stamp.width, ha.1]
        exact mul_le_mul_of_nonneg_right (by linarith) s.val.toBand.ell_pos.le
  have wl (f : Fin N → Option Stamp) : len (S.web s b f) =
      ∑ i : Fin N, len (S.suffix s (f i)) * Op.rank (opBlockExact b i : D.R) := by
    let P := (S.slot s).toBAction
    have eq (i : Fin N) : (P.block b i).map (S.web s b f) =
        (P.block b i).map (S.suffix s (f i)) :=
      (P.block_ortho b).map_iSup_map (fun j => S.suffix s (f j)) i
    have stab (i : Fin N) : (P.block b i).Stable (S.web s b f) := by
      rw [Hom.Stable, eq]
      exact le_iSup (fun j => (P.block b j).map (S.suffix s (f j))) i
    rw [(P.block_ortho b).len_eq_sum (P.sum_block b) stab]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq]
    have hr : Ranked P := fun {_} => (S.full s).rank_vert
    exact (invariant_rank (inv_suffix S.toCabinetFull s (f i)) hr
      (rat_opBlockExact b i) (pure_opBlockExact b i)).1
  constructor
  · unfold CabinetFull.web
    exact iSup_mono fun i => Hom.map_mono _ (sh _ (h i)).1
  · rw [wl, wl, ← Finset.sum_sub_distrib]
    simp only [Function.comp_apply, ← sub_mul]
    apply le_trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (sh _ (h i)).2 (op_rank_nonneg _)))
    rw [← Finset.mul_sum, sum_rank_opBlockExact, mul_one]