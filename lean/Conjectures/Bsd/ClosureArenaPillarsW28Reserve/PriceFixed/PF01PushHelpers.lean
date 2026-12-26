import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section P01FeeNonneg

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Proves nonnegativity of `SquareFull.fee` directly over `ClosureShaAvImpossibleV1`
(adapted from `OAI/NumberTheory/ShaFiniteness/Fee/Nonneg.lean`, Apache-2.0).
Discharges the `fee_nonneg` field of `ShaInitialV2.Fixed.PriceTheoryFull`.
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

private theorem stamp_width_pos (s : Stamp) : 0 < s.width :=
  mul_pos s.t_pos s.toBand.ell_pos

private theorem hom_surj_of_inj_of_vol_eq {C : Stage} [C.Strict] {U V : C.Obj}
    (f : Hom U V) (hinj : Function.Injective f) (hvol : U.vol = V.vol) :
    Function.Surjective f := by
  apply Hom.range_eq_top.mp
  by_contra hne
  have hlt : f.range < ⊤ := lt_top_iff_ne_top.mpr hne
  have hlen : len f.range < len (⊤ : V.Cut) := strictMono_len hlt
  rw [show f.range = f.map ⊤ from rfl, Hom.len_map_of_injective hinj,
    Stage.Obj.len_top, Stage.Obj.len_top, hvol] at hlen
  exact lt_irrefl _ hlen

private theorem finsum_idx_le_of_le {D : Script} (C : CabinetFull D) (s : C.menu)
    (p : FeeProbe D) (w : ℝ) (X : (C.slot s).obj.Cut) :
    (C.shrunk s p w).deg X ≤ ((C.slot s).can w).deg X := by
  change C.W.d ((C.slot s).can w).coat.label X +
      ↑(∑ᶠ v, scriptWt D v *
        (((C.slot s).can w).red v X).idx (C.shrink s p v) (((C.slot s).can w).coat.origin v)) ≤
    C.W.d ((C.slot s).can w).coat.label X +
      ↑(∑ᶠ v, scriptWt D v *
        (((C.slot s).can w).red v X).idx (((C.slot s).can w).base v) (((C.slot s).can w).coat.origin v))
  gcongr
  have hfin : (Function.support fun v : ShaAvImpossibleV1.FinPlace D.K =>
      scriptWt D v *
        (((C.slot s).can w).red v X).idx (C.shrink s p v) (((C.slot s).can w).coat.origin v)).Finite := by
    have h1 := C.shrink_fin s p
    have h2 := ((C.slot s).can w).coat.near
    refine Set.Finite.subset (h1.and h2) ?_
    intro v hv
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
    intro ⟨hsh, hnear⟩
    exact hv.2 (by rw [hsh, show (C.slot s).base v = ((C.slot s).can w).coat.origin v from hnear, Tower.Sub.idx_self])
  have hfin2 : (Function.support fun v : ShaAvImpossibleV1.FinPlace D.K =>
      scriptWt D v *
        (((C.slot s).can w).red v X).idx (((C.slot s).can w).base v) (((C.slot s).can w).coat.origin v)).Finite := by
    refine Set.Finite.subset ((C.slot s).can w).coat.near ?_
    intro v hv
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
    intro hnear
    exact hv.2 (by rw [hnear, Tower.Sub.idx_self])
  refine finsum_le_finsum hfin hfin2 fun v => ?_
  apply mul_le_mul_of_nonneg_left _ (VPlaceWeight_pos v.2).le
  have hadd := (((C.slot s).can w).red v X).idx_add
    (((C.slot s).can w).base v) (C.shrink s p v) (((C.slot s).can w).coat.origin v)
  have hnn : 0 ≤ (((C.slot s).can w).red v X).idx (((C.slot s).can w).base v) (C.shrink s p v) :=
    (((C.slot s).can w).red v X).idx_nonneg (C.shrink_le s p v)
  linarith

theorem deg_le_mass_of_surj {D : Script} (C : CabinetFull D) (s : C.menu) (w : ℝ)
    (h : Function.Surjective (C.ev s w)) (X : (C.slot s).obj.Cut) :
    ((C.slot s).can w).deg X ≤ ↑((C.slot s).can w).mass := by
  have h₁ := Bundle.Fee.rebate (C.ev_integral s w) ⊤ X ∅ 0 (by simp)
  rw [Finset.sum_empty, WithBot.coe_zero, add_zero, add_zero,
    (C.neutral w).top, zero_add] at h₁
  have hmap : (C.ev s w).map ⊤ = (⊤ : (C.slot s).obj.Cut) :=
    Hom.range_eq_top.mpr h
  have h₁' : ((C.slot s).can w).deg X ≤
      (C.V w).deg (⊤ ⊓ (C.ev s w).comap X) + ((C.slot s).can w).deg ⊤ := by
    refine h₁.trans_eq ?_
    refine congrArg ((C.V w).deg (⊤ ⊓ (C.ev s w).comap X) + ((C.slot s).can w).deg ·) ?_
    change (C.ev s w).map ⊤ ⊔ X = (⊤ : (C.slot s).obj.Cut)
    rw [hmap, top_sup_eq]
  have htop : ((C.slot s).can w).deg ⊤ = ↑((C.slot s).can w).mass :=
    Bundle.Good.price (Bundle.good_top ((C.slot s).can w))
  rw [htop] at h₁'
  exact h₁'.trans (add_le_of_nonpos_left ((C.neutral w).le _))

theorem deg_le_ordinary {D : Script} (S : SquareFull D) (s : S.menu) (X : (S.slot s).obj.Cut) :
    ((S.slot s).can s.val.width).deg X ≤ ↑(S.ordinary s) := by
  have hvol : (S.V s.val.width).obj.vol = (S.slot s).obj.vol := by
    rw [S.V_vol, S.slot_vol, max_eq_left (stamp_width_pos s.val).le]
  have hsurj : Function.Surjective (S.ev s s.val.width) :=
    hom_surj_of_inj_of_vol_eq (S.ev s s.val.width) (S.inj s le_rfl) hvol
  exact deg_le_mass_of_surj S.toCabinetFull s s.val.width hsurj X

theorem ordinary_nonneg {D : Script} (S : SquareFull D) (s : S.menu) : 0 ≤ S.ordinary s := by
  have h : ((S.slot s).can s.val.width).deg ⊥ ≤ ↑(S.ordinary s) := deg_le_ordinary S s ⊥
  have hbot : ((S.slot s).can s.val.width).deg ⊥ = (0 : WithBot ℝ) :=
    Bundle.deg_bot ((S.slot s).can s.val.width)
  have h0 : (0 : WithBot ℝ) ≤ ↑(S.ordinary s) := hbot ▸ h
  exact_mod_cast h0

theorem extra_nonneg {D : Script} (S : SquareFull D) (s : S.menu) (p : FeeProbe D) :
    0 ≤ S.extra s p := by
  rw [CabinetFull.extra, sub_nonneg]
  have hle := (finsum_idx_le_of_le S.toCabinetFull s p s.val.width (S.probe s p)).trans
    (deg_le_ordinary S s (S.probe s p))
  unfold Bundle.price
  cases hdeg : (S.shrunk s p s.val.width).deg (S.probe s p) with
  | bot => exact ordinary_nonneg S s
  | coe r =>
    rw [hdeg] at hle
    exact WithBot.coe_le_coe.mp hle

theorem square_fee_nonneg {D : Script} (S : SquareFull D) (b : Fee D) : 0 ≤ S.fee b := by
  unfold CabinetFull.fee
  split_ifs with h
  · cases b.probe with
    | none => exact ordinary_nonneg S ⟨b.slot, h.mem⟩
    | some p => exact extra_nonneg S ⟨b.slot, h.mem⟩ p
  · exact le_rfl

end Conjectures.Bsd.PriceFixed

end
end P01FeeNonneg

section P02PushHelpers

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Core `Push`, `Grade`, `Embed`, `RIso`, `gateAct`, `IsBasisLattice`, and cut
helpers over `ClosureShaAvImpossibleV1` at universe `1` (`FlagTheory.{1}`),
adapted from `OAI/NumberTheory/ShaFiniteness/Flags/{Basis,Push,Action}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter Set MeasureTheory
open scoped unitInterval ENNReal Topology

/-! ## `Cut` & `assemble` basic helpers -/

lemma cut_assemble' {X : Type*} [Flags X] {f : ℝ → Obj X} (h : IsFil f) :
    cut (assemble X f) = f := by
  classical
  have h1 : assemble X f = (exists_cut f h).choose := by
    rw [assemble, dite_eq_left h]
  rw [h1]
  exact (exists_cut f h).choose_spec

lemma cut_ext' {X : Type*} [Flags X] {x y : X} (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

lemma antitone_cut' {X : Type*} [Flags X] (x : X) : Antitone (cut x) :=
  (isFil_cut x).anti

lemma cut_mono' {X : Type*} [Flags X] {x y : X} (h : x ≤ y) (t : ℝ) : cut x t ≤ cut y t :=
  le_iff_cut.mp h t

lemma anchor_le_iff' {X : Type*} [Flags X] {a : ℝ} {x : X} :
    anchor a ≤ x ↔ cut x a = ⊤ := by
  constructor
  · intro h
    refine top_unique ?_
    have k := cut_mono' h a
    rw [anchor, cut_shift, cut_zero, sub_self, ite_eq_left le_rfl] at k
    exact k
  · intro h
    refine le_iff_cut.mpr fun t => ?_
    rw [anchor, cut_shift, cut_zero]
    split_ifs with ht
    · exact (h ▸ antitone_cut' x (sub_nonpos.mp ht) : (⊤ : Obj X) ≤ cut x t)
    · exact bot_le

lemma le_anchor_iff' {X : Type*} [Flags X] {b : ℝ} {x : X} :
    x ≤ anchor b ↔ ∀ t, b < t → cut x t = ⊥ := by
  constructor
  · intro h t ht
    have k := cut_mono' h t
    rw [anchor, cut_shift, cut_zero, ite_eq_right (not_le.mpr (sub_pos.mpr ht))] at k
    exact le_bot_iff.mp k
  · intro h
    refine le_iff_cut.mpr fun t => ?_
    rw [anchor, cut_shift, cut_zero]
    split_ifs with ht
    · exact le_top
    · rw [h t (lt_of_not_ge (fun hb => ht (sub_nonpos.mpr hb)))]

lemma cut_anchor' {X : Type*} [Flags X] (a t : ℝ) :
    cut (anchor a : X) t = if t ≤ a then ⊤ else ⊥ := by
  rw [anchor, cut_shift, cut_zero]
  simp only [sub_nonpos]

lemma cut_ind_of_mem' {X : Type*} [Flags X] (U : Obj X) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    cut (ind U : X) t = U := by
  rw [cut_ind, ite_eq_right (not_le.mpr h0), ite_eq_left h1]

lemma inCap_ind' {X : Type*} [Flags X] (U : Obj X) : InCap 0 1 (ind U : X) := by
  refine ⟨anchor_le_iff'.mpr ?_, le_anchor_iff'.mpr ?_⟩
  · rw [cut_ind, ite_eq_left le_rfl]
  · intro t ht
    rw [cut_ind, ite_eq_right (not_le.mpr (lt_trans zero_lt_one ht)), ite_eq_right (not_le.mpr ht)]

lemma InCap.cut_top' {X : Type*} [Flags X] {a b : ℝ} {x : X} (h : InCap a b x) {t : ℝ} (ht : t ≤ a) :
    cut x t = ⊤ :=
  anchor_le_iff'.mp ((anchor_mono ht).trans h.1)

lemma InCap.cut_bot' {X : Type*} [Flags X] {a b : ℝ} {x : X} (h : InCap a b x) {t : ℝ} (ht : b < t) :
    cut x t = ⊥ :=
  le_anchor_iff'.mp h.2 t ht

lemma rate_F' [FlagTheory.{1}] (L : Type 1) [RankLat L] : rate (F L) = total L :=
  (CutTheory.total_obj (X := F L)).symm

lemma area_bt' [FlagTheory.{1}] {X : Type 1} [Flags X] (x y : X) :
    area x y = dist x y ^ 2 :=
  (LawTheory.area_eq_iff (bt_tight x)).mpr (bt_tight y)

lemma cut_inf' [FlagTheory.{1}] {X : Type 1} [Flags X] (x y : X) (t : ℝ) :
    cut (x ⊓ y) t = cut x t ⊓ cut y t :=
  CutTheory.cut_inf x y t

lemma cut_sup' [FlagTheory.{1}] {X : Type 1} [Flags X] (x y : X) (t : ℝ) :
    cut (x ⊔ y) t = cut x t ⊔ cut y t :=
  CutTheory.cut_sup x y t

lemma len_ind' [FlagTheory.{1}] {X : Type 1} [Flags X] (U : Obj X) :
    len (ind U : X) = len U :=
  CutTheory.len_ind U

lemma pair_ind' [FlagTheory.{1}] {X : Type 1} [Flags X] (U V : Obj X) :
    pair (ind U : X) (ind V : X) = len (U ⊓ V) :=
  CutTheory.pair_ind U V

lemma tail_displ' [FlagTheory.{1}] {X : Type 1} [Flags X] (x : X) (t : ℝ) :
    (displ 0 x).real (Ici t) = len (cut x t) :=
  CutTheory.tail_displ x t

lemma integral_gap_cut' [FlagTheory.{1}] {X : Type 1} [Flags X] (x y : X) :
    (∫ t, gap (cut x t) (cut y t)) = gap x y :=
  CutTheory.integral_gap_cut x y

lemma integrable_gap_cut' [FlagTheory.{1}] {X : Type 1} [Flags X] (x y : X) :
    Integrable (fun t => gap (cut x t) (cut y t)) :=
  CutTheory.integrable_gap_cut x y

lemma integrable_dist_cut' [FlagTheory.{1}] {X : Type 1} [Flags X] (x y : X) :
    Integrable (fun t => dist (cut x t) (cut y t)) :=
  CutTheory.integrable_dist_cut x y

lemma integral_dist_cut' [FlagTheory.{1}] {X : Type 1} [Flags X] (x y : X) :
    (∫ t, dist (cut x t) (cut y t)) = d1 x y :=
  CutTheory.integral_dist_cut x y

/-! ## `IsBasisLattice` -/

structure IsBasisLattice {L : Type*} [RankLat L] (D : Set L) : Prop where
  supClosed : ∀ ⦃a b : L⦄, a ∈ D → b ∈ D → a ⊔ b ∈ D
  infClosed : ∀ ⦃a b : L⦄, a ∈ D → b ∈ D → a ⊓ b ∈ D
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D

lemma isBasisLattice_univ {L : Type*} [RankLat L] : IsBasisLattice (univ : Set L) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, trivial, trivial⟩

lemma IsBasisLattice.sup_mem {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLattice D)
    ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊔ b ∈ D := h.supClosed ha hb

lemma IsBasisLattice.inf_mem {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLattice D)
    ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊓ b ∈ D := h.infClosed ha hb

lemma IsBasisLattice.isSublattice {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLattice D) :
    IsSublattice D := ⟨fun _ ha _ hb => h.supClosed ha hb, fun _ ha _ hb => h.infClosed ha hb⟩

private lemma tendsto_finset_sup' {ι L : Type*} [RankLat L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  have : (⨆ s : Finset ι, s.sup f) = ⨆ i, f i :=
    le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
      (iSup_le fun i => le_iSup_of_le {i} (by simp))
  rw [← this]
  exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)

private lemma tendsto_finset_inf' {ι L : Type*} [RankLat L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) := by
  have : (⨅ s : Finset ι, s.inf f) = ⨅ i, f i :=
    le_antisymm (le_iInf fun i => iInf_le_of_le {i} (by simp))
      (le_iInf fun _ => Finset.le_inf fun i _ => iInf_le _ i)
  rw [← this]
  exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)

def ofClosed' {L : Type*} [RankLat L] (s : Set L) (bot : ⊥ ∈ s) (top : ⊤ ∈ s)
    (sup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (inf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s) (cl : IsClosed s) :
    CompleteSublattice L where
  carrier := s
  supClosed' _ hx _ hy := sup hx hy
  infClosed' _ hx _ hy := inf hx hy
  sSupClosed' t h := by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finset_sup' _) (.of_forall fun _ =>
      Finset.sup_mem s bot (fun _ hx _ hy => sup hx hy) _ _ fun i _ => h i.property)
  sInfClosed' t h := by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finset_inf' _) (.of_forall fun _ =>
      Finset.inf_mem s top (fun _ hx _ hy => inf hx hy) _ _ fun i _ => h i.property)

def IsBasisLattice.complete {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLattice D) :
    CompleteSublattice L :=
  ofClosed' (closure D)
    (subset_closure h.bot_mem)
    (subset_closure h.top_mem)
    (fun _ _ ha hb => map_mem_closure₂ continuous_sup ha hb (fun _ a _ b => h.supClosed a b))
    (fun _ _ ha hb => map_mem_closure₂ continuous_inf ha hb (fun _ a _ b => h.infClosed a b))
    isClosed_closure

lemma IsBasisLattice.subset_complete {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLattice D) :
    D ⊆ h.complete := subset_closure



/-! ## `Push`, `Grade`, `Embed`, `RIso` (at `Type 1`) -/

section PushSec
variable {L M : Type 1} [RankLat L] [RankLat M]
variable {X Y : Type 1} [Flags X] [Flags Y]
variable {c : ℝ}

lemma push_mono_of {f : L → M} (p : Push c f) : Monotone f := by
  intro U V h
  have k := p.gap_le U V
  rw [gap_of_le h, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

lemma push_dist_le {f : L → M} (p : Push c f) (U V : L) : dist (f U) (f V) ≤ c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (p.gap_le ..) (p.gap_le ..)

lemma push_len_le {f : L → M} (p : Push c f) (U : L) : len (f U) ≤ c * len U := by
  simpa [p.bot, dist_bot] using push_dist_le p U ⊥

lemma push_continuous {f : L → M} (p : Push c f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, p.nonneg⟩) (push_dist_le p)).continuous

lemma push_abs_tail_le {f : L → M} (p : Push c f) (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top, dist_top] using push_dist_le p (u t) ⊤
  · simpa [abs_of_nonneg (len_nonneg _)] using push_len_le p (u t)

lemma push_isFil {f : L → M} (p : Push c f) {u : ℝ → L} (h : IsFil u) :
    IsFil fun t => f (u t) := by
  have a : Antitone (fun t => f (u t)) := (push_mono_of p).comp_antitone h.anti
  refine ⟨a, fun t => (push_continuous p).continuousAt.comp_continuousWithinAt (h.left t), ?_⟩
  apply (h.tail.abs.const_mul c).mono'
  · exact ((measurable_const.add measurable_id'.norm).mul
      ((len_mono.comp_antitone a).measurable.sub
        (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (push_abs_tail_le p ..) (abs_nonneg _)

variable [FlagTheory.{1}]

lemma push_cut {f : Obj X → Obj Y} (p : Push c f) (x : X) (t : ℝ) :
    cut (push f x : Y) t = f (cut x t) :=
  congrFun (cut_assemble' (push_isFil p (isFil_cut x))) t

lemma push_zero' {f : Obj X → Obj Y} (p : Push c f) :
    push f (0 : X) = (0 : Y) := by
  refine cut_ext' fun t => ?_
  rw [push_cut p, cut_zero, cut_zero]
  split
  · exact p.top
  · exact p.bot

lemma push_shift' {f : Obj X → Obj Y} (p : Push c f) (x : X) (s : ℝ) :
    push f (shift x s) = shift (push f x : Y) s := by
  refine cut_ext' fun t => ?_
  rw [cut_shift, push_cut p, push_cut p, cut_shift]

lemma push_ind' {f : Obj X → Obj Y} (p : Push c f) (U : Obj X) :
    push f (ind U : X) = (ind (f U) : Y) := by
  refine cut_ext' fun t => ?_
  rw [push_cut p, cut_ind, cut_ind, apply_ite f, apply_ite f, p.top, p.bot]

lemma push_dil' {f : Obj X → Obj Y} (p : Push c f) (s : ℝ) (x : X) :
    push f (dil s x) = dil s (push f x : Y) := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h, dil_nonpos h, push_zero' p]
  · refine cut_ext' fun t => ?_
    rw [cut_dil h, push_cut p, push_cut p, cut_dil h]

lemma push_gap_le {f : Obj X → Obj Y} (p : Push c f) (x y : X) :
    gap (push f x : Y) (push f y) ≤ c * gap x y := by
  rw [← integral_gap_cut', ← integral_gap_cut' x, ← integral_const_mul]
  refine integral_mono (integrable_gap_cut' ..) ((integrable_gap_cut' ..).const_mul _) fun t => ?_
  rw [push_cut p, push_cut p]
  exact p.gap_le ..

lemma push_call_le {f : Obj X → Obj Y} (p : Push c f) (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s ≤ c * call x y s := by
  rw [call, ← push_shift' p]
  exact push_gap_le p ..

lemma push_dist_sq_le {f : Obj X → Obj Y} (p : Push c f) (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [← area_bt', ← area_bt', area, area, mul_left_comm c, ← integral_const_mul c]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (LawTheory.integrableOn_call ..) (LawTheory.integrableOn_call ..)
  · exact (Integrable.add (LawTheory.integrableOn_call ..) (LawTheory.integrableOn_call ..)).const_mul _
  · intro t
    dsimp only
    rw [mul_add]
    exact add_le_add (push_call_le p ..) (push_call_le p ..)

lemma grade_bot {f : L → M} (p : Grade c f) : f ⊥ = ⊥ :=
  len_eq_zero.mp (by rw [p.len_eq, len_bot, mul_zero])

lemma grade_toPush {f : L → M} (p : Grade c f) : Push c f where
  nonneg := p.nonneg
  bot := grade_bot p
  top := p.top
  gap_le U V := by
    rw [gap, gap, mul_sub, ← p.len_eq, ← p.len_eq]
    exact sub_le_sub le_rfl (len_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))

lemma grade_len_push {f : Obj X → Obj Y} (p : Grade c f) (x : X) :
    len (push f x : Y) = c * len x := by
  have hm : displ 0 (push f x : Y) = ENNReal.ofReal c • displ 0 x := by
    refine Measure.ext_of_Ici _ _ fun t => ?_
    have hl : displ 0 (push f x : Y) (Set.Ici t) = ENNReal.ofReal (len (cut (push f x : Y) t)) := by
      rw [← tail_displ', ofReal_measureReal]
    have hr : displ 0 x (Set.Ici t) = ENNReal.ofReal (len (cut x t)) := by
      rw [← tail_displ', ofReal_measureReal]
    rw [hl, Measure.smul_apply, hr, push_cut (grade_toPush p), p.len_eq,
      ENNReal.ofReal_mul p.nonneg, smul_eq_mul]
  have h := (DisplAPI.laws Y).displ_mean (0 : Y) (push f x : Y)
  rw [hm, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal p.nonneg, (DisplAPI.laws X).displ_mean (0 : X) x,
    len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

lemma embed_toPush {f : L → M} (p : Embed c f) : Push c f := grade_toPush p.toGrade

lemma embed_gap_eq {f : L → M} (p : Embed c f) (U V : L) : gap (f U) (f V) = c * gap U V := by
  rw [gap, gap, ← p.inf, p.len_eq, p.len_eq, mul_sub]

lemma embed_gap_push {f : Obj X → Obj Y} (p : Embed c f) (x y : X) :
    gap (push f x : Y) (push f y) = c * gap x y := by
  rw [← integral_gap_cut', ← integral_gap_cut' x, ← integral_const_mul]
  simp_rw [push_cut (embed_toPush p), embed_gap_eq p]

lemma embed_call_push {f : Obj X → Obj Y} (p : Embed c f) (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s = c * call x y s := by
  rw [call, ← push_shift' (embed_toPush p), embed_gap_push p, call]

lemma embed_dist_push_sq {f : Obj X → Obj Y} (p : Embed c f) (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 := by
  rw [← area_bt', ← area_bt', area, area, mul_left_comm c, ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [embed_call_push p, embed_call_push p, mul_add]

lemma embed_size_push_sq {f : Obj X → Obj Y} (p : Embed c f) (x : X) :
    size (push f x : Y) ^ 2 = c * size x ^ 2 := by
  simpa only [size, push_zero' (embed_toPush p)] using embed_dist_push_sq p x 0

lemma embed_pair_push {f : Obj X → Obj Y} (p : Embed c f) (x y : X) :
    pair (push f x : Y) (push f y) = c * pair x y := by
  rw [pair, pair, embed_dist_push_sq p, embed_size_push_sq p, embed_size_push_sq p,
    ← mul_div_assoc, mul_sub, mul_add]

lemma riso_embed (e : RIso L M) : Embed 1 e where
  nonneg := zero_le_one
  top := e.toOrderIso.map_top
  mono := e.toOrderIso.monotone
  len_eq x := (e.len_eq x).trans (one_mul _).symm
  inf := e.toOrderIso.map_inf

lemma riso_toPush (e : RIso L M) : Push 1 e := embed_toPush (riso_embed e)

lemma riso_isometry_push (e : RIso (Obj X) (Obj Y)) :
    Isometry (push e : X → Y) :=
  Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <| by
    rw [embed_dist_push_sq (riso_embed e), one_mul]

lemma gateAct_cut' (ρ : GateAction (Obj X)) (g : Gate) (x : X) (t : ℝ) :
    cut (gateAct ρ g x) t = ρ g (cut x t) :=
  push_cut (riso_toPush (ρ g)) x t

lemma gateAct_zero' (ρ : GateAction (Obj X)) (g : Gate) :
    gateAct ρ g 0 = 0 :=
  push_zero' (riso_toPush (ρ g))

lemma gateAct_shift' (ρ : GateAction (Obj X)) (g : Gate) (x : X) (s : ℝ) :
    gateAct ρ g (shift x s) = shift (gateAct ρ g x) s :=
  push_shift' (riso_toPush (ρ g)) x s

lemma gateAct_dil' (ρ : GateAction (Obj X)) (g : Gate) (s : ℝ) (x : X) :
    gateAct ρ g (dil s x) = dil s (gateAct ρ g x) :=
  push_dil' (riso_toPush (ρ g)) s x

lemma gateAct_one' (ρ : GateAction (Obj X)) (x : X) : gateAct ρ 1 x = x := by
  apply cut_ext'; intro t
  rw [gateAct_cut', map_one]; rfl

lemma gateAct_mul' (ρ : GateAction (Obj X)) (g h : Gate) (x : X) :
    gateAct ρ (g * h) x = gateAct ρ g (gateAct ρ h x) := by
  apply cut_ext'; intro t
  simp only [gateAct_cut', map_mul]; rfl

lemma gateAct_isometry' (ρ : GateAction (Obj X)) (g : Gate) :
    Isometry (gateAct ρ g) :=
  riso_isometry_push (ρ g)

lemma gateAct_pair' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    pair (gateAct ρ g x) (gateAct ρ g y) = pair x y := by
  have hd : dist (gateAct ρ g x) (gateAct ρ g y) = dist x y :=
    (gateAct_isometry' ρ g).dist_eq x y
  have hs1 : size (gateAct ρ g x) = size x := by
    rw [size, ← gateAct_zero' ρ g, (gateAct_isometry' ρ g).dist_eq, size]
  have hs2 : size (gateAct ρ g y) = size y := by
    rw [size, ← gateAct_zero' ρ g, (gateAct_isometry' ρ g).dist_eq, size]
  simp only [pair, hd, hs1, hs2]

lemma gateAct_cadd' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    gateAct ρ g (cadd x y) = cadd (gateAct ρ g x) (gateAct ρ g y) := by
  have hc : ∀ t : I, gateAct ρ g (chord x y t) = chord (gateAct ρ g x) (gateAct ρ g y) t := by
    intro t
    apply eq_chord
    · rw [(gateAct_isometry' ρ g).dist_eq, dist_chord_left, (gateAct_isometry' ρ g).dist_eq]
    · rw [(gateAct_isometry' ρ g).dist_eq, dist_chord_right, (gateAct_isometry' ρ g).dist_eq]
  rw [cadd, cadd, gateAct_dil', halfChord, halfChord, hc]

lemma push_gateAct' {f : Obj X → Obj Y} (p : Push c f)
    {ρ : GateAction (Obj X)} {τ : GateAction (Obj Y)} {g : Gate}
    (hc : ∀ U, f (ρ g U) = τ g (f U)) (x : X) :
    push f (gateAct ρ g x) = gateAct τ g (push f x) := by
  refine cut_ext' fun t => ?_
  rw [push_cut p, gateAct_cut', gateAct_cut', push_cut p, hc]

end PushSec

end Conjectures.Bsd.PriceFixed

end
end P02PushHelpers

section P03MeterChamber

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Proves `Meter.pair_eval_disjoint` over `ClosureShaAvImpossibleV1` at universe `1`
(adapted from `OAI/NumberTheory/ShaFiniteness/Flags/{Dial,Chamber}.lean`, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## `varianceBits`, `ones`, and `Based` disjoint commutation -/

private lemma based_agree_iff {I : Set ℕ} {g : Equiv.Perm TapeBits} (h : Based g I)
    (x y : TapeBits) : Agree I x y ↔ Agree I (g x) (g y) :=
  ⟨fun e => h.agree e, fun k => by simpa using h.symm.agree k⟩

private lemma based_commute_disjoint {I J : Set ℕ} {g h : Gate}
    (hg : Based g I) (hh : Based h J) (d : Disjoint I J) : g * h = h * g := by
  refine Gate.ext fun w => funext fun i => ?_
  rw [Gate.mul_apply, Gate.mul_apply]
  by_cases hi : i ∈ I
  · have hj : i ∉ J := disjoint_left.mp d hi
    rw [hh.out _ hj]
    exact (hg.agree (fun j hj' => (hh.out w (disjoint_left.mp d hj')).symm) i hi).symm
  · by_cases hj : i ∈ J
    · rw [hg.out _ hi]
      exact hh.agree (fun j hj' => (hg.out w (disjoint_right.mp d hj')).symm) i hj
    · rw [hg.out _ hi, hh.out _ hj, hh.out _ hj, hg.out _ hi]

private lemma varianceBits_eq' {S : Finset ℕ} {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

private lemma varianceBits_smul' (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq' Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

/-! ## Meter dial & disjoint chamber pairing -/

section MeterSec
variable {X : Type 1} [Flags X] [FlagTheory.{1}] (m : Meter X)

private lemma size_dial_sq' (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

private lemma pair_dial' {S : Finset ℕ} {a b : Vec} (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, size_dial_sq' m, size_dial_sq' m, m.dial_dist_sq,
    varianceBits_eq' ha, varianceBits_eq' hb,
    varianceBits_eq' (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma pair_dial_add' (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [pair_dial' m (Finsupp.support_add.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

private lemma pair_dial_smul' (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [pair_dial' m (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    pair_dial' m Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

private lemma dial_add' (a b : Vec) : m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [AR.pair_comm, pair_dial_add' m, pair_self, AR.pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [AR.pair_comm, pair_dial_add' m, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a + b)), pair_dial_add' m, left, right]
  exact le_of_eq (by ring)

private lemma dial_smul' {s : ℝ} (hs : 0 ≤ s) (a : Vec) : m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, pair_dial_smul' m, pair_self, size_dil hs,
    mul_pow, size_dial_sq' m, size_dial_sq' m, varianceBits_smul']
  ring

private lemma pair_dial_of_disjoint' {a b : Vec} (h : Disjoint a.support b.support) :
    pair (m.dial a) (m.dial b) = 0 := by
  rw [pair_dial' m Finset.subset_union_left Finset.subset_union_right]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases hi : i ∈ a.support
  · exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi))
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hi) _

private lemma act_dial_single' {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht | ht
  · have e (k : ℕ) : Finsupp.single k t = t • ones {k} := by simp [ones, Finsupp.smul_single]
    rw [e, e, dial_smul' m ht, dial_smul' m ht, Meter.act, gateAct_dil',
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k : ℕ) : Finsupp.single k t = (-t) • -ones {k} := by simp [ones, Finsupp.smul_single]
    rw [e, e, dial_smul' m (neg_nonneg.mpr ht), dial_smul' m (neg_nonneg.mpr ht),
      Meter.act, gateAct_dil', m.neg {i} {j} g (by simpa using neg)]

private lemma act_dial_disjoint' {I : Set ℕ} {g : Gate} (hg : Based g I) (a : Vec)
    (d : Disjoint I (a.support : Set ℕ)) : m.act g (m.dial a) = m.dial a := by
  classical
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      m.act g (m.dial (∑ i ∈ S, Finsupp.single i (a i))) =
        m.dial (∑ i ∈ S, Finsupp.single i (a i)) := by
    induction S using Finset.induction_on with
    | empty => simp [m.dial_zero, Meter.act, gateAct_zero']
    | @insert i S hi ih =>
      obtain ⟨hi', hs'⟩ := Finset.insert_subset_iff.mp hs
      have hsingle : m.act g (m.dial (Finsupp.single i (a i))) = m.dial (Finsupp.single i (a i)) := by
        have sub : I ⊆ {i}ᶜ := fun j hj h => disjoint_left.mp d hj (mem_singleton_iff.mp h ▸ hi')
        have out := hg.mono sub
        apply act_dial_single' m
        · intro x y
          exact forall₂_congr fun k hk => by
            rw [out.out _ (not_not.mpr hk), out.out _ (not_not.mpr hk)]
        · exact based_agree_iff out
      rw [Finset.sum_insert hi, dial_add' m, Meter.act, gateAct_cadd']
      change cadd (m.act g (m.dial (Finsupp.single i (a i))))
        (m.act g (m.dial (∑ j ∈ S, Finsupp.single j (a j)))) = _
      rw [hsingle, ih hs']
  have hfin := aux a.support Finset.Subset.rfl
  rwa [show (∑ i ∈ a.support, Finsupp.single i (a i)) = a from Finsupp.sum_single a] at hfin

private lemma act_eval_disjoint' {I J : Set ℕ} {g : Gate} {z : Chamber}
    (hg : Based g I) (hz : z.On J) (d : Disjoint I J) :
    m.act g (m.eval z) = m.eval z := by
  have h := act_dial_disjoint' m hg z.vec (d.mono_right hz.support)
  rw [Meter.eval, Meter.act, ← gateAct_mul', based_commute_disjoint hg hz.gate d, gateAct_mul']
  exact congrArg _ h

theorem pair_eval_disjoint' {I J : Set ℕ} {x y : Chamber}
    (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    pair (m.eval x) (m.eval y) = 0 := by
  have hl : m.act (x.gate * y.gate) (m.dial x.vec) = m.eval x := by
    rw [Meter.act, gateAct_mul', Meter.eval]
    exact congrArg _ (act_dial_disjoint' m hy.gate x.vec (d.symm.mono_right hx.support))
  have hr : m.act (x.gate * y.gate) (m.dial y.vec) = m.eval y := by
    rw [Meter.act, gateAct_mul']
    exact act_eval_disjoint' m hx.gate hy d
  rw [← hl, ← hr, Meter.act, gateAct_pair']
  exact pair_dial_of_disjoint' m (Finset.disjoint_coe.mp (d.mono hx.support hy.support))

end MeterSec

end Conjectures.Bsd.PriceFixed

end
end P03MeterChamber

section P04aMaxFlat

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Minimal `ConeFlat` / `MaxFlat` / `exists_maxFlat_pair` and `Fold` midpoint
helpers over `ClosureShaAvImpossibleV1` (adapted from
`OAI/NumberTheory/HeckeWeil/AR/{Flat,Fold}.lean`, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set
open scoped unitInterval

/-! ## `ConeFlat`, `MaxFlat`, and `exists_maxFlat_pair` -/

section FlatSec
variable {X : Type*} [Cone X] {S : Set X} {x y z : X}

private def coneJoin (S : Set X) (z : X) : Set X :=
  {p | ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ p = cadd x (dil t z)}

private lemma rotates_swap (h : Rotates x y z) : Rotates y x z := by
  change pair (cadd y x) z = pair y z + pair x z
  rw [cadd_comm, show pair (cadd x y) z = pair x z + pair y z from h, add_comm]

private lemma rotates_assoc (h : Rotates x y z) :
    cadd (cadd x y) z = cadd x (cadd y z) := by
  symm
  apply eq_cadd
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, show pair (cadd x y) z = pair x z + pair y z from h]
  have p := pair_cadd x (cadd y z) y
  have q := pair_cadd x (cadd y z) z
  rw [pair_cadd_left, AR.pair_comm (cadd x _) y] at p
  rw [pair_cadd_right, AR.pair_comm (cadd x _) z] at q
  have e := pair_cadd x y (cadd x (cadd y z))
  rw [AR.pair_comm x, pair_cadd_left] at e
  linarith

private lemma rotates_cycle (h : Rotates x y z) : Rotates y z x := by
  have e := congrArg (fun p => size p ^ 2) (rotates_assoc h)
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, size_sq_cadd,
    show pair (cadd x y) z = pair x z + pair y z from h] at e
  change pair (cadd y z) x = pair y x + pair z x
  rw [AR.pair_comm _ x, AR.pair_comm y x, AR.pair_comm z x]
  linarith

private lemma rotates_dil_right (h : Rotates x y z) (t : ℝ) : Rotates x y (dil t z) := by
  rcases le_total t 0 with ht | ht
  · change pair (cadd x y) (dil t z) = pair x (dil t z) + pair y (dil t z)
    rw [dil_nonpos ht, pair_zero_right, pair_zero_right, pair_zero_right, add_zero]
  change pair (cadd x y) (dil t z) = pair x (dil t z) + pair y (dil t z)
  rw [pair_dil_right ht, pair_dil_right ht, pair_dil_right ht,
    show pair (cadd x y) z = pair x z + pair y z from h, mul_add]

private lemma rotates_self (x z : X) : Rotates x x z := by
  change pair (cadd x x) z = pair x z + pair x z
  rw [cadd_self, pair_dil_left (by norm_num)]; ring

private lemma rotates_dil (x z : X) (s t : ℝ) : Rotates (dil s x) (dil t x) z :=
  rotates_cycle (rotates_dil_right (rotates_cycle (rotates_dil_right (rotates_cycle (rotates_self x z)) s)) t)

private lemma move_cadd (h : Rotates x y z) : cadd (cadd x z) y = cadd (cadd x y) z := by
  rw [rotates_assoc h, rotates_assoc (rotates_cycle (rotates_swap h)), cadd_comm z y]

private lemma add_shear (h : Rotates x y z) (t : ℝ) : Rotates (cadd x (dil t z)) y z := by
  have r (w : X) : Rotates w (dil t z) z :=
    rotates_cycle (rotates_dil_right (rotates_cycle (rotates_self z w)) t)
  change pair (cadd (cadd x (dil t z)) y) z = pair (cadd x (dil t z)) z + pair y z
  rw [move_cadd (rotates_dil_right h t),
    show pair (cadd (cadd x y) (dil t z)) z = pair (cadd x y) z + pair (dil t z) z from r _,
    show pair (cadd x (dil t z)) z = pair x z + pair (dil t z) z from r _,
    show pair (cadd x y) z = pair x z + pair y z from h]; ring

private lemma pair_shear (h : Rotates x y z) (s t : ℝ) :
    pair (cadd x (dil s z)) (cadd y (dil t z)) =
      pair x y + pair (dil s z) y + pair x (dil t z) + pair (dil s z) (dil t z) := by
  rw [AR.pair_comm,
    show pair (cadd y (dil t z)) (cadd x (dil s z)) = pair y (cadd x (dil s z)) + pair (dil t z) (cadd x (dil s z))
      from rotates_cycle (rotates_dil_right (add_shear h s) t),
    AR.pair_comm y, AR.pair_comm (dil t z),
    show pair (cadd x (dil s z)) y = pair x y + pair (dil s z) y
      from rotates_cycle (rotates_swap (rotates_dil_right h s)),
    show pair (cadd x (dil s z)) (dil t z) = pair x (dil t z) + pair (dil s z) (dil t z)
      from rotates_cycle (rotates_cycle (rotates_dil z x s t))]
  ring

private lemma sum_shear (h : Rotates x y z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cadd (cadd x (dil s z)) (cadd y (dil t z)) = cadd (cadd x y) (dil (s + t) z) := by
  rw [← rotates_assoc (rotates_dil_right (add_shear h s) t), move_cadd (rotates_dil_right h s),
    dil_add hs ht, rotates_assoc (rotates_cycle (rotates_cycle (rotates_dil z (cadd x y) s t)))]

private lemma subset_coneJoin (S : Set X) (z : X) : S ⊆ coneJoin S z :=
  fun x hx => ⟨x, hx, 0, le_rfl, by rw [dil_nonpos le_rfl, cadd_comm, zero_cadd]⟩

private lemma mem_coneJoin (h : (0 : X) ∈ S) (z : X) : z ∈ coneJoin S z :=
  ⟨0, h, 1, zero_le_one, by rw [dil_one, zero_cadd]⟩

private lemma coneFlat_extend (h : ConeFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) :
    ConeFlat (coneJoin S z) where
  zero_mem := subset_coneJoin _ _ h.zero_mem
  dil_mem := by
    rintro _ ⟨x, hx, s, hs, rfl⟩ t
    rcases le_total t 0 with ht | ht
    · rw [dil_nonpos ht]; exact subset_coneJoin _ _ h.zero_mem
    exact ⟨_, h.dil_mem hx t, t * s, mul_nonneg ht hs, by rw [dil_cadd, dil_dil ht hs]⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, s + t, add_nonneg hs ht, sum_shear (hz x hx y hy) hs ht⟩
  linear := by
    rintro _ _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩ ⟨w, hw, u, hu, rfl⟩
    rw [sum_shear (hz x hx y hy) hs ht,
      pair_shear (hz _ (h.cadd_mem hx hy) w hw),
      pair_shear (hz _ hx w hw), pair_shear (hz _ hy w hw),
      h.linear hx hy hw, rotates_dil_right (hz x hx y hy) u]
    simp only [pair_dil_left (add_nonneg hs ht), pair_dil_left hs, pair_dil_left ht]
    ring

private lemma coneFlat_exists_max (h : ConeFlat S) : ∃ T, S ⊆ T ∧ MaxFlat T := by
  refine zorn_subset_nonempty {S : Set X | ConeFlat S} ?_ S h
  intro c hc hdir hne
  change ∀ ⦃S⦄, S ∈ c → ConeFlat S at hc
  refine ⟨⋃₀ c, ?_, fun S hS => subset_sUnion_of_mem hS⟩
  constructor
  · obtain ⟨T, hT⟩ := hne; exact ⟨T, hT, (hc hT).zero_mem⟩
  · rintro x ⟨T, hT, hx⟩ t; exact ⟨T, hT, (hc hT).dil_mem hx t⟩
  · rintro x y ⟨T, hT, hx⟩ ⟨U, hU, hy⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    exact ⟨V, hV, (hc hV).cadd_mem (i hx) (j hy)⟩
  · rintro x y z ⟨T, hT, hx⟩ ⟨U, hU, hy⟩ ⟨W, hW, hz⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    obtain ⟨_, h', k, l⟩ := hdir.directedOn V hV W hW
    exact (hc h').linear (k (i hx)) (k (j hy)) (l hz)

lemma maxFlat_mem (h : MaxFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) : z ∈ S :=
  h.2 (coneFlat_extend h.1 hz) (subset_coneJoin ..) (mem_coneJoin h.1.zero_mem z)

lemma maxFlat_closed (h : MaxFlat S) : IsClosed S := by
  apply isClosed_of_closure_subset
  intro z hz
  refine maxFlat_mem h fun x hx y hy => ?_
  exact isClosed_eq (continuous_const.pair continuous_id)
    ((continuous_const.pair continuous_id).add (continuous_const.pair continuous_id))
    |>.closure_subset_iff.mpr (fun z' hz' => h.1.linear hx hy hz') hz

lemma exists_maxFlat_pair' (x y : X) : ∃ S : Set X, MaxFlat S ∧ x ∈ S ∧ y ∈ S := by
  have h0 : ConeFlat ({0} : Set X) :=
    ⟨rfl, by rintro _ rfl t; rw [dil_zero]; rfl,
     by rintro _ _ rfl rfl; rw [zero_cadd]; rfl,
     by rintro _ _ _ rfl rfl rfl; rw [zero_cadd, pair_zero_left, add_zero]⟩
  have hx : ConeFlat (coneJoin {0} x) :=
    coneFlat_extend h0 (by rintro _ rfl _ rfl; exact rotates_self ..)
  have hxy : ConeFlat (coneJoin (coneJoin {0} x) y) :=
    coneFlat_extend hx (by
      rintro _ ⟨_, rfl, s, _, rfl⟩ _ ⟨_, rfl, t, _, rfl⟩
      rw [zero_cadd, zero_cadd]; exact rotates_dil ..)
  obtain ⟨S, h, hS⟩ := coneFlat_exists_max hxy
  exact ⟨S, hS, h (subset_coneJoin _ _ (mem_coneJoin (S := {0}) rfl x)),
    h (mem_coneJoin hx.zero_mem y)⟩

end FlatSec

/-! ## `Fold` steps & midpoints -/

namespace Fold'

def step {X : Type*} [ShiftLat X] (r : ℝ) (p : X × X) : X × X :=
  let u := shift p.1 r
  let v := shift p.2 (-r)
  (u ⊓ v, u ⊔ v)

def run {X : Type*} [ShiftLat X] : List ℝ → X × X → X × X
  | [], p => p
  | r :: l, p => step r (run l p)

lemma mid {X : Type*} [WBT X] (l : List ℝ) (p : X × X) :
    halfChord (run l p).1 (run l p).2 = halfChord p.1 p.2 := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    dsimp only [run, step]
    rw [halfChord_sort, halfChord, chord_shift]
    dsimp only
    rw [show (1 - (1 / 2 : ℝ)) * r + (1 / 2 : ℝ) * -r = 0 by ring, shift_zero_eq]
    exact ih

end Fold'

end Conjectures.Bsd.PriceFixed

end
end P04aMaxFlat

section P05aCash

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

`Ops.CashLaw` Lipschitz estimate and dense continuous extension over
`ClosureShaAvImpossibleV1` at universe `1` (`FlagTheory.{1}`), adapted from
`OAI/NumberTheory/ShaFiniteness/Ops/Cash.lean` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set MeasureTheory Filter

lemma closure_forall_mem' {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (d : ∀ i, Set (Y i)) :
    closure {y : ∀ i, Y i | ∀ i, y i ∈ d i} = {y | ∀ i, y i ∈ closure (d i)} := by
  simpa [Set.pi] using closure_pi_set univ d

lemma dense_forall_mem' {Y : Type*} [TopologicalSpace Y]
    {d : Set Y} (hd : Dense d) (ι : Type*) : Dense {y : ι → Y | ∀ i, y i ∈ d} := by
  intro y
  rw [closure_forall_mem']
  exact fun _ => hd _

def cashExtend' {X I : Type*} [Flags X] [Fintype I] {D : Set X}
    (hd : Dense D) (p : (I → X) → X) : (I → X) → X :=
  (dense_forall_mem' hd I).extend (fun x => p x)

section CashSec
variable {X : Type 1} {I : Type*} [Flags X] [FlagTheory.{1}] [Fintype I]
variable {w : I → ℝ} {D : Set X} {p : (I → X) → X}
variable {x y : I → X}

lemma cashLaw_gap_le (q : Ops.CashLaw w D p)
    (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) :
    gap (p x) (p y) ≤ ∑ i, w i * gap (x i) (y i) := by
  have hz : ∀ i, (x ⊔ y) i ∈ D := fun i => q.sup_mem (hx i) (hy i)
  rw [gap_eq_sup]
  refine (sub_le_sub (len_mono (sup_le (q.mono hx hz le_sup_left)
    (q.mono hy hz le_sup_right))) le_rfl).trans_eq ?_
  rw [q.trace hz, q.trace hy]
  simp only [gap_eq_sup, mul_sub, Finset.sum_sub_distrib, Pi.sup_apply]

lemma cashLaw_call_le (q : Ops.CashLaw w D p)
    (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) (r : I → ℝ) :
    call (p x) (p y) (∑ i, w i * r i) ≤ ∑ i, w i * call (x i) (y i) (r i) := by
  rw [call, ← q.cash hx]
  exact cashLaw_gap_le q hy fun i => q.shift_mem (hx i) (r i)

lemma cashLaw_call_le_single (q : Ops.CashLaw w D p)
    (hx : ∀ j, x j ∈ D) (hy : ∀ j, y j ∈ D) (i : I)
    (he : ∀ j, j ≠ i → x j = y j) (s : ℝ) :
    call (p x) (p y) s ≤ call (dil (w i) (x i)) (dil (w i) (y i)) s := by
  classical
  let t := s / w i
  have eq : s = w i * t := (mul_div_cancel₀ s (q.pos i).ne').symm
  rw [eq, call_dil _ _ (q.pos i).le]
  have k := cashLaw_call_le q hx hy (fun j => if j = i then t else 0)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl] at k
  · exact k
  · intro j _ h; simp [h, he j h, call, shift_zero_eq, gap_self]
  · intro j _ h; simp [h]

lemma cashLaw_dist_le_single (q : Ops.CashLaw w D p)
    (hx : ∀ j, x j ∈ D) (hy : ∀ j, y j ∈ D) (i : I)
    (he : ∀ j, j ≠ i → x j = y j) :
    dist (p x) (p y) ≤ w i * dist (x i) (y i) := by
  rw [← dist_dil (q.pos i).le]
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [← area_bt', ← area_bt', area, area]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (LawTheory.integrableOn_call ..) (LawTheory.integrableOn_call ..)
  · exact Integrable.add (LawTheory.integrableOn_call ..) (LawTheory.integrableOn_call ..)
  · exact fun _ => add_le_add (cashLaw_call_le_single q hx hy i he _)
      (cashLaw_call_le_single q hy hx i (fun j h => (he j h).symm) _)

lemma cashLaw_dist_le (q : Ops.CashLaw w D p)
    (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D) :
    dist (p x) (p y) ≤ ∑ i, w i * dist (x i) (y i) := by
  classical
  suffices ∀ S : Finset I, (∀ i, i ∉ S → x i = y i) →
      dist (p x) (p y) ≤ ∑ i ∈ S, w i * dist (x i) (y i) from
    this Finset.univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing x with
  | empty =>
    intro he
    have : x = y := funext fun i => he i (by simp)
    simp [this]
  | @insert i S hi ih =>
    intro he
    let z := Function.update x i (y i)
    have zi : z i = y i := Function.update_self ..
    have zj : ∀ j, j ≠ i → z j = x j := fun _ h => Function.update_of_ne h _ _
    have hz : ∀ j, z j ∈ D := by
      intro j
      rcases eq_or_ne j i with rfl | h
      · rw [zi]; exact hy j
      · rw [zj j h]; exact hx j
    rw [Finset.sum_insert hi]
    refine (dist_triangle _ (p z) _).trans (add_le_add ?_ ?_)
    · simpa only [zi] using cashLaw_dist_le_single q hx hz i (fun j h => (zj j h).symm)
    · have eq : ∀ j ∉ S, z j = y j := by
        intro j hj
        rcases eq_or_ne j i with rfl | h
        · exact zi
        · rw [zj j h, he j (by simp [h, hj])]
      refine (ih hz eq).trans_eq (Finset.sum_congr rfl fun j hj => ?_)
      rw [zj j (ne_of_mem_of_not_mem hj hi)]

lemma cashLaw_lipschitzOn (q : Ops.CashLaw w D p) :
    LipschitzOnWith 1 p {x | ∀ i, x i ∈ D} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [NNReal.coe_one, ← q.sum_one, Finset.sum_mul]
  exact (cashLaw_dist_le q hx hy).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (q.pos i).le)

lemma cashExtend_eq' (q : Ops.CashLaw w D p) (hd : Dense D) (hx : ∀ i, x i ∈ D) :
    cashExtend' hd p x = p x :=
  (dense_forall_mem' hd I).extend_eq (cashLaw_lipschitzOn q).to_restrict.continuous ⟨x, hx⟩

lemma continuous_cashExtend' (q : Ops.CashLaw w D p) (hd : Dense D) :
    Continuous (cashExtend' hd p) :=
  ((dense_forall_mem' hd I).uniformContinuous_extend
    (cashLaw_lipschitzOn q).to_restrict.uniformContinuous).continuous

lemma cashLaw_extend (q : Ops.CashLaw w D p) (hd : Dense D) :
    Ops.CashLaw w univ (cashExtend' hd p) := by
  have hp := continuous_cashExtend' q hd
  have h := dense_forall_mem' hd I
  have hmono : ∀ ⦃x y : I → X⦄, (∀ i, x i ∈ (univ : Set X)) →
      (∀ i, y i ∈ (univ : Set X)) → x ≤ y → cashExtend' hd p x ≤ cashExtend' hd p y := by
    suffices ∀ z : (I → X) × (I → X), cashExtend' hd p z.1 ≤ cashExtend' hd p (z.1 ⊔ z.2) by
      intro x y _ _ hxy
      simpa only [sup_eq_right.mpr hxy] using this (x, y)
    intro z
    induction z using (h.prod h).induction
    · rename_i z hz
      have k := fun i => q.sup_mem (hz.1 i) (hz.2 i)
      rw [cashExtend_eq' q hd hz.1, cashExtend_eq' q hd (x := z.1 ⊔ z.2) k]
      exact q.mono hz.1 k le_sup_left
    · have c : Continuous (fun z : (I → X) × (I → X) => z.1 ⊔ z.2) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sup
          ((continuous_apply i).comp continuous_snd)
      exact isClosed_le (hp.comp continuous_fst) (hp.comp c)
  have hcash_all : ∀ (x : I → X) (r : I → ℝ),
      cashExtend' hd p (fun i => shift (x i) (r i)) = shift (cashExtend' hd p x) (∑ i, w i * r i) := by
    intro x r
    induction x using h.induction
    · rename_i z hz
      rw [cashExtend_eq' q hd hz, cashExtend_eq' q hd (fun i => q.shift_mem (hz i) _), q.cash hz]
    · exact isClosed_eq
        (hp.comp (continuous_pi fun i => continuous_shift_comp (continuous_apply i) continuous_const))
        (continuous_shift_comp hp continuous_const)
  have htrace_all : ∀ x : I → X,
      len (cashExtend' hd p x) = ∑ i, w i * len (x i) := by
    intro x
    induction x using h.induction
    · rename_i z hz
      rw [cashExtend_eq' q hd hz, q.trace hz]
    · exact isClosed_eq (continuous_len_comp hp) (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_len_comp (continuous_apply i)))
  have hdist_all : ∀ (x y : I → X),
      dist (cashExtend' hd p x) (cashExtend' hd p y) ≤ ∑ i, w i * dist (x i) (y i) := by
    intro x y
    induction x using h.induction generalizing y
    · rename_i x hx
      induction y using h.induction
      · rename_i y hy
        rw [cashExtend_eq' q hd hx, cashExtend_eq' q hd hy]
        exact q.dist_le hx hy
      · exact isClosed_le (continuous_const.dist hp) (continuous_finsetSum _ fun i _ =>
          continuous_const.mul (continuous_const.dist (continuous_apply i)))
    · exact by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun y => isClosed_le (hp.dist continuous_const)
          (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).dist continuous_const))
  refine ⟨q.pos, q.sum_one, fun _ _ _ _ => trivial, fun _ _ _ => trivial, hmono,
    fun x _ r => hcash_all x r, fun x _ => htrace_all x, fun _ _ _ _ => hdist_all _ _⟩

end CashSec

end Conjectures.Bsd.PriceFixed

end
end P05aCash
