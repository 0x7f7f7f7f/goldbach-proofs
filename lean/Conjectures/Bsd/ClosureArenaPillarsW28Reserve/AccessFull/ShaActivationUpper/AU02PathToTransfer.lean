import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL04QuietToBalance
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL02WedgeToShow
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationUpper.AU01LowerInterfaceAndExtract

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/ShaFiniteness/Activation/Path, Dawn, Parallax, Night, Operator, Exhibit, Primer, Transfer.
The fixed plate and exact grid predicates use the PC2 and merged p653 definitions.
-/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Filter MeasureTheory
open scoped Topology

namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
open Conjectures.Bsd.ShaActivationUpper Stage Stage.Obj
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable {A : W.Bundle}

theorem Fee.price_comap {f k} (hf : A.Fee A f k) (hs : Function.Surjective f)
    {Y} (hy : A.Good Y) :
    A.price Y ≤ A.price (f.comap Y) + k := by
  have h := hf.grade' ⊤ Y
  rw [top_inf_eq, Hom.map_top, Hom.range_eq_top.mpr hs, top_sup_eq,
    deg_top', hy.price, (hf.rational'.comap' hy).price,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  linarith

variable {S : A.Bases} {s : ∀ᶠ v in cofinite, S v = A.base v}
variable {L : A.Bases} {l : ∀ᶠ v in cofinite, L v = A.base v}

variable {f : Stage.Obj.Hom A.obj A.obj} {k : ℝ}

theorem balance_comap
    (hf : (A.modify S s).Fee (A.modify S s) f k)
    (hs : Function.Surjective f)
    (I : Finset V) (hI : ∀ v ∉ I, S v = A.base v ∧ L v = A.base v)
    {X Y} (hy : A.Good Y) (he : f.comap Y = X) :
    A.balance X ≤ A.receipt L l Y + k +
      ∑ v ∈ I, wt v * ((A.red v X).idx (S v) (A.base v) - (A.red v Y).idx (S v) (L v)) := by
  have hy' : (A.modify S s).Good Y := A.good_modify.mpr hy
  have hx : A.Good X := he ▸ A.good_modify.mp (hf.rational'.comap' hy')
  have h := hf.price_comap hs hy'
  erw [he, A.price_modify_diff S s L l I
      (fun v hv => (hI v hv).1.trans (hI v hv).2.symm) hy,
    A.price_modify_sum S s I (fun v hv => (hI v hv).1) hx] at h
  rw [balance, receipt]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

variable [FlagTheory.{1}]

theorem tally_transfer
    (hf : (A.modify S s).Fee (A.modify S s) f k)
    (hs : Function.Surjective f)
    (I : Finset V) (hI : ∀ v ∉ I, S v = A.base v ∧ L v = A.base v)
    {x y} (hx : Simple x) (hy : SimpleOn A.stock y)
    (he : ∀ t, f.comap (cut y t) = cut x t)
    {a b} (hab : a ≤ b)
    (e : V → ℝ)
    (hv : ∀ v ∈ I,
      (∫ t in Set.Ioc a b, ((A.red v (cut x t)).idx (S v) (A.base v) -
        (A.red v (cut y t)).idx (S v) (L v))) ≤ e v) :
    tally A.balance x a b ≤ tally (A.receipt L l) y a b + (b-a)*k +
      ∑ v ∈ I, wt v * e v := by
  let e' (v : V) (t) :=
    (A.red v (cut x t)).idx (S v) (A.base v) - (A.red v (cut y t)).idx (S v) (L v)
  let μ := volume.restrict (Set.Ioc a b)
  have he' (v) : Integrable (fun t => wt v * e' v t) μ :=
    ((hx.integrableOn (fun X => (A.red v X).idx (S v) (A.base v))).sub
      (hy.simple.integrableOn (fun X => (A.red v X).idx (S v) (L v)))).const_mul (wt v)
  have hsum : Integrable (fun t => ∑ v ∈ I, wt v * e' v t) μ :=
    integrable_finsetSum _ fun v _ => he' v
  have hy' : Integrable (fun t => A.receipt L l (cut y t)) μ := hy.simple.integrableOn _
  have hk : Integrable (fun _ => k) μ := integrable_const _
  rw [← tally_const y k hab]
  unfold tally
  refine (integral_mono (hx.integrableOn _) ((hy'.add hk).add hsum) (fun t =>
    balance_comap hf hs I hI (hy.mem t) (he t))).trans ?_
  rw [integral_add' (hy'.add hk) hsum, integral_add' hy' hk,
    integral_finsetSum I (fun v _ => he' v)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun v h => ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hv v h) (W.pos v).le

end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

open Conjectures.Bsd
open Conjectures.Bsd.ShaAvCoarseV1 (Unram FinEmb)
open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.ShaActivationUpper
open Stage Stage.Obj Function

namespace Conjectures.Bsd.ShaAvImpossibleV1.Plate
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

def dawn (P : Plate D W s) (full : PlateFullFixed D P) (v : FinPlace D.K) (hv : Unram D.K v.1)
    {d : ℝ} (hd : 0 ≤ d) : P.Eye :=
  let k := (d + s.err v.1) * s.b
  have hk : 0 ≤ k := mul_nonneg (add_nonneg hd (stamp_err_nonneg s _)) (s.pos.trans s.lt).le
  have he : s.lo v.1 k = d := by
    rw [stamp_lo_pos s _ hk, mul_div_cancel_right₀ _ (s.pos.trans s.lt).ne', add_sub_cancel_right]
  { family := P.base
    v := v
    depth := d
    precision := k
    safe := ⊤
    depth_nn := hd
    precision_nn := hk
    power := by simpa only [he] using (board_shift_le P.toBoard v).mp (board_shift_lo P.toBoard v k)
    sends a := plate_sends_base_unram_fixed full a.rat hv a.integral }

variable (P : Plate D W s) (v : FinPlace D.K)

theorem shift_mono' (k : ℝ) {L K : (P.loc v).Lat} (h : L ≤ K) :
    boardShift P.toBoard v k L ≤ boardShift P.toBoard v k K := by
  rw [board_shift_le]
  have hi := (board_shift_le P.toBoard v (d := k) (L := K)).mp le_rfl
  exact fun _ hx => hi (h hx)

theorem enf_deep {d k} (hk : d + s.ram D v.1 ≤ s.lo v.1 k) :
    (P.power v k).Sends (P.enf v) ((P.enf v).down d) := by
  have h := (P.shift_mono' v k (P.ram v)).trans <|
    (board_shift_lo P.toBoard v k).trans <|
    ((P.base v).down_anti hk).trans (Tower.Lat.down_mono _ (P.le_enf v))
  rw [board_flow_shift_down] at h
  rw [← board_shift_le]
  simpa [Tower.Lat.down_down, Tower.Lat.down_zero] using Tower.Lat.down_mono (-s.ram D v.1) h

def night (full : PlateFullFixed D P) {d : ℝ} (hd : 0 ≤ d) : P.Eye :=
  let k := (d + max (s.ram D v.1) 0 + s.err v.1) * s.b
  have hk : 0 ≤ k := mul_nonneg (add_nonneg (add_nonneg hd (le_max_right _ _))
    (stamp_err_nonneg s _)) (s.pos.trans s.lt).le
  { family := P.enf
    v := v
    depth := d
    precision := k
    safe := ⊤
    depth_nn := hd
    precision_nn := hk
    power := P.enf_deep v (by
      rw [stamp_lo_pos s _ hk, le_sub_iff_add_le, le_div_iff₀ (s.pos.trans s.lt)]
      exact mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add_right
        (le_max_left _ _) _) _) (s.pos.trans s.lt).le)
    sends a := full.enf_maps a.rat v a.integral }

end Conjectures.Bsd.ShaAvImpossibleV1.Plate

namespace Conjectures.Bsd.ShaActivationUpper
open Conjectures.Bsd.PriceFixed (area_bt' integral_gap_cut' push_shift' cut_ext')
open CutTheory
section
variable [FlagTheory.{1}]
variable {X Y : Type 1} [Flags X] [Flags Y]

lemma grade_call_push_of_inf {c : ℝ} {f : AR.Obj X → AR.Obj Y} (p : Grade c f) {x y : X}
    (h : ∀ s t, f (cut x s ⊓ cut y t) = f (cut x s) ⊓ f (cut y t)) (r : ℝ) :
    call (push f x : Y) (push f y) r = c * call x y r := by
  rw [call, call, ← integral_gap_cut', ← integral_gap_cut', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [cut_shift, cut_shift, push_cut (grade_toPush p), push_cut (grade_toPush p)]
  rw [gap, gap, inf_comm (f _), ← h, inf_comm (cut y t), p.len_eq, p.len_eq, mul_sub]

lemma grade_dist_push_sq_of_inf {c : ℝ} {f : AR.Obj X → AR.Obj Y} (p : Grade c f) {x y : X}
    (h : ∀ s t, f (cut x s ⊓ cut y t) = f (cut x s) ⊓ f (cut y t)) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 := by
  have k : ∀ s t, f (cut y s ⊓ cut x t) = f (cut y s) ⊓ f (cut x t) := by
    intro s t
    rw [inf_comm, h, inf_comm]
  rw [← area_bt', ← area_bt', area, area, mul_left_comm c, ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [grade_call_push_of_inf p h, grade_call_push_of_inf p k, mul_add]

lemma grade_chord_of_exact {c : ℝ} {f : AR.Obj X → AR.Obj Y} (p : Grade c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) (t : Set.Icc (0 : ℝ) 1) :
    (push f (chord x y t) : Y) = chord (push f x : Y) (push f y : Y) t := by
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg t.2.1 dist_nonneg)
    refine (PriceFixed.push_dist_sq_le (Y := Y) (grade_toPush p) _ _).trans ?_
    rw [dist_chord_left, mul_pow, mul_pow, h, mul_left_comm]
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    refine (PriceFixed.push_dist_sq_le (Y := Y) (grade_toPush p) _ _).trans ?_
    rw [dist_chord_right, mul_pow, mul_pow, h, mul_left_comm]

lemma grade_cadd_of_inf {c : ℝ} {f : AR.Obj X → AR.Obj Y} (p : Grade c f) {x y : X}
    (h : ∀ s t, f (cut x s ⊓ cut y t) = f (cut x s) ⊓ f (cut y t)) :
    (push f (cadd x y) : Y) = cadd (push f x) (push f y) := by
  rw [cadd, cadd, PriceFixed.push_dil' (grade_toPush p), halfChord, halfChord,
    grade_chord_of_exact p (grade_dist_push_sq_of_inf p h)]
end
end Conjectures.Bsd.ShaActivationUpper

namespace Conjectures.Bsd.ShaActivationUpper
open Conjectures.Bsd.PriceFixed (cut_ext' cut_anchor' cut_mono' anchor_le_iff' le_anchor_iff'
  integral_gap_cut' integrable_gap_cut' riso_toPush)
open CutTheory
section
variable {C : Stage} [C.Full] {V : C.Obj} [FlagTheory.{1}]
variable (f : Stage.Obj.Hom V V) {a b : ℝ}

lemma warp_mono : Monotone (warp f) := by
  intro x y h
  apply le_iff_cut.mpr
  intro t
  rw [cut_warpIso, cut_warpIso]
  exact (warpIso f).toOrderIso.monotone (cut_mono' h t)

lemma unwarp_mono : Monotone (unwarp f) := by
  intro x y h
  apply le_iff_cut.mpr
  intro t
  rw [cut_unwarpIso, cut_unwarpIso]
  exact (warpIso f).symm.toOrderIso.monotone (cut_mono' h t)

lemma warp_anchor (a : ℝ) : warp f (anchor a) = anchor a := by
  apply cut_ext'
  intro t
  rw [cut_warpIso, cut_anchor']
  split
  · exact (warpIso f).toOrderIso.map_top
  · exact (warpIso f).toOrderIso.map_bot

lemma unwarp_anchor (a : ℝ) : unwarp f (anchor a) = anchor a := by
  apply (isometry_warp f).injective
  rw [warp_unwarp, warp_anchor]

lemma cap_warp {x : F V.Cut} (hx : InCap a b x) : InCap a b (warp f x) :=
  ⟨(warp_anchor f a).symm.le.trans (warp_mono f hx.1),
    (warp_mono f hx.2).trans (warp_anchor f b).le⟩

lemma cap_unwarp {x : F V.Cut} (hx : InCap a b x) : InCap a b (unwarp f x) :=
  ⟨(unwarp_anchor f a).symm.le.trans (unwarp_mono f hx.1),
    (unwarp_mono f hx.2).trans (unwarp_anchor f b).le⟩

lemma warp_inf (x y : F V.Cut) : warp f (x ⊓ y) = warp f x ⊓ warp f y := by
  apply cut_ext'
  intro t
  rw [cut_warpIso, cut_inf, cut_inf, cut_warpIso, cut_warpIso]
  exact (warpIso f).toOrderIso.map_inf _ _

lemma warp_clip (x : F V.Cut) (a b : ℝ) : warp f (clip x a b) = clip (warp f x) a b := by
  unfold clip
  rw [warp_sup, warp_inf, warp_anchor, warp_anchor]

lemma unwarp_clip (x : F V.Cut) (a b : ℝ) : unwarp f (clip x a b) = clip (unwarp f x) a b := by
  apply (isometry_warp f).injective
  rw [warp_unwarp, warp_clip, warp_unwarp]

lemma warp_one (x : F V.Cut) : warp 1 x = x := by
  apply cut_ext'
  intro t
  rw [cut_warp (show Bijective (1 : Stage.Obj.Hom V V) from Function.bijective_id), Hom.one_map]

lemma warp_eq {f : Stage.Obj.Hom V V} {x : F V.Cut}
    (hs : ∀ t, f.map (cut x t) ≤ cut x t) : warp f x = x :=
  calc
    _ = warp f (unwarp f x) := congrArg (warp f) (unwarp_eq hs).symm
    _ = x := warp_unwarp _ _

lemma unwarp_mul {f g : Stage.Obj.Hom V V} (hf : Bijective f) (hg : Bijective g)
    (x : F V.Cut) : unwarp (f * g) x = unwarp g (unwarp f x) := by
  apply (isometry_warp (f*g)).injective
  rw [warp_unwarp, warp_mul hf hg, warp_unwarp, warp_unwarp]

end

section
variable [FlagTheory.{1}] {X : Type 1} [Flags X] {a b : ℝ} {x y : X}

lemma gap_of_cut_bound (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y)
    {ε : ℝ} (h : ∀ t, gap (cut x t) (cut y t) ≤ ε) :
    gap x y ≤ (b - a) * ε := by
  rw [← integral_gap_cut']
  have hi : IntegrableOn (fun _ : ℝ => ε) (Set.Ioc a b) := integrableOn_const
    (by simp)
  refine (integral_mono (integrable_gap_cut' x y) (hi.integrable_indicator measurableSet_Ioc)
    (fun t => ?_)).trans_eq ?_
  · by_cases ht : t ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem ht]
      exact h t
    rw [Set.indicator_of_notMem ht]
    apply le_of_eq
    apply gap_of_le
    by_cases he : t ≤ a
    · have e := cut_mono' hy.1 t
      rw [cut_anchor', if_pos he] at e
      exact le_top.trans e
    rw [le_anchor_iff'.mp hx.2 t (lt_of_not_ge fun htb => ht ⟨lt_of_not_ge he, htb⟩)]
    exact bot_le
  · rw [integral_indicator measurableSet_Ioc]
    simp [Real.volume_real_Ioc, hab]

lemma dist_sq_of_cut_bounds (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y)
    {ε : ℝ} (h : ∀ t, gap (cut x t) (cut y t) ≤ ε)
    (k : ∀ t, gap (cut y t) (cut x t) ≤ ε) :
    dist x y ^ 2 ≤ 2 * (b-a)^2 * ε := by
  refine (dist_sq_cap hx hy).trans ?_
  rw [d1_eq]
  refine (mul_le_mul_of_nonneg_left (add_le_add (gap_of_cut_bound hab hx hy h)
    (gap_of_cut_bound hab hy hx k)) (sub_nonneg.mpr hab)).trans_eq ?_
  ring

lemma dist_sq_warp_le_rank {C : Stage} [C.Full] {V : C.Obj}
    (hab : a ≤ b) {z : F V.Cut} (hz : InCap a b z)
    {f g : Stage.Obj.Hom V V} (hf : Bijective f) (hg : Bijective g) :
    dist (warp f z) (warp g z) ^ 2 ≤ 2 * (b-a)^2 * len (f-g).range := by
  refine dist_sq_of_cut_bounds hab (cap_warp f hz) (cap_warp g hz) (fun t => ?_) (fun t => ?_)
  · rw [cut_warp hf, cut_warp hg]
    exact ShaActivationLower.gap_map_sub .. 
  · rw [cut_warp hf, cut_warp hg]
    refine (ShaActivationLower.gap_map_sub ..).trans_eq ?_
    rw [← neg_sub, ← Hom.map_top, ← Hom.map_top, Hom.neg_map]

end
end Conjectures.Bsd.ShaActivationUpper

open Conjectures.Bsd.ShaActivationLower
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2.Jets Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.PriceFixed.Fsq

local instance au2NF {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance au2Gal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal
local instance au2Idx {u : ParamV} (d : ActDataV u) : HIdx d.S := d.idx

namespace Conjectures.Bsd.ShaAvImpossibleV1.TapeFull
variable {D : Script} {S : SquareFull D} (t : TapeFull S)
structure Turn (f : D.R) : Prop where
  rat : Op.Rat D.n f
  bij : Bijective (t.act f)

variable {t} (ht : t.Valid) {f g : D.R}
include ht

lemma turn_gate (a : Gate) : t.Turn (Op.gate a) := by
  refine ⟨OpExt.rat_gate _, ?_⟩
  have h (a b : Gate) : t.act (Op.gate a) * t.act (Op.gate b) = t.act (Op.gate (a*b)) := by
    rw [← ht.act_mul (OpExt.rat_gate _) (OpExt.rat_gate _), OpExt.gate_mul]
  have l : t.act (Op.gate a⁻¹) * t.act (Op.gate a) = 1 := by
    rw [h, inv_mul_cancel, OpExt.gate_one, ht.act_one]
  have r : t.act (Op.gate a) * t.act (Op.gate a⁻¹) = 1 := by
    rw [h, mul_inv_cancel, OpExt.gate_one, ht.act_one]
  exact ⟨(show LeftInverse (t.act (Op.gate a⁻¹)) (t.act (Op.gate a)) from
    fun x => by rw [← Hom.mul_apply, l, Hom.one_apply]).injective,
    (show RightInverse (t.act (Op.gate a⁻¹)) (t.act (Op.gate a)) from
    fun x => by rw [← Hom.mul_apply, r, Hom.one_apply]).surjective⟩

lemma low {ε} (h : Low D.n ε f) : len (t.act f).range ≤ ε := by
  obtain ⟨L,F,R,a,b,c,d,k,rfl⟩ := h
  rw [ht.act_mul (OpExt.Rat.mul a b) c, ht.act_mul a b, ← Hom.map_top, Hom.mul_map, Hom.mul_map]
  refine (Hom.len_map_le ..).trans ((len_mono (Hom.map_le_range ..)).trans ?_)
  rwa [ht.len_act_range b d]

lemma act_sub_valid (a : Op.Rat D.n f) (b : Op.Rat D.n g) :
    t.act (f-g) = t.act f - t.act g := by
  rw [eq_sub_iff_add_eq, ← ht.act_add (OpExt.Rat.sub a b) b, sub_add_cancel]

lemma Turn.mul (h : t.Turn f) (k : t.Turn g) : t.Turn (f*g) :=
  ⟨OpExt.Rat.mul h.rat k.rat, by rw [ht.act_mul h.rat k.rat]; exact h.bij.comp k.bij⟩

variable [FlagTheory.{1}]

lemma Turn.warp_mul (h : t.Turn f) (k : t.Turn g) (x : F t.Cut) :
    warp (t.act (f*g)) x = warp (t.act f) (warp (t.act g) x) := by
  rw [ht.act_mul h.rat k.rat, ShaActivationUpper.warp_mul h.bij k.bij]

lemma Turn.dist_sq (h : t.Turn f) (k : t.Turn g) {ε a b : ℝ}
    (e : Low D.n ε (f-g)) {x : F t.Cut} (hab : a ≤ b) (c : InCap a b x) :
    dist (warp (t.act f) x) (warp (t.act g) x) ^ 2 ≤ 2 * (b-a)^2 * ε := by
  refine (dist_sq_warp_le_rank hab c h.bij k.bij).trans ?_
  rw [← act_sub_valid ht h.rat k.rat]
  exact mul_le_mul_of_nonneg_left (low ht e) (by positivity)

end Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

namespace Conjectures.Bsd.ShaActivationLower.Scene

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

abbrev critical := c.P.can (actSlot c.q).width

lemma funded : c.critical.Funded :=
  ShaActivationUpper.funded c.S.toSquareFull c.slot

lemma goodCost : ShaActivationUpper.GoodCost c.critical.stock c.critical.debt := by
  letI : c.S.W.Sound := c.S.sound
  exact c.funded.goodCost

abbrev dawn (w : FinEmb d.K d.arena.p) {t : ℝ} (ht : 0 ≤ t) : c.P.Eye := by
  letI : c.S.W.Sound := c.S.sound
  exact c.P.dawn c.full ⟨_, VPlace.mk w⟩ d.arena.unram ht


variable (w : WorkshopV d (scale c.q)) (J : ArchKitV d.arena)

structure Operator (T : d.script.Bop) : Prop where
  eligible (σ) : Eligible d.n c.l.safe (T σ)
  onPool : FreshPorts.On w.pool T

lemma operator {s : SwitchV d.arena c.M} {T : d.script.Bop} (spec : SpecsV w J c.l s T) :
    c.Operator w T := ⟨spec.eligible, spec.onPool⟩

lemma Operator.rat {T : d.script.Bop} (h : c.Operator w T) : scriptBopRat d.script T :=
  fun σ => (h.eligible σ).rat

lemma Operator.safe {T : d.script.Bop} (h : c.Operator w T) :
    Branch.Safe T c.l.safe := fun σ => (h.eligible σ).supp

def AtEnds (Y : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X : d.script.Bop) (G : d.script.Br → Gate)
    (I : Finset d.script.Br),
    (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ I.card →
    (∀ σ, Eligible d.n c.l.safe (X σ)) →
    (∀ σ ∈ I, ∃ t, EndpointV w J c.l s σ t (X σ) ∧
      G σ = permV d c.l σ * c.l.shift (fun m => -(∑ i, s.β i m • t i))) →
    dist (unwarp (c.P.act X) Y) (routeFixed c.P.toBAction G Y) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)

def AtPaths (x : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X X' : d.script.Bop),
    (∀ σ, CloseV w J c.l s (X σ) (X' σ)) →
    gap (unwarp (c.P.act X) x) (unwarp (c.P.act X') x) ≤ scale c.q / u.P ^ (2*Param.A)

end Conjectures.Bsd.ShaActivationLower.Scene
namespace Conjectures.Bsd.ShaActivationUpper
section
variable (N : ℕ) [NeZero N]
lemma many_small (dvd : 64 ∣ N) :
    ∃ I : Finset (Fin N), Fintype.card (Fin N) ≤ 64 * I.card ∧
      ∀ i ∈ I, -3*C0 ≤ -(2*C0) + tilt N i ∧ 2*C0 + tilt N i ≤ 2*C0 := by
  let j : Fin N := ⟨N/64, Nat.div_lt_self (NeZero.pos N) (by decide)⟩
  refine ⟨Finset.Iio j, ?_, ?_⟩
  · rw [Fintype.card_fin, Fin.card_Iio]
    exact (Nat.mul_div_cancel' dvd).ge
  intro i hi
  refine ⟨?_, add_le_of_nonpos_right (tilt_nonpos _)⟩
  have h : 64 * i.val ≤ N := (Nat.mul_le_mul_left 64
    ((Finset.mem_Iio.mp hi).le : i.val ≤ N/64)).trans (Nat.mul_div_le _ _)
  have : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold tilt r0 C0
  field_simp
  linarith [show 64 * (i.val:ℝ) ≤ N by exact_mod_cast h]

end

lemma path_gap {X : Type*} [Flags X] (g : ℕ → X) {ε : ℝ} {n : ℕ}
    (h : ∀ i, i < n → gap (g i) (g (i+1)) ≤ ε) :
    gap (g 0) (g n) ≤ n * ε := by
  induction n with
  | zero => rw [gap_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (gap_triangle ..).trans (add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))
end Conjectures.Bsd.ShaActivationUpper

open Conjectures.Bsd.ShaOpsSweetspotV2 (opBlockExact)
open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.ShaWearFixed
namespace Conjectures.Bsd.ShaAvImpossibleV1.BAction
variable {D : Script} {C : Stage} [C.Full] {V : C.Obj} (P : BAction D V)
variable {N : ℕ} (b : Arr D.S (HFin (std N)))

abbrev block (i : Fin N) : Stage.Obj.Hom V V := P.vert (opBlockExact b i)

lemma block_ortho : Ortho (P.block b) where
  sq i := by
    unfold block
    rw [← P.vert_mul (rat_opBlockExact ..) (rat_opBlockExact ..), opBlockExact_idem]
  mul {i j} h := by
    unfold block
    rw [← P.vert_mul (rat_opBlockExact ..) (rat_opBlockExact ..), opBlockExact_mul, if_neg h]
    exact FSBase.BAct.act_zero P

lemma sum_block : ∑ i, P.block b i = 1 := by
  have h : (∑ i : Fin N, scriptLift D (opBlockExact b i)) = 1 := by
    funext σ
    rw [Finset.sum_apply]
    exact sum_opBlockExact b
  unfold block vert
  rw [← P.act_sum _ (fun i _ => sc_rat_lift D (rat_opBlockExact b i)), h]
  exact P.act_one

def blocks : Blocks V.Cut (Fin N) where
  block i := (P.block b i).range
  cover := Ortho.iSup_map (P.sum_block b) (U := ⊤) (fun _ => le_top)
  mass := ((P.block_ortho b).len_eq_sum (P.sum_block b) (U := ⊤) (fun _ => le_top)).symm

lemma block_split {X : V.Cut} (h : ∀ i, (P.block b i).Stable X) :
    (P.blocks b).Split X := by
  rw [Blocks.Split, Blocks.glue]
  refine Eq.trans ?_ (Ortho.iSup_map (P.sum_block b) h)
  refine iSup_congr fun i => ?_
  exact (inf_comm ..).trans (Hom.map_eq_inf ((P.block_ortho b).sq i) (h i)).symm

lemma block_range_eq {X : V.Cut} (i : Fin N) (h : (P.block b i).Stable X) :
    (P.blocks b).block i ⊓ X = (P.block b i).map X :=
  (inf_comm ..).trans (Hom.map_eq_inf ((P.block_ortho b).sq i) h).symm

lemma block_sum_len {X : V.Cut} (h : ∀ i, (P.block b i).Stable X) :
    len X = ∑ i, len ((P.block b i).map X) :=
  (P.block_ortho b).len_eq_sum (P.sum_block b) h

lemma block_sum_gap {X Y : V.Cut} (h : ∀ i, (P.block b i).Stable X)
    (k : ∀ i, (P.block b i).Stable Y) :
    gap X Y = ∑ i, gap ((P.block b i).map X) ((P.block b i).map Y) :=
  (P.block_ortho b).gap_eq_sum (P.sum_block b) h k

lemma block_cut_add [FlagTheory.{1}] {x : F V.Cut}
    (h : ∀ i t, (P.block b i).Stable (cut x t)) (a : Fin N → ℝ) (t : ℝ) :
    cut ((P.blocks b).add x a) t = ⨆ i, (P.block b i).map (cut x (t - a i)) := by
  rw [Blocks.cut_add, Blocks.glue]
  exact iSup_congr fun i => P.block_range_eq b i (h i _)

end Conjectures.Bsd.ShaAvImpossibleV1.BAction

namespace Conjectures.Bsd.ShaActivationLower.Scene
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvArenaV2.Pas

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

def labels : Arr d.S (HFin (std N)) :=
  ShaWearFixed.Buckets.arrComp (ShaWearFixed.Buckets.bucket N _) (Pas.hpGet w.probe)

def upperRacks : Blocks c.Cut (Fin N) := c.P.toBAction.blocks (c.labels w N)
def upperOffset : c.Flag := (c.upperRacks w N).flag (tilt N)

lemma cut_upperOffset (t : ℝ) :
    cut (c.upperOffset w N) t = (c.upperRacks w N).mask {i | t ≤ tilt N i} :=
  (c.upperRacks w N).cut_flag (tilt N) t

lemma simple_upperOffset : ShaActivationUpper.Simple (c.upperOffset w N) :=
  (c.upperRacks w N).simple_flag _

lemma cap_upperOffset : InCap (-r0) 0 (c.upperOffset w N) :=
  (c.upperRacks w N).mix_cap fun i =>
    ⟨anchor_mono (tilt_large i).le, anchor_mono (tilt_nonpos i)⟩

lemma fits_racks_of_stable {x : c.Flag}
    (h : ∀ t i, (c.P.toBAction.block (c.labels w N) i).Stable (cut x t)) :
    (c.upperRacks w N).Fits x := fun t => c.P.toBAction.block_split _ (h t)

def scaledRead : FoldedSqFull.State c.S.toFoldedSqFull :=
  dil (Real.sqrt u.h)⁻¹ (c.S.meter.read c.l.y)

variable [PriceTheoryExact] (J : ArchKitV d.arena)

structure Primer (M : ℕ) [NeZero M] (Y Z : c.Flag) : Prop where
  pulse : c.Pulse Y
  correlation : (actSlot c.q).width ≤ pair (clip Y (-C0) C0) (c.showFlag c.scaledRead)
  ends : c.AtEnds w J (clip Y (-C0) C0)
  close : dist Z (clip Y (-C0) C0) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)
  simple : ShaActivationUpper.Simple Z
  cap : InCap (-C0) C0 Z
  mask (t) : Mask c.S.toFoldedSqFull c.slot (cut Z t)
  fresh (t) : FreshPorts.Fresh c.P.toBAction w.probe (cut Z t)
  clean : ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧ ∀ t, c.Uncolored I (cut Z t)
  cost : ShaActivationUpper.tally c.critical.balance Z (-C0) C0 ≤ scale c.q * u.X
  paths : c.AtPaths w J (cadd Z (c.upperOffset w M))

end Conjectures.Bsd.ShaActivationLower.Scene
namespace Conjectures.Bsd.ShaActivationUpper

class PrimerTheory [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact] : Prop where
  primer {u : ParamV} {d : ActDataV u} (c : Scene d)
    (w : WorkshopV d (scale c.q)) (J : ArchKitV d.arena)
    (N : ℕ) [NeZero N] (fine : u.P ^ (100 * Param.A) ≤ N)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
      ∃ Y Z, c.Primer w J N Y Z

end Conjectures.Bsd.ShaActivationUpper
