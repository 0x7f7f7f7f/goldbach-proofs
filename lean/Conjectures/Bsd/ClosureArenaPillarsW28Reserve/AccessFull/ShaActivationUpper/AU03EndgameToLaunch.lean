import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL04QuietToBalance
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationUpper.AU02PathToTransfer

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/ShaFiniteness/Activation/Endgame, Day, Inertia, Compile, Display, Recenter, White, Launch.
The fixed plate and exact grid predicates use the PC2 and merged p653 definitions.
-/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Filter MeasureTheory
open scoped Topology

open Conjectures.Bsd

open Conjectures.Bsd.FsRebuildFixed
open Conjectures.Bsd.ShaActivationUpper
open Stage Stage.Obj Function

open Conjectures.Bsd.ShaActivationLower (Scene C0 r0 routeFixed gatesFixed pP_pos_V pL_pos_V pX_pos_V pP_eq_bigP bigP bigP_pos pConst_le_X_V pConst_le_L pExp_le_L actSlot_width_eq)
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2.Jets Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.PriceFixed.Fsq

local instance au3NF {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance au3Gal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal
local instance au3Idx {u : ParamV} (d : ActDataV u) : HIdx d.S := d.idx

namespace Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye
open Conjectures.Bsd.ShaActivationLower.Branch
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp} {P : Board D W s}
variable (e : P.Eye) {A B : D.Bop}

theorem see_eq_zero (a : e.Valid A) (h : DivAt A (VPlaceRep e.v.2) e.precision) :
    e.see A = 0 := by
  apply e.ext_cls
  intro x
  rw [e.see_cls a, Hom.zero_apply]
  apply (e.lat.cls_eq_zero ..).mpr
  let Q := scriptLift D (scriptPow D e.v.1 (-e.precision)) * A
  have b : e.Valid Q := ShaActivationLower.Branch.Valid.scale a h
  have H : P.hot e.v A = P.power e.v e.precision * P.hot e.v Q := by
    change P.hot e.v A = (P.hot e.v (scriptLift D (scriptPow D e.v.1 e.precision))).comp (P.hot e.v Q)
    rw [← board_hot_mul P e.v (sc_rat_lift D (sc_rat_pow ..)) b.rat]
    unfold Q
    rw [← mul_assoc, ← FSBase.scriptLift_mul, ← sc_pow_add, add_neg_cancel, sc_pow_zero,
      FSBase.scriptLift_one, one_mul]
  change P.hot e.v A x ∈ e.tail.sg
  rw [H]
  exact e.power (e.sends b x.prop)

theorem see_congr (a : e.Valid A) (b : e.Valid B)
    (h : DivAt (A-B) (VPlaceRep e.v.2) e.precision) : e.see A = e.see B := by
  rw [← sub_eq_zero, ← e.see_sub a b, e.see_eq_zero (ShaActivationLower.Branch.Valid.sub a b) h]

structure Turn (T : D.Bop) : Prop where
  valid : e.Valid T
  bijective : Bijective (e.see T)

lemma turn_gates {g : D.Br → Gate} (h : ∀ σ, g σ ∈ e.safe) :
    e.Turn (gatesFixed D g) := ⟨e.valid_gates h, e.sees_gates h⟩

theorem left_inverse_of_approximants {ι : Type*} (I : Finset ι)
    (a : e.Valid A) {R : ι → D.Bop} (r : ∀ i, e.Valid (R i))
    {L K : (P.loc e.v).Lat} (hR : ∀ i ∈ I, (P.hot e.v (R i)).Sends L K)
    {C : ι → D.Bop}
    (approx : ∀ i, ∃ Q : D.Bop, e.Valid Q ∧
      DivAt (C i - Q) (VPlaceRep e.v.2) e.precision ∧ (P.hot e.v Q).Sends K K)
    (h : (∑ i ∈ I, C i * R i) * A = 1) :
    ∃ f : Stage.Obj.Hom e.bar e.bar, f * e.see A = 1 ∧ f.map (e.film L) ≤ e.film K := by
  choose Q b d k using approx
  let T := ∑ i ∈ I, Q i * R i
  have bi (i) := ShaActivationLower.Branch.Valid.mul (b i) (r i)
  have t : e.Valid T := ShaActivationLower.Branch.Valid.sum _ fun i _ => bi i
  refine ⟨e.see T, ?_, ?_⟩
  · rw [← e.see_mul t a, ← e.see_one]
    symm
    apply e.see_congr ShaActivationLower.Branch.Valid.one (ShaActivationLower.Branch.Valid.mul t a)
    rw [← h, ← sub_mul]
    apply DivAt.mul_right _ a.integral
    unfold T
    rw [← Finset.sum_sub_distrib]
    refine DivAt.sum _ fun i _ => ?_
    rw [← sub_mul]
    exact (d i).mul_right (r i).integral
  · unfold T
    rw [e.see_sum _ (fun i _ => bi i)]
    refine Hom.sum_map_le fun i hi => ?_
    rw [e.see_mul (b i) (r i), Hom.mul_map]
    exact ((e.see _).map_mono (e.map_film_le (r i) (hR i hi))).trans
      (e.map_film_le (b i) (k i))

theorem gain_transfer_rows {ι : Type*} (I : Finset ι)
    (a : e.Valid A) {R : ι → D.Bop} (r : ∀ i, e.Valid (R i))
    {L K : (P.loc e.v).Lat} (hR : ∀ i ∈ I, (P.hot e.v (R i)).Sends L K)
    (hl : e.tail ≤ L) (hm : L ≤ K) (hh : K ≤ e.lat)
    {C : ι → D.Bop}
    (approx : ∀ i, ∃ Q : D.Bop, e.Valid Q ∧
      DivAt (C i - Q) (VPlaceRep e.v.2) e.precision ∧ (P.hot e.v Q).Sends K K)
    (h : (∑ i ∈ I, C i * R i) * A = 1) {X Z}
    (hXZ : (P.act A).map Z ≤ X) (Y) :
    e.gain K Y - e.gain L X ≤ e.depth * gap Y Z := by
  obtain ⟨f,hf,hmaps⟩ := e.left_inverse_of_approximants I a r hR approx h
  exact e.gain_transfer a hl hm hh hf hmaps hXZ Y

end Conjectures.Bsd.ShaAvImpossibleV1.Board.Eye
namespace Conjectures.Bsd.ShaAvImpossibleV1.Plate
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable (P : Plate D W s) (v : ShaAvImpossibleV1.FinPlace D.K)

abbrev gainAt (L : (P.loc v).Lat) (X : P.obj.Cut) := (P.red v X).idx (P.enf v) L

theorem gainAt_can_le (full : PlateFullFixed D P) (hr : 0 ≤ s.ram D v.1) (X) :
    P.gainAt v (P.base v) X ≤ s.ram D v.1 * len X :=
  (P.night v full hr).gain_le (P.ram v) (P.le_enf v) X

end Conjectures.Bsd.ShaAvImpossibleV1.Plate

namespace Conjectures.Bsd.ShaActivationLower.Scene
open Conjectures.Bsd.ShaAvArenaV2.Jets

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

variable (N : ℕ) [NeZero N]

def work (Z : c.Flag) := cadd Z (c.depth N)
def printFlag (T : d.script.Bop) (Z : c.Flag) := unwarp (c.P.act T) (c.work N Z)
def mist : ℝ := Real.sqrt (scale c.q * u.P) / u.L ^ (0.03 : ℝ)

lemma mist_nonneg : 0 ≤ c.mist := by
  unfold mist
  exact div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (pL_pos_V u).le _)

lemma warp_depth {T : d.script.Bop} (r : scriptBopRat d.script T) :
    warp (c.P.act T) (c.depth N) = c.depth N := warp_eq (c.stable_depth N r)

lemma unwarp_depth {T : d.script.Bop} (r : scriptBopRat d.script T) :
    unwarp (c.P.act T) (c.depth N) = c.depth N := unwarp_eq (c.stable_depth N r)

lemma printFlag_eq {T : d.script.Bop} (r : scriptBopRat d.script T) (Z : c.Flag) :
    c.printFlag N T Z = cadd (unwarp (c.P.act T) Z) (c.depth N) := by
  rw [printFlag, work, unwarp_cadd, c.unwarp_depth N r]

lemma cap_work {Z : c.Flag} (hz : InCap (-C0) C0 Z) :
    InCap (-(2*C0)) (2*C0) (c.work N Z) := by
  have hd := c.cap_depth N
  have hL : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  have h : 1 / u.L ≤ 1 := (div_le_iff₀ (pL_pos_V u)).mpr (by simpa using hL)
  constructor
  · refine le_trans ?_ (cadd_mono hz.1 hd.1)
    rw [cadd_anchor, shift_anchor]
    exact anchor_mono (by norm_num [C0])
  · refine le_trans (cadd_mono hz.2 hd.2) ?_
    rw [cadd_anchor, shift_anchor]
    exact anchor_mono (by unfold C0; linarith)

lemma cap_print {Z : c.Flag} (hz : InCap (-C0) C0 Z) (T : d.script.Bop) :
    InCap (-(2*C0)) (2*C0) (c.printFlag N T Z) :=
  cap_unwarp _ (c.cap_work N hz)

lemma dist_work (x y : c.Flag) : dist (c.work N x) (c.work N y) ≤ dist x y := by
  unfold work
  exact (dist_cadd_le ..).trans_eq (by rw [dist_self, add_zero])

lemma dist_print (T : d.script.Bop) (x y : c.Flag) :
    dist (c.printFlag N T x) (c.printFlag N T y) ≤ dist x y := by
  rw [printFlag, printFlag, dist_unwarp]
  exact c.dist_work N x y

lemma screen_dist_sq (m : FinEmb d.K d.arena.p) (x y : c.Flag) :
    dist (c.screen m x) (c.screen m y) ^ 2 ≤ u.P * dist x y ^ 2 := by
  rw [pP_eq_bigP]
  exact PriceFixed.push_dist_sq_le (X := c.Flag) (Y := c.ScreenFlag m)
    (ShaActivationUpper.grade_toPush (c.grade_screen m)) x y

set_option maxRecDepth 4000 in
lemma screen_print_dist_sq (m : FinEmb d.K d.arena.p) (T : d.script.Bop) (x y : c.Flag) :
    dist (c.screen m (c.printFlag N T x)) (c.screen m (c.printFlag N T y)) ^ 2 ≤
      u.P * dist x y ^ 2 :=
  (c.screen_dist_sq m _ _).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (c.dist_print N T x y) 2) (pP_pos_V u).le

end Conjectures.Bsd.ShaActivationLower.Scene

namespace Conjectures.Bsd.ShaActivationLower.Scene
open Conjectures.Bsd.ShaOpsSweetspotV2 (opBlockExact)
open Conjectures.Bsd.FsRebuildFixed.OpExtras

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]
def ramp := cadd (c.depth N) (c.upperOffset w N)
def load (Z : c.Flag) := cadd (c.work N Z) (c.upperOffset w N)
abbrev Masked (x : c.Flag) := ShaActivationUpper.SimpleOn
  {X | Mask c.S.toFoldedSqFull c.slot X} x

lemma cap_ramp : InCap (-r0) (1/u.L) (c.ramp w N) := by
  simpa [ramp] using cap_cadd (c.cap_depth N) (c.cap_upperOffset w N)

lemma fits_depth : (c.upperRacks w N).Fits (c.depth N) :=
  c.fits_racks_of_stable w N fun t i =>
    c.stable_depth N (T := scriptLift d.script (opBlockExact (c.labels w N) i))
      (fun _ => rat_opBlockExact ..) t

lemma simple_work {Z : c.Flag} (hz : ShaActivationUpper.Simple Z) :
    ShaActivationUpper.Simple (c.work N Z) :=
  (ShaActivationUpper.SimpleOn.cadd (D := Set.univ)
    ⟨hz, fun _ => Set.mem_univ _⟩ ⟨c.simple_depth _, fun _ => Set.mem_univ _⟩
      ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩).simple

lemma simple_print {Z : c.Flag} (hz : ShaActivationUpper.Simple Z) (T : d.script.Bop) :
    ShaActivationUpper.Simple (c.printFlag N T Z) :=
  simple_unwarp _ (c.simple_work N hz)

lemma simple_load {Z : c.Flag} (hz : ShaActivationUpper.Simple Z) :
    ShaActivationUpper.Simple (c.load w N Z) :=
  (ShaActivationUpper.SimpleOn.cadd (D := Set.univ)
    ⟨c.simple_work N hz, fun _ => Set.mem_univ _⟩ ⟨c.simple_upperOffset w N, fun _ => Set.mem_univ _⟩
      ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩).simple

lemma masks_basis : ShaActivationUpper.IsBasisLattice
    {X | Mask c.S.toFoldedSqFull c.slot X} where
  bot_mem := Mask.bot
  top_mem := Mask.top
  infClosed _ h _ k := Mask.inf h k
  supClosed _ h _ k := Mask.sup h k

lemma mask_suffix (v : Option Stamp) :
    Mask c.S.toFoldedSqFull c.slot (c.S.toCabinetFull.suffix c.slot v) := by
  cases v with
  | none => exact Mask.top
  | some t =>
    by_cases h : t ∈ c.S.menu ∧ t.Thin c.slot.val
    · let v : c.S.menu := ⟨t,h.1⟩
      have hv : v.val.Thin c.slot.val := h.2
      rw [Suffix.some_eq c.S.toCabinetFull c.slot v hv]
      exact Mask.ker v hv
    · simp only [CabinetFull.suffix,Fee.request,dif_neg h]
      exact Mask.top

lemma masked_depth : c.Masked (c.depth N) := by
  refine ⟨c.simple_depth N, fun t => ?_⟩
  rw [cut_depth]
  exact c.mask_suffix _

lemma mask_block (i : Fin N) :
    Mask c.S.toFoldedSqFull c.slot ((c.upperRacks w N).block i) := by
  exact Mask.map (T := scriptLift d.script (opBlockExact (c.labels w N) i))
    Mask.top (fun _ => rat_opBlockExact ..)

lemma masked_offset : c.Masked (c.upperOffset w N) := by
  refine ⟨c.simple_upperOffset w N, fun t => ?_⟩
  rw [cut_upperOffset]
  exact (c.upperRacks w N).mask_mem c.masks_basis (c.mask_block w N) _

variable {c} in
lemma Masked.sum {x y : c.Flag} (hx : c.Masked x) (hy : c.Masked y) :
    c.Masked (cadd x y) :=
  hx.cadd hy c.masks_basis.toIsSublattice

variable {c} in
lemma Masked.push_act {x : c.Flag} (hx : c.Masked x) {T : d.script.Bop}
    (r : scriptBopRat d.script T) : c.Masked (warp (c.P.act T) x) := by
  refine ⟨simple_warp _ hx.simple, fun t => ?_⟩
  by_cases h : Bijective (c.P.act T)
  · rw [cut_warp h]
    exact Mask.map (hx.mem t) r
  · rw [cut_warpIso, warpIso, dif_neg h]
    exact hx.mem t

variable {c} in
lemma Masked.pull_act {x : c.Flag} (hx : c.Masked x) {T : d.script.Bop}
    (r : scriptBopRat d.script T) : c.Masked (unwarp (c.P.act T) x) := by
  refine ⟨simple_unwarp _ hx.simple, fun t => ?_⟩
  by_cases h : Bijective (c.P.act T)
  · rw [cut_unwarp h]
    exact Mask.comap (hx.mem t) r
  · rw [cut_unwarpIso, warpIso, dif_neg h]
    exact hx.mem t

lemma masked_ramp : c.Masked (c.ramp w N) :=
  (c.masked_depth N).sum (c.masked_offset w N)

namespace Primer
variable {c w N} [PriceTheoryExact] {J : ArchKitV d.arena} {Y Z : c.Flag}
variable (h : c.Primer w J N Y Z)
include h

lemma masked : c.Masked Z := ⟨h.simple,h.mask⟩

lemma masked_work : c.Masked (c.work N Z) := h.masked.sum (c.masked_depth _)
lemma masked_load : c.Masked (c.load w N Z) := h.masked_work.sum (c.masked_offset ..)
lemma masked_print {T : d.script.Bop} (r : scriptBopRat d.script T) :
    c.Masked (c.printFlag N T Z) := h.masked_work.pull_act r

lemma cap_work : InCap (-(2*C0)) (2*C0) (c.work N Z) := c.cap_work N h.cap

lemma cap_load : InCap (-(2*C0) - r0) (2*C0) (c.load w N Z) := by
  simpa only [load, add_zero, sub_eq_add_neg] using cap_cadd h.cap_work (c.cap_upperOffset w N)

lemma cap_print (T) : InCap (-(2*C0)) (2*C0) (c.printFlag N T Z) :=
  c.cap_print N h.cap T

lemma fresh_work (t) : FreshPorts.Fresh c.P.toBAction w.probe (cut (c.work N Z) t) := by
  have b : ShaActivationUpper.IsBasisLattice {X | FreshPorts.Fresh c.P.toBAction w.probe X} :=
    { supClosed := fun _ h _ k => FreshPorts.Fresh.sup h k
      infClosed := fun _ h _ k => FreshPorts.Fresh.inf h k
      bot_mem := FreshPorts.Fresh.bot
      top_mem := FreshPorts.Fresh.top }
  exact (ShaActivationUpper.SimpleOn.cadd (L := c.Cut) ⟨h.simple,h.fresh⟩
    ⟨c.simple_depth N,c.fresh_depth N w⟩ b.toIsSublattice).mem t

lemma work_stock (maskGood : ∀ t, c.critical.Good (cut (c.depth N) t))
    (hz : ∀ t, c.critical.Good (cut Z t)) :
    ShaActivationUpper.SimpleOn c.critical.stock (c.work N Z) := by
  letI : c.S.W.Sound := c.S.sound
  exact ShaActivationUpper.SimpleOn.cadd (L := c.Cut) ⟨h.simple,hz⟩
    ⟨c.simple_depth N,maskGood⟩ c.critical.base_stock.toIsSublattice

end Primer

variable [PriceTheoryExact]

def White (X : c.Cut) : Prop :=
  ∀ {x : FoldedSqFull.State c.S.toFoldedSqFull}, ShaActivationLower.Marker c.site c.l.mark.bits x →
    (∀ g ∈ c.l.safe, c.S.meter.act g x = x) → pair (c.showFlag x) (indic X) = 0

variable {c} {X : c.Cut}

lemma Uncolored.white {I} (h : c.Uncolored I X) : c.White X :=
  fun hx _ => h.zero hx


set_option maxRecDepth 4000 in
omit [PriceTheoryExact] in
lemma white_error {x y : FoldedSqFull.State c.S.toFoldedSqFull}
    (h : pair (c.showFlag x) (indic X) = 0)
    (dxy : dist (shift y c.cash) x ≤ scale c.q / u.P) :
    |pair (c.showFlag y) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) := by
  have pos : 0 < (actSlot c.q).width := by rw [actSlot_width_eq]; exact mul_pos (scale_pos _) (by norm_num)
  have hp := abs_pair_sub_left (c.showFlag (shift y c.cash)) (c.showFlag x) (indic X)
  rw [h, sub_zero] at hp
  have hlen : len (indic X) = len X := PriceFixed.len_ind' (X := c.Flag) X
  have hsize : size (indic X) ^ 2 = len X := by
    rw [← pair_self]
    exact (PriceFixed.pair_ind' (X := c.Flag) X X).trans (congrArg len (inf_idem X))
  rw [← hlen, ← pair_shift_left, ← c.show_shift]
  apply hp.trans
  refine le_of_sq_le_sq ?_ (mul_nonneg pos.le
    (div_nonneg (scale_pos _).le (pP_pos_V u).le))
  rw [mul_pow, c.dist_sq_show, hsize]
  have hw : len X ≤ (actSlot c.q).width := (Cut.len_le_vol X).trans_eq c.vol
  calc
    _ ≤ (actSlot c.q).width * (scale c.q / u.P) ^ 2 * (actSlot c.q).width := by
      have := len_nonneg X
      have := pos
      gcongr
    _ = _ := by ring
end Conjectures.Bsd.ShaActivationLower.Scene
