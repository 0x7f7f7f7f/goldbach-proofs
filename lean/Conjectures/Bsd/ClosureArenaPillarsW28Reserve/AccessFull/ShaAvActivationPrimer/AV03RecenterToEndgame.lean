import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV02SceneSiteToRailing

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
ShaAV/SF/Activation on the exact-price model.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAvActivationPrimer
open Conjectures.Bsd.ShaAccessExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

variable {u : ParamV} {d : ActDataV u}
local instance DNF3 (a : ActDataV u) : NumberField a.K := a.nf
local instance DGal3 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance DHidx3 (a : ActDataV u) : NSA.HIdx a.S := a.idx


section Motion
variable {C : Stage} [C.Full] {V : C.Obj} (f : Stage.Obj.Hom V V)

open Classical in
def warpIso : RIso V.Cut V.Cut :=
  if h : Function.Bijective f then homRIso h else 1

lemma warpIso_of_bijective (h : Function.Bijective f) : warpIso f = homRIso h := by
  rw [warpIso, dif_pos h]

variable [FlagTheory.{1}]

def warp : F V.Cut → F V.Cut := pushF (warpIso f)
def unwarp : F V.Cut → F V.Cut := pushF (warpIso f).symm

variable (x y : F V.Cut)

lemma cut_warp (t : ℝ) : cut (warp f x) t = warpIso f (cut x t) :=
  push_cut (riso_toPush (warpIso f)) x t

lemma cut_unwarp (t : ℝ) : cut (unwarp f x) t = (warpIso f).symm (cut x t) :=
  push_cut (riso_toPush (warpIso f).symm) x t

lemma cut_warp_of_bijective (hf : Function.Bijective f) (t : ℝ) :
    cut (warp f x) t = f.map (cut x t) := by
  rw [cut_warp, warpIso_of_bijective f hf]
  rfl

lemma cut_unwarp_of_bijective (hf : Function.Bijective f) (t : ℝ) :
    cut (unwarp f x) t = f.comap (cut x t) := by
  rw [cut_unwarp, warpIso_of_bijective f hf]
  rfl

lemma warp_unwarp : warp f (unwarp f x) = x := by
  refine cut_ext' fun t => ?_
  rw [cut_warp, cut_unwarp]
  exact (warpIso f).toOrderIso.apply_symm_apply _

lemma unwarp_warp : unwarp f (warp f x) = x := by
  refine cut_ext' fun t => ?_
  rw [cut_unwarp, cut_warp]
  exact (warpIso f).toOrderIso.symm_apply_apply _

lemma dist_warp : dist (warp f x) (warp f y) = dist x y :=
  (riso_isometry_push (X := F V.Cut) (Y := F V.Cut) (warpIso f)).dist_eq x y

lemma dist_unwarp : dist (unwarp f x) (unwarp f y) = dist x y :=
  (riso_isometry_push (X := F V.Cut) (Y := F V.Cut) (warpIso f).symm).dist_eq x y

lemma warp_zero : warp f 0 = 0 :=
  push_zero' (X := F V.Cut) (Y := F V.Cut) (riso_toPush (warpIso f))

lemma unwarp_zero : unwarp f 0 = 0 :=
  push_zero' (X := F V.Cut) (Y := F V.Cut) (riso_toPush (warpIso f).symm)

lemma warp_shift (r : ℝ) : warp f (shift x r) = shift (warp f x) r :=
  push_shift' (X := F V.Cut) (Y := F V.Cut) (riso_toPush (warpIso f)) x r

lemma unwarp_shift (r : ℝ) : unwarp f (shift x r) = shift (unwarp f x) r :=
  push_shift' (X := F V.Cut) (Y := F V.Cut) (riso_toPush (warpIso f).symm) x r

lemma size_warp : size (warp f x) = size x := by
  change dist _ 0 = dist _ 0
  rw [← warp_zero f, dist_warp, warp_zero]

lemma size_unwarp : size (unwarp f x) = size x := by
  change dist _ 0 = dist _ 0
  rw [← unwarp_zero f, dist_unwarp, unwarp_zero]

lemma warp_eq (h : ∀ t, f.Stable (cut x t)) : warp f x = x := by
  refine cut_ext' fun t => ?_
  rw [cut_warp, warpIso]
  split
  · rename_i hf
    exact eq_of_len_eq (h t) (Stage.Obj.Hom.len_map_of_injective hf.1 _)
  · rfl

lemma unwarp_eq (h : ∀ t, f.Stable (cut x t)) : unwarp f x = x := by
  exact (congrArg (unwarp f) (warp_eq f x h).symm).trans (unwarp_warp f x)

lemma warp_gates {D : Script} (P : BAction D V) (g : D.Br → Gate) :
    warp (P.act (gatesFixed D g)) x = routeFixed P g x := by
  unfold warp
  rw [warpIso_of_bijective _ (act_gatesFixed_bijective P g)]
  rfl

lemma unwarp_gates {D : Script} (P : BAction D V) (g : D.Br → Gate) :
    unwarp (P.act (gatesFixed D g)) x = routeFixed P g⁻¹ x := by
  apply (riso_isometry_push (X := F V.Cut) (Y := F V.Cut)
    (warpIso (P.act (gatesFixed D g)))).injective
  change warp _ _ = warp _ _
  rw [warp_unwarp, warp_gates, ← routeFixed_mul, mul_inv_cancel, routeFixed_one]

end Motion

open Conjectures.Bsd.ShaWearFixed
open NSA

variable [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)

def label (w : WorkshopV d (scale c.q)) (N : ℕ) [hN : NeZero N] :
    Arr d.S (HFin (std N)) :=
  Buckets.arrComp (@Buckets.bucket N hN w.gauge.J) (Pas.hpGet w.gauge.port)

/-- On the selected blocks the input to the projection is the full cut.
On all other blocks the self restriction gives the bottom cut. -/
def rail (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N] (t : ℝ) : c.Cut :=
  c.S.web c.slot (c.label w N)
    (fun i => if t ≤ Mesh.tilt N i then none else some c.slot.val)

def offset (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N] : c.Flag :=
  assemble c.Flag (c.rail w N)

def mist : ℝ := √(scale c.q * u.P) / u.L ^ (0.03:ℝ)

def work (N : ℕ) [NeZero N] (Z : c.Flag) := cadd Z (c.depth N)

def ramp (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N] :=
  cadd (c.depth N) (c.offset w N)

def load (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N] (Z : c.Flag) :=
  cadd (c.work N Z) (c.offset w N)

def printFlag (N : ℕ) [NeZero N] (T : d.script.Bop) (Z : c.Flag) :=
  unwarp (c.P.act T) (c.work N Z)

def baseFlag (N : ℕ) [NeZero N] (Z : c.Flag) :=
  routeFixed c.P.toBAction (permV d c.l) (c.work N Z)

lemma idle {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s} {T} (h : SpecsV w J c.l s T) (zero : s.z = fun _ _ => d.arena.zero.zero)
    (N : ℕ) [NeZero N] (Z : c.Flag) :
    c.printFlag N T Z = c.baseFlag N Z := by
  rw [printFlag, show T = gatesFixed d.script (permV d c.l)⁻¹ from funext (h.idle zero),
    unwarp_gates, inv_inv]
  rfl

lemma Operator.unwarp_depth {w : WorkshopV d (scale c.q)} {T : d.script.Bop}
    (h : c.Operator w T) (N : ℕ) [NeZero N] :
    unwarp (c.P.act T) (c.depth N) = c.depth N :=
  unwarp_eq _ _ (c.stable_depth N h.rat)

lemma route_depth (g : d.script.Br → Gate) (N : ℕ) [NeZero N] :
    routeFixed c.P.toBAction g (c.depth N) = c.depth N := by
  rw [← warp_gates]
  exact warp_eq _ _ (c.stable_depth N (gatesFixed_rat _ g))

def normalized : c.State := dil (Real.sqrt u.base.h)⁻¹ (c.S.meter.read c.l.y)

def balance (X : c.Cut) : ℝ := c.critical.mass - c.critical.price X

variable (w : WorkshopV d (scale c.q)) (J : ArchKitV d.arena)

def EndMove (s : SwitchV d.arena c.M) (σ : d.script.Br) (X : d.script.R)
    (g : Gate) : Prop :=
  (∃ t, EndpointV w J c.l s σ t X ∧
    g = permV d c.l σ * c.l.shift (fun m => -(∑ i, s.β i m • t i))) ∨
  (X = Op.gate c.l.dummyGate ∧ ∃ f, g = c.l.shift f * c.l.dummyGate)

def AtEnds (Y : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X : d.script.Bop) (G : d.script.Br → Gate)
    (F : Finset d.script.Br),
    (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ F.card →
    (∀ σ, Eligible d.n c.l.safe (X σ)) →
    (∀ σ ∈ F, c.EndMove w J s σ (X σ) (G σ)) →
    dist (unwarp (c.P.act X) Y) (routeFixed c.P.toBAction G Y) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)

def AtPaths (x : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X X' : d.script.Bop),
    (∀ σ, CloseV w J c.l s (X σ) (X' σ)) →
    gap (unwarp (c.P.act X) x) (unwarp (c.P.act X') x) ≤ scale c.q / u.P ^ (2*Param.A)

variable [ShaOpsExactSupportsFull.PriceTheoryExact]

structure Primer (N : ℕ) [NeZero N] (Y Z : c.Flag) : Prop where
  pulse : c.PulseV Y
  correlation : (actSlot c.q).width / u.Y ≤
    pair (routeFixed c.P.toBAction (permV d c.l) (clip Y (-C0) C0)) (c.showFlag c.normalized)
  ends : c.AtEnds w J (clip Y (-C0) C0)
  close : dist Z (clip Y (-C0) C0) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)
  simple : Simple Z
  cap : InCap (-C0) C0 Z
  mask (t) : Mask c.S.toFoldedSqFull c.slot (cut Z t)
  fresh (t) : c.Fresh w (cut Z t)
  clean : ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧ ∀ t, c.Uncolored I c.l.mark.bits (cut Z t)
  cost : (∫ t in Ioc (-C0) C0, c.balance (cut Z t)) ≤ scale c.q * u.X
  paths : c.AtPaths w J (cadd Z (c.offset w N))

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer

local instance pNF3 {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance pGal3 {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal

class PrimerTheoryV [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact] : Prop where
  primer {u : ParamV} {d : ActDataV u} (c : SceneVExact d)
    (w : WorkshopV d (scale c.q)) (J : ArchKitV d.arena)
    (N : ℕ) [NeZero N] (fine : u.P ^ (100 * Param.A) ≤ (N : ℝ))
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
      ∃ Y Z, c.Primer w J N Y Z

end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

section Transfer
variable [FlagTheory.{1}]
variable {X Y : Type 1} [Flags X] [Flags Y]

lemma push_clip_exact {r : ℝ} {f : Obj X → Obj Y} (h : Push r f)
    (x : X) (a b : ℝ) : (push f (clip x a b) : Y) = clip (push f x) a b := by
  refine cut_ext' fun t => ?_
  rw [push_cut h, CutTheory.cut_clip, CutTheory.cut_clip, push_cut h]
  split_ifs
  · exact h.top
  · rfl
  · exact h.bot

lemma embed_push_chord {r : ℝ} {f : Obj X → Obj Y} (h : Embed r f)
    (x y : X) (t : unitInterval) :
    (push f (chord x y t) : Y) = chord (push f x) (push f y) t := by
  apply eq_chord
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.property.1 dist_nonneg)
    rw [embed_dist_push_sq h, dist_chord_left, mul_pow, mul_pow, embed_dist_push_sq h]
    exact le_of_eq (by ring)
  · refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr t.property.2) dist_nonneg)
    rw [embed_dist_push_sq h, dist_chord_right, mul_pow, mul_pow, embed_dist_push_sq h]
    exact le_of_eq (by ring)

lemma embed_push_cadd {r : ℝ} {f : Obj X → Obj Y} (h : Embed r f)
    (x y : X) : (push f (cadd x y) : Y) = cadd (push f x) (push f y) := by
  rw [cadd_eq, cadd_eq, push_dil' (embed_toPush h), embed_push_chord h]

variable {C : Stage} [C.Full] {V : C.Obj} (f : Stage.Obj.Hom V V)
variable (x y : F V.Cut)

lemma warp_clip (a b : ℝ) : warp f (clip x a b) = clip (warp f x) a b :=
  push_clip_exact (X := F V.Cut) (Y := F V.Cut) (riso_toPush (warpIso f)) x a b

lemma unwarp_clip (a b : ℝ) : unwarp f (clip x a b) = clip (unwarp f x) a b :=
  push_clip_exact (X := F V.Cut) (Y := F V.Cut) (riso_toPush (warpIso f).symm) x a b

lemma warp_cadd : warp f (cadd x y) = cadd (warp f x) (warp f y) :=
  embed_push_cadd (X := F V.Cut) (Y := F V.Cut) (riso_embed (warpIso f)) x y

lemma unwarp_cadd : unwarp f (cadd x y) = cadd (unwarp f x) (unwarp f y) :=
  embed_push_cadd (X := F V.Cut) (Y := F V.Cut) (riso_embed (warpIso f).symm) x y

variable {D : Script} (P : BAction D V) (g : D.Br → Gate)

lemma route_clip (a b : ℝ) :
    routeFixed P g (clip x a b) = clip (routeFixed P g x) a b := by
  rw [← warp_gates, ← warp_gates, warp_clip]

lemma route_cadd : routeFixed P g (cadd x y) = cadd (routeFixed P g x) (routeFixed P g y) := by
  rw [← warp_gates, ← warp_gates, ← warp_gates, warp_cadd]

lemma route_zero : routeFixed P g 0 = 0 := by rw [← warp_gates, warp_zero]

end Transfer

variable {u : ParamV} {d : ActDataV u} [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)

local instance NF32 (a : ActDataV u) : NumberField a.K := a.nf
local instance Gal32 (a : ActDataV u) : IsGalois ℚ a.K := a.gal

lemma screen_clip (w : FinEmb d.K d.arena.p) (x : c.Flag) (a b : ℝ) :
    c.screen w (clip x a b) = clip (c.screen w x) a b :=
  push_clip_exact (X := c.Flag) (Y := c.ScreenFlag w) (grade_toPush (c.screen_grade w)) x a b

lemma screen_dist (w : FinEmb d.K d.arena.p) (x y : c.Flag) :
    dist (c.screen w x) (c.screen w y) ^ 2 ≤ u.P * dist x y ^ 2 :=
  push_dist_sq_le (X := c.Flag) (Y := c.ScreenFlag w)
    (grade_toPush (c.screen_grade w)) x y

lemma work_move (N : ℕ) [NeZero N] (Z : c.Flag) :
    dist Z (c.work N Z) ≤ √(scale c.q) / u.L := by
  rw [work, dist_comm, dist_cadd_left]
  have k := c.cap_depth N
  have h := dist_mono_left k.1 k.2
  have hl := pL_pos_V u
  rw [anchor_zero, dist_comm, ← size, dist_comm, ← size, size_anchor,
    abs_of_nonneg (by positivity), show rate c.Flag = _ from
      (rate_F' _).trans c.vol, actSlot_width_eq, ← mul_div_assoc, mul_one] at h
  exact h.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_of_le_one_right (scale_pos c.q).le (by norm_num))) hl.le)

end Conjectures.Bsd.ShaAccessExact.SceneVExact
