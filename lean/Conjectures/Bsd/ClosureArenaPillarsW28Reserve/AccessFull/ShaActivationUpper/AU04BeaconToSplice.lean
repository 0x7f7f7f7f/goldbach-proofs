import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationUpper.AU03EndgameToLaunch

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/ShaFiniteness/Activation/Beacon, Mount, Transit, Canonical, Primed, Splice.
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

local instance au4NF {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance au4Gal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal
local instance au4Idx {u : ParamV} (d : ActDataV u) : HIdx d.S := d.idx

namespace Conjectures.Bsd.ShaActivationUpper
open Conjectures.Bsd.ShaActivationLower (pOne_lt_X pL_le_X pL_pos pConst_le_X pX_pos)
/-! ## Archimedean bounds for the error terms
The lower bounds on L and X come from the parameter of the fixed scene.
The first two estimates follow the proof in ShaActivationLower.Wedge.
-/
lemma const_le_L_rpow (p : Param) {c ε : ℝ} (hε : (1e-4 : ℝ) ≤ ε) (hc : c ≤ 1e90) :
    c ≤ p.L ^ ε := by
  have h1 : Real.exp 1e100 ≤ p.L := pExp_le_L p
  have h2 : (Real.exp 1e100) ^ ε ≤ p.L ^ ε :=
    Real.rpow_le_rpow (Real.exp_pos _).le h1 (by linarith)
  rw [← Real.exp_mul] at h2
  have h3 : 1e100 * ε + 1 ≤ Real.exp (1e100 * ε) := Real.add_one_le_exp _
  linarith

lemma div_L_rpow_le (p : Param) {a b : ℝ} (hdiff : (1e-4 : ℝ) ≤ b - a)
    {c : ℝ} (hc : c ≤ 1e90) :
    c / p.L ^ b ≤ 1 / p.L ^ a := by
  have hp : 0 < p.L := pL_pos p
  have ha : 0 < p.L ^ a := Real.rpow_pos_of_pos hp a
  have hsplit : p.L ^ b = p.L ^ a * p.L ^ (b - a) := by
    rw [← Real.rpow_add hp, add_sub_cancel]
  rw [hsplit, div_le_div_iff₀ (mul_pos ha (Real.rpow_pos_of_pos hp _)) ha, one_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left (const_le_L_rpow p hdiff hc) ha.le

lemma one_le_P (u : ParamV) : 1 ≤ u.P := by
  rw [pP_eq_bigP, bigP]
  exact Real.one_le_rpow (pOne_lt_X u.base).le (by positivity)

lemma X_pow_le_P (u : ParamV) : u.X ^ 100 ≤ u.P := by
  rw [pP_eq_bigP, bigP, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (pOne_lt_X u.base).le
    (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) u.dim])

lemma L_le_X_sq (u : ParamV) : u.L ≤ u.X ^ 2 := by
  have h : 100 ≤ u.X := pConst_le_X_V u (by norm_num)
  exact (pL_le_X u.base).trans <| (mul_le_mul_of_nonneg_right h (pX_pos_V u).le).trans_eq
    (pow_two u.X).symm

lemma L_le_P (u : ParamV) : u.L ≤ u.P :=
  (L_le_X_sq u).trans ((pow_le_pow_right₀ (pOne_lt_X u.base).le (by decide : 2 ≤ 100)).trans
    (X_pow_le_P u))

lemma frac_shift_bound (p : Param) {x a b k : ℝ} (hx : 0 ≤ x) (hk : k ≤ 1e90)
    (hl : 1e-4 ≤ b - a) : k * (x / p.L ^ b) ≤ x / p.L ^ a := by
  calc
    _ = x * (k / p.L ^ b) := by ring
    _ ≤ x * (1 / p.L ^ a) := mul_le_mul_of_nonneg_left (div_L_rpow_le p hl hk) hx
    _ = _ := by ring

lemma two_close (u : ParamV) {x y z : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (cy : y ^ 2 ≤ x / u.L ^ (0.1 : ℝ))
    (cz : z ≤ Real.sqrt x / u.L) :
    y + z ≤ Real.sqrt x / u.L ^ (0.04 : ℝ) := by
  have hp := pL_pos_V u
  have hl : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  have h1 : y ≤ Real.sqrt x / u.L ^ (0.05 : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt hx, ← Real.rpow_mul_natCast hp.le]
    norm_num at cy ⊢
    exact cy
  have h2 : z ≤ Real.sqrt x / u.L ^ (0.05 : ℝ) := by
    refine cz.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_)
    exact Real.rpow_le_self_of_one_le hl (by norm_num)
  exact (add_le_add h1 h2).trans <| by
    rw [← two_mul]
    exact frac_shift_bound u.base (Real.sqrt_nonneg _) (by norm_num) (by norm_num)

set_option maxRecDepth 4000 in
lemma small_bar (u : ParamV) {s x y : ℝ} (hs : 0 ≤ s)
    (h : x ≤ Real.sqrt s / u.L ^ (0.04 : ℝ)) (hx : 0 ≤ x)
    (d : y ^ 2 ≤ u.P * x ^ 2) :
    y ≤ Real.sqrt (s*u.P) / u.L ^ (0.03 : ℝ) := by
  have hp := pL_pos_V u
  have hp' : 0 < u.P := pP_pos_V u
  have hl : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  have r : Real.sqrt (s*u.P) / u.L ^ (0.04 : ℝ) ≤
      Real.sqrt (s*u.P) / u.L ^ (0.03 : ℝ) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  apply le_trans _ r
  apply le_of_sq_le_sq _ (by positivity)
  refine d.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) hp'.le).trans_eq ?_
  rw [div_pow, div_pow, Real.sq_sqrt hs, Real.sq_sqrt (mul_nonneg hs hp'.le)]
  ring

end Conjectures.Bsd.ShaActivationUpper

namespace Conjectures.Bsd.ShaActivationLower.Scene

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)

def baseFlag (N : ℕ) [NeZero N] (Z : c.Flag) :=
  routeFixed c.P.toBAction (permV d c.l) (c.work N Z)

lemma idle {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s} {T} (h : SpecsV w J c.l s T) (zero : s.z = fun _ _ => d.arena.zero.zero)
    (N : ℕ) [NeZero N] (Z : c.Flag) :
    c.printFlag N T Z = c.baseFlag N Z := by
  apply (isometry_warp (c.P.act T)).injective
  rw [printFlag, warp_unwarp, baseFlag,
    show T = gatesFixed d.script (permV d c.l)⁻¹ from funext (h.idle zero)]
  have eq (g : d.script.Br → Gate) (x : c.Flag) :
      warp (c.P.act (gatesFixed d.script g)) x = routeFixed c.P.toBAction g x := by
    apply PriceFixed.cut_ext'
    intro t
    rw [cut_warp (act_gatesFixed_bijective c.P.toBAction g), cut_routeFixed]
  rw [eq, ← routeFixed_mul, inv_mul_cancel, routeFixed_one]

lemma work_move (N : ℕ) [NeZero N] (Z : c.Flag) :
    dist Z (c.work N Z) ≤ Real.sqrt (scale c.q) / u.L := by
  rw [work, dist_comm, dist_cadd_left]
  have k := c.cap_depth N
  have h := dist_mono_left k.1 k.2
  rw [anchor_zero, dist_comm, ← size, dist_comm, ← size, size_anchor,
    abs_of_nonneg (one_div_nonneg.mpr (pL_pos_V u).le)] at h
  have rate_eq : rate c.Flag = (actSlot c.q).width :=
    (PriceFixed.rate_F' c.Cut).trans c.vol
  rw [rate_eq, actSlot_width_eq, ← div_eq_mul_one_div] at h
  refine h.trans <| div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (pL_pos_V u).le
  exact mul_le_of_le_one_right (scale_pos _).le (by norm_num)

lemma close_work {N : ℕ} [NeZero N] {Y Z : c.Flag}
    (close : dist Z (clip Y (-C0) C0) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)) :
    dist (clip Y (-C0) C0) (c.work N Z) ≤ Real.sqrt (scale c.q) / u.L^(0.04:ℝ) := by
  refine (dist_triangle _ Z _).trans ?_
  rw [dist_comm _ Z]
  exact two_close u (scale_pos _).le dist_nonneg dist_nonneg close (c.work_move N Z)

lemma iris_small (m : FinEmb d.K d.arena.p) {x y : c.Flag}
    (h : dist x y ≤ Real.sqrt (scale c.q) / u.L ^ (0.04 : ℝ)) :
    dist (c.screen m x) (c.screen m y) ≤ c.mist :=
  small_bar u (scale_pos _).le h dist_nonneg (c.screen_dist_sq m x y)

end Conjectures.Bsd.ShaActivationLower.Scene
