import Conjectures.Bsd.S1P751XtrLiveScores.M05b1LabChannels

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Curve bending, integral rays, Reel, Bits, Horn, and Wave (part 2). -/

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
open LabCore LabCore.Lab
open scoped Classical

namespace LabCore.Lab

/-! ## 3. Curve Bending, Integral Rays, Reel, Bits, Horn, and Wave -/

section BendAndWave
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {p : G.R} {X X' Y Y' Z Z' : E.Ray}

def Curve.flip (f : Curve G) : Curve G where
  run x := -f.run (-x)
  mono _ _ h := neg_le_neg (f.mono (neg_le_neg h))
  mod _ h := mod_neg (f.mod (mod_neg h))
  internal P u hu :=
    unaryInternal_M05b (fun x : ℝ => -x)
      (f.internal P _ (unaryInternal_M05b (fun x : ℝ => -x) hu))

@[simp] theorem Curve.flip_run (f : Curve G) (x : Hy ℝ) : f.flip x = -f (-x) := rfl

structure Curve.Gentle (p : G.R) (f : Curve G) (d : Hy ℝ) : Prop where
  lip {x y} (h : x ≤ y) : f y - f x ≤ d * (y - x)
  small : W1.Grow p.val d 1
  zero : W1.Grow p.val (f 0) 1

namespace Curve.Gentle
variable {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d)
include h

theorem nn : 0 ≤ d := by
  have h1 := h.lip (show (0 : Hy ℝ) ≤ 1 by norm_num)
  have h2 := f.mono (show (0 : Hy ℝ) ≤ 1 by norm_num)
  linarith

theorem mod : G.Mod d := mod_of_grow h.small (mod_mem p.property)

theorem flip : f.flip.Gentle p d where
  lip k := by simp only [Curve.flip_run]; linarith [h.lip (neg_le_neg k)]
  small := h.small
  zero := by rw [Curve.flip_run, neg_zero]; exact grow_of_abs_le h.zero (by rw [abs_neg])

def rest : Curve G where
  run x := d * x - f x
  mono _ _ k := by linarith [h.lip k]
  mod _ m := mod_sub (mod_mul h.mod m) (f.mod m)
  internal P u hu := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y)
    (ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y) (internalConst P.obj (B := fixed ℝ) d) hu)
    (f.internal P u hu)

theorem rest_run (x : Hy ℝ) : h.rest x = d * x - f x := rfl

theorem rest_gentle : h.rest.Gentle p d where
  lip k := by rw [rest_run, rest_run]; linarith [f.mono k]
  small := h.small
  zero := by rw [rest_run, mul_zero, zero_sub]; exact grow_of_abs_le h.zero (by rw [abs_neg])

theorem small_res : W1.Grow p.val (res G d).val 1 :=
  grow_of_mod_grow h.mod h.small

theorem lip_sq (x y : Hy ℝ) : (f x - f y) ^ 2 ≤ d ^ 2 * (x - y) ^ 2 := by
  rw [← mul_pow, sq_le_sq]
  rcases le_total x y with k | k
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (f.mono k))]
    have h1 := h.lip k
    rw [abs_mul, abs_of_nonneg h.nn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr k)]
    exact h1
  · rw [abs_of_nonneg (sub_nonneg.mpr (f.mono k)), abs_mul, abs_of_nonneg h.nn,
      abs_of_nonneg (sub_nonneg.mpr k)]
    exact h.lip k

theorem pair (X Z : E.Ray) :
    (X.bend f).pair Z + (X.bend h.rest).pair Z = res G d * X.pair Z := by
  unfold Ray.pair
  rw [← E.mean_add (E.ray_pair_approx (X.bend f) Z) (E.ray_pair_approx (X.bend h.rest) Z),
    ← E.mean_mul (res G d) (E.ray_pair_approx X Z)]
  congr 1; funext w
  obtain ⟨F, x, z, _⟩ := flagFrame (X w) (Z w)
  let xf : F.Code ((X.bend f) w) := x.combine x (fun u _ => f u)
    ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
  let xr : F.Code ((X.bend h.rest) w) := x.combine x (fun u _ => h.rest u)
    ⟨fun hk _ => h.rest.mono hk, fun hk _ => h.rest.mod hk, fun P u _ hu _ => h.rest.internal P u hu⟩
  rw [xf.pair z, xr.pair z, x.pair z,
    ← hsum_add F.small (frame_code_pair_approx xf z) (frame_code_pair_approx xr z),
    ← hsum_mul_left F.small (res G d) (frame_code_pair_approx x z)]
  congr 1; funext i
  have hrf : xf.res i + xr.res i = res G d * x.res i := by
    have hm1 : G.Mod (f (x.val i)) := f.mod (x.mod i)
    have hm2 : G.Mod (d * x.val i - f (x.val i)) := h.rest.mod (x.mod i)
    change res G (f (x.val i)) + res G (d * x.val i - f (x.val i)) = res G d * res G (x.val i)
    rw [← res_add_of_mod hm1 hm2, add_sub_cancel, res_mul_of_mod h.mod (x.mod i)]
  have hlin : (xf.res i + xr.res i) * z.res i * F.mass i = (res G d * x.res i) * z.res i * F.mass i := by
    rw [hrf]
  linarith

theorem pair_flip (X Z : E.Ray) :
    (X.bend f.flip).pair Z + (X.bend h.rest.flip).pair Z = res G d * X.pair Z := by
  unfold Ray.pair
  rw [← E.mean_add (E.ray_pair_approx (X.bend f.flip) Z) (E.ray_pair_approx (X.bend h.rest.flip) Z),
    ← E.mean_mul (res G d) (E.ray_pair_approx X Z)]
  congr 1; funext w
  obtain ⟨F, x, z, _⟩ := flagFrame (X w) (Z w)
  let xf : F.Code ((X.bend f.flip) w) := x.combine x (fun u _ => f.flip u)
    ⟨fun hk _ => f.flip.mono hk, fun hk _ => f.flip.mod hk, fun P u _ hu _ => f.flip.internal P u hu⟩
  let xr : F.Code ((X.bend h.rest.flip) w) := x.combine x (fun u _ => h.rest.flip u)
    ⟨fun hk _ => h.rest.flip.mono hk, fun hk _ => h.rest.flip.mod hk, fun P u _ hu _ => h.rest.flip.internal P u hu⟩
  rw [xf.pair z, xr.pair z, x.pair z,
    ← hsum_add F.small (frame_code_pair_approx xf z) (frame_code_pair_approx xr z),
    ← hsum_mul_left F.small (res G d) (frame_code_pair_approx x z)]
  congr 1; funext i
  have hrf : xf.res i + xr.res i = res G d * x.res i := by
    have hm1 : G.Mod (-f (-x.val i)) := f.flip.mod (x.mod i)
    have hm2 : G.Mod (-(d * -x.val i - f (-x.val i))) := h.rest.flip.mod (x.mod i)
    change res G (-f (-x.val i)) + res G (-(d * -x.val i - f (-x.val i))) = res G d * res G (x.val i)
    rw [← res_add_of_mod hm1 hm2,
      show -f (-x.val i) + -(d * -x.val i - f (-x.val i)) = d * x.val i by ring,
      res_mul_of_mod h.mod (x.mod i)]
  have hlin : (xf.res i + xr.res i) * z.res i * F.mass i = (res G d * x.res i) * z.res i * F.mass i := by
    rw [hrf]
  linarith

end Curve.Gentle

theorem Ray.Near.bend {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d) (e : Ray.Near p X Y) :
    Ray.Near p (X.bend f) (Y.bend f) := by
  have u : (X.bend f).d2 (Y.bend f) ≤ res G d ^ 2 * X.d2 Y := by
    unfold Ray.d2
    rw [← E.mean_mul (res G d ^ 2) (E.ray_d2_approx X Y)]
    refine E.mean_mono (E.ray_d2_approx (X.bend f) (Y.bend f))
      (approx_mul (res G d ^ 2) (E.ray_d2_approx X Y)) fun w => ?_
    obtain ⟨F, x, y, _⟩ := flagFrame (X w) (Y w)
    let xf : F.Code ((X.bend f) w) := x.combine x (fun u _ => f u)
      ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
    let yf : F.Code ((Y.bend f) w) := y.combine y (fun u _ => f u)
      ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
    have hsq_app {A B : Flag (E.V w)} (a : F.Code A) (b : F.Code B) :
        ∃ u, Approx (fun i => (a.res i - b.res i) ^ 2 * F.mass i) u := by
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx a a) (frame_code_pair_approx b b))
        (approx_mul 2 (frame_code_pair_approx a b))
      refine ⟨u, fun i => ?_⟩
      have heq : (a.res i - b.res i) ^ 2 * F.mass i =
          a.res i * a.res i * F.mass i + b.res i * b.res i * F.mass i -
          2 * (a.res i * b.res i * F.mass i) := by ring
      dsimp only; rw [heq]; exact hu i
    rw [flag_d_sq_pair, flag_d_sq_code xf yf, flag_d_sq_pair, flag_d_sq_code x y,
      ← hsum_mul_left F.small (res G d ^ 2) (hsq_app x y)]
    refine hsum_le F.small (hsq_app xf yf) (approx_mul (res G d ^ 2) (hsq_app x y)) fun i => ?_
    have hlip : (xf.res i - yf.res i) ^ 2 ≤ res G d ^ 2 * (x.res i - y.res i) ^ 2 := by
      have h1 := h.lip_sq (x.val i) (y.val i)
      have h2 := res_mono (mod_pow2 (mod_sub (f.mod (x.mod i)) (f.mod (y.mod i))))
        (mod_mul (mod_pow2 h.mod) (mod_pow2 (mod_sub (x.mod i) (y.mod i)))) h1
      rwa [res_pow2_of_mod (mod_sub (f.mod (x.mod i)) (f.mod (y.mod i))),
        res_sub_of_mod (f.mod (x.mod i)) (f.mod (y.mod i)),
        res_mul_of_mod (mod_pow2 h.mod) (mod_pow2 (mod_sub (x.mod i) (y.mod i))),
        res_pow2_of_mod h.mod, res_pow2_of_mod (mod_sub (x.mod i) (y.mod i)),
        res_sub_of_mod (x.mod i) (y.mod i)] at h2
    have hm := F.mass_nonneg i
    nlinarith
  have hm_d2 : (res G d ^ 2 * X.d2 Y).val = (res G d).val * (res G d).val * (X.d2 Y).val := by
    have hsq : (res G d ^ 2).val = (res G d).val * (res G d).val := by rw [sq]; rfl
    change (res G d ^ 2).val * (X.d2 Y).val = _; rw [hsq]
  exact much_of_le ((X.bend f).d2_nonneg (Y.bend f)) u
    (by rw [hm_d2, mul_comm]; exact much_mul_grow e (grow_mul h.small_res h.small_res))

theorem Ray.Mild.bend {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d) (m : X.Mild p) :
    (X.bend f).Mild p := by
  have mz : G.Mod (f 0) := f.mod (mod_zero G)
  have u : (X.bend f).energy ≤ 2 * (res G d ^ 2 * X.energy + res G (f 0) ^ 2) := by
    unfold Ray.energy Ray.pair
    have ha1 := approx_mul (res G d ^ 2) (E.ray_pair_approx X X)
    have ha2 := approx_mul (res G (f 0) ^ 2) E.dim_approx
    have hmean_c : 2 * (res G d ^ 2 * E.mean (fun w => Flag.pairCuts (X w).cut (X w).cut) + res G (f 0) ^ 2) =
        E.mean (fun w => 2 * (res G d ^ 2 * Flag.pairCuts (X w).cut (X w).cut + res G (f 0) ^ 2 * (E.V w).dim)) := by
      rw [E.mean_mul 2 (approx_add ha1 ha2), E.mean_add ha1 ha2, E.mean_mul (res G d ^ 2) (E.ray_pair_approx X X),
        E.mean_const_dim]
    rw [hmean_c]
    refine E.mean_mono (E.ray_pair_approx (X.bend f) (X.bend f)) (approx_mul 2 (approx_add ha1 ha2)) fun w => ?_
    obtain ⟨F, x, _, _⟩ := flagFrame (X w) (X w)
    let xf : F.Code ((X.bend f) w) := x.combine x (fun u _ => f u)
      ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
    have hf1 := approx_mul (res G d ^ 2) (frame_code_pair_approx x x)
    have hf2 := approx_mul (res G (f 0) ^ 2) (frame_mass_approx F)
    rw [xf.pair xf, x.pair x, ← F.sum_mass,
      ← hsum_mul_left F.small (res G d ^ 2) (frame_code_pair_approx x x),
      ← hsum_mul_left F.small (res G (f 0) ^ 2) (frame_mass_approx F),
      ← hsum_add F.small hf1 hf2,
      ← hsum_mul_left F.small 2 (approx_add hf1 hf2)]
    refine hsum_le F.small (frame_code_pair_approx xf xf) (approx_mul 2 (approx_add hf1 hf2)) fun i => ?_
    have h1 := h.lip_sq (x.val i) 0
    rw [sub_zero] at h1
    have h2 := res_mono (mod_pow2 (mod_sub (f.mod (x.mod i)) mz))
      (mod_mul (mod_pow2 h.mod) (mod_pow2 (x.mod i))) h1
    rw [res_pow2_of_mod (mod_sub (f.mod (x.mod i)) mz), res_sub_of_mod (f.mod (x.mod i)) mz,
      res_mul_of_mod (mod_pow2 h.mod) (mod_pow2 (x.mod i)), res_pow2_of_mod h.mod, res_pow2_of_mod (x.mod i)] at h2
    have hm := F.mass_nonneg i
    have hxf : xf.res i = res G (f (x.val i)) := rfl
    have hsq := sq_nonneg (res G (f (x.val i)) - 2 * res G (f 0))
    change xf.res i * xf.res i * F.mass i ≤ 2 * (res G d ^ 2 * (x.res i * x.res i * F.mass i) + res G (f 0) ^ 2 * F.mass i)
    rw [hxf]
    have h2' : (res G (f (x.val i)) - res G (f 0)) * (res G (f (x.val i)) - res G (f 0)) ≤
        (res G d * res G d) * (res G (x.val i) * res G (x.val i)) := by simpa only [sq] using h2
    have hsq' : 0 ≤ (res G (f (x.val i)) - 2 * res G (f 0)) * (res G (f (x.val i)) - 2 * res G (f 0)) := by
      simpa only [sq] using hsq
    have hxres : x.res i = res G (x.val i) := rfl
    have h2f : res G (f (x.val i)) * res G (f (x.val i)) ≤
        2 * (res G d ^ 2 * (x.res i * x.res i) + res G (f 0) ^ 2) := by
      have hd_sq : res G d ^ 2 = res G d * res G d := sq _
      have h0sq : res G (f 0) ^ 2 = res G (f 0) * res G (f 0) := sq _
      rw [hxres, hd_sq, h0sq]; nlinarith only [h2', hsq']
    have hmul := mul_le_mul_of_nonneg_right h2f hm
    nlinarith only [hmul]
  have hs0 : W1.Grow p.val (res G (f 0)).val 1 := grow_of_mod_grow mz h.zero
  have hv_rhs : (2 * (res G d ^ 2 * X.energy + res G (f 0) ^ 2)).val =
      2 * ((res G d).val * (res G d).val * X.energy.val + (res G (f 0)).val * (res G (f 0)).val) := by
    change 2 * ((res G d ^ 2).val * X.energy.val + (res G (f 0) ^ 2).val) = _
    have hsq1 : (res G d ^ 2).val = (res G d).val * (res G d).val := by rw [sq]; rfl
    have hsq2 : (res G (f 0) ^ 2).val = (res G (f 0)).val * (res G (f 0)).val := by rw [sq]; rfl
    rw [hsq1, hsq2]
  exact grow_of_le (Ray.energy_nonneg _) u
    (by rw [hv_rhs]; exact grow_mul_nat 2 (grow_add (grow_mul (grow_mul h.small_res h.small_res) m) (grow_mul hs0 hs0)))

theorem Ray.Opp.bend {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d) (o : Ray.Opp p X X') :
    Ray.Opp p (X.bend f) (X'.bend f.flip) := by
  refine ⟨Ray.Mild.bend h o.fst, Ray.Mild.bend h.flip o.snd, Ray.near_zero.mpr ?_⟩
  have u : (X.bend f + X'.bend f.flip).energy ≤ res G d ^ 2 * (X + X').energy := by
    unfold Ray.energy Ray.pair
    rw [← E.mean_mul (res G d ^ 2) (E.ray_pair_approx (X + X') (X + X'))]
    refine E.mean_mono (E.ray_pair_approx (X.bend f + X'.bend f.flip) (X.bend f + X'.bend f.flip))
      (approx_mul (res G d ^ 2) (E.ray_pair_approx (X + X') (X + X'))) fun w => ?_
    obtain ⟨F, x, x', _⟩ := flagFrame (X w) (X' w)
    let xf : F.Code ((X.bend f) w) := x.combine x (fun u _ => f u)
      ⟨fun hk _ => f.mono hk, fun hk _ => f.mod hk, fun P u _ hu _ => f.internal P u hu⟩
    let x'f : F.Code ((X'.bend f.flip) w) := x'.combine x' (fun u _ => f.flip u)
      ⟨fun hk _ => f.flip.mono hk, fun hk _ => f.flip.mod hk, fun P u _ hu _ => f.flip.internal P u hu⟩
    change R12EngineLift.Flag.pairCuts (flagAdd ((X.bend f) w) ((X'.bend f.flip) w)).cut
        (flagAdd ((X.bend f) w) ((X'.bend f.flip) w)).cut ≤
      res G d ^ 2 * R12EngineLift.Flag.pairCuts (flagAdd (X w) (X' w)).cut (flagAdd (X w) (X' w)).cut
    rw [(xf.add x'f).pair (xf.add x'f), (x.add x').pair (x.add x'),
      ← hsum_mul_left F.small (res G d ^ 2) (frame_code_pair_approx (x.add x') (x.add x'))]
    refine hsum_le F.small (frame_code_pair_approx (xf.add x'f) (xf.add x'f))
      (approx_mul (res G d ^ 2) (frame_code_pair_approx (x.add x') (x.add x'))) fun i => ?_
    have h1 := h.lip_sq (x.val i) (-x'.val i)
    rw [sub_neg_eq_add] at h1
    have h2 := res_mono (mod_pow2 (mod_sub (f.mod (x.mod i)) (f.mod (mod_neg (x'.mod i)))))
      (mod_mul (mod_pow2 h.mod) (mod_pow2 (mod_add (x.mod i) (x'.mod i)))) h1
    rw [res_pow2_of_mod (mod_sub (f.mod (x.mod i)) (f.mod (mod_neg (x'.mod i)))),
      res_sub_of_mod (f.mod (x.mod i)) (f.mod (mod_neg (x'.mod i))),
      res_mul_of_mod (mod_pow2 h.mod) (mod_pow2 (mod_add (x.mod i) (x'.mod i))),
      res_pow2_of_mod h.mod, res_pow2_of_mod (mod_add (x.mod i) (x'.mod i)),
      res_add_of_mod (x.mod i) (x'.mod i)] at h2
    have hadd1 : (xf.add x'f).res i = res G (f (x.val i)) - res G (f (-x'.val i)) := by
      change res G (f (x.val i) + -f (-x'.val i)) = _
      rw [← sub_eq_add_neg, res_sub_of_mod (f.mod (x.mod i)) (f.mod (mod_neg (x'.mod i)))]
    have hadd2 : (x.add x').res i = x.res i + x'.res i := res_add_of_mod (x.mod i) (x'.mod i)
    change (xf.add x'f).res i * (xf.add x'f).res i * F.mass i ≤
      res G d ^ 2 * ((x.add x').res i * (x.add x').res i * F.mass i)
    rw [hadd1, hadd2]
    have h2' : (res G (f (x.val i)) - res G (f (-x'.val i))) * (res G (f (x.val i)) - res G (f (-x'.val i))) ≤
        (res G d * res G d) * ((res G (x.val i) + res G (x'.val i)) * (res G (x.val i) + res G (x'.val i))) := by
      simpa only [sq] using h2
    have hd_sq : res G d ^ 2 = res G d * res G d := sq _
    have hxres : x.res i = res G (x.val i) := rfl
    have hx'res : x'.res i = res G (x'.val i) := rfl
    have hm := F.mass_nonneg i
    have hmul := mul_le_mul_of_nonneg_right h2' hm
    rw [hd_sq, hxres, hx'res]; nlinarith only [hmul]
  have hm_eq : (res G d ^ 2 * (X + X').energy).val = (res G d).val * (res G d).val * (X + X').energy.val := by
    have hsq : (res G d ^ 2).val = (res G d).val * (res G d).val := by rw [sq]; rfl
    change (res G d ^ 2).val * (X + X').energy.val = _; rw [hsq]
  exact much_of_le (Ray.energy_nonneg _) u
    (by rw [hm_eq, mul_comm]; exact much_mul_grow (Ray.near_zero.mp o.cancel) (grow_mul h.small_res h.small_res))

theorem Ray.Splits.bend_l {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d)
    (o : Ray.Opp p X X') (m : Z.Mild p) (s : Ray.Splits p Z X X') :
    Ray.Splits p (Z.bend f) X X' := by
  have hb : W1.AlmostEq p.val (((Z.bend f).pair X + (Z.bend f).pair X').val +
      ((Z.bend h.rest).pair X + (Z.bend h.rest).pair X').val) 0 := by
    have heq : ((Z.bend f).pair X + (Z.bend f).pair X') + ((Z.bend h.rest).pair X + (Z.bend h.rest).pair X') =
        res G d * (Z.pair X + Z.pair X') := by
      have h1 := h.pair Z X; have h2 := h.pair Z X'; linarith
    have hv : ((Z.bend f).pair X + (Z.bend f).pair X').val + ((Z.bend h.rest).pair X + (Z.bend h.rest).pair X').val =
        (res G d).val * (Z.pair X + Z.pair X').val := congrArg Subtype.val heq
    rw [hv]; simpa only [mul_zero] using almostEq_mul_left h.small_res s
  have h1 := o.upper (Ray.Mild.bend h m)
  have h2 := o.upper (Ray.Mild.bend h.rest_gentle m)
  have hlo : W1.AlmostLE p.val 0 ((Z.bend f).pair X + (Z.bend f).pair X').val := by
    have h3 := almostLE_trans (almostLE_of_almostEq (almostEq_symm hb)) (almostLE_add (almostLE_refl _ _) h2)
    simpa only [add_zero] using h3
  exact almostEq_of_le_le h1 hlo

theorem Ray.Splits.bend_r {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d)
    (o : Ray.Opp p X X') (m : Z.Mild p) (s : Ray.Splits p Z X X') :
    Ray.Splits p Z (X.bend f) (X'.bend f.flip) := by
  have hb : W1.AlmostEq p.val ((Z.pair (X.bend f) + Z.pair (X'.bend f.flip)).val +
      (Z.pair (X.bend h.rest) + Z.pair (X'.bend h.rest.flip)).val) 0 := by
    have heq : (Z.pair (X.bend f) + Z.pair (X'.bend f.flip)) +
        (Z.pair (X.bend h.rest) + Z.pair (X'.bend h.rest.flip)) =
        res G d * (X.pair Z + X'.pair Z) := by
      rw [Z.pair_comm (X.bend f), Z.pair_comm (X'.bend f.flip),
        Z.pair_comm (X.bend h.rest), Z.pair_comm (X'.bend h.rest.flip)]
      have h1 := h.pair X Z; have h2 := h.pair_flip X' Z; linarith
    have hv : (Z.pair (X.bend f) + Z.pair (X'.bend f.flip)).val +
        (Z.pair (X.bend h.rest) + Z.pair (X'.bend h.rest.flip)).val =
        (res G d).val * (X.pair Z + X'.pair Z).val := congrArg Subtype.val heq
    rw [hv]; simpa only [mul_zero] using almostEq_mul_left h.small_res s.eq
  have h1 := (o.bend h).upper m
  have h2 := (o.bend h.rest_gentle).upper m
  have hlo : W1.AlmostLE p.val 0 (Z.pair (X.bend f) + Z.pair (X'.bend f.flip)).val := by
    have h3 := almostLE_trans (almostLE_of_almostEq (almostEq_symm hb)) (almostLE_add (almostLE_refl _ _) h2)
    simpa only [add_zero] using h3
  exact almostEq_of_le_le h1 hlo

theorem Bay.Cal.bend {F : Bay E p} {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d) (m : F.Cal X) :
    F.Cal (X.bend f) :=
  ⟨Ray.Mild.bend h m.mild, fun a => (m.splits a).bend_l h (F.beam a).opp m.mild⟩

theorem Bay.Beam.bend {F : Bay E p} {f : Curve G} {d : Hy ℝ} (h : f.Gentle p d) (b : F.Beam X X') :
    F.Beam (X.bend f) (X'.bend f.flip) :=
  ⟨b.fst.bend h, b.snd.bend h.flip, fun t => (b.splits t).bend_r h b.opp t.mild⟩

def Ray.Integral (X : E.Ray) : Prop := ∀ w, (X w).integral
def Ray.ZBox (X : E.Ray) (r : Hy ℤ) : Prop := ∀ w, (X w).ZOn (-r) r
def Ray.Whole (p : G.R) (X : E.Ray) : Prop :=
  ∃ r : Hy ℤ, 0 ≤ r ∧ W1.Grow p.val (hintToReal r) 1 ∧ X.ZBox r

theorem Ray.ZBox.mono {r s : Hy ℤ} (h : X.ZBox r) (m : r ≤ s) : X.ZBox s := fun w =>
  ⟨(h w).integral,
   fun ht => (h w).within.low (ht.trans (hintToReal_mono (hint_neg_le_neg m))),
   fun ht => (h w).within.high ((hintToReal_mono m).trans_lt ht)⟩

theorem Ray.ZBox.add {r s : Hy ℤ} (h : X.ZBox r) (k : Y.ZBox s) : (X + Y).ZBox (r + s) := fun w => by
  have hz := flagAdd_zOn (h w) (k w)
  have hneg : -(r + s) = -r + -s := by
    obtain ⟨j, fr, fs, rfl, rfl⟩ := hy_pair_germ r s
    change hyMap Neg.neg (hyMap₂ (· + ·) _ _) = hyMap₂ (· + ·) (hyMap Neg.neg _) (hyMap Neg.neg _)
    rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => Int.neg_add)
  rwa [← hneg] at hz

theorem Ray.ZBox.zero : (0 : E.Ray).ZBox 0 := fun w =>
  ⟨fun t => by
    change (if ceilR t ≤ 0 then (⊤ : (E.V w).Sub) else ⊥) = if t ≤ 0 then ⊤ else ⊥
    have hiff : t ≤ 0 ↔ ceilR t ≤ 0 := by
      obtain ⟨j, ft, rfl⟩ := hy_single_germ t
      rw [show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
      change hyPred₂ (· ≤ ·) _ _ ↔ hyPred₂ (· ≤ ·) (hyMap (fun z : ℤ => (z : ℝ)) (hyMap (fun r : ℝ => ⌈r⌉) _)) _
      rw [hyMap_germ, hyMap_germ, hyPred₂_iff, hyPred₂_iff]
      exact ⟨fun h => h.mono fun _ hk => by exact_mod_cast Int.ceil_le.mpr hk,
        fun h => h.mono fun _ hk => (Int.le_ceil _).trans (by exact_mod_cast hk)⟩
    by_cases h0 : t ≤ 0
    · rw [ite_eq_left (hiff.mp h0), ite_eq_left h0]
    · rw [ite_eq_right (mt hiff.mpr h0), ite_eq_right h0],
   ⟨fun ht => by
      change (if _ ≤ 0 then (⊤ : (E.V w).Sub) else ⊥) = ⊤
      rw [neg_zero, hintToReal_zero] at ht; exact ite_eq_left ht,
    fun ht => by
      change (if _ ≤ 0 then (⊤ : (E.V w).Sub) else ⊥) = ⊥
      rw [hintToReal_zero] at ht; exact ite_eq_right (not_le.mpr ht)⟩⟩

theorem Ray.Whole.zero : (0 : E.Ray).Whole p :=
  ⟨0, le_rfl, by rw [hintToReal_zero]; exact grow_zero p.val, Ray.ZBox.zero⟩

theorem Ray.Whole.add (h : X.Whole p) (k : Y.Whole p) : (X + Y).Whole p := by
  obtain ⟨r, nr, mr, hr⟩ := h; obtain ⟨s, ns, ms, hs⟩ := k
  exact ⟨r + s, hint_add_nonneg nr ns, by rw [hintToReal_add]; exact grow_add mr ms, hr.add hs⟩

theorem Ray.Whole.fits (h : X.Whole p) (k : Y.Whole p) :
    ∃ r : Hy ℤ, 0 ≤ r ∧ W1.Grow p.val (hintToReal r) 1 ∧ X.ZBox r ∧ Y.ZBox r := by
  obtain ⟨r, nr, mr, hr⟩ := h; obtain ⟨s, ns, ms, hs⟩ := k
  rcases le_total r s with e | e
  · exact ⟨s, ns, ms, hr.mono e, hs⟩
  · exact ⟨r, nr, mr, hr, hs.mono e⟩

theorem Ray.Whole.integral (h : X.Whole p) : X.Integral := fun w => (h.choose_spec.2.2 w).integral

def Curve.Tame (p : G.R) (f : Curve G) : Prop :=
  ∀ ⦃x : Hy ℝ⦄, W1.Grow p.val x 1 → W1.Grow p.val (f x) 1

def Curve.Whole (f : Curve G) : Prop :=
  ∀ x : Hy ℤ, hintToReal (hyMap (fun r : ℝ => ⌊r⌋) (f (hintToReal x))) = f (hintToReal x)

theorem Curve.Tame.gentle {f : Curve G} (t : f.Tame p) (h : X.Whole p) (k : Y.Whole p) :
    ∃ (g : Curve G) (d : Hy ℝ), g.Gentle p d ∧ X.bend f = X.bend g ∧
      Y.bend f = Y.bend g ∧ Y.bend f.flip = Y.bend g.flip := by
  obtain ⟨r, nr, mr, hx, hy⟩ := h.fits k
  let q : Hy ℝ := |f (hintToReal r)| + |f (-hintToReal r)|
  have hq_gr : W1.Grow p.val q 1 :=
    grow_add (grow_of_abs_le (t mr) (by rw [abs_abs]))
      (grow_of_abs_le (t (grow_of_abs_le mr (by rw [abs_neg]))) (by rw [abs_abs]))
  have hq_nn : 0 ≤ q := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let b : Hy ℝ := q + 1
  have hb_nn : 0 ≤ b := by linarith
  have hb_gr : W1.Grow p.val b 1 := grow_add hq_gr (grow_one p.val)
  have hb_mod : G.Mod b := mod_of_grow hb_gr (mod_mem p.property)
  have hbd : ∀ x : Hy ℝ, -hintToReal r ≤ x → x ≤ hintToReal r → |f x| ≤ b := fun x h1 h2 => by
    have hle : |f x| ≤ q := abs_le.mpr ⟨by linarith [neg_abs_le (f (-hintToReal r)), f.mono h1, abs_nonneg (f (hintToReal r))],
      (f.mono h2).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
    linarith
  let u (z : Hy ℝ) : Hy ℝ := max (-b) (min (f z) b)
  have hu_mono : Monotone u := fun _ _ e => max_le_max le_rfl (min_le_min (f.mono e) le_rfl)
  have hu_bd (z : Hy ℝ) : |u z| ≤ b := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let fl (x : Hy ℝ) : Hy ℝ := hintToReal (hyMap (fun a : ℝ => ⌊a⌋) x)
  have hfl_b (x : Hy ℝ) : fl x ≤ x ∧ x ≤ fl x + 1 := by
    obtain ⟨j, xs, rfl⟩ := hy_single_germ x
    have h1 : fl (germ j xs) = germ j (fun k => (⌊xs k⌋ : ℝ)) := by
      unfold fl hintToReal; rw [hyMap_germ, hyMap_germ]
    rw [h1, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
    change hyPred₂ (· ≤ ·) _ _ ∧ hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _)
    rw [hyMap₂_germ]
    exact ⟨(hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Int.floor_le (xs k)),
      (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (Int.lt_floor_add_one (xs k)).le)⟩
  let gRun (x : Hy ℝ) : Hy ℝ := min (u (fl x + 1)) (u (fl x) + 2 * b * (x - fl x))
  have hg_both {x y : Hy ℝ} (e : x ≤ y) : gRun x ≤ gRun y ∧ gRun y - gRun x ≤ 2 * b * (y - x) := by
    have hlo (z : Hy ℝ) : u (fl z) ≤ gRun z :=
      le_min (hu_mono (by linarith)) (le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr (hfl_b z).1)))
    have hhi (z : Hy ℝ) : gRun z ≤ u (fl z + 1) := min_le_left _ _
    have hcases : fl y = fl x ∨ fl x + 1 ≤ fl y := by
      obtain ⟨j, xs, ys, rfl, rfl⟩ := hy_pair_germ x y
      have hev := (hyPred₂_iff (· ≤ ·)).mp e
      have hfx : fl (germ j xs) = germ j (fun k => (⌊xs k⌋ : ℝ)) := by unfold fl hintToReal; rw [hyMap_germ, hyMap_germ]
      have hfy : fl (germ j ys) = germ j (fun k => (⌊ys k⌋ : ℝ)) := by unfold fl hintToReal; rw [hyMap_germ, hyMap_germ]
      rw [hfx, hfy, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
      change _ ∨ hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) _
      rw [hyMap₂_germ]
      rcases (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
          (hev.mono fun k hk => (Int.floor_mono hk).eq_or_lt) with heq | hlt
      · exact Or.inl (germ_eq.mpr (heq.mono fun k hk => congrArg (Int.cast (R := ℝ)) hk.symm))
      · exact Or.inr ((hyPred₂_iff (· ≤ ·)).mpr (hlt.mono fun k hk => by exact_mod_cast Int.add_one_le_of_lt hk))
    rcases hcases with heq | hstep
    · unfold gRun; rw [heq]
      have hd : 0 ≤ 2 * b * (y - x) := mul_nonneg (by linarith) (sub_nonneg.mpr e)
      refine ⟨min_le_min le_rfl (by nlinarith), ?_⟩
      rcases le_total (u (fl x + 1)) (u (fl x) + 2 * b * (x - fl x)) with h1 | h1
      · rw [min_eq_left h1]; linarith [min_le_left (u (fl x + 1)) (u (fl x) + 2 * b * (y - fl x))]
      · rw [min_eq_right h1]; linarith [min_le_right (u (fl x + 1)) (u (fl x) + 2 * b * (y - fl x))]
    · refine ⟨(hhi x).trans ((hu_mono hstep).trans (hlo y)), ?_⟩
      rcases hstep.eq_or_lt with h1 | h1
      · unfold gRun; rw [← h1]
        have hx1 := (hfl_b x).2
        have hb1 := abs_le.mp (hu_bd (fl x)); have hb2 := abs_le.mp (hu_bd (fl x + 1))
        have hmin_y : min (u (fl x + 1 + 1)) (u (fl x + 1) + 2 * b * (y - (fl x + 1))) ≤
            u (fl x + 1) + 2 * b * (y - (fl x + 1)) := min_le_right _ _
        rcases le_total (u (fl x + 1)) (u (fl x) + 2 * b * (x - fl x)) with hc | hc
        · rw [min_eq_left hc]; nlinarith
        · rw [min_eq_right hc]; nlinarith
      · have hyx : 1 ≤ y - x := by
          have hfl_step2 : fl x + 2 ≤ fl y := by
            obtain ⟨j, xs, ys, rfl, rfl⟩ := hy_pair_germ x y
            have hfx : fl (germ j xs) = germ j (fun k => (⌊xs k⌋ : ℝ)) := by unfold fl hintToReal; rw [hyMap_germ, hyMap_germ]
            have hfy : fl (germ j ys) = germ j (fun k => (⌊ys k⌋ : ℝ)) := by unfold fl hintToReal; rw [hyMap_germ, hyMap_germ]
            rw [hfx, hfy, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm] at h1
            rw [hfx, hfy, show (2 : Hy ℝ) = germ j (fun _ => (2 : ℝ)) from (germ_const _ _).symm]
            change hyPred₂ (· < ·) (hyMap₂ (· + ·) _ _) _ at h1
            change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) _
            rw [hyMap₂_germ] at h1 ⊢
            exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h1).mono fun k hk => by
              have hlt_z : ⌊xs k⌋ + 1 < ⌊ys k⌋ := by exact_mod_cast hk
              have hle_z : ⌊xs k⌋ + 2 ≤ ⌊ys k⌋ := by omega
              exact_mod_cast hle_z)
          have hfx := (hfl_b x).2; have hfy := (hfl_b y).1; linarith
        have hb1 := abs_le.mp (hu_bd (fl x)); have hb2 := abs_le.mp (hu_bd (fl y + 1))
        have hlo_x := hlo x; have hhi_y := hhi y
        nlinarith
  have hg_bd (x : Hy ℝ) : |gRun x| ≤ b := by
    have hlo : -b ≤ gRun x := (abs_le.mp (hu_bd (fl x))).1.trans
      (le_min (hu_mono (by linarith)) (le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr (hfl_b x).1))))
    have hhi : gRun x ≤ b := (min_le_left _ _).trans (abs_le.mp (hu_bd (fl x + 1))).2
    exact abs_le.mpr ⟨hlo, hhi⟩
  let g : Curve G := {
    run := gRun
    mono := fun _ _ e => (hg_both e).1
    mod := fun x _ => mod_of_abs_le hb_mod (by rw [abs_of_nonneg hb_nn]; exact hg_bd x)
    internal := fun P a ha => by
      have hfl_int : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => fl (a p)) := by
        obtain ⟨w, hw⟩ := unaryInternal_M05b (fun r : ℝ => (⌊r⌋ : ℝ)) ha
        refine ⟨w, funext fun p => ?_⟩
        rw [← congrFun hw p]
        obtain ⟨j, fa, hfa⟩ := hy_single_germ (a p)
        rw [← hfa]; unfold fl hintToReal; rw [hyMap_germ, hyMap_germ, hyMap_germ]
      have hfl1_int : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => fl (a p) + 1) :=
        ErXtrClean.XTR.Scan.binaryInternal (fun r s : ℝ => r + s) hfl_int (internalConst P.obj (B := fixed ℝ) 1)
      have hu_int (v : P → Hy ℝ) (hv : IsInternal (A := P.obj) (B := fixed ℝ) v) :
          IsInternal (A := P.obj) (B := fixed ℝ) (fun p => u (v p)) :=
        ErXtrClean.XTR.Scan.binaryInternal (fun r s : ℝ => max r s) (internalConst P.obj (B := fixed ℝ) (-b))
          (ErXtrClean.XTR.Scan.binaryInternal (fun r s : ℝ => min r s) (f.internal P v hv)
            (internalConst P.obj (B := fixed ℝ) b))
      exact ErXtrClean.XTR.Scan.binaryInternal (fun r s : ℝ => min r s) (hu_int _ hfl1_int)
        (ErXtrClean.XTR.Scan.binaryInternal (fun r s : ℝ => r + s) (hu_int _ hfl_int)
          (ErXtrClean.XTR.Scan.binaryInternal (fun r s : ℝ => r * s) (internalConst P.obj (B := fixed ℝ) (2 * b))
            (ErXtrClean.XTR.Scan.binaryInternal (fun r s : ℝ => r - s) ha hfl_int)))
  }
  have hg_gentle : g.Gentle p (2 * b) :=
    ⟨fun e => (hg_both e).2, grow_mul_nat 2 hb_gr, grow_of_abs_le hb_gr (by rw [abs_of_nonneg hb_nn]; exact hg_bd 0)⟩
  have hg_agree (z : Hy ℤ) (h1 : -r ≤ z) (h2 : z ≤ r) : f (hintToReal z) = g (hintToReal z) := by
    have hfz : fl (hintToReal z) = hintToReal z := by
      obtain ⟨j, zs, rfl⟩ := hy_single_germ z
      unfold fl hintToReal; rw [hyMap_germ, hyMap_germ, hyMap_germ]
      exact germ_eq.mpr (Eventually.of_forall fun k => by simp)
    change f (hintToReal z) = min (u (fl (hintToReal z) + 1)) (u (fl (hintToReal z)) + 2 * b * (hintToReal z - fl (hintToReal z)))
    rw [hfz, sub_self, mul_zero, add_zero, min_eq_right (hu_mono (by linarith))]
    have hbdz := abs_le.mp (hbd (hintToReal z) (by rw [← hintToReal_neg]; exact hintToReal_mono h1) (hintToReal_mono h2))
    unfold u; rw [min_eq_left hbdz.2, max_eq_right hbdz.1]
  have heq_bend_aux (Z : E.Ray) (hz : Z.ZBox r) (f1 f2 : Curve G)
      (hagree : ∀ z : Hy ℤ, -r ≤ z → z ≤ r → f1 (hintToReal z) = f2 (hintToReal z)) :
      Z.bend f1 = Z.bend f2 := by
    have hle_dir (g1 g2 : Curve G) (hag : ∀ z : Hy ℤ, -r ≤ z → z ≤ r → g1 (hintToReal z) = g2 (hintToReal z))
        (w : E.Ω) (t : Hy ℝ) : ((Z.bend g1) w).cut t ≤ ((Z.bend g2) w).cut t := by
      apply (cut_flagRescore_le (X := Z w) (f := g1.run) (hf_mono := g1.mono)
        (hf_mod := fun hx => g1.mod hx) (hf_int := g1.internal)).mpr
      intro a ht
      rcases lt_or_ge (hintToReal r) a with hhi | hhi
      · rw [(hz w).within.high hhi]; exact bot_le
      · let za : Hy ℤ := hyMap (fun x : ℝ => ⌈x⌉) a
        have hza_eq : (Z w).cut a = (Z w).cut (hintToReal za) := ((hz w).integral a).symm
        rcases lt_or_ge za (-r) with hlo | hlo
        · rw [hza_eq, (hz w).within.low (hintToReal_mono hlo.le)]
          have h1 : (Z w).cut (hintToReal (-r)) = ⊤ := (hz w).within.low le_rfl
          have hle_a : a ≤ hintToReal (-r) := (le_ceilR a).trans (hintToReal_mono hlo.le)
          have htr : t ≤ g2.run (hintToReal (-r)) := by
            rw [← hag (-r) le_rfl (hint_neg_le_self nr)]; exact ht.trans (g1.mono hle_a)
          rw [← h1]
          exact le_cut_flagRescore (X := Z w) (f := g2.run) (hf_mono := g2.mono)
            (hf_mod := fun hx => g2.mod hx) (hf_int := g2.internal) htr
        · have hza_hi : za ≤ r := ceilR_le_int hhi
          have htr : t ≤ g2.run (hintToReal za) := by
            rw [← hag za hlo hza_hi]; exact ht.trans (g1.mono (le_ceilR a))
          rw [hza_eq]
          exact le_cut_flagRescore (X := Z w) (f := g2.run) (hf_mono := g2.mono)
            (hf_mod := fun hx => g2.mod hx) (hf_int := g2.internal) htr
    apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
    exact le_antisymm (hle_dir f1 f2 hagree w t) (hle_dir f2 f1 (fun z h1 h2 => (hagree z h1 h2).symm) w t)
  have hflip_agree (z : Hy ℤ) (h1 : -r ≤ z) (h2 : z ≤ r) : f.flip (hintToReal z) = g.flip (hintToReal z) := by
    simp only [Curve.flip_run, ← hintToReal_neg]
    exact congrArg Neg.neg (hg_agree (-z) (hint_neg_le_neg h2) (by rw [← hint_neg_neg r]; exact hint_neg_le_neg h1))
  exact ⟨g, 2 * b, hg_gentle, heq_bend_aux X hx f g hg_agree, heq_bend_aux Y hy f g hg_agree,
    heq_bend_aux Y hy f.flip g.flip hflip_agree⟩

theorem Bay.Cal.bendZ {F : Bay E p} {f : Curve G} (t : f.Tame p) (h : X.Whole p) (c : F.Cal X) :
    F.Cal (X.bend f) := by
  obtain ⟨_, _, g, x, _, _⟩ := t.gentle h h; rw [x]; exact c.bend g

theorem Bay.Beam.bendZ {F : Bay E p} {f : Curve G} (t : f.Tame p) (h : X.Whole p) (k : X'.Whole p)
    (b : F.Beam X X') : F.Beam (X.bend f) (X'.bend f.flip) := by
  obtain ⟨_, _, g, x, _, y⟩ := t.gentle h k; rw [x, y]; exact b.bend g

/-- Two-state spin curve `± 1/2` at threshold `j : Hy ℤ`. -/
def spinCurve (G : Scale) (j : Hy ℤ) : Curve G where
  run x := if hintToReal j ≤ x then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)
  mono x y h := by
    dsimp only
    by_cases h1 : hintToReal j ≤ x
    · rw [ite_eq_left h1, ite_eq_left (h1.trans h)]
    · rw [ite_eq_right h1]; by_cases h2 : hintToReal j ≤ y
      · rw [ite_eq_left h2]; norm_num
      · rw [ite_eq_right h2]
  mod x _ := by
    by_cases h1 : hintToReal j ≤ x
    · rw [ite_eq_left h1]; exact mod_half G
    · rw [ite_eq_right h1]; exact mod_neg (mod_half G)
  internal P u hu := by
    obtain ⟨q, hq⟩ := internal_real_le (internalConst P.obj (B := fixed ℝ) (hintToReal j)) hu
    obtain ⟨w, hw⟩ := internal_ite_real q (internalConst P.obj (B := fixed ℝ) ((1 : Hy ℝ) / 2))
      (internalConst P.obj (B := fixed ℝ) (-((1 : Hy ℝ) / 2)))
    refine ⟨w, funext fun p => ?_⟩
    rw [← congrFun hw p]
    by_cases h1 : hintToReal j ≤ u p
    · rw [ite_eq_left h1, ite_eq_left ((hq p).mpr h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt (hq p).mp h1)]

theorem spinCurve_tame (j : Hy ℤ) : (spinCurve G j).Tame p := fun x _ => by
  change W1.Grow p.val (if hintToReal j ≤ x then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)) 1
  split_ifs
  · exact grow_of_abs_le (grow_one p.val) (by norm_num)
  · exact grow_of_abs_le (grow_one p.val) (by norm_num)

theorem spinCurve_flip (h : X.Integral) (j : Hy ℤ) :
    X.bend (spinCurve G j).flip = X.bend (spinCurve G (1 - j)) := by
  have hagree (z : Hy ℤ) : (spinCurve G j).flip (hintToReal z) = spinCurve G (1 - j) (hintToReal z) := by
    change -(if hintToReal j ≤ -hintToReal z then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)) =
      if hintToReal (1 - j) ≤ hintToReal z then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)
    rw [← hintToReal_neg]
    have hiff : ¬ hintToReal j ≤ hintToReal (-z) ↔ hintToReal (1 - j) ≤ hintToReal z := by
      rw [hintToReal_le_iff, hintToReal_le_iff, not_le]
      obtain ⟨k, fj, fz, rfl, rfl⟩ := hy_pair_germ j z
      rw [show (1 : Hy ℤ) = germ k (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
      change hyPred₂ (· < ·) (hyMap Neg.neg _) _ ↔ hyPred₂ (· ≤ ·) (hyMap₂ (· - ·) _ _) _
      rw [hyMap_germ, hyMap₂_germ, hyPred₂_iff, hyPred₂_iff]
      exact ⟨fun h => h.mono fun _ hk => by omega, fun h => h.mono fun _ hk => by omega⟩
    by_cases h1 : hintToReal j ≤ hintToReal (-z)
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => (hiff.mpr h2) h1)]
    · rw [ite_eq_right h1, ite_eq_left (hiff.mp h1), neg_neg]
  apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
  apply le_antisymm
  · apply (cut_flagRescore_le (X := X w) (f := (spinCurve G j).flip.run)
      (hf_mono := (spinCurve G j).flip.mono) (hf_mod := fun hx => (spinCurve G j).flip.mod hx)
      (hf_int := (spinCurve G j).flip.internal)).mpr
    intro a ht
    let za : Hy ℤ := hyMap (fun x : ℝ => ⌈x⌉) a
    have hza : (X w).cut a = (X w).cut (hintToReal za) := (h w a).symm
    rw [hza]
    have htr : t ≤ (spinCurve G (1 - j)).run (hintToReal za) := by
      rw [← hagree za]; exact ht.trans ((spinCurve G j).flip.mono (le_ceilR a))
    exact le_cut_flagRescore (X := X w) (f := (spinCurve G (1 - j)).run)
      (hf_mono := (spinCurve G (1 - j)).mono) (hf_mod := fun hx => (spinCurve G (1 - j)).mod hx)
      (hf_int := (spinCurve G (1 - j)).internal) htr
  · apply (cut_flagRescore_le (X := X w) (f := (spinCurve G (1 - j)).run)
      (hf_mono := (spinCurve G (1 - j)).mono) (hf_mod := fun hx => (spinCurve G (1 - j)).mod hx)
      (hf_int := (spinCurve G (1 - j)).internal)).mpr
    intro a ht
    let za : Hy ℤ := hyMap (fun x : ℝ => ⌈x⌉) a
    have hza : (X w).cut a = (X w).cut (hintToReal za) := (h w a).symm
    rw [hza]
    have htr : t ≤ (spinCurve G j).flip.run (hintToReal za) := by
      rw [hagree za]; exact ht.trans ((spinCurve G (1 - j)).mono (le_ceilR a))
    exact le_cut_flagRescore (X := X w) (f := (spinCurve G j).flip.run)
      (hf_mono := (spinCurve G j).flip.mono) (hf_mod := fun hx => (spinCurve G j).flip.mod hx)
      (hf_int := (spinCurve G j).flip.internal) htr

private theorem frame_ite_mass_approx {V : C.Obj} (F : Frame V) {p : F.index → Prop}
    (hp : ∃ u : IPred F.index, ∀ i, Truth (ieval u i) ↔ p i) :
    ∃ u, Approx (I := F.index) (fun i => if p i then F.mass i else 0) u :=
  approx_ite hp (frame_mass_approx F) (approx_const F.index 0)

theorem spinCurve_pair (X Y : E.Ray) (i j : Hy ℤ) :
    (X.bend (spinCurve G i)).pair (Y.bend (spinCurve G j)) =
      (X.cut (hintToReal i) ⊓ Y.cut (hintToReal j)).dim -
        ((X.cut (hintToReal i)).dim + (Y.cut (hintToReal j)).dim) / 2 + 1 / 4 := by
  unfold Ray.pair Cut.dim
  have hci : ∃ u, Approx (fun w => ((X w).cut (hintToReal i)).dim) u := E.cut_dim_approx (X.cut (hintToReal i))
  have hcj : ∃ u, Approx (fun w => ((Y w).cut (hintToReal j)).dim) u := E.cut_dim_approx (Y.cut (hintToReal j))
  have hcij : ∃ u, Approx (fun w => ((X w).cut (hintToReal i) ⊓ (Y w).cut (hintToReal j)).dim) u :=
    E.cut_dim_approx (X.cut (hintToReal i) ⊓ Y.cut (hintToReal j))
  have hhalf_a : ∃ u, Approx (fun w => (((X w).cut (hintToReal i)).dim + ((Y w).cut (hintToReal j)).dim) / 2) u :=
    approx_div 2 (approx_add hci hcj)
  have hhalf_eq : E.mean (fun w => (((X w).cut (hintToReal i)).dim + ((Y w).cut (hintToReal j)).dim) / 2) =
      (E.mean (fun w => ((X w).cut (hintToReal i)).dim) + E.mean (fun w => ((Y w).cut (hintToReal j)).dim)) / 2 := by
    have hm := E.mean_mul (1 / 2 : G.R) (approx_add hci hcj)
    rw [E.mean_add hci hcj] at hm
    simpa only [one_div, inv_mul_eq_div] using hm
  have h1 : E.mean (fun w => ((X w).cut (hintToReal i) ⊓ (Y w).cut (hintToReal j)).dim) -
      (E.mean (fun w => ((X w).cut (hintToReal i)).dim) + E.mean (fun w => ((Y w).cut (hintToReal j)).dim)) / 2 + 1 / 4 =
      E.mean (fun w => ((X w).cut (hintToReal i) ⊓ (Y w).cut (hintToReal j)).dim -
        (((X w).cut (hintToReal i)).dim + ((Y w).cut (hintToReal j)).dim) / 2 + (1 / 4 : G.R) * (E.V w).dim) := by
    rw [E.mean_add (approx_sub hcij hhalf_a) (approx_mul (1 / 4 : G.R) E.dim_approx),
      E.mean_sub hcij hhalf_a, hhalf_eq, E.mean_const_dim]
  change E.mean _ = E.mean (fun w => ((X w).cut (hintToReal i) ⊓ (Y w).cut (hintToReal j)).dim) -
      (E.mean (fun w => ((X w).cut (hintToReal i)).dim) + E.mean (fun w => ((Y w).cut (hintToReal j)).dim)) / 2 + 1 / 4
  rw [h1]; congr 1; funext w
  obtain ⟨F, x, y, _⟩ := flagFrame (X w) (Y w)
  let xi : F.Code ((X.bend (spinCurve G i)) w) := x.combine x (fun u _ => spinCurve G i u)
    ⟨fun hk _ => (spinCurve G i).mono hk, fun hk _ => (spinCurve G i).mod hk,
     fun P u _ hu _ => (spinCurve G i).internal P u hu⟩
  let yj : F.Code ((Y.bend (spinCurve G j)) w) := y.combine y (fun u _ => spinCurve G j u)
    ⟨fun hk _ => (spinCurve G j).mono hk, fun hk _ => (spinCurve G j).mod hk,
     fun P u _ hu _ => (spinCurve G j).internal P u hu⟩
  rw [xi.pair yj, ((x.marks (hintToReal i)).inf (y.marks (hintToReal j))).dim,
    (x.marks (hintToReal i)).dim, (y.marks (hintToReal j)).dim, ← F.sum_mass]
  have hpi := frame_ite_mass_approx F (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal i)) x.internal)
  have hpj := frame_ite_mass_approx F (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal j)) y.internal)
  have hpij : ∃ u, Approx (fun k => if hintToReal i ≤ x.val k ∧ hintToReal j ≤ y.val k then F.mass k else 0) u := by
    obtain ⟨u, hu⟩ := frame_ite_mass_approx F (internal_and_pred
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal i)) x.internal)
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal j)) y.internal))
    exact ⟨u, fun k => by
      have huk := hu k; dsimp only at huk ⊢
      by_cases h1 : hintToReal i ≤ x.val k <;> by_cases h2 : hintToReal j ≤ y.val k <;>
        simpa only [h1, h2, and_self, and_false, false_and, ite_true, ite_false] using huk⟩
  have hhalf_f : ∃ u, Approx (fun k => ((if hintToReal i ≤ x.val k then F.mass k else 0) +
      (if hintToReal j ≤ y.val k then F.mass k else 0)) / 2) u := by
    obtain ⟨u, hu⟩ := approx_mul (1 / 2 : G.R) (approx_add hpi hpj)
    exact ⟨u, fun k => by simpa only [one_div, inv_mul_eq_div] using hu k⟩
  have hsum_half : (hsum (I := F.index) (fun k => if hintToReal i ≤ x.val k then F.mass k else 0) +
      hsum (I := F.index) (fun k => if hintToReal j ≤ y.val k then F.mass k else 0)) / 2 =
      hsum (I := F.index) (fun k => ((if hintToReal i ≤ x.val k then F.mass k else 0) +
        (if hintToReal j ≤ y.val k then F.mass k else 0)) / 2) := by
    rw [← hsum_add F.small hpi hpj]
    have hm := hsum_mul_left F.small (1 / 2 : G.R) (approx_add hpi hpj)
    simpa only [one_div, inv_mul_eq_div] using hm.symm
  have hsum_eq :
      hsum (I := F.index) (fun k => if hintToReal i ≤ x.val k ∧ hintToReal j ≤ y.val k then F.mass k else 0) -
      (hsum (I := F.index) (fun k => if hintToReal i ≤ x.val k then F.mass k else 0) +
       hsum (I := F.index) (fun k => if hintToReal j ≤ y.val k then F.mass k else 0)) / 2 +
      (1 / 4 : G.R) * hsum (I := F.index) F.mass =
      hsum (I := F.index) (fun k =>
        (if hintToReal i ≤ x.val k ∧ hintToReal j ≤ y.val k then F.mass k else 0) -
        ((if hintToReal i ≤ x.val k then F.mass k else 0) + (if hintToReal j ≤ y.val k then F.mass k else 0)) / 2 +
        (1 / 4 : G.R) * F.mass k) := by
    symm
    have h1 := hsum_add F.small (approx_sub hpij hhalf_f) (approx_mul (1 / 4 : G.R) (frame_mass_approx F))
    have h2 := hsum_sub F.small hpij hhalf_f
    have h3 := hsum_mul_left F.small (1 / 4 : G.R) (frame_mass_approx F)
    rw [h1, h2, h3, ← hsum_half]
  trans (hsum (I := F.index) (fun k =>
      (if hintToReal i ≤ x.val k ∧ hintToReal j ≤ y.val k then F.mass k else 0) -
      ((if hintToReal i ≤ x.val k then F.mass k else 0) + (if hintToReal j ≤ y.val k then F.mass k else 0)) / 2 +
      (1 / 4 : G.R) * F.mass k))
  · congr 1; funext k
    have h12 : res G ((1 : Hy ℝ) / 2) = 1 / 2 := res_half G
    have hm12 : res G (-((1 : Hy ℝ) / 2)) = -(1 / 2) := by rw [res_neg_of_mod (mod_half G), h12]
    change res G (if hintToReal i ≤ x.val k then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)) *
        res G (if hintToReal j ≤ y.val k then (1 : Hy ℝ) / 2 else -((1 : Hy ℝ) / 2)) * F.mass k = _
    by_cases hi : hintToReal i ≤ x.val k <;> by_cases hj : hintToReal j ≤ y.val k <;>
      simp only [hi, hj, and_self, and_false, false_and, ite_true, ite_false, h12, hm12] <;> ring
  · rw [← hsum_eq]
    congr 1; congr 1; congr 1; funext k
    by_cases hi : hintToReal i ≤ x.val k <;> by_cases hj : hintToReal j ≤ y.val k <;>
      simp [hi, hj]

def Ray.high (p : G.R) (X : E.Ray) (i : Hy ℤ) : E.Wall p := wall p (X.cut (hintToReal i))

def Ray.OppBits (p : G.R) (X X' : E.Ray) : Prop :=
  ∀ i : Hy ℤ, IsCompl (X.high p i) (X'.high p (1 - i))

def Ray.SplitBits (p : G.R) (Z X X' : E.Ray) : Prop :=
  ∀ j i : Hy ℤ, Ports (Z.high p j) (X.high p i) (X'.high p (1 - i))

private theorem code_val_int_of_integral {V : C.Obj} {X : Flag V} (hx : X.integral)
    {F : Frame V} (x : F.Code X) {k : F.index} (hm : 0 < F.mass k) :
    ∃ z : Hy ℤ, x.val k = hintToReal z := by
  let z : Hy ℤ := hyMap (fun a : ℝ => ⌊a⌋) (x.val k)
  refine ⟨z, ?_⟩
  have hle : hintToReal z ≤ x.val k := by
    obtain ⟨j, fx, hfx⟩ := hy_single_germ (x.val k)
    dsimp only [z]; unfold hintToReal; rw [← hfx]
    change hyPred₂ (· ≤ ·) (hyMap (fun a : ℤ => (a : ℝ)) (hyMap (fun r : ℝ => ⌊r⌋) _)) _
    rw [hyMap_germ, hyMap_germ, hyPred₂_iff]
    exact Eventually.of_forall fun _ => Int.floor_le _
  by_contra hne
  have hlt : hintToReal z < x.val k := lt_of_le_of_ne hle (Ne.symm hne)
  have hlt_c : x.val k < ceilR (x.val k) := by
    obtain ⟨j, fx, hfx⟩ := hy_single_germ (x.val k)
    dsimp only [z] at hlt; unfold hintToReal at hlt; unfold ceilR hintToReal
    rw [← hfx] at hlt ⊢
    change hyPred₂ (· < ·) (hyMap (fun a : ℤ => (a : ℝ)) (hyMap (fun r : ℝ => ⌊r⌋) _)) _ at hlt
    change hyPred₂ (· < ·) _ (hyMap (fun a : ℤ => (a : ℝ)) (hyMap (fun r : ℝ => ⌈r⌉) _))
    rw [hyMap_germ, hyMap_germ] at hlt ⊢
    exact (hyPred₂_iff (· < ·)).mpr (((hyPred₂_iff (· < ·)).mp hlt).mono fun s hk => by
      have h1 : ⌊fx s⌋ < ⌈fx s⌉ := by
        have : (⌊fx s⌋ : ℝ) < (⌈fx s⌉ : ℝ) := hk.trans_le (Int.le_ceil _)
        exact_mod_cast this
      have h2 : (⌊fx s⌋ : ℝ) + 1 ≤ (⌈fx s⌉ : ℝ) := by
        have h2z : ⌊fx s⌋ + 1 ≤ ⌈fx s⌉ := Int.add_one_le_iff.mpr h1
        exact_mod_cast h2z
      linarith [Int.lt_floor_add_one (fx s)])
  have hhi : X.cut (ceilR (x.val k)) ≤ F.high k := x.high hlt_c
  unfold ceilR at hhi
  rw [hx (x.val k)] at hhi
  have hm0 : F.mass k = 0 := F.cross_zero ((x.low k).trans hhi)
  linarith

private theorem code_val_within {V : C.Obj} {X : Flag V} {a b : Hy ℝ} (hw : X.Within a b)
    {F : Frame V} (x : F.Code X) {k : F.index} (hm : 0 < F.mass k) :
    a ≤ x.val k ∧ x.val k ≤ b := by
  constructor
  · by_contra hlt
    have h1 := x.high (lt_of_not_ge hlt)
    rw [hw.low le_rfl] at h1
    have hm0 : F.mass k = 0 := F.cross_zero (le_top.trans h1)
    linarith
  · by_contra hlt
    have h1 := x.low k
    rw [hw.high (lt_of_not_ge hlt)] at h1
    have hm0 : F.mass k = 0 := F.cross_zero (h1.trans bot_le)
    linarith

theorem Ray.Opp.bits (o : Ray.Opp p X X') (hx : X.Integral) (hx' : X'.Integral) :
    Ray.OppBits p X X' := by
  intro i
  have hq : (X.cut (hintToReal i) ⊓ X'.cut (hintToReal (1 - i))).dim +
      (1 - (X.cut (hintToReal i) ⊔ X'.cut (hintToReal (1 - i))).dim) ≤ (X + X').energy := by
    unfold Cut.dim Ray.energy Ray.pair
    have hi : ∃ u, Approx (fun w => ((X w).cut (hintToReal i) ⊓ (X' w).cut (hintToReal (1 - i))).dim) u :=
      E.cut_dim_approx (X.cut (hintToReal i) ⊓ X'.cut (hintToReal (1 - i)))
    have hs : ∃ u, Approx (fun w => ((X w).cut (hintToReal i) ⊔ (X' w).cut (hintToReal (1 - i))).dim) u :=
      E.cut_dim_approx (X.cut (hintToReal i) ⊔ X'.cut (hintToReal (1 - i)))
    have hmean : E.mean (fun w => ((X w).cut (hintToReal i) ⊓ (X' w).cut (hintToReal (1 - i))).dim) +
        (1 - E.mean (fun w => ((X w).cut (hintToReal i) ⊔ (X' w).cut (hintToReal (1 - i))).dim)) =
        E.mean (fun w => ((X w).cut (hintToReal i) ⊓ (X' w).cut (hintToReal (1 - i))).dim +
          ((E.V w).dim - ((X w).cut (hintToReal i) ⊔ (X' w).cut (hintToReal (1 - i))).dim)) := by
      rw [E.mean_add hi (approx_sub E.dim_approx hs), E.mean_sub E.dim_approx hs, E.mean_dim]
    change E.mean (fun w => ((X w).cut (hintToReal i) ⊓ (X' w).cut (hintToReal (1 - i))).dim) +
        (1 - E.mean (fun w => ((X w).cut (hintToReal i) ⊔ (X' w).cut (hintToReal (1 - i))).dim)) ≤ _
    rw [hmean]
    refine E.mean_mono (approx_add hi (approx_sub E.dim_approx hs))
      (E.ray_pair_approx (X + X') (X + X')) fun w => ?_
    obtain ⟨F, x, x', _⟩ := flagFrame (X w) (X' w)
    change ((X w).cut (hintToReal i) ⊓ (X' w).cut (hintToReal (1 - i))).dim +
        ((E.V w).dim - ((X w).cut (hintToReal i) ⊔ (X' w).cut (hintToReal (1 - i))).dim) ≤
      R12EngineLift.Flag.pairCuts (flagAdd (X w) (X' w)).cut (flagAdd (X w) (X' w)).cut
    rw [((x.marks (hintToReal i)).inf (x'.marks (hintToReal (1 - i)))).dim,
      ((x.marks (hintToReal i)).sup (x'.marks (hintToReal (1 - i)))).dim,
      ← F.sum_mass, (x.add x').pair (x.add x')]
    have hpi := frame_ite_mass_approx F (internal_and_pred
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal i)) x.internal)
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal (1 - i))) x'.internal))
    have hps := frame_ite_mass_approx F (internal_or_pred
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal i)) x.internal)
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal (1 - i))) x'.internal))
    rw [← hsum_sub F.small (frame_mass_approx F) hps, ← hsum_add F.small hpi (approx_sub (frame_mass_approx F) hps)]
    refine hsum_le F.small (approx_add hpi (approx_sub (frame_mass_approx F) hps))
      (frame_code_pair_approx (x.add x') (x.add x')) fun k => ?_
    have hadd : (x.add x').res k = x.res k + x'.res k := res_add_of_mod (x.mod k) (x'.mod k)
    rw [hadd]
    by_cases h1 : hintToReal i ≤ x.val k <;> by_cases h2 : hintToReal (1 - i) ≤ x'.val k
    · -- Both `x.val k ≥ i` and `x'.val k ≥ 1 - i` → `x.val k + x'.val k ≥ 1`, so `(x.res + x'.res)^2 ≥ 1`!
      have hge1 : (1 : Hy ℝ) ≤ x.val k + x'.val k := by
        have := add_le_add h1 h2
        rw [← hintToReal_add, add_sub_cancel, hintToReal_one] at this; exact this
      have hres1 : (1 : G.R) ≤ x.res k + x'.res k := by
        have := res_mono (mod_one G) (mod_add (x.mod k) (x'.mod k)) hge1
        rwa [res_one, res_add_of_mod (x.mod k) (x'.mod k)] at this
      simp only [h1, h2, and_self, or_self, ite_true, sub_self, add_zero]
      have hm := F.mass_nonneg k
      have ha2 : (1 : G.R) ≤ (x.res k + x'.res k) * (x.res k + x'.res k) := by nlinarith only [hres1]
      nlinarith only [ha2, hm]
    · simp only [h1, h2, and_false, or_false, ite_true, ite_false, sub_self, add_zero]
      exact mul_nonneg (mul_self_nonneg _) (F.mass_nonneg k)
    · simp only [h1, h2, false_and, false_or, ite_true, ite_false, sub_self, add_zero]
      exact mul_nonneg (mul_self_nonneg _) (F.mass_nonneg k)
    · -- Neither: if `F.mass k > 0`, both `x.val k` and `x'.val k` are integers (by `hx w`, `hx' w`)!
      -- So `x.val k ≤ i - 1` and `x'.val k ≤ -i`, hence `x.val k + x'.val k ≤ -1`!
      simp only [h1, h2, and_self, or_self, ite_false, sub_zero, zero_add]
      rcases (F.mass_nonneg k).eq_or_lt with hm0 | hmpos
      · rw [← hm0, mul_zero]
      · have hzx := code_val_int_of_integral (hx w) x hmpos
        have hzx' := code_val_int_of_integral (hx' w) x' hmpos
        have hle1 : x.val k + x'.val k ≤ -1 := by
          obtain ⟨zx, hzx_eq⟩ := hzx; obtain ⟨zx', hzx'_eq⟩ := hzx'
          rw [hzx_eq] at h1 ⊢; rw [hzx'_eq] at h2 ⊢
          rw [hintToReal_le_iff, not_le] at h1 h2
          rw [← hintToReal_add, show (-1 : Hy ℝ) = hintToReal (-1) from by rw [hintToReal_neg, hintToReal_one],
            hintToReal_le_iff]
          obtain ⟨j0, fi, fx, fx', rfl, rfl, rfl⟩ := hy_triple_germ i zx zx'
          have h1' := (hyPred₂_iff (· < ·)).mp h1
          have h2_rew : 1 - germ j0 fi = germ j0 (fun k => 1 - fi k) := by
            rw [show (1 : Hy ℤ) = germ j0 (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
            exact hyMap₂_germ (· - ·) j0 _ _
          rw [h2_rew] at h2
          have h2' := (hyPred₂_iff (· < ·)).mp h2
          change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) _ _) (germ j0 (fun _ => (-1 : ℤ)))
          rw [hyMap₂_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (h1'.and h2' |>.mono fun _ ⟨ha, hb⟩ => by omega)
        have hresm1 : x.res k + x'.res k ≤ -1 := by
          have := res_mono (mod_add (x.mod k) (x'.mod k)) (mod_neg (mod_one G)) hle1
          rwa [res_add_of_mod (x.mod k) (x'.mod k), res_neg_of_mod (mod_one G), res_one] at this
        have hm := F.mass_nonneg k
        have ha2 : (1 : G.R) ≤ (x.res k + x'.res k) * (x.res k + x'.res k) := by nlinarith only [hresm1]
        nlinarith only [ha2, hm]
  have hm_e : W1.Much p.val (X + X').energy.val 1 := Ray.near_zero.mp o.cancel
  have hnn1 : 0 ≤ (X.cut (hintToReal i) ⊓ X'.cut (hintToReal (1 - i))).dim := Cut.dim_nonneg _
  have hnn2 : 0 ≤ 1 - (X.cut (hintToReal i) ⊔ X'.cut (hintToReal (1 - i))).dim := sub_nonneg.mpr (Cut.unit _)
  have hinf0 : W1.AlmostEq p.val (X.cut (hintToReal i) ⊓ X'.cut (hintToReal (1 - i))).dim.val 0 := by
    change W1.Much p.val ((X.cut (hintToReal i) ⊓ X'.cut (hintToReal (1 - i))).dim.val - 0) 1
    rw [sub_zero]; exact much_of_le hnn1 (by linarith only [hq, hnn2]) hm_e
  have hsup1 : W1.AlmostEq p.val (X.cut (hintToReal i) ⊔ X'.cut (hintToReal (1 - i))).dim.val 1 := by
    change W1.Much p.val ((X.cut (hintToReal i) ⊔ X'.cut (hintToReal (1 - i))).dim.val - 1) 1
    have h1 := much_of_le hnn2 (by linarith only [hq, hnn1]) hm_e
    change W1.Much p.val (1 - (X.cut (hintToReal i) ⊔ X'.cut (hintToReal (1 - i))).dim.val) 1 at h1
    exact much_of_abs_le h1 (by rw [abs_sub_comm])
  rw [Ray.high, Ray.high, isCompl_iff, disjoint_iff, codisjoint_iff, ← wall_inf, ← wall_sup,
    wall_eq_bot, wall_eq_top]
  exact ⟨hinf0, hsup1⟩

theorem Ray.spin_iff (o : Ray.OppBits p X X') (j i : Hy ℤ) :
    Ray.Splits p (Z.bend (spinCurve G j)) (X.bend (spinCurve G i)) (X'.bend (spinCurve G (1 - i))) ↔
      Ports (Z.high p j) (X.high p i) (X'.high p (1 - i)) := by
  have c := o i
  unfold Ray.high at c ⊢
  rw [Ray.Splits, spinCurve_pair, spinCurve_pair, ports_iff c.disjoint]
  have hcd := wall_compl_dim c
  change W1.Much p.val (((X.cut (hintToReal i)).dim + (X'.cut (hintToReal (1 - i))).dim).val - 1) 1 at hcd
  change W1.Much p.val _ 1 ↔ W1.Much p.val _ 1
  have heq : (((Z.cut (hintToReal j) ⊓ X.cut (hintToReal i)).dim -
        ((Z.cut (hintToReal j)).dim + (X.cut (hintToReal i)).dim) / 2 + 1 / 4) +
      ((Z.cut (hintToReal j) ⊓ X'.cut (hintToReal (1 - i))).dim -
        ((Z.cut (hintToReal j)).dim + (X'.cut (hintToReal (1 - i))).dim) / 2 + 1 / 4)).val - 0 =
      (((Z.cut (hintToReal j) ⊓ X.cut (hintToReal i)).dim +
        (Z.cut (hintToReal j) ⊓ X'.cut (hintToReal (1 - i))).dim).val - (Z.cut (hintToReal j)).dim.val) -
      (((X.cut (hintToReal i)).dim + (X'.cut (hintToReal (1 - i))).dim).val - 1) / 2 := by
    change (((Z.cut (hintToReal j) ⊓ X.cut (hintToReal i)).dim.val -
        ((Z.cut (hintToReal j)).dim.val + (X.cut (hintToReal i)).dim.val) / 2 + 1 / 4) +
      ((Z.cut (hintToReal j) ⊓ X'.cut (hintToReal (1 - i))).dim.val -
        ((Z.cut (hintToReal j)).dim.val + (X'.cut (hintToReal (1 - i))).dim.val) / 2 + 1 / 4)) - 0 =
      (((Z.cut (hintToReal j) ⊓ X.cut (hintToReal i)).dim.val +
        (Z.cut (hintToReal j) ⊓ X'.cut (hintToReal (1 - i))).dim.val) - (Z.cut (hintToReal j)).dim.val) -
      (((X.cut (hintToReal i)).dim.val + (X'.cut (hintToReal (1 - i))).dim.val) - 1) / 2
    ring
  have hhalf : W1.Much p.val ((((X.cut (hintToReal i)).dim + (X'.cut (hintToReal (1 - i))).dim).val - 1) / 2) 1 :=
    much_of_abs_le hcd (by rw [abs_div, abs_of_pos (by norm_num : (0 : Hy ℝ) < 2)]; linarith [abs_nonneg (((X.cut (hintToReal i)).dim + (X'.cut (hintToReal (1 - i))).dim).val - 1)])
  rw [heq]
  constructor
  · intro h
    have hsum := much_add h hhalf
    rwa [sub_add_cancel] at hsum
  · intro h
    have h1 := much_add h (much_neg hhalf)
    rwa [← sub_eq_add_neg] at h1

theorem Ray.beam_bits {F : Bay E p} (b : F.Beam X X') (c : F.Cal Z)
    (hx : X.Whole p) (hx' : X'.Whole p) (hz : Z.Whole p) :
    Ray.SplitBits p Z X X' := by
  intro j i
  rw [← Ray.spin_iff (b.opp.bits hx.integral hx'.integral), ← spinCurve_flip hx'.integral]
  exact (b.bendZ (spinCurve_tame i) hx hx').splits (c.bendZ (spinCurve_tame j) hz)

theorem approx_hsum_right {I J : Obj.{0}} (smI : G.Small I) {f : I → J → G.R}
    (hf : ∃ u, Approx (I := ProdObj I J) (fun p => f (left p) (right p)) u) :
    ∃ w, Approx (fun j : J => hsum (I := I) (fun i => f i j)) w := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨u', hu'⟩ := internalComp ⟨u, rfl⟩ (zip_internal in_right in_left)
  have hf' : ∃ v, Approx (I := ProdObj J I) (fun p => f (right p) (left p)) v :=
    ⟨u', fun p => by rw [← congrFun hu' p]; simpa only [left_zip, right_zip] using hu (zip (right p) (left p))⟩
  obtain ⟨w, hw⟩ := approx_hsum smI hf'
  exact ⟨w, fun j => by simpa only [left_zip, right_zip] using hw j⟩

theorem approx_ravg_of_pair {I Ω : Obj.{0}} [HFinite Ω] [Nonempty Ω] {f : I → Ω → G.R}
    (hf : ∃ u, Approx (I := ProdObj I Ω) (fun p => f (left p) (right p)) u) :
    ∃ w, Approx (fun i : I => ErXtrClean.ravg (f i)) w := by
  obtain ⟨u, hu⟩ := hf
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
  let w : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r.stage))
    (fun s a => (∑' b, us s (a, b)) / Nat.card (B (r s)))
  have hw_pay : payload w = pay r.stage (fun s a => (∑' b, us s (a, b)) / Nat.card (B (r s))) := payPack _ _
  refine ⟨w, fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  let ui : Arr Ω (fixed ℝ) := pack (arrTok (atStage hΩ' q) (fixedTok ℝ q.stage)) (fun s b => us (q s) (is s, b))
  have hui_pay : payload ui = pay q.stage (fun s b => us (q s) (is s, b)) := payPack _ _
  have hui : Approx (fun b => f i b) ui := fun b => by
    obtain ⟨q2, bs, hbs⟩ := exists_pay ((tok_payload b).trans (atStage hΩ' q))
    have e1 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt hui_pay q2) hbs.symm)
    let p0 : ProdObj I Ω := pack (prodTok (atStage (atStage hI' q) q2) (atStage (atStage hΩ' q) q2))
      (fun s => (is (q2 s), bs s))
    have hp0_pay : payload p0 = pay q2.stage (fun s => (is (q2 s), bs s)) := payPack _ _
    have hl_p0 : ieval l0 p0 = i := payload_inj (
      (evalPay (atStage (atStage hI' q) q2) (payAt (payAt (payAt hl0 r) q) q2) hp0_pay).trans (payAt his.symm q2).symm)
    have hr_p0 : ieval r0 p0 = b := payload_inj (
      (evalPay (atStage (atStage hΩ' q) q2) (payAt (payAt (payAt hr0 r) q) q2) hp0_pay).trans hbs)
    have hphi_p0 : ieval φ p0 = zip i b := by rw [← congrFun hφ p0, hl_p0, hr_p0]
    have e2 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt (payAt hus.symm q) q2) hp0_pay)
    rw [e1, ← e2, compEval, hphi_p0]; simpa only [left_zip, right_zip] using hu (zip i b)
  dsimp only
  rw [approx_ravg_eq hui]
  have hev : (ieval w i : Hy ℝ) = meanInternal ui := by
    rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) his.symm), meanAt (atStage hΩ' q) hui_pay]
  rw [hev]
  exact res_approx hui.mean_mod

theorem hsum_div {I : Obj.{0}} (sm : G.Small I) (c : G.R) {f : I → G.R} (hf : ∃ u, Approx f u) :
    hsum (I := I) (fun i => f i / c) = hsum (I := I) f / c := by
  have hm := hsum_mul_left sm c⁻¹ hf
  simpa only [div_eq_inv_mul] using hm

theorem hsum_comm {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J) {f : I → J → G.R}
    (hf : ∃ u, Approx (I := ProdObj I J) (fun p => f (left p) (right p)) u) :
    hsum (I := I) (fun i => hsum (I := J) (fun j => f i j)) =
      hsum (I := J) (fun j => hsum (I := I) (fun i => f i j)) := by
  by_cases hneJ : Nonempty J
  · have : HFinite J := ⟨smJ.1⟩
    have hc_eq (g : J → G.R) (hg : ∃ u, Approx g u) :
        hsum (I := J) g = res G (hnatToReal (hcard J)) * ErXtrClean.ravg g := by
      obtain ⟨u, hu⟩ := hg
      rw [Approx.hsum_eq smJ hu, approx_ravg_eq hu, sumInternal_eq_card_mul_mean u,
        res_mul_of_mod smJ.2 hu.mean_mod]
    have h1 : (fun i => hsum (I := J) (fun j => f i j)) =
        fun i => res G (hnatToReal (hcard J)) * ErXtrClean.ravg (f i) :=
      funext fun i => hc_eq (f i) (approx_slice_left hf i)
    rw [h1, hsum_mul_left smI _ (approx_ravg_of_pair hf), ravg_hsum_comm smI hf,
      ← hc_eq _ (approx_hsum_right smI hf)]
  · have h0 : (fun i => hsum (I := J) (fun j => f i j)) = fun _ => 0 :=
      funext fun i => hsum_empty smJ hneJ _
    rw [h0, hsum_zero smI, hsum_empty smJ hneJ]

private theorem ray_over_approx_aux (A B : E.Ray) :
    ∃ u, Approx (fun w => flagOver (A w) (B w)) u := by
  let S : E.Ray := ⟨fun w => flagSup (A w) (B w), E.legal_ray_sup A B⟩
  obtain ⟨u, hu⟩ := approx_sub (E.ray_tr_approx S) (E.ray_tr_approx B)
  exact ⟨u, fun w => by dsimp only; rw [flagOver_eq]; exact hu w⟩

private theorem zseg_val_internal (a b : Hy ℤ) :
    IsInternal (A := ZSeg a b) (B := fixed ℤ) (fun i => ZSeg.val i) := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℤ => x + y)
    (internalConst (ZSeg a b) (B := fixed ℤ) a)
    (unaryInternal_M05b (fun n : ℕ => (n : ℤ)) (hval_internal (zsegLen a b)))
  refine ⟨w, funext fun i => ?_⟩
  rw [← congrFun hw i]; rfl

private theorem ray_zseg_leak_pair_approx_aux (A B : E.Ray) {a b : Hy ℤ} (smZ : G.Small (ZSeg a b)) :
    ∃ u, Approx (I := ProdObj (ZSeg a b) E.Ω)
      (fun p => subLeak ((A (right p)).cut (hintToReal (ZSeg.val (left p))))
        ((B (right p)).cut (hintToReal (ZSeg.val (left p))))) u := by
  let P : Probe := ⟨ProdObj (ZSeg a b) E.Ω, testable_prod (small_testable smZ) E.test⟩
  obtain ⟨uR, huR⟩ := (in_right (I := ZSeg a b) (J := E.Ω))
  have ht : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => hintToReal (ZSeg.val (left p))) := by
    obtain ⟨w, hw⟩ := unaryInternal_M05b (fun z : ℤ => (z : ℝ)) (internalComp (zseg_val_internal a b) in_left)
    exact ⟨w, funext fun p => by rw [← congrFun hw p]; rfl⟩
  have hW : Plot (I := P) (fun p => (E.V (ieval uR p)).wire) := E.legal_wire P uR
  have hA : C.zoneSpace.plot (I := P) (fun p => Law.code ((A (ieval uR p)).cut (hintToReal (ZSeg.val (left p)))).zone) := by
    have h1 := (A.legal P uR).1 P (iid P.obj) (fun p => hintToReal (ZSeg.val (left p))) ht
    have hcongr : ∀ q1 q2 : P.obj, q1 = q2 →
        Law.code ((A (ieval uR q1)).cut (hintToReal (ZSeg.val (left q2)))).zone =
        Law.code ((A (ieval uR q2)).cut (hintToReal (ZSeg.val (left q2)))).zone :=
      fun q1 q2 h => by subst h; rfl
    convert h1 using 1; funext p; exact (hcongr _ p (idEval P.obj p)).symm
  have hB : C.zoneSpace.plot (I := P) (fun p => Law.code ((B (ieval uR p)).cut (hintToReal (ZSeg.val (left p)))).zone) := by
    have h1 := (B.legal P uR).1 P (iid P.obj) (fun p => hintToReal (ZSeg.val (left p))) ht
    have hcongr : ∀ q1 q2 : P.obj, q1 = q2 →
        Law.code ((B (ieval uR q1)).cut (hintToReal (ZSeg.val (left q2)))).zone =
        Law.code ((B (ieval uR q2)).cut (hintToReal (ZSeg.val (left q2)))).zone :=
      fun q1 q2 h => by subst h; rfl
    convert h1 using 1; funext p; exact (hcongr _ p (idEval P.obj p)).symm
  have hprod := EnginePlot.Coherent.legal_prod hW hW
  have hadd : Plot (I := P) (fun p => Knobs.add (E.V (ieval uR p)).wire) :=
    EnginePlot.Coherent.legal_hadd hprod hW (EnginePlot.Coherent.legal_fst hW hW) (EnginePlot.Coherent.legal_snd hW hW)
  have hSup : C.zoneSpace.plot (I := P) (fun p => Law.code (((A (ieval uR p)).cut (hintToReal (ZSeg.val (left p))) ⊔
      (B (ieval uR p)).cut (hintToReal (ZSeg.val (left p)))).zone)) :=
    C.legal_imageZone _ _ _ _ hprod hW (C.legal_prodZone _ _ _ _ hW hW hA hB) hadd
  have hL1 := C.legal_length (P := P) _ _ hW hSup
  have hL2 := C.legal_length (P := P) _ _ hW hB
  obtain ⟨u, hu⟩ := approx_sub hL1 hL2
  refine ⟨u, fun p => ?_⟩
  have hEq : subLeak ((A (right p)).cut (hintToReal (ZSeg.val (left p))))
      ((B (right p)).cut (hintToReal (ZSeg.val (left p)))) =
      C.length (((A (ieval uR p)).cut (hintToReal (ZSeg.val (left p))) ⊔
        (B (ieval uR p)).cut (hintToReal (ZSeg.val (left p)))).zone) -
      C.length ((B (ieval uR p)).cut (hintToReal (ZSeg.val (left p)))).zone := by
    have hp : right p = ieval uR p := congrFun huR p
    have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
        subLeak ((A w1).cut (hintToReal (ZSeg.val (left p)))) ((B w1).cut (hintToReal (ZSeg.val (left p)))) =
        C.length (((A w2).cut (hintToReal (ZSeg.val (left p))) ⊔ (B w2).cut (hintToReal (ZSeg.val (left p)))).zone) -
        C.length ((B w2).cut (hintToReal (ZSeg.val (left p)))).zone := fun w1 w2 h => by
      subst h; rw [subLeak_eq]; unfold Sub.dim; ring
    exact hcongr _ _ hp
  dsimp only; rw [hEq]; exact hu p

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem zseg_count_sub {r za zb : Hy ℤ} (smZ : G.Small (ZSeg (-r) r))
    (ha : -r ≤ za ∧ za ≤ r) (hb : -r ≤ zb ∧ zb ≤ r) :
    hsum (I := ZSeg (-r) r) (fun i =>
      if hintToReal (ZSeg.val i) ≤ hintToReal za ∧ ¬ hintToReal (ZSeg.val i) ≤ hintToReal zb
      then (1 : G.R) else 0) =
    max (res G (hintToReal za) - res G (hintToReal zb)) 0 := by
  have hr_nn : 0 ≤ r := hint_nonneg_of_neg_le ha.1 ha.2
  have hnn_r : (0 : Hy ℝ) ≤ hintToReal r := by simpa only [hintToReal_zero] using hintToReal_mono hr_nn
  have hmZ (z : Hy ℤ) (hz : -r ≤ z ∧ z ≤ r) : G.Mod (hintToReal z) := by
    have h1 : G.Mod (hnatToReal (hcard (ZSeg (-r) r))) := smZ.2
    rw [zseg_card_eq (hint_neg_le_self hr_nn), hintToReal_neg] at h1
    have hmr : G.Mod (hintToReal r) := by
      have hle : |hintToReal r| ≤ |hintToReal r - -hintToReal r + 1| := by
        rw [abs_of_nonneg hnn_r, abs_of_nonneg (by linarith)]; linarith
      exact mod_of_abs_le h1 hle
    have habs_z : |hintToReal z| ≤ hintToReal r :=
      abs_le.mpr ⟨by rw [← hintToReal_neg]; exact hintToReal_mono hz.1, hintToReal_mono hz.2⟩
    exact mod_of_abs_le hmr (by rw [abs_of_nonneg hnn_r]; exact habs_z)
  have hma := hmZ za ha; have hmb := hmZ zb hb
  have hiff (i : ZSeg (-r) r) :
      (hintToReal (ZSeg.val i) ≤ hintToReal za ∧ ¬ hintToReal (ZSeg.val i) ≤ hintToReal zb) ↔
      (zb < ZSeg.val i ∧ ZSeg.val i ≤ za) := by
    rw [hintToReal_le_iff, hintToReal_le_iff, not_le]; tauto
  have hres_eq : res G (hintToReal (max (za - zb) 0)) = max (res G (hintToReal za) - res G (hintToReal zb)) 0 := by
    rcases le_total za zb with h | h
    · have hsub0 : za - zb ≤ 0 := by
        obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ za zb
        have h' := (hyPred₂_iff (· ≤ ·)).mp h
        rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm]
        change hyPred₂ (· ≤ ·) (hyMap₂ (· - ·) _ _) _
        rw [hyMap₂_germ, hyPred₂_iff]; exact h'.mono fun _ hk => by omega
      rw [max_eq_right hsub0, hintToReal_zero, res_zero,
        max_eq_right (sub_nonpos.mpr (res_mono hma hmb (hintToReal_mono h)))]
    · have hsub0 : 0 ≤ za - zb := by
        obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ za zb
        have h' := (hyPred₂_iff (· ≤ ·)).mp h
        rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm]
        change hyPred₂ (· ≤ ·) _ (hyMap₂ (· - ·) _ _)
        rw [hyMap₂_germ, hyPred₂_iff]; exact h'.mono fun _ hk => by omega
      rw [max_eq_left hsub0, hintToReal_sub, res_sub_of_mod hma hmb,
        max_eq_left (sub_nonneg.mpr (res_mono hmb hma (hintToReal_mono h)))]
  rw [← hres_eq]
  obtain ⟨j, fr, fa, fb, hr_eq, ha_eq, hb_eq⟩ := hy_triple_germ r za zb
  have hnr_eq : -r = germ j (fun k => -fr k) := by rw [← hr_eq]; exact hyMap_germ (fun z : ℤ => -z) j fr
  have hlen_eq : zsegLen (-r) r = germ j (fun k => Int.toNat (fr k - (-fr k) + 1)) := by
    unfold zsegLen; rw [hnr_eq, ← hr_eq]
    exact hyMap₂_germ (fun x y : ℤ => (y - x + 1).toNat) j (fun k => -fr k) fr
  let ind : ∀ k, Fin (Int.toNat (fr k - (-fr k) + 1)) → ℝ :=
    fun k i => if fb k < -fr k + (i.val : ℤ) ∧ -fr k + (i.val : ℤ) ≤ fa k then 1 else 0
  let uInd : Arr (ZSeg (-r) r) (fixed ℝ) := pack (arrTok (fin_token hlen_eq) (fixedTok ℝ j)) ind
  have huInd_pay : payload uInd = pay j ind := payPack _ _
  have huInd_app : Approx (I := ZSeg (-r) r)
      (fun i => if hintToReal (ZSeg.val i) ≤ hintToReal za ∧ ¬ hintToReal (ZSeg.val i) ≤ hintToReal zb then (1 : G.R) else 0) uInd := by
    intro i
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hlen_eq))
    have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt huInd_pay q) his.symm)
    have hval_i : ZSeg.val i = germ q.stage (fun k => -fr (q k) + ((is k).val : ℤ)) := by
      have ha_g := reindexGerm hnr_eq q
      have hv_g := valPay (reindexNat hlen_eq q) his.symm
      unfold ZSeg.val hnatToInt
      rw [hv_g]
      have hadd_g : (-r) + hyMap (fun n : ℕ => (n : ℤ)) (germ q.stage fun k => (is k).val) =
          germ q.stage (fun k => -fr (q k) + ((is k).val : ℤ)) := by
        rw [ha_g]
        change hyMap₂ (· + ·) _ (hyMap (fun n : ℕ => (n : ℤ)) _) = _
        rw [hyMap_germ, hyMap₂_germ]
      exact hadd_g
    have htr : (zb < ZSeg.val i ∧ ZSeg.val i ≤ za) ↔
        ∀ᶠ k in base q.stage, fb (q k) < -fr (q k) + ((is k).val : ℤ) ∧ -fr (q k) + ((is k).val : ℤ) ≤ fa (q k) := by
      rw [hval_i, reindexGerm ha_eq.symm q, reindexGerm hb_eq.symm q]
      change (hyPred₂ (· < ·) _ _ ∧ hyPred₂ (· ≤ ·) _ _) ↔ _
      rw [hyPred₂_iff, hyPred₂_iff]
      exact ⟨fun ⟨h1, h2⟩ => h1.and h2, fun h => ⟨h.mono fun _ p => p.1, h.mono fun _ p => p.2⟩⟩
    dsimp only; rw [hev]
    split_ifs with hc
    · have h1 := htr.mp ((hiff i).mp hc)
      have hge : germ q.stage (fun k => ind (q k) (is k)) = (1 : Hy ℝ) := by
        rw [show (1 : Hy ℝ) = germ q.stage (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
        exact germ_eq.mpr (h1.mono fun k hk => by dsimp only [ind]; exact ite_eq_left hk)
      rw [hge, show (1 : G.R).val = 1 from rfl]; exact eqMod_refl 1
    · have hnot : ∀ᶠ k in base q.stage, ¬ (fb (q k) < -fr (q k) + ((is k).val : ℤ) ∧ -fr (q k) + ((is k).val : ℤ) ≤ fa (q k)) :=
        ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun k => Classical.em (fb (q k) < -fr (q k) + ((is k).val : ℤ) ∧ -fr (q k) + ((is k).val : ℤ) ≤ fa (q k)))).resolve_left
          (mt htr.mpr (mt (hiff i).mpr hc))
      have hge : germ q.stage (fun k => ind (q k) (is k)) = (0 : Hy ℝ) := by
        rw [show (0 : Hy ℝ) = germ q.stage (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
        exact germ_eq.mpr (hnot.mono fun k hk => by dsimp only [ind]; exact ite_eq_right hk)
      rw [hge, show (0 : G.R).val = 0 from rfl]; exact eqMod_refl 0
  rw [Approx.hsum_eq smZ huInd_app]
  congr 1
  rw [sumAt (fin_token hlen_eq) huInd_pay]
  have ha1 : ∀ᶠ k in base j, -fr k ≤ fa k ∧ fa k ≤ fr k := by
    have h1 := ha.1; have h2 := ha.2
    rw [hnr_eq, ← ha_eq] at h1; rw [← ha_eq, ← hr_eq] at h2
    exact ((hyPred₂_iff (· ≤ ·)).mp h1).and ((hyPred₂_iff (· ≤ ·)).mp h2)
  have hb1 : ∀ᶠ k in base j, -fr k ≤ fb k ∧ fb k ≤ fr k := by
    have h1 := hb.1; have h2 := hb.2
    rw [hnr_eq, ← hb_eq] at h1; rw [← hb_eq, ← hr_eq] at h2
    exact ((hyPred₂_iff (· ≤ ·)).mp h1).and ((hyPred₂_iff (· ≤ ·)).mp h2)
  have hrhs : hintToReal (max (za - zb) 0) = germ j (fun k => ((max (fa k - fb k) 0 : ℤ) : ℝ)) := by
    rw [← ha_eq, ← hb_eq, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm]
    unfold hintToReal
    change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ max (hyMap₂ (· - ·) _ _) _) = _
    rw [hyMap₂_germ, hyMap₂_germ, hyMap_germ]
  rw [hrhs]; apply germ_eq.mpr
  filter_upwards [ha1, hb1] with k ⟨hka1, hka2⟩ ⟨hkb1, hkb2⟩
  rw [tsum_fintype]
  dsimp only [ind]
  rw [Finset.sum_boole]
  norm_cast
  have hbij : (Finset.univ.filter (fun i : Fin (Int.toNat (fr k - (-fr k) + 1)) =>
      fb k < -fr k + (i.val : ℤ) ∧ -fr k + (i.val : ℤ) ≤ fa k)).card = (max (fa k - fb k) 0).toNat := by
    let emb : Fin (Int.toNat (fr k - (-fr k) + 1)) ↪ ℤ :=
      ⟨fun i => -fr k + (i.val : ℤ), fun i1 i2 h => Fin.ext (Nat.cast_injective (add_left_cancel h : (i1.val : ℤ) = (i2.val : ℤ)))⟩
    have hmap : (Finset.univ.filter (fun i : Fin (Int.toNat (fr k - (-fr k) + 1)) =>
        fb k < -fr k + (i.val : ℤ) ∧ -fr k + (i.val : ℤ) ≤ fa k)).map emb = Finset.Ioc (fb k) (fa k) := by
      ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ioc, emb]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun ⟨hz1, hz2⟩ => ?_⟩
      have hz_nn : 0 ≤ z + fr k := by omega
      have hlen_nn : 0 ≤ fr k - -fr k + 1 := by omega
      have hlt_nat : (z + fr k).toNat < (fr k - -fr k + 1).toNat := by
        have h1 : ((z + fr k).toNat : ℤ) = z + fr k := Int.toNat_of_nonneg hz_nn
        have h2 : ((fr k - -fr k + 1).toNat : ℤ) = fr k - -fr k + 1 := Int.toNat_of_nonneg hlen_nn
        omega
      have hval_z : -fr k + ((z + fr k).toNat : ℤ) = z := by
        have h1 : ((z + fr k).toNat : ℤ) = z + fr k := Int.toNat_of_nonneg hz_nn
        omega
      refine ⟨⟨(z + fr k).toNat, hlt_nat⟩, ?_, hval_z⟩
      rw [hval_z]; exact ⟨hz1, hz2⟩
    rw [← Finset.card_map emb, hmap, Int.card_Ioc]
    rcases le_total (fa k - fb k) 0 with hle | hle
    · rw [max_eq_right hle, Int.toNat_of_nonpos hle]; rfl
    · rw [max_eq_left hle]
  rw [hbij]; exact Int.toNat_of_nonneg (le_max_right _ _)

private theorem frame_over_le_zseg_hsum {V : C.Obj} {A B : Flag V} {r : Hy ℤ}
    (smZ : G.Small (ZSeg (-r) r)) (ba : A.ZOn (-r) r) (bb : B.ZOn (-r) r)
    {F : Frame V} (a : F.Code A) (b : F.Code B) :
    hsum (I := F.index) (fun k => max (a.res k - b.res k) 0 * F.mass k) ≤
      hsum (I := ZSeg (-r) r) (fun i => subLeak (A.cut (hintToReal (ZSeg.val i))) (B.cut (hintToReal (ZSeg.val i)))) := by
  let g : ZSeg (-r) r → F.index → G.R := fun i k =>
    if hintToReal (ZSeg.val i) ≤ a.val k ∧ ¬ hintToReal (ZSeg.val i) ≤ b.val k then F.mass k else 0
  have hleak_eq (i : ZSeg (-r) r) :
      subLeak (A.cut (hintToReal (ZSeg.val i))) (B.cut (hintToReal (ZSeg.val i))) =
      hsum (I := F.index) (fun k => g i k) := by
    rw [subLeak_eq, ((a.marks (hintToReal (ZSeg.val i))).sup (b.marks (hintToReal (ZSeg.val i)))).dim,
      (b.marks (hintToReal (ZSeg.val i))).dim]
    have hps := frame_ite_mass_approx F (internal_or_pred
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal (ZSeg.val i))) a.internal)
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal (ZSeg.val i))) b.internal))
    have hpb := frame_ite_mass_approx F
      (internal_real_le (internalConst F.index (B := fixed ℝ) (hintToReal (ZSeg.val i))) b.internal)
    rw [← hsum_sub F.small hps hpb]
    congr 1; funext k; dsimp only [g]
    by_cases ha : hintToReal (ZSeg.val i) ≤ a.val k <;> by_cases hb : hintToReal (ZSeg.val i) ≤ b.val k <;>
      simp [ha, hb]
  have hpair_g : ∃ u, Approx (I := ProdObj (ZSeg (-r) r) F.index) (fun p => g (left p) (right p)) u := by
    have hzr : IsInternal (A := ProdObj (ZSeg (-r) r) F.index) (B := fixed ℝ) (fun p => hintToReal (ZSeg.val (left p))) := by
      obtain ⟨w, hw⟩ := unaryInternal_M05b (fun z : ℤ => (z : ℝ)) (internalComp (zseg_val_internal (-r) r) in_left)
      exact ⟨w, funext fun p => by rw [← congrFun hw p]; rfl⟩
    have hp1 := internal_real_le hzr (internalComp a.internal in_right)
    have hp2 := internal_real_le hzr (internalComp b.internal in_right)
    obtain ⟨u2, hu2⟩ := hp2
    have hnp2 : ∃ v : IPred (ProdObj (ZSeg (-r) r) F.index),
        ∀ p, Truth (ieval v p) ↔ ¬ hintToReal (ZSeg.val (left p)) ≤ b.val (right p) := by
      obtain ⟨v, hv⟩ := unaryInternal_M05b (fun x : Prop => ¬ x) ⟨u2, rfl⟩
      refine ⟨v, fun p => ?_⟩
      rw [← hu2 p, ← congrFun hv p]
      obtain ⟨j, fp, hfp⟩ := hy_single_germ (ieval u2 p)
      rw [← hfp, hyMap_germ]
      have ht (f : Sample → Prop) : Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
        unfold Truth
        have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔ germ j f = germ j (fun _ => True) := by
          rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
          exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
            fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
        rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
      rw [ht, ht]
      exact ⟨fun hnt ht0 => (Eventually.exists ((hnt.and ht0).mono fun _ ⟨x, y⟩ => x y)).choose_spec,
        fun hnot => ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
          (Eventually.of_forall fun k => Classical.em (fp k))).resolve_left hnot⟩
    have hand := internal_and_pred hp1 hnp2
    obtain ⟨um, hum⟩ := frame_mass_approx F
    obtain ⟨um', hum'⟩ := internalComp ⟨um, rfl⟩ (in_right (I := ZSeg (-r) r) (J := F.index))
    obtain ⟨w, hw⟩ := approx_ite hand ⟨um', fun p => by rw [← congrFun hum' p]; exact hum (right p)⟩
      (approx_const _ 0)
    exact ⟨w, fun p => by
      have hwp := hw p; dsimp only [g] at hwp ⊢
      by_cases h1 : hintToReal (ZSeg.val (left p)) ≤ a.val (right p) <;>
        by_cases h2 : hintToReal (ZSeg.val (left p)) ≤ b.val (right p) <;>
        simpa only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false] using hwp⟩
  simp_rw [hleak_eq]
  rw [hsum_comm smZ F.small hpair_g]
  refine hsum_le F.small (frame_max_sub_mass_approx a b) (approx_hsum_right smZ hpair_g) fun k => ?_
  rcases (F.mass_nonneg k).eq_or_lt with hm0 | hmpos
  · rw [← hm0, mul_zero]
    have hg0 : (fun i => g i k) = fun _ => 0 := funext fun i => by dsimp only [g]; split_ifs <;> simp [← hm0]
    rw [hg0, hsum_zero smZ]
  · obtain ⟨za, hza⟩ := code_val_int_of_integral ba.integral a hmpos
    obtain ⟨zb, hzb⟩ := code_val_int_of_integral bb.integral b hmpos
    have hba := code_val_within ba.within a hmpos
    have hbb := code_val_within bb.within b hmpos
    rw [hza, hintToReal_le_iff, hintToReal_le_iff] at hba
    rw [hzb, hintToReal_le_iff, hintToReal_le_iff] at hbb
    have hpull : hsum (I := ZSeg (-r) r) (fun i => g i k) =
        hsum (I := ZSeg (-r) r) (fun i =>
          if hintToReal (ZSeg.val i) ≤ hintToReal za ∧ ¬ hintToReal (ZSeg.val i) ≤ hintToReal zb
          then (1 : G.R) else 0) * F.mass k := by
      have hzr1 : IsInternal (A := ZSeg (-r) r) (B := fixed ℝ) (fun i => hintToReal (ZSeg.val i)) := by
        obtain ⟨w, hw⟩ := unaryInternal_M05b (fun z : ℤ => (z : ℝ)) (zseg_val_internal (-r) r)
        exact ⟨w, funext fun i => by rw [← congrFun hw i]; rfl⟩
      have hnp2 : ∃ v : IPred (ZSeg (-r) r),
          ∀ i, Truth (ieval v i) ↔ ¬ hintToReal (ZSeg.val i) ≤ hintToReal zb := by
        obtain ⟨u, hu⟩ := internal_real_le hzr1 (internalConst _ (B := fixed ℝ) (hintToReal zb))
        obtain ⟨v, hv⟩ := unaryInternal_M05b (fun x : Prop => ¬ x) ⟨u, rfl⟩
        refine ⟨v, fun i => ?_⟩
        rw [← hu i, ← congrFun hv i]
        obtain ⟨j, fp, hfp⟩ := hy_single_germ (ieval u i)
        rw [← hfp, hyMap_germ]
        have ht (f : Sample → Prop) : Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
          unfold Truth
          have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔ germ j f = germ j (fun _ => True) := by
            rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
            exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
              fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
          rw [h1, germ_eq]; exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
        rw [ht, ht]
        exact ⟨fun hnt ht0 => (Eventually.exists ((hnt.and ht0).mono fun _ ⟨x, y⟩ => x y)).choose_spec,
          fun hnot => ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
            (Eventually.of_forall fun k => Classical.em (fp k))).resolve_left hnot⟩
      have hp := internal_and_pred
        (internal_real_le hzr1 (internalConst _ (B := fixed ℝ) (hintToReal za))) hnp2
      have hp_app : ∃ u, Approx (I := ZSeg (-r) r) (fun i =>
          if hintToReal (ZSeg.val i) ≤ hintToReal za ∧ ¬ hintToReal (ZSeg.val i) ≤ hintToReal zb
          then (1 : G.R) else 0) u := by
        obtain ⟨u, hu⟩ := approx_ite hp (approx_const _ (1 : G.R)) (approx_const _ (0 : G.R))
        exact ⟨u, fun i => by
          have hui := hu i; dsimp only at hui ⊢
          by_cases h1 : hintToReal (ZSeg.val i) ≤ hintToReal za <;>
            by_cases h2 : hintToReal (ZSeg.val i) ≤ hintToReal zb <;>
            simpa only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false] using hui⟩
      rw [mul_comm, ← hsum_mul_left smZ (F.mass k) hp_app]
      congr 1; funext i; dsimp only [g]; rw [hza, hzb]; split_ifs <;> ring
    rw [hpull, zseg_count_sub smZ hba hbb]
    change max (res G (a.val k) - res G (b.val k)) 0 * F.mass k ≤ _
    rw [hza, hzb]

/-- Direct `d2 ≤ (2 * r) * (over X Y + over Y X)` and `near_of_high`! -/
theorem Ray.near_of_high (hx : X.Whole p) (hy : Y.Whole p)
    (h : ∀ i : Hy ℤ, X.high p i = Y.high p i) : Ray.Near p X Y := by
  obtain ⟨r, nr, mr, bx, by'⟩ := hx.fits hy
  have mR : G.Mod (hintToReal r) := mod_of_grow mr (mod_mem p.property)
  have smZ : G.Small (ZSeg (-r) r) := zseg_small (by rw [hintToReal_neg]; exact mod_neg mR) mR
  have hcZ : W1.Grow p.val (res G (hnatToReal (hcard (ZSeg (-r) r)))).val 1 := by
    rw [zseg_card_eq (hint_neg_le_self nr), hintToReal_neg]
    have h2r : W1.Grow p.val (hintToReal r - -hintToReal r + 1) 1 := by
      rw [show hintToReal r - -hintToReal r + 1 = 2 * hintToReal r + 1 by ring]
      exact grow_add (grow_mul_nat 2 mr) (grow_one p.val)
    exact grow_of_mod_grow (mod_add (mod_sub mR (mod_neg mR)) (mod_one G)) h2r
  have hover_le (A B : E.Ray) (ba : A.ZBox r) (bb : B.ZBox r)
      (hle : ∀ i : Hy ℤ, A.high p i ≤ B.high p i) : W1.AlmostEq p.val (A.rayOver B).val 0 := by
    have hpair := ray_zseg_leak_pair_approx_aux A B smZ
    have hbound : A.rayOver B ≤ hsum (I := ZSeg (-r) r) (fun i => (A.cut (hintToReal (ZSeg.val i))).leak (B.cut (hintToReal (ZSeg.val i)))) := by
      let fLeak : ZSeg (-r) r → E.Ω → G.R := fun i w =>
        subLeak ((A w).cut (hintToReal (ZSeg.val i))) ((B w).cut (hintToReal (ZSeg.val i)))
      have hleak_fun : (fun i : ZSeg (-r) r => (A.cut (hintToReal (ZSeg.val i))).leak (B.cut (hintToReal (ZSeg.val i)))) =
          fun i => ErXtrClean.ravg (fLeak i) / E.mass := funext fun _ => rfl
      have hcomm : ErXtrClean.ravg (fun w => hsum (I := ZSeg (-r) r) (fun i => fLeak i w)) =
          hsum (I := ZSeg (-r) r) (fun i => ErXtrClean.ravg (fLeak i)) :=
        (ravg_hsum_comm (f := fLeak) smZ hpair).symm
      have hravg_app : ∃ w, Approx (I := ZSeg (-r) r) (fun i => ErXtrClean.ravg (fLeak i)) w :=
        approx_ravg_of_pair (f := fLeak) hpair
      have hmean_sum : hsum (I := ZSeg (-r) r) (fun i => (A.cut (hintToReal (ZSeg.val i))).leak (B.cut (hintToReal (ZSeg.val i)))) =
          E.mean (fun w => hsum (I := ZSeg (-r) r) (fun i => fLeak i w)) := by
        rw [hleak_fun, hsum_div smZ E.mass hravg_app, ← hcomm]; rfl
      rw [hmean_sum]
      refine E.mean_mono (ray_over_approx_aux A B) (approx_hsum_right (f := fLeak) smZ hpair) fun w => ?_
      obtain ⟨F, a, b, _⟩ := flagFrame (A w) (B w)
      rw [flagOver_code a b]
      exact frame_over_le_zseg_hsum smZ (ba w) (bb w) a b
    have hnn : 0 ≤ A.rayOver B := by
      unfold Ray.rayOver; rw [← E.mean_zero]
      exact E.mean_mono (approx_const E.Ω 0) (ray_over_approx_aux A B) (fun w => flagOver_nonneg (A w) (B w))
    have hzero : W1.AlmostEq p.val (hsum (I := ZSeg (-r) r) (fun i =>
        (A.cut (hintToReal (ZSeg.val i))).leak (B.cut (hintToReal (ZSeg.val i))))).val 0 :=
      hsum_almostEq_zero smZ hcZ (approx_div E.mass (approx_ravg_of_pair (f := fun i w =>
          subLeak ((A w).cut (hintToReal (ZSeg.val i))) ((B w).cut (hintToReal (ZSeg.val i)))) hpair)) fun i => by
        have hi : W1.Much p.val ((A.cut (hintToReal (ZSeg.val i))).leak (B.cut (hintToReal (ZSeg.val i)))).val 1 :=
          wall_le.mp (hle (ZSeg.val i))
        change W1.Much p.val (((A.cut (hintToReal (ZSeg.val i))).leak (B.cut (hintToReal (ZSeg.val i)))).val - 0) 1
        rwa [sub_zero]
    change W1.Much p.val ((hsum (I := ZSeg (-r) r) (fun i =>
      (A.cut (hintToReal (ZSeg.val i))).leak (B.cut (hintToReal (ZSeg.val i))))).val - 0) 1 at hzero
    change W1.Much p.val ((A.rayOver B).val - 0) 1
    rw [sub_zero] at hzero ⊢
    exact much_of_le hnn hbound hzero
  have hd2_le : X.d2 Y ≤ (2 * res G (hintToReal r)) * (X.rayOver Y + Y.rayOver X) := by
    unfold Ray.d2 Ray.rayOver
    rw [← E.mean_add (ray_over_approx_aux X Y) (ray_over_approx_aux Y X),
      ← E.mean_mul (2 * res G (hintToReal r)) (approx_add (ray_over_approx_aux X Y) (ray_over_approx_aux Y X))]
    refine E.mean_mono (E.ray_d2_approx X Y)
      (approx_mul _ (approx_add (ray_over_approx_aux X Y) (ray_over_approx_aux Y X))) fun w => ?_
    obtain ⟨F, x, y, _⟩ := flagFrame (X w) (Y w)
    rw [flag_d_sq_pair, flag_d_sq_code x y, flagOver_code x y, flagOver_code y x,
      ← hsum_add F.small (frame_max_sub_mass_approx x y) (frame_max_sub_mass_approx y x),
      ← hsum_mul_left F.small (2 * res G (hintToReal r))
        (approx_add (frame_max_sub_mass_approx x y) (frame_max_sub_mass_approx y x))]
    have hsq_app : ∃ u, Approx (I := F.index) (fun k => (x.res k - y.res k) ^ 2 * F.mass k) u := by
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx x x) (frame_code_pair_approx y y))
        (approx_mul 2 (frame_code_pair_approx x y))
      refine ⟨u, fun k => ?_⟩
      have heq : (x.res k - y.res k) ^ 2 * F.mass k =
          x.res k * x.res k * F.mass k + y.res k * y.res k * F.mass k -
          2 * (x.res k * y.res k * F.mass k) := by ring
      dsimp only; rw [heq]; exact hu k
    refine hsum_le F.small hsq_app
      (approx_mul (2 * res G (hintToReal r))
        (approx_add (frame_max_sub_mass_approx x y) (frame_max_sub_mass_approx y x))) fun k => ?_
    rcases (F.mass_nonneg k).eq_or_lt with hm0 | hmpos
    · rw [← hm0, mul_zero, mul_zero, mul_zero, add_zero, mul_zero]
    · have hbx := code_val_within (bx w).within x hmpos
      have hby := code_val_within (by' w).within y hmpos
      have hrx : |x.res k| ≤ res G (hintToReal r) := by
        have h1 := res_mono (by rw [hintToReal_neg]; exact mod_neg mR) (x.mod k) hbx.1
        have h2 := res_mono (x.mod k) mR hbx.2
        rw [hintToReal_neg, res_neg_of_mod mR] at h1
        exact abs_le.mpr ⟨h1, h2⟩
      have hry : |y.res k| ≤ res G (hintToReal r) := by
        have h1 := res_mono (by rw [hintToReal_neg]; exact mod_neg mR) (y.mod k) hby.1
        have h2 := res_mono (y.mod k) mR hby.2
        rw [hintToReal_neg, res_neg_of_mod mR] at h1
        exact abs_le.mpr ⟨h1, h2⟩
      have habs : |x.res k - y.res k| ≤ 2 * res G (hintToReal r) := by
        have h1 := abs_le.mp hrx; have h2 := abs_le.mp hry
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax_sum : max (x.res k - y.res k) 0 + max (y.res k - x.res k) 0 = |x.res k - y.res k| := by
        rcases le_total (x.res k) (y.res k) with hle | hle
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
            zero_add, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), add_zero,
            abs_of_nonneg (sub_nonneg.mpr hle)]
      have hsq : (x.res k - y.res k) ^ 2 ≤ (2 * res G (hintToReal r)) * (max (x.res k - y.res k) 0 + max (y.res k - x.res k) 0) := by
        rw [hmax_sum, ← sq_abs]; nlinarith only [habs, abs_nonneg (x.res k - y.res k)]
      have hm := F.mass_nonneg k
      have hmul := mul_le_mul_of_nonneg_right hsq hm
      nlinarith only [hmul]
  have ho1 := hover_le X Y bx by' (fun i => (h i).le)
  have ho2 := hover_le Y X by' bx (fun i => (h i).ge)
  change W1.Much p.val ((X.rayOver Y).val - 0) 1 at ho1
  change W1.Much p.val ((Y.rayOver X).val - 0) 1 at ho2
  rw [sub_zero] at ho1 ho2
  have hgr2r : W1.Grow p.val (2 * res G (hintToReal r)).val 1 :=
    grow_mul_nat 2 (grow_of_mod_grow mR mr)
  exact much_of_le (X.d2_nonneg Y) hd2_le
    (by change W1.Much p.val ((2 * res G (hintToReal r)).val * (X.rayOver Y + Y.rayOver X).val) 1
        rw [mul_comm]; exact much_mul_grow (much_add ho1 ho2) hgr2r)

structure Bay.Wave (F : Bay E p) (X X' : E.Ray) : Prop where
  beam : F.Beam X X'
  fst : X.Whole p
  snd : X'.Whole p

theorem Bay.Wave.zero {F : Bay E p} : F.Wave 0 0 :=
  ⟨Bay.Beam.zero, Ray.Whole.zero, Ray.Whole.zero⟩

theorem Bay.Wave.symm {F : Bay E p} (x : F.Wave X X') : F.Wave X' X :=
  ⟨x.beam.symm, x.snd, x.fst⟩

theorem Bay.Wave.add {F : Bay E p} (x : F.Wave X X') (y : F.Wave Y Y') : F.Wave (X + Y) (X' + Y') :=
  ⟨x.beam.add y.beam, x.fst.add y.fst, x.snd.add y.snd⟩

theorem Bay.Wave.compl {F : Bay E p} (x : F.Wave X X') : Ray.OppBits p X X' :=
  x.beam.opp.bits x.fst.integral x.snd.integral

theorem Bay.Wave.split {F : Bay E p} (x : F.Wave X X') (y : F.Wave Y Y') : Ray.SplitBits p X Y Y' :=
  Ray.beam_bits y.beam x.beam.fst y.fst y.snd x.fst

def Ray.Horn (p : G.R) (X Y Z : E.Ray) : Prop :=
  ∀ i j : Hy ℤ, X.high p i ⊓ Y.high p j ≤ Z.high p (i + j)

end BendAndWave

end LabCore.Lab

namespace LabChannels
end LabChannels

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
