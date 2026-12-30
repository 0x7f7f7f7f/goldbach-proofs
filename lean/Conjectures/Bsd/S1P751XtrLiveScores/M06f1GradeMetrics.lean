import Conjectures.Bsd.S1P751XtrLiveScores.M06eStackAndScreen

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Grading engine (`Grade/{See,Square,Slices,Loss,Bins,Tick,Moment,Incidence,Pay}`)
   adapted cleanly to `HXSysGlobal` + `Frame` + `Mesh.integral` without `Flag.pi`. -/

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
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject PlayerDials
open scoped Classical

namespace GradeOps

/-! ## 1. `Frame.Code` Combinators & `Flag` Metric Functions -/

section FlagMetrics
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

theorem unaryInternalG {I : Obj.{0}} {α β : Type} (f : α → β) {g : I → Hy α}
    (hg : IsInternal (A := I) (B := fixed α) g) :
    IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ => f x) hg hg
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fi, hfi⟩ := hy_single_germ (g i)
  rw [← hfi, hyMap₂_germ, hyMap_germ]

private theorem mod_minG {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) : G.Mod (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem mod_maxG {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) : G.Mod (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

def codeSup {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) : F.Code (flagSup X Y) where
  val i := max (x.val i) (y.val i)
  mod i := mod_maxG (x.mod i) (y.mod i)
  internal := ErXtrClean.XTR.Scan.binaryInternal max x.internal y.internal
  low i := by
    change F.low i ≤ X.cut (max (x.val i) (y.val i)) ⊔ Y.cut (max (x.val i) (y.val i))
    rcases le_total (x.val i) (y.val i) with h | h
    · rw [max_eq_right h]; exact (y.low i).trans le_sup_right
    · rw [max_eq_left h]; exact (x.low i).trans le_sup_left
  high {i t} h := by
    change X.cut t ⊔ Y.cut t ≤ F.high i
    exact sup_le (x.high (lt_of_le_of_lt (le_max_left _ _) h)) (y.high (lt_of_le_of_lt (le_max_right _ _) h))

def codeInf {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) : F.Code (flagInf X Y) where
  val i := min (x.val i) (y.val i)
  mod i := mod_minG (x.mod i) (y.mod i)
  internal := ErXtrClean.XTR.Scan.binaryInternal min x.internal y.internal
  low i := by
    change F.low i ≤ X.cut (min (x.val i) (y.val i)) ⊓ Y.cut (min (x.val i) (y.val i))
    exact le_inf ((x.low i).trans (X.antitone (min_le_left _ _))) ((y.low i).trans (Y.antitone (min_le_right _ _)))
  high {i t} h := by
    change X.cut t ⊓ Y.cut t ≤ F.high i
    rcases le_total (x.val i) (y.val i) with hle | hle
    · rw [min_eq_left hle] at h; exact inf_le_left.trans (x.high h)
    · rw [min_eq_right hle] at h; exact inf_le_right.trans (y.high h)

def codeClamp {F : Frame V} {X : Flag V} (x : F.Code X) (a b : Hy ℝ) (ma : G.Mod a) (mb : G.Mod b) :
    F.Code (flagClamp X a b ma mb) :=
  codeInf (codeSup x (Frame.Code.const F a ma)) (Frame.Code.const F b mb)

def codeMid {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) : F.Code (flagMid X Y) :=
  (x.add y).scale (1 / 2) (mod_half G)

def flagMoment (X : Flag V) (A : V.Sub) : G.R :=
  R12EngineLift.Flag.liftCuts X.cut (fun B => (A ⊓ B).dim)

def flagNormSq (X : Flag V) : G.R :=
  R12EngineLift.Flag.pairCuts X.cut X.cut

def flagOver (X Y : Flag V) : G.R :=
  flagTr (flagSup X Y) - flagTr Y

def flagD1 (X Y : Flag V) : G.R :=
  flagOver X Y + flagOver Y X

def flagFat (X Y : Flag V) (A : V.Sub) : G.R :=
  flagMoment (flagMid X Y) A - (flagMoment X A + flagMoment Y A) / 2

def flagBend (X Y Z : Flag V) : G.R :=
  R12EngineLift.Flag.pairCuts (flagMid X Y).cut Z.cut -
    (R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut Z.cut) / 2

def flagWiggle (X : Flag V) (A : V.Sub) : G.R :=
  flagMoment (flagSup X (flagZero V)) A - flagMoment (flagInf X (flagZero V)) A

omit [EngineHxLaws C] in
theorem flagMoment_bot (X : Flag V) : flagMoment X ⊥ = 0 := by
  unfold flagMoment R12EngineLift.Flag.liftCuts
  have h0 : (fun t => ((⊥ : V.Sub) ⊓ X.cut t).dim - ((⊥ : V.Sub) ⊓ R12EngineLift.Flag.zeroCut V t).dim) = fun _ => 0 :=
    funext fun _ => by rw [bot_inf_eq, bot_inf_eq, sub_self]
  rw [h0]; exact mesh_integral_zero G

omit [EngineHxLaws C] in
theorem flagMoment_top (X : Flag V) : flagMoment X ⊤ = flagTr X := by
  unfold flagMoment flagTr R12EngineLift.Flag.liftCuts
  refine congrArg ErXtrClean.Mesh.integral (funext fun _ => ?_)
  dsimp only; rw [top_inf_eq, top_inf_eq]

theorem flagTr_mono {X Y : Flag V} (h : ∀ t, X.cut t ≤ Y.cut t) : flagTr X ≤ flagTr Y := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  unfold flagTr; rw [x.tr, y.tr]
  refine hsum_le F.small (frame_res_mul_mass_approx F x.val x.internal x.mod)
    (frame_res_mul_mass_approx F y.val y.internal y.mod) fun i => ?_
  by_cases h0 : F.low i ≤ F.high i
  · rw [F.cross_zero h0, mul_zero, mul_zero]
  · have hle : x.val i ≤ y.val i := by
      by_contra hgt; push Not at hgt
      exact h0 ((x.low i).trans ((h _).trans (y.high hgt)))
    exact mul_le_mul_of_nonneg_right (res_mono (x.mod i) (y.mod i) hle) (F.mass_nonneg i)

theorem flagTr_zero : flagTr (flagZero V) = 0 := by
  obtain ⟨F, x, _⟩ := flagOrderedFrame (flagZero V)
  let hz : F.Code (flagZero V) := Frame.Code.zero F
  unfold flagTr; rw [hz.tr]
  have h0 : (fun i : F.index => hz.res i * F.mass i) = fun _ => 0 :=
    funext fun i => by change res G 0 * F.mass i = 0; rw [res_zero, zero_mul]
  rw [h0, hsum_zero F.small]

theorem flagTr_const (a : Hy ℝ) (ma : G.Mod a) : flagTr (flagConst V a ma) = res G a * V.dim := by
  obtain ⟨F, _, _⟩ := flagOrderedFrame (flagConst V a ma)
  let hc : F.Code (flagConst V a ma) := Frame.Code.const F a ma
  unfold flagTr; rw [hc.tr]
  change hsum (I := F.index) (fun i => res G a * F.mass i) = res G a * V.dim
  rw [hsum_mul_left F.small (res G a) (frame_mass_approx F), F.sum_mass]

theorem flagTr_mid (X Y : Flag V) : flagTr (flagMid X Y) = (flagTr X + flagTr Y) / 2 := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  let xm := codeMid x y
  unfold flagTr; rw [xm.tr, x.tr, y.tr]
  change hsum (I := F.index) (fun i => xm.res i * F.mass i) =
    (hsum (I := F.index) (fun i => res G (x.val i) * F.mass i) +
     hsum (I := F.index) (fun i => res G (y.val i) * F.mass i)) / 2
  rw [← hsum_add F.small (frame_res_mul_mass_approx F x.val x.internal x.mod)
    (frame_res_mul_mass_approx F y.val y.internal y.mod),
    div_eq_mul_inv, mul_comm, ← hsum_mul_left F.small (2 : G.R)⁻¹
      (approx_add (frame_res_mul_mass_approx F x.val x.internal x.mod) (frame_res_mul_mass_approx F y.val y.internal y.mod))]
  refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
  change res G (max (1 / 2 : Hy ℝ) 0 * (x.val i + y.val i)) * F.mass i =
    (2 : G.R)⁻¹ * (res G (x.val i) * F.mass i + res G (y.val i) * F.mass i)
  rw [max_eq_left (by norm_num : (0 : Hy ℝ) ≤ 1 / 2),
    res_mul_of_mod (mod_half G) (mod_add (x.mod i) (y.mod i)),
    res_half, res_add_of_mod (x.mod i) (y.mod i)]
  ring

theorem flagMid_normSq (X Y : Flag V) :
    flagNormSq (flagMid X Y) = (flagNormSq X + flagNormSq Y) / 2 - X.d Y ^ 2 / 4 := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  let xm := codeMid x y
  rw [flagNormSq, flagNormSq, flagNormSq, xm.pair xm, x.pair x, y.pair y, flag_d_sq_pair, flag_d_sq_code x y]
  have hx2 := frame_code_pair_approx x x
  have hy2 := frame_code_pair_approx y y
  have hd2 : ∃ u, Approx (I := F.index) (fun i => (x.res i - y.res i) ^ 2 * F.mass i) u := by
    obtain ⟨u, hu⟩ := approx_sub (approx_add hx2 hy2) (approx_mul 2 (frame_code_pair_approx x y))
    refine ⟨u, fun i => ?_⟩
    have heq : (x.res i - y.res i) ^ 2 * F.mass i =
        x.res i * x.res i * F.mass i + y.res i * y.res i * F.mass i - 2 * (x.res i * y.res i * F.mass i) := by ring
    dsimp only; rw [heq]; exact hu i
  rw [← hsum_add F.small hx2 hy2, div_eq_mul_inv, mul_comm _ (2 : G.R)⁻¹,
    ← hsum_mul_left F.small (2 : G.R)⁻¹ (approx_add hx2 hy2),
    div_eq_mul_inv, mul_comm _ (4 : G.R)⁻¹, ← hsum_mul_left F.small (4 : G.R)⁻¹ hd2,
    ← hsum_sub F.small (approx_mul (2 : G.R)⁻¹ (approx_add hx2 hy2)) (approx_mul (4 : G.R)⁻¹ hd2)]
  refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
  have hmi : xm.res i = (x.res i + y.res i) / 2 := by
    change res G (max (1 / 2 : Hy ℝ) 0 * (x.val i + y.val i)) = (res G (x.val i) + res G (y.val i)) / 2
    rw [max_eq_left (by norm_num : (0 : Hy ℝ) ≤ 1 / 2),
      res_mul_of_mod (mod_half G) (mod_add (x.mod i) (y.mod i)),
      res_half, res_add_of_mod (x.mod i) (y.mod i)]
    ring
  rw [hmi]; ring

theorem flagOver_code {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) :
    flagOver X Y = hsum (I := F.index) (fun i => max (x.res i - y.res i) 0 * F.mass i) := by
  unfold flagOver flagTr
  rw [(codeSup x y).tr, y.tr]
  change hsum (I := F.index) (fun i => res G ((codeSup x y).val i) * F.mass i) -
    hsum (I := F.index) (fun i => res G (y.val i) * F.mass i) = _
  rw [← hsum_sub F.small (frame_res_mul_mass_approx F (codeSup x y).val (codeSup x y).internal (codeSup x y).mod)
      (frame_res_mul_mass_approx F y.val y.internal y.mod)]
  refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
  change res G (max (x.val i) (y.val i)) * F.mass i - res G (y.val i) * F.mass i =
    max (res G (x.val i) - res G (y.val i)) 0 * F.mass i
  rw [← sub_mul]
  congr 1
  rcases le_total (x.val i) (y.val i) with h | h
  · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr (res_mono (x.mod i) (y.mod i) h))]
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr (res_mono (y.mod i) (x.mod i) h))]

theorem flagD1_code {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) :
    flagD1 X Y = hsum (I := F.index) (fun i => |x.res i - y.res i| * F.mass i) := by
  unfold flagD1
  rw [flagOver_code x y, flagOver_code y x]
  have h1 : ∃ u, Approx (I := F.index) (fun i => max (x.res i - y.res i) 0 * F.mass i) u := by
    let hsup := codeSup x y
    obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx F hsup.val hsup.internal hsup.mod)
      (frame_res_mul_mass_approx F y.val y.internal y.mod)
    refine ⟨u, fun i => ?_⟩
    have heq : max (x.res i - y.res i) 0 * F.mass i = hsup.res i * F.mass i - y.res i * F.mass i := by
      rw [← sub_mul]; congr 1
      change max (res G (x.val i) - res G (y.val i)) 0 = res G (max (x.val i) (y.val i)) - res G (y.val i)
      rcases le_total (x.val i) (y.val i) with h | h
      · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr (res_mono (x.mod i) (y.mod i) h))]
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr (res_mono (y.mod i) (x.mod i) h))]
    dsimp only; rw [heq]; exact hu i
  have h2 : ∃ u, Approx (I := F.index) (fun i => max (y.res i - x.res i) 0 * F.mass i) u := by
    let hsup := codeSup y x
    obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx F hsup.val hsup.internal hsup.mod)
      (frame_res_mul_mass_approx F x.val x.internal x.mod)
    refine ⟨u, fun i => ?_⟩
    have heq : max (y.res i - x.res i) 0 * F.mass i = hsup.res i * F.mass i - x.res i * F.mass i := by
      rw [← sub_mul]; congr 1
      change max (res G (y.val i) - res G (x.val i)) 0 = res G (max (y.val i) (x.val i)) - res G (x.val i)
      rcases le_total (y.val i) (x.val i) with h | h
      · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr (res_mono (y.mod i) (x.mod i) h))]
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr (res_mono (x.mod i) (y.mod i) h))]
    dsimp only; rw [heq]; exact hu i
  rw [← hsum_add F.small h1 h2]
  refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
  rw [← add_mul]; congr 1
  rcases le_total (x.res i) (y.res i) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring

theorem flagTail_sq_code {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) (a : G.R) :
    X.tail Y a ^ 2 = hsum (I := F.index) (fun i => max (x.res i + a - y.res i) 0 ^ 2 * F.mass i) := by
  rw [flag_tail_eq X Y a]
  let hsh : F.Code (flagSup (flagShift X a.val (mod_mem a.property)) Y) :=
    codeSup (x.shift a.val (mod_mem a.property)) y
  rw [flag_d_sq_pair, flag_d_sq_code hsh y]
  refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
  congr 2
  change res G (max (x.val i + a.val) (y.val i)) - res G (y.val i) = max (res G (x.val i) + a - res G (y.val i)) 0
  have ha : res G (x.val i + a.val) = res G (x.val i) + a :=
    (res_add_of_mod (x.mod i) (mod_mem a.property)).trans (congrArg (res G (x.val i) + ·) (res_val a))
  rcases le_total (x.val i + a.val) (y.val i) with h | h
  · rw [max_eq_right h, sub_self, max_eq_right]
    have h1 : res G (x.val i + a.val) ≤ res G (y.val i) := res_mono (mod_add (x.mod i) (mod_mem a.property)) (y.mod i) h
    rw [ha] at h1; linarith
  · rw [max_eq_left h, ha, max_eq_left]
    have h1 : res G (y.val i) ≤ res G (x.val i + a.val) := res_mono (y.mod i) (mod_add (x.mod i) (mod_mem a.property)) h
    rw [ha] at h1; linarith

omit [EngineHxLaws C] in
theorem flagExcess_nonneg (X Y : Flag V) (r : G.R) : 0 ≤ X.excess Y r := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem flag_approx_max_sq {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) (a : G.R) :
    ∃ u, Approx (I := F.index) (fun i => max (x.res i + a - y.res i) 0 ^ 2 * F.mass i) u := by
  let hsh := codeSup (x.shift a.val (mod_mem a.property)) y
  obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx hsh hsh) (frame_code_pair_approx y y))
    (approx_mul 2 (frame_code_pair_approx hsh y))
  refine ⟨u, fun i => ?_⟩
  have h1 : hsh.res i - y.res i = max (x.res i + a - y.res i) 0 := by
    change res G (max (x.val i + a.val) (y.val i)) - res G (y.val i) = max (res G (x.val i) + a - res G (y.val i)) 0
    have ha : res G (x.val i + a.val) = res G (x.val i) + a :=
      (res_add_of_mod (x.mod i) (mod_mem a.property)).trans (congrArg (res G (x.val i) + ·) (res_val a))
    rcases le_total (x.val i + a.val) (y.val i) with h | h
    · rw [max_eq_right h, sub_self, max_eq_right]
      have h2 : res G (x.val i + a.val) ≤ res G (y.val i) := res_mono (mod_add (x.mod i) (mod_mem a.property)) (y.mod i) h
      rw [ha] at h2; linarith
    · rw [max_eq_left h, ha, max_eq_left]
      have h2 : res G (y.val i) ≤ res G (x.val i + a.val) := res_mono (y.mod i) (mod_add (x.mod i) (mod_mem a.property)) h
      rw [ha] at h2; linarith
  have heq : max (x.res i + a - y.res i) 0 ^ 2 * F.mass i =
      hsh.res i * hsh.res i * F.mass i + y.res i * y.res i * F.mass i - 2 * (hsh.res i * y.res i * F.mass i) := by
    rw [← h1]; ring
  dsimp only; rw [heq]; exact hu i

theorem flag_sq_huber (X Y : Flag V) (c : Hy ℝ) (m : G.Mod c) (r : G.R) :
    flagNormSq X - flagNormSq Y ≤
      2 * res G c * (flagTr X - flagTr Y) + 2 * r * flagD1 X Y + X.excess (flagConst V c m) r := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  let cc : F.Code (flagConst V c m) := Frame.Code.const F c m
  have hx2 := frame_code_pair_approx x x
  have hy2 := frame_code_pair_approx y y
  have htrX := frame_res_mul_mass_approx F x.val x.internal x.mod
  have htrY := frame_res_mul_mass_approx F y.val y.internal y.mod
  have hd1 : ∃ u, Approx (I := F.index) (fun i => |x.res i - y.res i| * F.mass i) u := by
    let hsup := codeSup x y; let hinf := codeInf x y
    obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx F hsup.val hsup.internal hsup.mod)
      (frame_res_mul_mass_approx F hinf.val hinf.internal hinf.mod)
    refine ⟨u, fun i => ?_⟩
    have heq : |x.res i - y.res i| * F.mass i = hsup.res i * F.mass i - hinf.res i * F.mass i := by
      rw [← sub_mul]; congr 1
      change |res G (x.val i) - res G (y.val i)| = res G (max (x.val i) (y.val i)) - res G (min (x.val i) (y.val i))
      rcases le_total (x.val i) (y.val i) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (res_mono (x.mod i) (y.mod i) h))]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (res_mono (y.mod i) (x.mod i) h))]
    dsimp only; rw [heq]; exact hu i
  have he1 := flag_approx_max_sq x cc (-r)
  have he2 := flag_approx_max_sq cc x (-r)
  unfold flagTr
  rw [flagNormSq, flagNormSq, x.pair x, y.pair y, x.tr, y.tr, flagD1_code x y,
    R12EngineLift.Flag.excess, flagTail_sq_code x cc (-r), flagTail_sq_code cc x (-r)]
  change hsum (I := F.index) (fun i => x.res i * x.res i * F.mass i) -
      hsum (I := F.index) (fun i => y.res i * y.res i * F.mass i) ≤
    2 * res G c * (hsum (I := F.index) (fun i => res G (x.val i) * F.mass i) -
      hsum (I := F.index) (fun i => res G (y.val i) * F.mass i)) +
    2 * r * hsum (I := F.index) (fun i => |x.res i - y.res i| * F.mass i) +
    (hsum (I := F.index) (fun i => max (x.res i + -r - cc.res i) 0 ^ 2 * F.mass i) +
     hsum (I := F.index) (fun i => max (cc.res i + -r - x.res i) 0 ^ 2 * F.mass i))
  rw [← hsum_sub F.small hx2 hy2, ← hsum_sub F.small htrX htrY,
    ← hsum_mul_left F.small (2 * res G c) (approx_sub htrX htrY),
    ← hsum_mul_left F.small (2 * r) hd1,
    ← hsum_add F.small (approx_mul (2 * res G c) (approx_sub htrX htrY)) (approx_mul (2 * r) hd1),
    ← hsum_add F.small he1 he2,
    ← hsum_add F.small (approx_add (approx_mul (2 * res G c) (approx_sub htrX htrY)) (approx_mul (2 * r) hd1))
      (approx_add he1 he2)]
  refine hsum_le F.small (approx_sub hx2 hy2)
    (approx_add (approx_add (approx_mul (2 * res G c) (approx_sub htrX htrY)) (approx_mul (2 * r) hd1))
      (approx_add he1 he2)) fun i => ?_
  have hpt : x.res i * x.res i - y.res i * y.res i ≤
      2 * res G c * (x.res i - y.res i) + 2 * r * |x.res i - y.res i| +
      (max (x.res i + -r - res G c) 0 ^ 2 + max (res G c + -r - x.res i) 0 ^ 2) := by
    let p := max (x.res i + -r - res G c) 0
    let q := max (res G c + -r - x.res i) 0
    rcases le_total (y.res i) (x.res i) with g | g
    · rw [abs_of_nonneg (sub_nonneg.mpr g)]
      nlinarith only [sq_nonneg (x.res i - y.res i - p),
        mul_le_mul_of_nonneg_right (show x.res i + -r - res G c ≤ p from le_max_left _ _) (sub_nonneg.mpr g),
        sq_nonneg q]
    · rw [abs_of_nonpos (sub_nonpos.mpr g)]
      nlinarith only [sq_nonneg (y.res i - x.res i - q),
        mul_le_mul_of_nonneg_right (show res G c + -r - x.res i ≤ q from le_max_left _ _) (sub_nonneg.mpr g),
        sq_nonneg p]
  have hmul := mul_le_mul_of_nonneg_right hpt (F.mass_nonneg i)
  change x.res i * x.res i * F.mass i - y.res i * y.res i * F.mass i ≤
    2 * res G c * (x.res i * F.mass i - y.res i * F.mass i) +
    2 * r * (|x.res i - y.res i| * F.mass i) +
    (max (x.res i + -r - res G c) 0 ^ 2 * F.mass i + max (res G c + -r - x.res i) 0 ^ 2 * F.mass i)
  linarith only [hmul]

private theorem jens_sq (a b : G.R) :
    max ((a + b) / 2) 0 ^ 2 ≤ (max a 0 ^ 2 + max b 0 ^ 2) / 2 := by
  have h : max ((a + b) / 2) 0 ≤ (max a 0 + max b 0) / 2 := by
    apply max_le
    · linarith only [le_max_left a 0, le_max_left b 0]
    · linarith only [le_max_right a 0, le_max_right b 0]
  have hsq : max ((a + b) / 2) 0 ^ 2 ≤ ((max a 0 + max b 0) / 2) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) h 2
  nlinarith only [hsq, sq_nonneg (max a 0 - max b 0)]

theorem flag_excess_mid (X Y : Flag V) (c : Hy ℝ) (m : G.Mod c) (r : G.R) :
    (flagMid X Y).excess (flagConst V c m) r ≤
      (X.excess (flagConst V c m) r + Y.excess (flagConst V c m) r) / 2 := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  let xm := codeMid x y
  let cc : F.Code (flagConst V c m) := Frame.Code.const F c m
  have hm1 := flag_approx_max_sq xm cc (-r)
  have hm2 := flag_approx_max_sq cc xm (-r)
  have hx1 := flag_approx_max_sq x cc (-r)
  have hx2 := flag_approx_max_sq cc x (-r)
  have hy1 := flag_approx_max_sq y cc (-r)
  have hy2 := flag_approx_max_sq cc y (-r)
  unfold R12EngineLift.Flag.excess
  rw [flagTail_sq_code xm cc (-r), flagTail_sq_code cc xm (-r),
    flagTail_sq_code x cc (-r), flagTail_sq_code cc x (-r),
    flagTail_sq_code y cc (-r), flagTail_sq_code cc y (-r),
    ← hsum_add F.small hm1 hm2, ← hsum_add F.small hx1 hx2, ← hsum_add F.small hy1 hy2,
    ← hsum_add F.small (approx_add hx1 hx2) (approx_add hy1 hy2),
    div_eq_mul_inv, mul_comm _ (2 : G.R)⁻¹,
    ← hsum_mul_left F.small (2 : G.R)⁻¹ (approx_add (approx_add hx1 hx2) (approx_add hy1 hy2))]
  refine hsum_le F.small (approx_add hm1 hm2)
    (approx_mul (2 : G.R)⁻¹ (approx_add (approx_add hx1 hx2) (approx_add hy1 hy2))) fun i => ?_
  have hmi : xm.res i = (x.res i + y.res i) / 2 := by
    change res G (max (1 / 2 : Hy ℝ) 0 * (x.val i + y.val i)) = (res G (x.val i) + res G (y.val i)) / 2
    rw [max_eq_left (by norm_num : (0 : Hy ℝ) ≤ 1 / 2),
      res_mul_of_mod (mod_half G) (mod_add (x.mod i) (y.mod i)),
      res_half, res_add_of_mod (x.mod i) (y.mod i)]; ring
  have h1 := jens_sq (x.res i + -r - cc.res i) (y.res i + -r - cc.res i)
  have h2 := jens_sq (cc.res i + -r - x.res i) (cc.res i + -r - y.res i)
  have heq1 : xm.res i + -r - cc.res i = (x.res i + -r - cc.res i + (y.res i + -r - cc.res i)) / 2 := by rw [hmi]; ring
  have heq2 : cc.res i + -r - xm.res i = (cc.res i + -r - x.res i + (cc.res i + -r - y.res i)) / 2 := by rw [hmi]; ring
  rw [heq1, heq2]
  have hadd := add_le_add h1 h2
  have hmul := mul_le_mul_of_nonneg_right hadd (F.mass_nonneg i)
  linarith only [hmul]

theorem flag_cat_mid (X Y Z : Flag V) :
    (flagMid X Y).d Z ^ 2 + 2 * flagBend X Y Z =
      (X.d Z ^ 2 + Y.d Z ^ 2) / 2 - X.d Y ^ 2 / 4 := by
  unfold flagBend
  rw [flag_d_sq_pair, flag_d_sq_pair, flag_d_sq_pair]
  have hm := flagMid_normSq X Y
  unfold flagNormSq at hm
  linarith only [hm]

theorem flag_bend_le (X Y Z W : Flag V) :
    4 * flagBend X Y Z ≤ X.quadGap Z Y W := by
  have a := flag_d_mid_sq Z W (flagMid X Y)
  rw [flag_d_comm Z (flagMid X Y), flag_d_comm W (flagMid X Y)] at a
  unfold R12EngineLift.Flag.quadGap
  rw [flag_d_comm Z Y, flag_d_comm W X]
  linarith only [a, sq_nonneg ((flagMid Z W).d (flagMid X Y)), flag_cat_mid X Y Z, flag_d_mid_sq X Y W]

theorem flag_d1_mid_le (X Y : Flag V) :
    flagD1 (flagMid X Y) (flagZero V) ≤ (flagD1 X (flagZero V) + flagD1 Y (flagZero V)) / 2 := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  let xm := codeMid x y; let z0 := Frame.Code.zero F
  have had : ∀ {Z : Flag V} (a : F.Code Z), ∃ u, Approx (I := F.index) (fun i => |a.res i - z0.res i| * F.mass i) u := fun a => by
    let hsup := codeSup a z0; let hinf := codeInf a z0
    obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx F hsup.val hsup.internal hsup.mod)
      (frame_res_mul_mass_approx F hinf.val hinf.internal hinf.mod)
    refine ⟨u, fun i => ?_⟩
    have heq : |a.res i - z0.res i| * F.mass i = hsup.res i * F.mass i - hinf.res i * F.mass i := by
      rw [← sub_mul]; congr 1
      change |res G (a.val i) - res G 0| = res G (max (a.val i) 0) - res G (min (a.val i) 0)
      rcases le_total (a.val i) 0 with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (res_mono (a.mod i) (mod_zero G) h))]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (res_mono (mod_zero G) (a.mod i) h))]
    dsimp only; rw [heq]; exact hu i
  rw [flagD1_code xm z0, flagD1_code x z0, flagD1_code y z0,
    ← hsum_add F.small (had x) (had y), div_eq_mul_inv, mul_comm _ (2 : G.R)⁻¹,
    ← hsum_mul_left F.small (2 : G.R)⁻¹ (approx_add (had x) (had y))]
  refine hsum_le F.small (had xm) (approx_mul (2 : G.R)⁻¹ (approx_add (had x) (had y))) fun i => ?_
  have hmi : xm.res i = (x.res i + y.res i) / 2 := by
    change res G (max (1 / 2 : Hy ℝ) 0 * (x.val i + y.val i)) = (res G (x.val i) + res G (y.val i)) / 2
    rw [max_eq_left (by norm_num : (0 : Hy ℝ) ≤ 1 / 2),
      res_mul_of_mod (mod_half G) (mod_add (x.mod i) (y.mod i)),
      res_half, res_add_of_mod (x.mod i) (y.mod i)]; ring
  have hz0 : z0.res i = 0 := res_zero G
  rw [hmi, hz0, sub_zero, sub_zero, sub_zero]
  have habs : |(x.res i + y.res i) / 2| ≤ (|x.res i| + |y.res i|) / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : G.R) ≤ 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right habs (F.mass_nonneg i)
  linarith only [hmul]

theorem flag_d1_zero_le_pair_add_dim (X : Flag V) :
    flagD1 X (flagZero V) ≤ R12EngineLift.Flag.pairCuts X.cut X.cut + V.dim := by
  obtain ⟨F, x, _⟩ := flagOrderedFrame X
  let z0 := Frame.Code.zero F
  have had : ∃ u, Approx (I := F.index) (fun i => |x.res i - z0.res i| * F.mass i) u := by
    let hsup := codeSup x z0; let hinf := codeInf x z0
    obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx F hsup.val hsup.internal hsup.mod)
      (frame_res_mul_mass_approx F hinf.val hinf.internal hinf.mod)
    refine ⟨u, fun i => ?_⟩
    have heq : |x.res i - z0.res i| * F.mass i = hsup.res i * F.mass i - hinf.res i * F.mass i := by
      rw [← sub_mul]; congr 1
      change |res G (x.val i) - res G 0| = res G (max (x.val i) 0) - res G (min (x.val i) 0)
      rcases le_total (x.val i) 0 with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (res_mono (x.mod i) (mod_zero G) h))]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (res_mono (mod_zero G) (x.mod i) h))]
    dsimp only; rw [heq]; exact hu i
  rw [flagD1_code x z0, x.pair x, ← F.sum_mass, ← hsum_add F.small (frame_code_pair_approx x x) (frame_mass_approx F)]
  refine hsum_le F.small had (approx_add (frame_code_pair_approx x x) (frame_mass_approx F)) fun i => ?_
  have hz0 : z0.res i = 0 := res_zero G
  rw [hz0, sub_zero]
  have h1 : |x.res i| ≤ x.res i * x.res i + 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (2 * x.res i + 1)], by nlinarith [sq_nonneg (2 * x.res i - 1)]⟩
  have hmul := mul_le_mul_of_nonneg_right h1 (F.mass_nonneg i)
  linarith only [hmul]

theorem flag_wiggle_range (X Z : Flag V) (a b : Hy ℝ) :
    flagWiggle X (Z.cut a) - flagWiggle X (Z.cut b) ≤ flagD1 X (flagZero V) := by
  obtain ⟨F, x, z, _⟩ := flagFrame X Z
  let z0 := Frame.Code.zero F
  let xs := codeSup x z0; let xi := codeInf x z0
  have had : ∃ u, Approx (I := F.index) (fun i => |x.res i - z0.res i| * F.mass i) u := by
    obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx F xs.val xs.internal xs.mod)
      (frame_res_mul_mass_approx F xi.val xi.internal xi.mod)
    refine ⟨u, fun i => ?_⟩
    have heq : |x.res i - z0.res i| * F.mass i = xs.res i * F.mass i - xi.res i * F.mass i := by
      rw [← sub_mul]; congr 1
      change |res G (x.val i) - res G 0| = res G (max (x.val i) 0) - res G (min (x.val i) 0)
      rcases le_total (x.val i) 0 with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (res_mono (x.mod i) (mod_zero G) h))]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (res_mono (mod_zero G) (x.mod i) h))]
    dsimp only; rw [heq]; exact hu i
  have hwig (t : Hy ℝ) : flagWiggle X (Z.cut t) =
      hsum (I := F.index) (fun i => if t ≤ z.val i then |x.res i - z0.res i| * F.mass i else 0) := by
    unfold flagWiggle flagMoment
    rw [xs.moment (z.marks t), xi.moment (z.marks t)]
    have hp := internal_real_le (internalConst F.index (B := fixed ℝ) t) z.internal
    have h1 := approx_ite hp (frame_res_mul_mass_approx F xs.val xs.internal xs.mod) (approx_const F.index 0)
    have h2 := approx_ite hp (frame_res_mul_mass_approx F xi.val xi.internal xi.mod) (approx_const F.index 0)
    change hsum (I := F.index) (fun i => if t ≤ z.val i then res G (xs.val i) * F.mass i else 0) -
      hsum (I := F.index) (fun i => if t ≤ z.val i then res G (xi.val i) * F.mass i else 0) = _
    rw [← hsum_sub F.small h1 h2]
    refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
    by_cases hti : t ≤ z.val i
    · rw [ite_eq_left hti, ite_eq_left hti, ite_eq_left hti, ← sub_mul]; congr 1
      change res G (max (x.val i) 0) - res G (min (x.val i) 0) = |res G (x.val i) - res G 0|
      rcases le_total (x.val i) 0 with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (res_mono (x.mod i) (mod_zero G) h))]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (res_mono (mod_zero G) (x.mod i) h))]
    · rw [ite_eq_right hti, ite_eq_right hti, ite_eq_right hti, sub_self]
  rw [hwig a, hwig b, flagD1_code x z0]
  have hpa := internal_real_le (internalConst F.index (B := fixed ℝ) a) z.internal
  have hpb := internal_real_le (internalConst F.index (B := fixed ℝ) b) z.internal
  have ha_app := approx_ite hpa had (approx_const F.index 0)
  have hb_app := approx_ite hpb had (approx_const F.index 0)
  rw [← hsum_sub F.small ha_app hb_app]
  refine hsum_le F.small (approx_sub ha_app hb_app) had fun i => ?_
  have hnn : 0 ≤ |x.res i - z0.res i| * F.mass i := mul_nonneg (abs_nonneg _) (F.mass_nonneg i)
  by_cases ha : a ≤ z.val i <;> by_cases hb : b ≤ z.val i <;> simp only [ha, hb, ite_true, ite_false] <;> linarith

theorem hsum_neg_G {I : Obj.{0}} (sm : G.Small I) {f : I → G.R}
    (hf : ∃ u, Approx (I := I) f u) :
    hsum (I := I) (fun i => -f i) = -hsum (I := I) f := by
  have h := hsum_mul_left sm (-1 : G.R) hf
  have heq : (fun i : I => -1 * f i) = fun i => -f i := funext fun i => by ring
  rw [heq] at h; rw [h]; ring

theorem flag_wiggle_cell (X Z : Flag V) {a t d : Hy ℝ} (m : G.Mod a) (l : G.Mod t) (e : G.Mod d)
    (p : a ≤ t) (n : 0 ≤ d) :
    |res G d * flagMoment X (Z.cut t) -
      (R12EngineLift.Flag.pairCuts X.cut (flagClamp Z a (t + d) m (mod_add l e)).cut -
       R12EngineLift.Flag.pairCuts X.cut (flagClamp Z a t m l).cut)| ≤
      res G d * flagWiggle X (Z.cut t) - res G d * flagWiggle X (Z.cut (t + d)) := by
  obtain ⟨F, x, z, _⟩ := flagFrame X Z
  let z0 := Frame.Code.zero F
  let xs := codeSup x z0; let xi := codeInf x z0
  let c1 := codeClamp z a (t + d) m (mod_add l e)
  let c0 := codeClamp z a t m l
  have hpt_mom : flagMoment X (Z.cut t) = hsum (I := F.index) (fun i => if t ≤ z.val i then x.res i * F.mass i else 0) :=
    x.moment (z.marks t)
  have hwig (s : Hy ℝ) : flagWiggle X (Z.cut s) =
      hsum (I := F.index) (fun i => if s ≤ z.val i then |x.res i| * F.mass i else 0) := by
    unfold flagWiggle flagMoment
    rw [xs.moment (z.marks s), xi.moment (z.marks s)]
    have hp := internal_real_le (internalConst F.index (B := fixed ℝ) s) z.internal
    have h1 := approx_ite hp (frame_res_mul_mass_approx F xs.val xs.internal xs.mod) (approx_const F.index 0)
    have h2 := approx_ite hp (frame_res_mul_mass_approx F xi.val xi.internal xi.mod) (approx_const F.index 0)
    change hsum (I := F.index) (fun i => if s ≤ z.val i then res G (xs.val i) * F.mass i else 0) -
      hsum (I := F.index) (fun i => if s ≤ z.val i then res G (xi.val i) * F.mass i else 0) = _
    rw [← hsum_sub F.small h1 h2]
    refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
    by_cases hsi : s ≤ z.val i
    · rw [ite_eq_left hsi, ite_eq_left hsi, ite_eq_left hsi, ← sub_mul]; congr 1
      change res G (max (x.val i) 0) - res G (min (x.val i) 0) = |res G (x.val i)|
      rcases le_total (x.val i) 0 with h | h
      · rw [max_eq_right h, min_eq_left h, res_zero, abs_of_nonpos (by rw [← res_zero]; exact res_mono (x.mod i) (mod_zero G) h)]; ring
      · rw [max_eq_left h, min_eq_right h, res_zero, abs_of_nonneg (by rw [← res_zero]; exact res_mono (mod_zero G) (x.mod i) h)]; ring
    · rw [ite_eq_right hsi, ite_eq_right hsi, ite_eq_right hsi, sub_self]
  have hpt_ap : ∃ u, Approx (I := F.index) (fun i => if t ≤ z.val i then x.res i * F.mass i else 0) u :=
    approx_ite (internal_real_le (internalConst F.index (B := fixed ℝ) t) z.internal)
      (frame_res_mul_mass_approx F x.val x.internal x.mod) (approx_const F.index 0)
  have hwig_ap (s : Hy ℝ) : ∃ u, Approx (I := F.index) (fun i => if s ≤ z.val i then |x.res i| * F.mass i else 0) u := by
    have had : ∃ u, Approx (I := F.index) (fun i => |x.res i| * F.mass i) u := by
      obtain ⟨u, hu⟩ := approx_sub (frame_res_mul_mass_approx F xs.val xs.internal xs.mod)
        (frame_res_mul_mass_approx F xi.val xi.internal xi.mod)
      refine ⟨u, fun i => ?_⟩
      have heq : |x.res i| * F.mass i = xs.res i * F.mass i - xi.res i * F.mass i := by
        rw [← sub_mul]; congr 1
        change |res G (x.val i)| = res G (max (x.val i) 0) - res G (min (x.val i) 0)
        rcases le_total (x.val i) 0 with h | h
        · rw [max_eq_right h, min_eq_left h, res_zero, abs_of_nonpos (by rw [← res_zero]; exact res_mono (x.mod i) (mod_zero G) h)]; ring
        · rw [max_eq_left h, min_eq_right h, res_zero, abs_of_nonneg (by rw [← res_zero]; exact res_mono (mod_zero G) (x.mod i) h)]; ring
      dsimp only; rw [heq]; exact hu i
    exact approx_ite (internal_real_le (internalConst F.index (B := fixed ℝ) s) z.internal) had (approx_const F.index 0)
  have hc1x : R12EngineLift.Flag.pairCuts X.cut (flagClamp Z a (t + d) m (mod_add l e)).cut =
      hsum (I := F.index) (fun i => c1.res i * x.res i * F.mass i) := by
    rw [flag_pair_comm X]; exact c1.pair x
  have hc0x : R12EngineLift.Flag.pairCuts X.cut (flagClamp Z a t m l).cut =
      hsum (I := F.index) (fun i => c0.res i * x.res i * F.mass i) := by
    rw [flag_pair_comm X]; exact c0.pair x
  rw [hpt_mom, hc1x, hc0x,
    hwig t, hwig (t + d),
    ← hsum_mul_left F.small (res G d) hpt_ap,
    ← hsum_sub F.small (frame_code_pair_approx c1 x) (frame_code_pair_approx c0 x),
    ← hsum_sub F.small (approx_mul (res G d) hpt_ap)
      (approx_sub (frame_code_pair_approx c1 x) (frame_code_pair_approx c0 x)),
    ← hsum_mul_left F.small (res G d) (hwig_ap t),
    ← hsum_mul_left F.small (res G d) (hwig_ap (t + d)),
    ← hsum_sub F.small (approx_mul (res G d) (hwig_ap t)) (approx_mul (res G d) (hwig_ap (t + d)))]
  have hterm (i : F.index) :
      |res G d * (if t ≤ z.val i then x.res i * F.mass i else 0) -
        (c1.res i * x.res i * F.mass i - c0.res i * x.res i * F.mass i)| ≤
      res G d * (if t ≤ z.val i then |x.res i| * F.mass i else 0) -
        res G d * (if t + d ≤ z.val i then |x.res i| * F.mass i else 0) := by
    have hd_nn : 0 ≤ res G d := by rw [← res_zero]; exact res_mono (mod_zero G) e n
    have hc1 : c1.res i = res G (min (max (z.val i) a) (t + d)) := rfl
    have hc0 : c0.res i = res G (min (max (z.val i) a) t) := rfl
    by_cases h1 : t + d ≤ z.val i
    · have h0 : t ≤ z.val i := by linarith
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h1, sub_self, hc1, hc0]
      have hmin1 : min (max (z.val i) a) (t + d) = t + d := min_eq_right (h1.trans (le_max_left _ _))
      have hmin0 : min (max (z.val i) a) t = t := min_eq_right (h0.trans (le_max_left _ _))
      rw [hmin1, hmin0, res_add_of_mod l e]
      have heq : res G d * (x.res i * F.mass i) - ((res G t + res G d) * x.res i * F.mass i - res G t * x.res i * F.mass i) = 0 := by ring
      rw [heq, abs_zero]
    · by_cases h0 : t ≤ z.val i
      · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right h1, mul_zero, sub_zero, hc1, hc0]
        have hlt : z.val i < t + d := lt_of_not_ge h1
        have hmin1 : min (max (z.val i) a) (t + d) = z.val i := by
          rw [max_eq_left (p.trans h0), min_eq_left hlt.le]
        have hmin0 : min (max (z.val i) a) t = t := min_eq_right (h0.trans (le_max_left _ _))
        rw [hmin1, hmin0]
        have hdiff : res G d * (x.res i * F.mass i) - (res G (z.val i) * x.res i * F.mass i - res G t * x.res i * F.mass i) =
            (res G d - (res G (z.val i) - res G t)) * (x.res i * F.mass i) := by ring
        rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (F.mass_nonneg i)]
        have hle1 : 0 ≤ res G (z.val i) - res G t := sub_nonneg.mpr (res_mono l (z.mod i) h0)
        have hle2 : res G (z.val i) - res G t ≤ res G d := by
          have := res_mono (z.mod i) (mod_add l e) hlt.le
          rw [res_add_of_mod l e] at this; linarith
        rw [abs_of_nonneg (by linarith only [hle2])]
        have h3 := mul_le_mul_of_nonneg_right (show res G d - (res G (z.val i) - res G t) ≤ res G d by linarith only [hle1])
          (mul_nonneg (abs_nonneg (x.res i)) (F.mass_nonneg i))
        linarith only [h3]
      · have hlt : z.val i < t := lt_of_not_ge h0
        have hlt2 : z.val i < t + d := by linarith
        rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1, mul_zero, sub_self, hc1, hc0]
        have hmin1 : min (max (z.val i) a) (t + d) = max (z.val i) a := min_eq_left (max_le hlt2.le (by linarith))
        have hmin0 : min (max (z.val i) a) t = max (z.val i) a := min_eq_left (max_le hlt.le p)
        rw [hmin1, hmin0, sub_self, sub_self, abs_zero]
  have hLHS_app := approx_sub (approx_mul (res G d) hpt_ap) (approx_sub (frame_code_pair_approx c1 x) (frame_code_pair_approx c0 x))
  have hRHS_app := approx_sub (approx_mul (res G d) (hwig_ap t)) (approx_mul (res G d) (hwig_ap (t + d)))
  rw [abs_le]
  constructor
  · rw [← hsum_neg_G F.small hRHS_app]
    exact hsum_le F.small (approx_neg hRHS_app) hLHS_app fun i => (abs_le.mp (hterm i)).1
  · exact hsum_le F.small hLHS_app hRHS_app fun i => (abs_le.mp (hterm i)).2

/-- Indicator flag of a subobject `A` (`cut t = ⊤` for `t ≤ 0`, `A` for `0 < t ≤ 1`, `⊥` for `1 < t`). -/
def subFlag (A : V.Sub) : Flag V where
  cut t := if t ≤ 0 then ⊤ else if t ≤ 1 then A else ⊥
  legal := by
    apply ErXtrClean.legal_iff.mpr
    intro Q u
    obtain ⟨p0, hp0⟩ := internal_real_le ⟨u, rfl⟩ (internalConst Q.obj (B := fixed ℝ) 0)
    obtain ⟨p1, hp1⟩ := internal_real_le ⟨u, rfl⟩ (internalConst Q.obj (B := fixed ℝ) 1)
    have htop : C.zoneSpace.plot (I := Q) (fun _ => Law.code V.num) := (C.zoneAll _).legal_all V.num Q
    have hA : C.zoneSpace.plot (I := Q) (fun _ => Law.code A.zone) := (C.zoneAll _).legal_all A.zone Q
    have hbot : C.zoneSpace.plot (I := Q) (fun _ => Law.code V.den) := (C.zoneAll _).legal_all V.den Q
    have hmid : C.zoneSpace.plot (I := Q) (fun q => Law.code (if ieval u q ≤ 1 then A else ⊥).zone) :=
      C.zoneSpace.patch p1 hA hbot
        (fun q hq => by rw [ite_eq_left ((hp1 q).mp hq)])
        (fun q hq => by rw [ite_eq_right (mt (hp1 q).mpr hq)]; rfl)
    exact C.zoneSpace.patch p0 htop hmid
      (fun q hq => by dsimp only; rw [ite_eq_left ((hp0 q).mp hq)]; rfl)
      (fun q hq => by dsimp only; rw [ite_eq_right (mt (hp0 q).mpr hq)]; rfl)
  support := by
    have h01z : (0 : Hy ℤ) ≤ 1 := by rw [← hintToReal_le_iff, hintToReal_zero, hintToReal_one]; norm_num
    obtain ⟨s, htop, hbot, hins⟩ := integer_grain h01z (by rw [hintToReal_one]; exact mod_one G)
    have hceil0 : ceilR (0 : Hy ℝ) = 0 := by
      change hyMap (fun z : ℤ => (z : ℝ)) (hyMap (fun r : ℝ => ⌈r⌉) (std 0)) = std 0
      rw [hyMap_std, hyMap_std, Int.ceil_zero, Int.cast_zero]
    have h0mem : HFinset.mem (0 : Hy ℝ) s.points := by
      have h0 := hins 0 (by rw [hintToReal_one]; norm_num) (by rw [hintToReal_one]; norm_num)
      rwa [hceil0] at h0
    have h1mem : HFinset.mem (1 : Hy ℝ) s.points := by simpa only [hintToReal_one] using htop
    refine ⟨s, ?_, ?_, ?_⟩
    · intro t u h
      by_cases ht0 : t ≤ 0
      · have hu0 : u ≤ 0 := h 0 h0mem ht0
        rw [ite_eq_left ht0, ite_eq_left hu0]
      · rw [ite_eq_right ht0]
        by_cases ht1 : t ≤ 1
        · rw [ite_eq_left ht1]
          by_cases hu0 : u ≤ 0
          · rw [ite_eq_left hu0]; exact le_top
          · rw [ite_eq_right hu0]
            have hu1 : u ≤ 1 := h 1 h1mem ht1
            rw [ite_eq_left hu1]
        · rw [ite_eq_right ht1]; exact bot_le
    · intro t ht
      rw [ite_eq_left (ht 0 h0mem)]
    · intro t ht
      have h1 : 1 < t := ht 1 h1mem
      rw [ite_eq_right (by linarith), ite_eq_right (not_le_of_gt h1)]

theorem subFlag_lift (A : V.Sub) (h : V.Sub → G.R) :
    R12EngineLift.Flag.liftCuts (subFlag A).cut h = h A - h ⊥ := by
  unfold R12EngineLift.Flag.liftCuts
  have heq : (fun t : Hy ℝ => h ((subFlag A).cut t) - h (R12EngineLift.Flag.zeroCut V t)) =
      (fun t : Hy ℝ => (if t ≤ 1 then h A - h ⊥ else 0) - (if t ≤ 0 then h A - h ⊥ else 0)) := by
    funext t; unfold subFlag R12EngineLift.Flag.zeroCut; dsimp only
    by_cases h0 : t ≤ 0
    · have h1 : t ≤ 1 := h0.trans (by norm_num)
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h1, ite_eq_left h0, sub_self, sub_self]
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, sub_zero]
      by_cases h1 : t ≤ 1
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, sub_self]
  rw [heq, mesh_integral_stair (mod_one G) (h A - h ⊥), res_one, one_mul]

theorem subFlag_moment (A B : V.Sub) : flagMoment (subFlag A) B = (B ⊓ A).dim := by
  unfold flagMoment; rw [subFlag_lift, inf_bot_eq, sub_bot_dim, sub_zero]

theorem subFlag_tr (A : V.Sub) : flagTr (subFlag A) = A.dim := by
  rw [← flagMoment_top, subFlag_moment, top_inf_eq]

theorem subFlag_pair (A : V.Sub) (X : Flag V) :
    R12EngineLift.Flag.pairCuts (subFlag A).cut X.cut = flagMoment X A := by
  unfold R12EngineLift.Flag.pairCuts
  rw [subFlag_lift A (fun a => R12EngineLift.Flag.liftCuts X.cut (fun b => (a ⊓ b).dim))]
  change flagMoment X A - flagMoment X ⊥ = flagMoment X A
  rw [flagMoment_bot, sub_zero]

theorem subFlag_d1_zero (A : V.Sub) : flagD1 (subFlag A) (flagZero V) = A.dim := by
  have hle : ∀ t, (flagZero V).cut t ≤ (subFlag A).cut t := fun t => by
    unfold flagZero flagConst subFlag; dsimp only
    by_cases h0 : t ≤ 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]; exact bot_le
  have hsup : flagSup (subFlag A) (flagZero V) = subFlag A :=
    R12EngineLift.Flag.ext fun t => sup_eq_left.mpr (hle t)
  have hsup' : flagSup (flagZero V) (subFlag A) = subFlag A :=
    R12EngineLift.Flag.ext fun t => sup_eq_right.mpr (hle t)
  unfold flagD1 flagOver
  rw [hsup, hsup', flagTr_zero, sub_zero, sub_self, add_zero, subFlag_tr]

end FlagMetrics

/-! ## 2. `Sector` Seeing & `Grade/See` + `Grade/Square` -/

section SectorGrade
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

omit [EngineHxLaws C] in
theorem sec_down_top' (s : Sector V) : SectorOps.down s ⊤ = ⊤ := by
  apply SectorOps.up_injective s
  rw [SectorOps.up_down, show SectorOps.up s ⊤ = s.hi from rfl, top_inf_eq, sup_eq_left.mpr s.le]

omit [EngineHxLaws C] in
theorem sec_down_bot' (s : Sector V) : SectorOps.down s ⊥ = ⊥ := by
  apply SectorOps.up_injective s
  rw [SectorOps.up_down, show SectorOps.up s ⊥ = s.lo from rfl, bot_inf_eq, bot_sup_eq]

omit [EngineHxLaws C] in
theorem sectorSee_const (s : Sector V) (a : Hy ℝ) (ma : G.Mod a) :
    sectorSee s (flagConst V a ma) = flagConst s.obj a ma := by
  apply R12EngineLift.Flag.ext; intro t
  rw [sectorSee_cut]; unfold flagConst; dsimp only
  split
  · exact sec_down_top' s
  · exact sec_down_bot' s

omit [EngineHxLaws C] in
theorem sectorSee_zero (s : Sector V) : sectorSee s (flagZero V) = flagZero s.obj :=
  sectorSee_const s 0 (mod_zero G)

omit [EngineHxLaws C] in
theorem sectorSee_shift (s : Sector V) (X : Flag V) (a : Hy ℝ) (ma : G.Mod a) :
    sectorSee s (flagShift X a ma) = flagShift (sectorSee s X) a ma :=
  R12EngineLift.Flag.ext fun _ => rfl

omit [EngineHxLaws C] in
theorem sectorSee_clamp (s : Sector V) (X : Flag V) (a b : Hy ℝ) (ma : G.Mod a) (mb : G.Mod b) :
    sectorSee s (flagClamp X a b ma mb) = flagClamp (sectorSee s X) a b ma mb := by
  apply R12EngineLift.Flag.ext; intro t
  rw [sectorSee_cut]; unfold flagClamp flagInf flagSup flagConst; dsimp only
  by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;>
    simp only [ha, hb, ite_true, ite_false, sup_top_eq, inf_bot_eq, sup_bot_eq, inf_top_eq,
      sec_down_top', sec_down_bot']
  rfl

omit [EngineHxLaws C] in
theorem grain_bound_exists_G (g : W3.Grain G) :
    ∃ b : Hy ℝ, G.Mod b ∧ 0 ≤ b ∧
      (∀ (W : C.Obj) (Z : Flag W), Grained Z.cut g → ∀ t, ¬ (-b < t ∧ t ≤ b) → Z.cut t = R12EngineLift.Flag.zeroCut W t) := by
  let b := max (max |grainLo g| |grainHi g|) 1
  have mlo : G.Mod |grainLo g| := mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp (g.mod (grainLo_mem g)))
  have mhi : G.Mod |grainHi g| := mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp (g.mod (grainHi_mem g)))
  refine ⟨b, mod_maxG (mod_maxG mlo mhi) (mod_one G), le_trans (by norm_num) (le_max_right _ _), fun W Z hz t ht => ?_⟩
  rcases le_or_gt t (-b) with hlo | hgt
  · have h0 : t ≤ 0 := hlo.trans (by linarith [le_max_right (max |grainLo g| |grainHi g|) (1 : Hy ℝ)])
    rw [R12EngineLift.Flag.zeroCut, ite_eq_left h0]
    exact hz.full fun x hx =>
      hlo.trans ((neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))).trans
        ((neg_abs_le _).trans (grainLo_le hx)))
  · have hhi : b < t := by by_contra hle; exact ht ⟨hgt, not_lt.mp hle⟩
    have hn0 : ¬ t ≤ 0 := not_le.mpr (lt_of_le_of_lt (by linarith [le_max_right (max |grainLo g| |grainHi g|) (1 : Hy ℝ)]) hhi)
    rw [R12EngineLift.Flag.zeroCut, ite_eq_right hn0]
    exact hz.empty fun x hx =>
      (le_grainHi hx).trans_lt ((le_abs_self _).trans_lt
        (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hhi))

theorem flag_supp_rep_G (X : Flag V) (A : V.Sub) :
    ∃ (b : Hy ℝ) (u : Arr (fixed ℝ) (fixed ℝ)),
      Mesh.Supported (fun t => (A ⊓ X.cut t).dim - (A ⊓ R12EngineLift.Flag.zeroCut V t).dim) b ∧
      Mesh.Represents b (fun t => (A ⊓ X.cut t).dim - (A ⊓ R12EngineLift.Flag.zeroCut V t).dim) u := by
  obtain ⟨s, hs⟩ := X.support
  obtain ⟨b, mb, hnn, hcut_eq⟩ := grain_bound_exists_G (C := C) s
  have hsupp : Mesh.Supported (fun t => (A ⊓ X.cut t).dim - (A ⊓ R12EngineLift.Flag.zeroCut V t).dim) b :=
    ⟨mb, fun t ht => by dsimp only; rw [hcut_eq V X hs t ht, sub_self]⟩
  obtain ⟨u, hu⟩ := mesh_represents_of_legalSubVal (X := X.cut) (g := fun U => (A ⊓ U).dim)
    (fun Q r => ErXtrClean.legal_iff.mp X.legal Q r) (legalSubVal_inf_dim A) mb hnn
  exact ⟨b, u, hsupp, hu⟩

theorem mesh_supported_subG {f g : Hy ℝ → G.R} {b : Hy ℝ}
    (hf : Mesh.Supported f b) (hg : Mesh.Supported g b) :
    Mesh.Supported (fun t => f t - g t) b :=
  ⟨hf.1, fun t ht => by dsimp only; rw [hf.2 t ht, hg.2 t ht, sub_zero]⟩

theorem mesh_represents_subG {f g : Hy ℝ → G.R} {b : Hy ℝ}
    {u v : Arr (fixed ℝ) (fixed ℝ)} (hf : Mesh.Represents b f u) (hg : Mesh.Represents b g v) :
    ∃ w : Arr (fixed ℝ) (fixed ℝ), Mesh.Represents b (fun t => f t - g t) w := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨u, rfl⟩ ⟨v, rfl⟩
  refine ⟨w, fun i h1 h2 => ?_⟩
  change G.Tiny (ieval w (Mesh.tick i) - ((f (Mesh.tick i)).val - (g (Mesh.tick i)).val))
  rw [← congrFun hw (Mesh.tick i)]
  change G.Tiny ((ieval u (Mesh.tick i) : Hy ℝ) - ieval v (Mesh.tick i) -
    ((f (Mesh.tick i)).val - (g (Mesh.tick i)).val))
  rw [show (ieval u (Mesh.tick i) : Hy ℝ) - ieval v (Mesh.tick i) -
    ((f (Mesh.tick i)).val - (g (Mesh.tick i)).val) =
    (ieval u (Mesh.tick i) - (f (Mesh.tick i)).val) + -(ieval v (Mesh.tick i) - (g (Mesh.tick i)).val) by ring]
  exact tiny_add (hf i h1 h2) (tiny_neg (hg i h1 h2))

theorem sectorSee_tr (s : Sector V) (X : Flag V) :
    flagTr (sectorSee s X) = flagMoment X s.hi - flagMoment X s.lo := by
  obtain ⟨b1, u1, hs1, hr1⟩ := flag_supp_rep_G X s.hi
  obtain ⟨b2, u2, hs2, hr2⟩ := flag_supp_rep_G X s.lo
  let b := max b1 b2
  have mb : G.Mod b := mod_maxG hs1.1 hs2.1
  have hs1' := mesh_supported_mono hs1 mb (le_max_left b1 b2)
  have hs2' := mesh_supported_mono hs2 mb (le_max_right b1 b2)
  obtain ⟨v1, hv1⟩ := mesh_represents_of_supported (b := b) hs1 hr1
  obtain ⟨v2, hv2⟩ := mesh_represents_of_supported (b := b) hs2 hr2
  have heq : (fun t : Hy ℝ => ((sectorSee s X).cut t).dim - (R12EngineLift.Flag.zeroCut s.obj t).dim) =
      (fun t => ((s.hi ⊓ X.cut t).dim - (s.hi ⊓ R12EngineLift.Flag.zeroCut V t).dim) -
        ((s.lo ⊓ X.cut t).dim - (s.lo ⊓ R12EngineLift.Flag.zeroCut V t).dim)) := by
    funext t
    rw [sectorSee_cut, SectorOps.dim_down s (X.cut t), inf_comm (X.cut t) s.hi, inf_comm (X.cut t) s.lo]
    have hz : R12EngineLift.Flag.zeroCut s.obj t = SectorOps.down s (R12EngineLift.Flag.zeroCut V t) := by
      unfold R12EngineLift.Flag.zeroCut; split
      · exact (sec_down_top' s).symm
      · exact (sec_down_bot' s).symm
    rw [hz, SectorOps.dim_down s (R12EngineLift.Flag.zeroCut V t), inf_comm _ s.hi, inf_comm _ s.lo]
    ring
  unfold flagTr flagMoment R12EngineLift.Flag.liftCuts
  rw [heq]
  exact mesh_integral_sub hs1' hs2' hv1 hv2

theorem sectorSee_mid_of_subobject (s : Sector V) (X Y : Flag V) (h : s.lo = ⊥) :
    ∀ t, (flagMid (sectorSee s X) (sectorSee s Y)).cut t ≤ (sectorSee s (flagMid X Y)).cut t := by
  intro t
  unfold flagMid flagScale
  rw [cut_flagRescore_le]
  intro a ha
  rw [flagAdd_adds]
  intro x y hxy
  rw [← SectorOps.up_le_up s, sectorSee_cut, sectorSee_cut,
    show SectorOps.up s (SectorOps.down s (X.cut x) ⊓ SectorOps.down s (Y.cut y)) =
      SectorOps.up s (SectorOps.down s (X.cut x)) ⊓ SectorOps.up s (SectorOps.down s (Y.cut y)) from rfl,
    SectorOps.up_down, SectorOps.up_down, sectorSee_cut, SectorOps.up_down, h, sup_bot_eq, sup_bot_eq, sup_bot_eq]
  have h1 : (X.cut x ⊓ s.hi) ⊓ (Y.cut y ⊓ s.hi) = (X.cut x ⊓ Y.cut y) ⊓ s.hi := by
    apply le_antisymm
    · exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)
    · exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  rw [h1]
  refine le_inf ?_ inf_le_right
  refine inf_le_left.trans ((le_cut_flagCombine (C := C) (f := fun u v => u + v) (hf := canCombine_add G) hxy).trans ?_)
  exact le_cut_flagRescore ha

theorem sectorSee_mid_of_quotient (s : Sector V) (X Y : Flag V) (h : s.hi = ⊤) :
    ∀ t, (sectorSee s (flagMid X Y)).cut t ≤ (flagMid (sectorSee s X) (sectorSee s Y)).cut t := by
  intro t
  rw [← SectorOps.up_le_up s, sectorSee_cut, SectorOps.up_down, h, inf_top_eq]
  refine sup_le ?_ ((SectorOps.up_le_up s).mpr bot_le)
  unfold flagMid flagScale
  rw [cut_flagRescore_le]
  intro a ha
  rw [flagAdd_adds]
  intro x y hxy
  have h1 : X.cut x ⊓ Y.cut y ≤ SectorOps.up s (SectorOps.down s (X.cut x) ⊓ SectorOps.down s (Y.cut y)) := by
    change X.cut x ⊓ Y.cut y ≤ SectorOps.up s (SectorOps.down s (X.cut x)) ⊓ SectorOps.up s (SectorOps.down s (Y.cut y))
    rw [SectorOps.up_down, SectorOps.up_down, h, inf_top_eq, inf_top_eq]
    exact inf_le_inf le_sup_left le_sup_left
  refine h1.trans ((SectorOps.up_le_up s).mpr ?_)
  exact (le_cut_flagCombine (C := C) (X := sectorSee s X) (Y := sectorSee s Y)
    (f := fun u v => u + v) (hf := canCombine_add G) hxy).trans
    (le_cut_flagRescore (X := flagAdd (sectorSee s X) (sectorSee s Y)) ha)

theorem flagFat_bot (X Y : Flag V) : flagFat X Y ⊥ = 0 := by
  unfold flagFat; rw [flagMoment_bot, flagMoment_bot, flagMoment_bot]; ring

theorem flagFat_top (X Y : Flag V) : flagFat X Y ⊤ = 0 := by
  unfold flagFat; rw [flagMoment_top, flagMoment_top, flagMoment_top, flagTr_mid]; ring

theorem flagFat_nonneg (X Y : Flag V) (A : V.Sub) : 0 ≤ flagFat X Y A := by
  let s : Sector V := ⟨⊥, A, bot_le⟩
  unfold flagFat; rw [sub_nonneg]
  have h := flagTr_mono (sectorSee_mid_of_subobject s X Y rfl)
  rw [flagTr_mid, sectorSee_tr, sectorSee_tr, sectorSee_tr] at h
  change (flagMoment X A - flagMoment X ⊥ + (flagMoment Y A - flagMoment Y ⊥)) / 2 ≤
    flagMoment (flagMid X Y) A - flagMoment (flagMid X Y) ⊥ at h
  rw [flagMoment_bot, flagMoment_bot, flagMoment_bot, sub_zero, sub_zero, sub_zero] at h
  exact h

theorem sectorSee_tr_mid (s : Sector V) (X Y : Flag V) :
    flagTr (sectorSee s (flagMid X Y)) - flagTr (flagMid (sectorSee s X) (sectorSee s Y)) =
      flagFat X Y s.hi - flagFat X Y s.lo := by
  rw [flagTr_mid, sectorSee_tr, sectorSee_tr, sectorSee_tr, flagFat, flagFat]; ring

theorem flagOver_eq_sub_inf (X Y : Flag V) :
    flagOver X Y = flagTr X - flagTr (flagInf X Y) := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  have hval : flagTr (flagSup X Y) + flagTr (flagInf X Y) = flagTr X + flagTr Y := by
    unfold flagTr
    rw [(codeSup x y).tr, (codeInf x y).tr, x.tr, y.tr]
    change hsum (I := F.index) (fun i => res G ((codeSup x y).val i) * F.mass i) +
      hsum (I := F.index) (fun i => res G ((codeInf x y).val i) * F.mass i) =
      hsum (I := F.index) (fun i => res G (x.val i) * F.mass i) +
      hsum (I := F.index) (fun i => res G (y.val i) * F.mass i)
    rw [← hsum_add F.small (frame_res_mul_mass_approx F (codeSup x y).val (codeSup x y).internal (codeSup x y).mod)
        (frame_res_mul_mass_approx F (codeInf x y).val (codeInf x y).internal (codeInf x y).mod),
      ← hsum_add F.small (frame_res_mul_mass_approx F x.val x.internal x.mod)
        (frame_res_mul_mass_approx F y.val y.internal y.mod)]
    refine congrArg (hsum (I := F.index)) (funext fun i => ?_)
    change res G (max (x.val i) (y.val i)) * F.mass i + res G (min (x.val i) (y.val i)) * F.mass i =
      res G (x.val i) * F.mass i + res G (y.val i) * F.mass i
    rcases le_total (x.val i) (y.val i) with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  unfold flagOver; linarith only [hval]

theorem flagOver_antitone_right {X Y Y' : Flag V} (h : ∀ t, Y.cut t ≤ Y'.cut t) :
    flagOver X Y' ≤ flagOver X Y := by
  rw [flagOver_eq_sub_inf, flagOver_eq_sub_inf]
  have hle : flagTr (flagInf X Y) ≤ flagTr (flagInf X Y') :=
    flagTr_mono fun t => inf_le_inf le_rfl (h t)
  linarith only [hle]

theorem sectorSee_over_le (s : Sector V) (X Y : Flag V) :
    flagOver (sectorSee s X) (sectorSee s Y) ≤ flagOver X Y := by
  have hsup : ∀ t, (flagSup (sectorSee s X) (sectorSee s Y)).cut t ≤ (sectorSee s (flagSup X Y)).cut t := fun t => by
    change SectorOps.down s (X.cut t) ⊔ SectorOps.down s (Y.cut t) ≤ SectorOps.down s (X.cut t ⊔ Y.cut t)
    exact sup_le (SectorOps.down_mono s le_sup_left) (SectorOps.down_mono s le_sup_right)
  have h1 := flagTr_mono hsup
  unfold flagOver
  have h2 : flagTr (sectorSee s (flagSup X Y)) - flagTr (sectorSee s Y) ≤ flagTr (flagSup X Y) - flagTr Y := by
    have hleak (A B : V.Sub) : subLeak (SectorOps.down s A) (SectorOps.down s B) ≤ subLeak A B := by
      rw [← SectorOps.leak_up s, SectorOps.up_down, SectorOps.up_down]
      exact (subLeak_sup_le _ _ _ _).trans (by
        rw [subLeak_self, add_zero]; exact (subLeak_inf_le _ _ _ _).trans (by rw [subLeak_self, add_zero]))
    obtain ⟨b1, u1, hs1, hr1⟩ := flag_supp_rep_G (flagSup X Y) s.hi
    obtain ⟨b2, u2, hs2, hr2⟩ := flag_supp_rep_G (flagSup X Y) s.lo
    obtain ⟨b3, u3, hs3, hr3⟩ := flag_supp_rep_G Y s.hi
    obtain ⟨b4, u4, hs4, hr4⟩ := flag_supp_rep_G Y s.lo
    obtain ⟨b5, u5, hs5, hr5⟩ := flag_supp_rep_G (flagSup X Y) ⊤
    obtain ⟨b6, u6, hs6, hr6⟩ := flag_supp_rep_G Y ⊤
    let b := max (max (max b1 b2) (max b3 b4)) (max b5 b6)
    have mb : G.Mod b := mod_maxG (mod_maxG (mod_maxG hs1.1 hs2.1) (mod_maxG hs3.1 hs4.1)) (mod_maxG hs5.1 hs6.1)
    have hs1' := mesh_supported_mono hs1 mb (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hs2' := mesh_supported_mono hs2 mb (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hs3' := mesh_supported_mono hs3 mb (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hs4' := mesh_supported_mono hs4 mb (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hs5' := mesh_supported_mono hs5 mb (le_trans (le_max_left _ _) (le_max_right _ _))
    have hs6' := mesh_supported_mono hs6 mb (le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨v1, hv1⟩ := mesh_represents_of_supported (b := b) hs1 hr1
    obtain ⟨v2, hv2⟩ := mesh_represents_of_supported (b := b) hs2 hr2
    obtain ⟨v3, hv3⟩ := mesh_represents_of_supported (b := b) hs3 hr3
    obtain ⟨v4, hv4⟩ := mesh_represents_of_supported (b := b) hs4 hr4
    obtain ⟨v5, hv5⟩ := mesh_represents_of_supported (b := b) hs5 hr5
    obtain ⟨v6, hv6⟩ := mesh_represents_of_supported (b := b) hs6 hr6
    obtain ⟨v12, hv12⟩ := mesh_represents_subG hv1 hv2
    obtain ⟨v34, hv34⟩ := mesh_represents_subG hv3 hv4
    obtain ⟨vL, hvL⟩ := mesh_represents_subG hv12 hv34
    obtain ⟨vR, hvR⟩ := mesh_represents_subG hv5 hv6
    have hL : flagTr (sectorSee s (flagSup X Y)) - flagTr (sectorSee s Y) =
        ErXtrClean.Mesh.integral (fun t => (SectorOps.down s ((flagSup X Y).cut t)).dim - (SectorOps.down s (Y.cut t)).dim) := by
      rw [sectorSee_tr, sectorSee_tr]; unfold flagMoment R12EngineLift.Flag.liftCuts
      rw [← mesh_integral_sub hs1' hs2' hv1 hv2, ← mesh_integral_sub hs3' hs4' hv3 hv4,
          ← mesh_integral_sub (mesh_supported_subG hs1' hs2') (mesh_supported_subG hs3' hs4') hv12 hv34]
      refine congrArg ErXtrClean.Mesh.integral (funext fun t => ?_)
      rw [SectorOps.dim_down s ((flagSup X Y).cut t), SectorOps.dim_down s (Y.cut t),
        inf_comm _ s.hi, inf_comm _ s.lo, inf_comm _ s.hi, inf_comm _ s.lo]; ring
    have hR : flagTr (flagSup X Y) - flagTr Y =
        ErXtrClean.Mesh.integral (fun t => ((flagSup X Y).cut t).dim - (Y.cut t).dim) := by
      rw [← flagMoment_top (flagSup X Y), ← flagMoment_top Y]; unfold flagMoment R12EngineLift.Flag.liftCuts
      rw [← mesh_integral_sub hs5' hs6' hv5 hv6]
      refine congrArg ErXtrClean.Mesh.integral (funext fun t => ?_)
      simp only [top_inf_eq]; ring
    have hEqL : (fun t => (SectorOps.down s ((flagSup X Y).cut t)).dim - (SectorOps.down s (Y.cut t)).dim) =
        (fun t => (((s.hi ⊓ (flagSup X Y).cut t).dim - (s.hi ⊓ R12EngineLift.Flag.zeroCut V t).dim) -
                   ((s.lo ⊓ (flagSup X Y).cut t).dim - (s.lo ⊓ R12EngineLift.Flag.zeroCut V t).dim)) -
                  (((s.hi ⊓ Y.cut t).dim - (s.hi ⊓ R12EngineLift.Flag.zeroCut V t).dim) -
                   ((s.lo ⊓ Y.cut t).dim - (s.lo ⊓ R12EngineLift.Flag.zeroCut V t).dim))) := funext fun t => by
      rw [SectorOps.dim_down s ((flagSup X Y).cut t), SectorOps.dim_down s (Y.cut t),
        inf_comm _ s.hi, inf_comm _ s.lo, inf_comm _ s.hi, inf_comm _ s.lo]; ring
    have hEqR : (fun t => ((flagSup X Y).cut t).dim - (Y.cut t).dim) =
        (fun t => ((⊤ ⊓ (flagSup X Y).cut t).dim - (⊤ ⊓ R12EngineLift.Flag.zeroCut V t).dim) -
                  ((⊤ ⊓ Y.cut t).dim - (⊤ ⊓ R12EngineLift.Flag.zeroCut V t).dim)) := funext fun t => by
      simp only [top_inf_eq]; ring
    rw [hL, hR, hEqL, hEqR]
    refine mesh_integral_le (mesh_supported_subG (mesh_supported_subG hs1' hs2') (mesh_supported_subG hs3' hs4'))
      (mesh_supported_subG hs5' hs6') hvL hvR fun t => ?_
    rw [← congrFun hEqL t, ← congrFun hEqR t]
    have hge : Y.cut t ≤ (flagSup X Y).cut t := le_sup_right
    have hge' : SectorOps.down s (Y.cut t) ≤ SectorOps.down s ((flagSup X Y).cut t) := SectorOps.down_mono s hge
    have hL' : (SectorOps.down s ((flagSup X Y).cut t)).dim - (SectorOps.down s (Y.cut t)).dim =
        subLeak (SectorOps.down s ((flagSup X Y).cut t)) (SectorOps.down s (Y.cut t)) := by
      unfold subLeak; rw [inf_eq_right.mpr hge']
    have hR' : ((flagSup X Y).cut t).dim - (Y.cut t).dim = subLeak ((flagSup X Y).cut t) (Y.cut t) := by
      unfold subLeak; rw [inf_eq_right.mpr hge]
    rw [hL', hR']; exact hleak _ _
  linarith only [h1, h2]

omit [EngineHxLaws C] in
private theorem sector_ext {s t : Sector V} (hlo : s.lo = t.lo) (hhi : s.hi = t.hi) : s = t := by
  cases s; cases t; dsimp only at hlo hhi; subst hlo; subst hhi; rfl

theorem sectorSee_d1_see_mid (s : Sector V) (X Y : Flag V) :
    flagD1 (flagMid (sectorSee s X) (sectorSee s Y)) (sectorSee s (flagMid X Y)) ≤
      flagFat X Y s.hi + flagFat X Y s.lo := by
  have hover : flagOver (sectorSee s (flagMid X Y)) (flagMid (sectorSee s X) (sectorSee s Y)) ≤ flagFat X Y s.hi := by
    let d : Sector V := ⟨⊥, s.hi, bot_le⟩
    let j : Sector d.obj := ⟨SectorOps.down d s.lo, ⊤, le_top⟩
    let dj : Sector V := ⟨SectorOps.up d j.lo, SectorOps.up d j.hi, (SectorOps.up_le_up d).mpr j.le⟩
    have hdj : dj = s := by
      refine sector_ext ?_ rfl
      change SectorOps.up d (SectorOps.down d s.lo) = s.lo
      rw [SectorOps.up_down]; change s.lo ⊓ s.hi ⊔ ⊥ = s.lo
      rw [sup_bot_eq, inf_eq_left.mpr s.le]
    rw [← hdj]
    have hsee (Z : Flag V) : sectorSee dj Z = sectorSee j (sectorSee d Z) := by
      apply R12EngineLift.Flag.ext; intro t
      apply SectorOps.up_injective dj
      have h1 : SectorOps.up dj ((sectorSee dj Z).cut t) = Z.cut t ⊓ s.hi ⊔ s.lo := by
        rw [sectorSee_cut, SectorOps.up_down, hdj]
      have h2 : SectorOps.up dj ((sectorSee j (sectorSee d Z)).cut t) =
          SectorOps.up d (SectorOps.up j (SectorOps.down j (SectorOps.down d (Z.cut t)))) := rfl
      have hj_up : SectorOps.up j (SectorOps.down j (SectorOps.down d (Z.cut t))) =
          SectorOps.down d (Z.cut t) ⊔ SectorOps.down d s.lo := by
        rw [SectorOps.up_down]; change SectorOps.down d (Z.cut t) ⊓ ⊤ ⊔ SectorOps.down d s.lo = _
        rw [inf_top_eq]
      rw [h1, h2, hj_up,
        show SectorOps.up d (SectorOps.down d (Z.cut t) ⊔ SectorOps.down d s.lo) =
          SectorOps.up d (SectorOps.down d (Z.cut t)) ⊔ SectorOps.up d (SectorOps.down d s.lo) from rfl,
        SectorOps.up_down, SectorOps.up_down, sup_bot_eq, sup_bot_eq, inf_eq_left.mpr s.le]
    rw [hsee (flagMid X Y), hsee X, hsee Y]
    have hq := sectorSee_mid_of_quotient j (sectorSee d X) (sectorSee d Y) rfl
    have hstep1 := flagOver_antitone_right (X := sectorSee j (sectorSee d (flagMid X Y))) hq
    have hstep2 := sectorSee_over_le j (sectorSee d (flagMid X Y)) (flagMid (sectorSee d X) (sectorSee d Y))
    have hsub := sectorSee_mid_of_subobject d X Y rfl
    have hsup_eq : flagSup (sectorSee d (flagMid X Y)) (flagMid (sectorSee d X) (sectorSee d Y)) =
        sectorSee d (flagMid X Y) :=
      R12EngineLift.Flag.ext fun t => sup_eq_left.mpr (hsub t)
    have hstep3 : flagOver (sectorSee d (flagMid X Y)) (flagMid (sectorSee d X) (sectorSee d Y)) = flagFat X Y s.hi := by
      unfold flagOver; rw [hsup_eq, sectorSee_tr_mid]
      change flagFat X Y s.hi - flagFat X Y ⊥ = flagFat X Y s.hi
      rw [flagFat_bot, sub_zero]
    exact (hstep1.trans hstep2).trans_eq hstep3
  have htr := sectorSee_tr_mid s X Y
  unfold flagD1 flagOver at hover ⊢
  have hcomm : flagSup (flagMid (sectorSee s X) (sectorSee s Y)) (sectorSee s (flagMid X Y)) =
      flagSup (sectorSee s (flagMid X Y)) (flagMid (sectorSee s X) (sectorSee s Y)) :=
    R12EngineLift.Flag.ext fun t => sup_comm _ _
  rw [hcomm]
  linarith only [hover, htr]

def sectorGain (s : Sector V) (X Y : Flag V) : G.R :=
  flagNormSq (flagMid (sectorSee s X) (sectorSee s Y)) - flagNormSq (sectorSee s (flagMid X Y))

def sectorCharge (s : Sector V) (X : Flag V) (c : Hy ℝ) (m : G.Mod c) (r : G.R) : G.R :=
  (sectorSee s X).excess (flagConst s.obj c m) r

theorem sectorGain_bound (s : Sector V) (X Y : Flag V) (c : Hy ℝ) (m : G.Mod c) {r : G.R} (hr : 0 ≤ r) :
    sectorGain s X Y ≤
      2 * res G c * (flagFat X Y s.lo - flagFat X Y s.hi) +
      2 * r * (flagFat X Y s.hi + flagFat X Y s.lo) +
      (sectorCharge s X c m r + sectorCharge s Y c m r) / 2 := by
  refine (flag_sq_huber _ _ c m r).trans ?_
  rw [← neg_sub (flagTr (sectorSee s (flagMid X Y))), sectorSee_tr_mid, neg_sub]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sectorSee_d1_see_mid s X Y) (by linarith)))
    (flag_excess_mid (sectorSee s X) (sectorSee s Y) c m r)

end SectorGrade

end GradeOps
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
