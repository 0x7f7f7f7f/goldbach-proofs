import Conjectures.Bsd.S1P751XtrLiveScores.M06cLabProject

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Tray helpers, Glass & ProjGlass (emit/wire/pair), everyPerm, Projector, Slice,
   Room.Half, and Tray.Packed adapted to HXSysGlobal + DitherCodec. -/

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
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore DitherCodec LabProject
open scoped Classical

namespace LabSliceAndProject

private theorem unaryInternal {I : Obj.{0}} {α β : Type} (f : α → β) {g : I → Hy α}
    (hg : IsInternal (A := I) (B := fixed α) g) :
    IsInternal (A := I) (B := fixed β) (fun i => hyMap f (g i)) := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x _ => f x) hg hg
  refine ⟨u, funext fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fi, hfi⟩ := hy_single_germ (g i)
  rw [← hfi, hyMap₂_germ, hyMap_germ]

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem hintToReal_lt_iff {a b : Hy ℤ} : hintToReal a < hintToReal b ↔ a < b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  unfold hintToReal
  change hyPred₂ (· < ·) (hyMap (fun z : ℤ => (z : ℝ)) _) (hyMap (fun z : ℤ => (z : ℝ)) _) ↔ hyPred₂ (· < ·) _ _
  rw [hyMap_germ, hyMap_germ, hyPred₂_iff, hyPred₂_iff]
  exact ⟨fun h => h.mono fun _ hk => by exact_mod_cast hk, fun h => h.mono fun _ hk => by exact_mod_cast hk⟩

private theorem much_div_pos {p x y : Hy ℝ} (hy : 0 < y) (h : W1.Much p x 1) (hg : W1.Grow p y⁻¹ 1) :
    W1.Much p (x / y) 1 := by
  rw [div_eq_mul_inv]; exact much_mul_grow h hg

private theorem much_of_mul_le_much {p x y : Hy ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hle : y * x ≤ 1) (h : W1.Much p (y * x) 1) (hg : W1.Grow p y⁻¹ 1) :
    W1.Much p x 1 := by
  have h1 := much_mul_grow h hg
  have heq : y * x * y⁻¹ = x := by rw [mul_comm y x, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one]
  rwa [heq] at h1

private theorem almostEq_of_le_sub_much {p a b c : Hy ℝ}
    (hlo : a - c ≤ b) (hhi : b ≤ a) (hc : W1.Much p c 1) : W1.AlmostEq p b a := by
  change W1.Much p (b - a) 1
  exact much_of_abs_le hc (by
    rw [abs_le]
    have h1 := le_abs_self c; have h2 := neg_abs_le c
    exact ⟨by linarith, by linarith⟩)

private theorem much_of_inv_grow_mul {p x y : Hy ℝ} (hx : W1.Much p x 1) (hy : W1.Grow p y⁻¹ 1)
    (hpos : 0 < y) : W1.Much p (x / y) 1 := by
  rw [div_eq_mul_inv]; exact much_mul_grow hx hy

private theorem almostLE_div_pos {p a b y : Hy ℝ} (hy : 0 < y) (hg : W1.Grow p y⁻¹ 1)
    (h : W1.AlmostLE p a b) : W1.AlmostLE p (a / y) (b / y) := by
  change W1.Much p (max (a - b) 0) 1 at h
  change W1.Much p (max (a / y - b / y) 0) 1
  have hm : max (a / y - b / y) 0 = max (a - b) 0 * y⁻¹ := by
    rw [← sub_div, div_eq_mul_inv]
    rcases le_total (a - b) 0 with h1 | h1
    · rw [max_eq_right h1, zero_mul, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h1 (inv_nonneg.mpr hy.le))]
    · rw [max_eq_left h1, max_eq_left (mul_nonneg h1 (inv_nonneg.mpr hy.le))]
  rw [hm]; exact much_mul_grow h hg

private theorem grow_self (p : Hy ℝ) : W1.Grow p p 1 :=
  ⟨1, by rw [abs_one, mul_one, pow_one]; exact le_max_right _ _⟩

private theorem sec_up_down' {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) (U : V.Sub) : SectorOps.up s (SectorOps.down s U) = (U ⊔ s.lo) ⊓ s.hi := by
  rw [SectorOps.up_down]
  apply le_antisymm
  · exact le_inf (sup_le (inf_le_left.trans le_sup_left) le_sup_right) (sup_le inf_le_right s.le)
  · intro r x hx
    obtain ⟨h1, h2⟩ := (Sub.mem_inf).mp hx
    obtain ⟨p, hp, rfl⟩ := view_exists x
    have hp1 := (Sub.view_mem (U ⊔ s.lo) (s.hi.hi r ((Sub.view_mem s.hi _).mp h2))).mp h1
    have hp2 := (Sub.view_mem s.hi (s.hi.hi r ((Sub.view_mem s.hi _).mp h2))).mp h2
    obtain ⟨u, hu, v, hv, huv⟩ := (C.repr_zoneSup U.zone s.lo.zone r p).mp hp1
    have hv_hi : v ∈ C.repr r s.hi.zone := (Sector.sub_zone_le.mp s.le) r hv
    have hu_hi : u ∈ C.repr r s.hi.zone := by
      have hsub := (C.repr r s.hi.zone).sub_mem hp2 hv_hi
      simpa only [← huv, add_sub_cancel_right] using hsub
    refine (Sub.view_mem (U ⊓ s.hi ⊔ s.lo) (s.hi.hi r hp2)).mpr ?_
    exact (C.repr_zoneSup _ _ r p).mpr ⟨u, (C.repr_zoneInf _ _ r u).mpr ⟨hu, hu_hi⟩, v, hv, huv⟩

private theorem sec_up_top {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) : SectorOps.up s ⊤ = s.hi := rfl

private theorem sec_up_bot {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) : SectorOps.up s ⊥ = s.lo := rfl

private theorem sec_down_top {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) : SectorOps.down s ⊤ = ⊤ := by
  apply SectorOps.up_injective s
  rw [SectorOps.up_down, sec_up_top, top_inf_eq, sup_eq_left.mpr s.le]

private theorem sec_down_bot {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) : SectorOps.down s ⊥ = ⊥ := by
  apply SectorOps.up_injective s
  rw [SectorOps.up_down, sec_up_bot, bot_inf_eq, bot_sup_eq]

private theorem sec_lo_le_up {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) (U : s.obj.Sub) : s.lo ≤ SectorOps.up s U :=
  (SectorOps.up_le_up s).mpr bot_le

private theorem sec_up_le_hi {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) (U : s.obj.Sub) : SectorOps.up s U ≤ s.hi :=
  (SectorOps.up_le_up s).mpr le_top

private theorem sec_up_mono {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    (s : Sector V) {U W : s.obj.Sub} (h : U ≤ W) : SectorOps.up s U ≤ SectorOps.up s W :=
  (SectorOps.up_le_up s).mpr h

/-! ## 1. `Tray` Helpers (`Lab/Tray.lean`) -/

section TrayExtras
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable (s : Tray E)

@[simp] theorem tray_up_bot : s.up ⊥ = s.lo := rfl
@[simp] theorem tray_up_top : s.up ⊤ = s.hi := rfl
@[simp] theorem tray_up_inf (a b : s.lab.Cut) : s.up (a ⊓ b) = s.up a ⊓ s.up b := rfl
@[simp] theorem tray_up_sup (a b : s.lab.Cut) : s.up (a ⊔ b) = s.up a ⊔ s.up b := rfl

theorem tray_up_down (a : E.Cut) : s.up (s.down a) = a ⊓ s.hi ⊔ s.lo := rfl

theorem tray_up_down' (a : E.Cut) : s.up (s.down a) = (a ⊔ s.lo) ⊓ s.hi := by
  apply Cut.ext; intro w; exact sec_up_down' (s.box w) (a w)

@[simp] theorem tray_down_top : s.down ⊤ = ⊤ := by
  apply Cut.ext; intro w; exact sec_down_top (s.box w)

@[simp] theorem tray_down_bot : s.down ⊥ = ⊥ := by
  apply Cut.ext; intro w; exact sec_down_bot (s.box w)

@[simp] theorem tray_see_cut (X : E.Ray) (t : Hy ℝ) : (s.see X).cut t = s.down (X.cut t) := rfl

theorem tray_small : s.share ≤ 1 := by
  rw [s.share_eq]
  have h1 := Cut.unit s.hi; have h2 := Cut.dim_nonneg s.lo
  linarith

theorem tray_leak_up (a b : s.lab.Cut) : (s.up a).leak (s.up b) = s.share * a.leak b := by
  unfold Cut.leak
  have hr : s.share * s.lab.mean (fun w => subLeak (a w) (b w)) = E.mean (fun w => subLeak (a w) (b w)) :=
    s.rebase (fun w => subLeak (a w) (b w))
  rw [hr]
  refine congrArg E.mean (funext fun w => ?_)
  exact SectorOps.leak_up (s.box w) (a w) (b w)

theorem tray_dim_down (a : E.Cut) : s.share * (s.down a).dim ≤ a.dim := by
  unfold Cut.dim
  have hr : s.share * s.lab.mean (fun w => ((s.down a) w).dim) = E.mean (fun w => ((s.down a) w).dim) :=
    s.rebase (fun w => ((s.down a) w).dim)
  rw [hr]
  refine E.mean_mono (E.cut_dim_approx (s.up (s.down a)) |>.elim fun u hu => ?_) (E.cut_dim_approx a) fun w => ?_
  · obtain ⟨u0, hu0⟩ := approx_sub ⟨u, hu⟩ (E.cut_dim_approx s.lo)
    exact ⟨u0, fun w => by
      have hdim : (SectorOps.down (s.box w) (a w)).dim = (s.up (s.down a) w).dim - (s.lo w).dim := by
        change (C.length ((a w ⊓ (s.box w).hi ⊔ (s.box w).lo).zone) - C.length (s.box w).lo.zone) =
          (C.length ((a w ⊓ (s.box w).hi ⊔ (s.box w).lo).zone) - C.length (E.V w).den) -
          (C.length (s.box w).lo.zone - C.length (E.V w).den)
        ring
      change G.EqMod (ieval u0 w) ((SectorOps.down (s.box w) (a w)).dim.val)
      rw [hdim]; exact hu0 w⟩
  · change (SectorOps.down (s.box w) (a w)).dim ≤ (a w).dim
    rw [SectorOps.dim_down (s.box w) (a w)]
    exact (sub_le_self _ (sub_dim_nonneg _)).trans (sub_dim_mono inf_le_left)

theorem tray_zbox {r : Hy ℤ} {X : E.Ray} (h : X.ZBox r) : (s.see X).ZBox r := fun w => by
  refine ⟨fun t => ?_, ⟨fun l => ?_, fun l => ?_⟩⟩
  · change SectorOps.down (s.box w) ((X w).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) t))) =
      SectorOps.down (s.box w) ((X w).cut t)
    rw [(h w).integral t]
  · change SectorOps.down (s.box w) ((X w).cut _) = ⊤
    rw [(h w).within.low l, sec_down_top]
  · change SectorOps.down (s.box w) ((X w).cut _) = ⊥
    rw [(h w).within.high l, sec_down_bot]

theorem tray_whole {p : G.R} {X : E.Ray} : X.Whole p → (s.see X).Whole p :=
  fun ⟨r, n, m, x⟩ => ⟨r, n, m, tray_zbox s x⟩

theorem tray_wide_up_wall {p : G.R} {s : Tray E} (h : s.Wide p) {a b : s.lab.Cut} :
    wall p (s.up a) ≤ wall p (s.up b) ↔ wall p a ≤ wall p b := by
  rw [wall_le, wall_le]; unfold Cut.Below; rw [tray_leak_up s a b]
  have hsh_pos : (0 : Hy ℝ) < s.share.val := s.share_pos
  have hsh_le1 : s.share.val ≤ 1 := tray_small s
  have hsh_gr : W1.Grow p.val s.share.val 1 :=
    grow_of_abs_le (grow_one p.val) (by rw [abs_of_pos hsh_pos, abs_one]; exact hsh_le1)
  constructor
  · intro hm
    have h1 := much_mul_grow hm h
    have heq : (s.share * a.leak b).val * s.share⁻¹.val = (a.leak b).val := by
      change (s.share.val * (a.leak b).val) * s.share.val⁻¹ = (a.leak b).val
      rw [mul_comm s.share.val, mul_assoc, mul_inv_cancel₀ hsh_pos.ne', mul_one]
    rwa [heq] at h1
  · intro hm
    change W1.Much p.val (s.share.val * (a.leak b).val) 1
    rw [mul_comm]; exact much_mul_grow hm hsh_gr

theorem tray_wide_up_eq {p : G.R} {s : Tray E} (h : s.Wide p) {a b : s.lab.Cut} :
    wall p (s.up a) = wall p (s.up b) ↔ wall p a = wall p b := by
  rw [le_antisymm_iff, tray_wide_up_wall h, tray_wide_up_wall h, ← le_antisymm_iff]

end TrayExtras

/-! ## 2. `Glass` Combinators and `ProjGlass` (`Lab/Glass.lean`) -/

section GlassSec
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E D : Lab C}
variable {p : G.R}

/-- Relate a cut in `E` to anything coarsely equal to its `Glass` image in `D`. -/
def glassLink (g : Glass E D p) (a : E.Cut) (u : D.Cut) : Prop :=
  wall p (g.showCut a) = wall p u

theorem glass_bot (g : Glass E D p) : glassLink g ⊥ ⊥ := by
  have e := g.leak ⊤ ⊥
  rw [Cut.leak_eq, Cut.leak_eq, sup_bot_eq, Cut.dim_top, Cut.dim_bot, sub_zero] at e
  rw [glassLink, wall_bot, wall_eq_bot]
  have h1 : (g.showCut ⊤ ⊔ g.showCut ⊥).dim ≤ 1 := Cut.unit _
  have hnn : 0 ≤ (g.showCut ⊥).dim := Cut.dim_nonneg _
  change W1.Much p.val (((g.showCut ⊤ ⊔ g.showCut ⊥).dim - (g.showCut ⊥).dim).val - 1) 1 at e
  change W1.Much p.val ((g.showCut ⊥).dim.val - 0) 1
  rw [sub_zero]
  have hle : (g.showCut ⊥).dim.val ≤ 1 - ((g.showCut ⊤ ⊔ g.showCut ⊥).dim - (g.showCut ⊥).dim).val := by
    change (g.showCut ⊥).dim.val ≤ 1 - ((g.showCut ⊤ ⊔ g.showCut ⊥).dim.val - (g.showCut ⊥).dim.val)
    linarith [show (g.showCut ⊤ ⊔ g.showCut ⊥).dim.val ≤ 1 from h1]
  have hnn2 : (0 : Hy ℝ) ≤ (g.showCut ⊥).dim.val := hnn
  exact much_of_abs_le e (by
    rw [abs_of_nonneg hnn2]
    exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _))

theorem glass_dim (g : Glass E D p) (a : E.Cut) :
    W1.AlmostEq p.val (g.showCut a).dim.val a.dim.val := by
  have e := g.leak a ⊥
  rw [Cut.leak_def, Cut.leak_def, inf_eq_right.mpr (g.mono bot_le), inf_bot_eq, Cut.dim_bot, sub_zero] at e
  have hb := wall_dim (glass_bot g)
  rw [Cut.dim_bot] at hb
  have hsum := almostEq_add e hb
  have hlhs : ((g.showCut a).dim - (g.showCut ⊥).dim).val + (g.showCut ⊥).dim.val = (g.showCut a).dim.val := by
    change ((g.showCut a).dim.val - (g.showCut ⊥).dim.val) + (g.showCut ⊥).dim.val = _; ring
  have hrhs : a.dim.val + (0 : G.R).val = a.dim.val := by
    change a.dim.val + 0 = a.dim.val; ring
  rwa [hlhs, hrhs] at hsum

theorem glass_top (g : Glass E D p) : glassLink g ⊤ ⊤ := by
  rw [glassLink, wall_top, wall_eq_top, show (1 : Hy ℝ) = (⊤ : E.Cut).dim.val by rw [Cut.dim_top]; rfl]
  exact glass_dim g ⊤

theorem glass_match_dim (g : Glass E D p) {a : E.Cut} {u : D.Cut} (x : glassLink g a u) :
    W1.AlmostEq p.val u.dim.val a.dim.val :=
  almostEq_trans (almostEq_symm (wall_dim x)) (glass_dim g a)

theorem glass_show_inf (g : Glass E D p) (a b : E.Cut) :
    wall p (g.showCut (a ⊓ b)) = wall p (g.showCut a ⊓ g.showCut b) := by
  apply wall_eq_of_dim (wall_mono p (le_inf (g.mono inf_le_left) (g.mono inf_le_right)))
  have e := g.leak a b
  rw [Cut.leak_def, Cut.leak_def] at e
  have ha := glass_dim g a
  have hab := glass_dim g (a ⊓ b)
  apply almostLE_of_almostEq
  have h1 := almostEq_sub ha e
  have hlhs : (g.showCut a).dim.val - ((g.showCut a).dim - (g.showCut a ⊓ g.showCut b).dim).val =
      (g.showCut a ⊓ g.showCut b).dim.val := by
    change (g.showCut a).dim.val - ((g.showCut a).dim.val - (g.showCut a ⊓ g.showCut b).dim.val) = _; ring
  have hrhs : a.dim.val - (a.dim - (a ⊓ b).dim).val = (a ⊓ b).dim.val := by
    change a.dim.val - (a.dim.val - (a ⊓ b).dim.val) = _; ring
  rw [hlhs, hrhs] at h1
  exact almostEq_trans h1 (almostEq_symm hab)

theorem glass_show_sup (g : Glass E D p) (a b : E.Cut) :
    wall p (g.showCut (a ⊔ b)) = wall p (g.showCut a ⊔ g.showCut b) := by
  symm
  apply wall_eq_of_dim (wall_mono p (sup_le (g.mono le_sup_left) (g.mono le_sup_right)))
  have e := g.leak a b
  rw [Cut.leak_eq, Cut.leak_eq] at e
  have hb := glass_dim g b
  have hab := glass_dim g (a ⊔ b)
  apply almostLE_of_almostEq
  have h1 := almostEq_add e hb
  have hlhs : ((g.showCut a ⊔ g.showCut b).dim - (g.showCut b).dim).val + (g.showCut b).dim.val =
      (g.showCut a ⊔ g.showCut b).dim.val := by
    change ((g.showCut a ⊔ g.showCut b).dim.val - (g.showCut b).dim.val) + (g.showCut b).dim.val = _; ring
  have hrhs : ((a ⊔ b).dim - b.dim).val + b.dim.val = (a ⊔ b).dim.val := by
    change ((a ⊔ b).dim.val - b.dim.val) + b.dim.val = _; ring
  rw [hlhs, hrhs] at h1
  exact almostEq_trans hab (almostEq_symm h1)

theorem glass_parse (g : Glass E D p) : Parse p p (glassLink g) where
  top := glass_top g
  bot := glass_bot g
  inf x y := (glass_show_inf g _ _).trans (congrArg₂ (· ⊓ ·) x y)
  sup x y := (glass_show_sup g _ _).trans (congrArg₂ (· ⊔ ·) x y)
  mono {a b _ _} x y h := by
    unfold glassLink at x y
    rw [← x, ← y, wall_le]; unfold Cut.Below
    have e := g.leak a b
    have hm := wall_le.mp h
    change W1.Much p.val (((g.showCut a).leak (g.showCut b)).val - (a.leak b).val) 1 at e
    rw [show ((g.showCut a).leak (g.showCut b)).val =
      (((g.showCut a).leak (g.showCut b)).val - (a.leak b).val) + (a.leak b).val by ring]
    exact much_add e hm

def glassCable (g : Glass E D p) : Cable E p D p 1 where
  aligned := ⟨grow_self p.val, grow_self p.val⟩
  link := glassLink g
  bot := glass_bot g
  top := glass_top g
  go := (glass_parse g).go
  budget := ⟨by norm_num, grow_one p.val⟩
  len x := by rw [one_mul]; exact almostLE_of_almostEq (glass_match_dim g x)

theorem glass_pair (g : Glass E D p) {X Y : E.Ray} {U V : D.Ray}
    (x : (glassCable g).Wire X U) (y : (glassCable g).Wire Y V) :
    W1.AlmostEq p.val (U.pair V).val (X.pair Y).val := by
  obtain ⟨r, n, m, a, b⟩ := x.box
  obtain ⟨s, l, k, c, d⟩ := y.box
  let R : Reel p := ⟨r, n, m⟩
  let S : Reel p := ⟨s, l, k⟩
  rw [R.pair_zbox S b d, R.pair_zbox S a c]
  have haUV := Reel.pair_spin_approx R S U V
  have haXY := Reel.pair_spin_approx R S X Y
  let fUV : R.Edge → S.Edge → G.R := fun i j => (U.bend (spinCurve G (R.mark i))).pair (V.bend (spinCurve G (S.mark j)))
  let fXY : R.Edge → S.Edge → G.R := fun i j => (X.bend (spinCurve G (R.mark i))).pair (Y.bend (spinCurve G (S.mark j)))
  have hSUV : ∃ u, Approx (I := R.Edge) (fun i => hsum (I := S.Edge) (fun j => fUV i j)) u := by
    obtain ⟨u, hu⟩ := approx_hsum S.small haUV
    refine ⟨u, fun i => ?_⟩
    have hi := hu i; dsimp only at hi
    have heq : (fun j => (U.bend (spinCurve G (R.mark (left (zip i j))))).pair
        (V.bend (spinCurve G (S.mark (right (zip i j)))))) = (fun j => fUV i j) :=
      funext fun j => by rw [left_zip, right_zip]
    rwa [heq] at hi
  have hSXY : ∃ u, Approx (I := R.Edge) (fun i => hsum (I := S.Edge) (fun j => fXY i j)) u := by
    obtain ⟨u, hu⟩ := approx_hsum S.small haXY
    refine ⟨u, fun i => ?_⟩
    have hi := hu i; dsimp only at hi
    have heq : (fun j => (X.bend (spinCurve G (R.mark (left (zip i j))))).pair
        (Y.bend (spinCurve G (S.mark (right (zip i j)))))) = (fun j => fXY i j) :=
      funext fun j => by rw [left_zip, right_zip]
    rwa [heq] at hi
  refine hsum_almostEq R.small R.short hSUV hSXY fun i => ?_
  refine hsum_almostEq S.small S.short (approx_slice_left (f := fUV) haUV i) (approx_slice_left (f := fXY) haXY i) fun j => ?_
  rw [spinCurve_pair, spinCurve_pair]
  have h1 := glass_match_dim g ((glass_parse g).inf (x.cut (R.mark i)) (y.cut (S.mark j)))
  have h2 := glass_match_dim g (x.cut (R.mark i))
  have h3 := glass_match_dim g (y.cut (S.mark j))
  have h23 : W1.AlmostEq p.val (((U.cut (hintToReal (R.mark i))).dim + (V.cut (hintToReal (S.mark j))).dim) / 2).val
      (((X.cut (hintToReal (R.mark i))).dim + (Y.cut (hintToReal (S.mark j))).dim) / 2).val := by
    have ha := almostEq_add h2 h3
    change W1.Much p.val (((U.cut (hintToReal (R.mark i))).dim.val + (V.cut (hintToReal (S.mark j))).dim.val) -
      ((X.cut (hintToReal (R.mark i))).dim.val + (Y.cut (hintToReal (S.mark j))).dim.val)) 1 at ha
    change W1.Much p.val ((((U.cut (hintToReal (R.mark i))).dim.val + (V.cut (hintToReal (S.mark j))).dim.val) / 2) -
      (((X.cut (hintToReal (R.mark i))).dim.val + (Y.cut (hintToReal (S.mark j))).dim.val) / 2)) 1
    rw [← sub_div]
    exact much_div_pos (by norm_num) ha (grow_of_abs_le (grow_one p.val) (by norm_num))
  have h4 := almostEq_add (almostEq_sub h1 h23) (almostEq_refl p.val (1 / 4 : Hy ℝ))
  exact h4

theorem glass_energy (g : Glass E D p) {X : E.Ray} {U : D.Ray} (x : (glassCable g).Wire X U) :
    W1.AlmostEq p.val U.energy.val X.energy.val :=
  glass_pair g x x

/-- `ProjGlass` enriches `Glass` with parametric legality of `showCut` so `emit` yields a legal `D.Ray`. -/
structure ProjGlass (E D : Lab C) (p : G.R) extends Glass E D p where
  plot_param : ∀ {P : Probe} (u : Arr P.obj D.Ω) (a : P → E.Cut),
    C.zoneSpace.plot (I := ⟨ProdObj P.obj E.Ω, testable_prod P.test E.test⟩)
      (fun q => Law.code ((a (left q)) (right q)).zone) →
    C.zoneSpace.plot (I := P) (fun q => Law.code ((showCut (a q)) (ieval u q)).zone)

namespace ProjGlass
variable (g : ProjGlass E D p) (R : Reel p)

def click (X : E.Ray) (i : Hy ℤ) : D.Cut :=
  if i ≤ -R.r then ⊤ else if R.r < i then ⊥ else g.showCut (X.cut (hintToReal i))

theorem click_anti (X : E.Ray) {i j : Hy ℤ} (h : i ≤ j) : g.click R X j ≤ g.click R X i := by
  have hm := g.mono (show X.cut (hintToReal j) ≤ X.cut (hintToReal i) from fun w => (X w).antitone (hintToReal_mono h))
  unfold click
  by_cases hj1 : j ≤ -R.r
  · rw [ite_eq_left hj1, ite_eq_left (h.trans hj1)]
  · rw [ite_eq_right hj1]
    by_cases hi1 : i ≤ -R.r
    · rw [ite_eq_left hi1]; exact le_top
    · rw [ite_eq_right hi1]
      by_cases hj2 : R.r < j
      · rw [ite_eq_left hj2]; exact bot_le
      · rw [ite_eq_right hj2, ite_eq_right (fun hi2 => hj2 (hi2.trans_le h))]
        exact hm

theorem click_full (X : E.Ray) {i : Hy ℤ} (h : i ≤ -R.r) : g.click R X i = ⊤ := by
  unfold click; exact ite_eq_left h

theorem click_empty (X : E.Ray) {i : Hy ℤ} (h : R.r < i) : g.click R X i = ⊥ := by
  unfold click
  have hnot : ¬ i ≤ -R.r := by
    intro hle; exact not_lt_of_ge (hle.trans (hint_neg_le_self R.nn)) h
  rw [ite_eq_right hnot, ite_eq_left h]

private theorem zseg_grain (r : Hy ℤ) (nn : 0 ≤ r) (mr : G.Mod (hintToReal r)) :
    ∃ s : W3.Grain G, ∀ x : Hy ℝ, HFinset.mem x s.points ↔
      ∃ z : Hy ℤ, -r ≤ z ∧ z ≤ r + 1 ∧ x = hintToReal z := by
  have mr1 : G.Mod (hintToReal (r + 1)) := by rw [hintToReal_add, hintToReal_one]; exact mod_add mr (mod_one G)
  have smZ : G.Small (ZSeg (-r) (r + 1)) := zseg_small (by rw [hintToReal_neg]; exact mod_neg mr) mr1
  have hr_le : -r ≤ r + 1 := (hint_neg_le_self nn).trans (by
    obtain ⟨j, fr, rfl⟩ := hy_single_germ r
    rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
    change hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _)
    rw [hyMap₂_germ, hyPred₂_iff]; exact Eventually.of_forall fun _ => by omega)
  obtain ⟨j, fr, rfl⟩ := hy_single_germ r
  let pts : HFinset (fixed ℝ) := pack (finsetTok (fixedTok ℝ j))
    (fun k => (Finset.Icc (-fr k) (fr k + 1)).image (fun z : ℤ => (z : ℝ)))
  have hpts_pay : payload pts = pay j (fun k => (Finset.Icc (-fr k) (fr k + 1)).image (fun z : ℤ => (z : ℝ))) := payPack _ _
  have hmem (x : Hy ℝ) : HFinset.mem x pts ↔ ∃ z : Hy ℤ, -(germ j fr) ≤ z ∧ z ≤ germ j fr + 1 ∧ x = hintToReal z := by
    constructor
    · intro h
      obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ j))
      rw [memPay (x := (x : fixed ℝ)) hxs.symm (payAt hpts_pay q)] at h
      have hex : ∀ᶠ k in base q.stage, ∃ z : ℤ, -fr (q k) ≤ z ∧ z ≤ fr (q k) + 1 ∧ (z : ℝ) = xs k :=
        h.mono fun k hk => by
          obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hk
          exact ⟨z, (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2, he⟩
      obtain ⟨q2, _, hq2⟩ := reindex_of_eventually hex
      refine ⟨germ q2.stage (fun k => (hq2 k).choose), ?_, ?_, ?_⟩
      · rw [reindexGerm (show -(germ j fr) = germ j (fun k => -fr k) from hyMap_germ Neg.neg j fr) (q.comp q2)]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (hq2 k).choose_spec.1)
      · rw [reindexGerm (show germ j fr + 1 = germ j (fun k => fr k + 1) from by
          rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]; exact hyMap₂_germ (· + ·) j _ _) (q.comp q2)]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (hq2 k).choose_spec.2.1)
      · rw [fixedPay (x := (x : fixed ℝ)) (payAt hxs.symm q2)]; unfold hintToReal; rw [hyMap_germ]
        exact germ_eq.mpr (Eventually.of_forall fun k => (hq2 k).choose_spec.2.2.symm)
    · rintro ⟨z, hlo, hhi, rfl⟩
      obtain ⟨q2, fz, hfz⟩ := exists_pay ((tok_payload (I := fixed ℤ) z).trans (fixedTok ℤ j))
      have hz_eq := fixedPay (x := (z : fixed ℤ)) hfz.symm
      have hlo' : ∀ᶠ k in base q2.stage, -fr (q2 k) ≤ fz k := by
        rw [reindexGerm (show -(germ j fr) = germ j (fun k => -fr k) from hyMap_germ Neg.neg j fr) q2, hz_eq] at hlo
        exact (hyPred₂_iff (· ≤ ·)).mp hlo
      have hhi' : ∀ᶠ k in base q2.stage, fz k ≤ fr (q2 k) + 1 := by
        rw [reindexGerm (show germ j fr + 1 = germ j (fun k => fr k + 1) from by
          rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]; exact hyMap₂_germ (· + ·) j _ _) q2, hz_eq] at hhi
        exact (hyPred₂_iff (· ≤ ·)).mp hhi
      have hxz : hintToReal z = germ q2.stage (fun k => (fz k : ℝ)) := by rw [hz_eq]; unfold hintToReal; rw [hyMap_germ]
      rw [memPay (x := (hintToReal z : fixed ℝ)) (payFixed (hintToReal z) hxz) (payAt hpts_pay q2)]
      exact (hlo'.and hhi').mono fun k ⟨h1, h2⟩ =>
        Finset.mem_image.mpr ⟨fz k, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
  have hlight : Light G pts := by
    refine ⟨?_⟩
    have hcard_le : hnatToReal (HFinset.card pts) ≤ hnatToReal (hcard (ZSeg (-(germ j fr)) (germ j fr + 1))) := by
      rw [zseg_card_eq hr_le, hintToReal_add, hintToReal_one, hintToReal_neg,
        cardPay (fixedTok ℝ j) hpts_pay]
      have hr_ev : ∀ᶠ k in base j, 0 ≤ fr k := by
        rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at nn
        exact (hyPred₂_iff (· ≤ ·)).mp nn
      have h1 : hintToReal (germ j fr) + 1 - -hintToReal (germ j fr) + 1 = germ j (fun k => (2 * fr k + 2 : ℝ)) := by
        unfold hintToReal; rw [hyMap_germ]
        rw [show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
        change hyMap₂ (· + ·) (hyMap₂ (· - ·) (hyMap₂ (· + ·) _ _) (hyMap Neg.neg _)) _ = _
        rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => by ring)
      rw [h1]; unfold hnatToReal; rw [hyMap_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr (hr_ev.mono fun k hk => ?_)
      have hci : ((Finset.Icc (-fr k) (fr k + 1)).image (fun z : ℤ => (z : ℝ))).card ≤ (Finset.Icc (-fr k) (fr k + 1)).card :=
        Finset.card_image_le
      have hcc : ((Finset.Icc (-fr k) (fr k + 1)).card : ℝ) = 2 * (fr k : ℝ) + 2 := by
        rw [Int.card_Icc]; have hnn : 0 ≤ fr k + 1 + 1 - -fr k := by omega
        have := Int.toNat_of_nonneg hnn
        have hcast : (((fr k + 1 + 1 - -fr k).toNat : ℤ) : ℝ) = ((fr k + 1 + 1 - -fr k : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) this
        push_cast at hcast ⊢; linarith
      exact (Nat.cast_le.mpr hci).trans_eq hcc
    exact mod_of_abs_le smZ.2 (by rw [abs_of_nonneg (hnatToReal_nonneg _), abs_of_nonneg (hnatToReal_nonneg _)]; exact hcard_le)
  have hne : ∃ x, HFinset.mem x pts :=
    ⟨hintToReal (germ j fr), (hmem _).mpr ⟨germ j fr, hint_neg_le_self nn, by
      rw [show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
      change hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _); rw [hyMap₂_germ, hyPred₂_iff]
      exact Eventually.of_forall fun _ => by omega, rfl⟩⟩
  have hmod : ∀ {x}, HFinset.mem x pts → G.Mod x := fun {x} hx => by
    obtain ⟨z, hlo, hhi, rfl⟩ := (hmem x).mp hx
    have hnn_r : (0 : Hy ℝ) ≤ hintToReal (germ j fr) := by simpa only [hintToReal_zero] using hintToReal_mono nn
    have habs : |hintToReal z| ≤ hintToReal (germ j fr) + 1 :=
      abs_le.mpr ⟨by linarith [show -hintToReal (germ j fr) ≤ hintToReal z from by rw [← hintToReal_neg]; exact hintToReal_mono hlo],
        by simpa only [hintToReal_add, hintToReal_one] using hintToReal_mono hhi⟩
    exact mod_of_abs_le (mod_add mr (mod_one G)) (by rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ hintToReal (germ j fr) + 1 by linarith)]; exact habs)
  exact ⟨⟨pts, hlight, hne, hmod⟩, hmem⟩

private theorem click_plot_param (X : E.Ray) {P : Probe} (u : Arr P.obj D.Ω)
    (t : P → Hy ℝ) (ht : IsInternal (A := P.obj) (B := fixed ℝ) t) :
    C.zoneSpace.plot (I := P)
      (fun p => Law.code ((g.click R X (hyMap (fun x : ℝ => ⌈x⌉) (t p))) (ieval u p)).zone) := by
  have hz_int : IsInternal (A := P.obj) (B := fixed ℤ) (fun p => hyMap (fun x : ℝ => ⌈x⌉) (t p)) :=
    unaryInternal (fun x : ℝ => ⌈x⌉) ht
  have hzr_int : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t p))) :=
    unaryInternal (fun z : ℤ => (z : ℝ)) hz_int
  obtain ⟨q1, hq1⟩ := internal_real_le hzr_int (internalConst P.obj (B := fixed ℝ) (hintToReal (-R.r)))
  obtain ⟨q2, hq2⟩ := internal_real_le hzr_int (internalConst P.obj (B := fixed ℝ) (hintToReal R.r))
  have htop : C.zoneSpace.plot (I := P) (fun p => Law.code (D.V (ieval u p)).num) := D.legal_num P u
  have hbot : C.zoneSpace.plot (I := P) (fun p => Law.code (D.V (ieval u p)).den) := D.legal_den P u
  have hmid : C.zoneSpace.plot (I := P) (fun p => Law.code ((g.showCut (X.cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t p))))) (ieval u p)).zone) := by
    apply g.plot_param u (fun p => X.cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t p))))
    let PE : Probe := ⟨ProdObj P.obj E.Ω, testable_prod P.test E.test⟩
    obtain ⟨uR, huR⟩ := in_right (I := P.obj) (J := E.Ω)
    obtain ⟨uZ, huZ⟩ := hzr_int
    obtain ⟨uL, huL⟩ := in_left (I := P.obj) (J := E.Ω)
    have hcomp : IsInternal (A := PE.obj) (B := fixed ℝ)
        (fun q => hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t (left q)))) := by
      obtain ⟨w, hw⟩ := internalComp ⟨uZ, rfl⟩ ⟨uL, rfl⟩
      refine ⟨w, funext fun q => ?_⟩
      rw [← congrFun hw q, ← congrFun huZ (ieval uL q), ← congrFun huL q]
    have h1 := (X.legal PE uR).1 PE (iid PE.obj)
      (fun q => hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t (left q)))) hcomp
    convert h1 using 1; funext q
    have hq : right q = ieval uR (ieval (iid PE.obj) q) := by rw [idEval PE.obj q]; exact congrFun huR q
    have hcongr : ∀ w1 w2 : E.Ω, w1 = w2 →
        Law.code ((X w1).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t (left q))))).zone =
        Law.code ((X w2).cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t (left q))))).zone := fun w1 w2 h => by subst h; rfl
    exact hcongr _ _ hq
  have h2 : C.zoneSpace.plot (I := P)
      (fun p => Law.code ((if R.r < hyMap (fun x : ℝ => ⌈x⌉) (t p) then (⊥ : D.Cut)
        else g.showCut (X.cut (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) (t p))))) (ieval u p)).zone) :=
    C.zoneSpace.patch q2 hmid hbot
      (fun p hp => by
        have hle : hyMap (fun x : ℝ => ⌈x⌉) (t p) ≤ R.r := hintToReal_le_iff.mp ((hq2 p).mp hp)
        rw [ite_eq_right (not_lt_of_ge hle)])
      (fun p hp => by
        have hgt : R.r < hyMap (fun x : ℝ => ⌈x⌉) (t p) := lt_of_not_ge (fun h => hp ((hq2 p).mpr (hintToReal_mono h)))
        rw [ite_eq_left hgt]; rfl)
  exact C.zoneSpace.patch q1 htop h2
    (fun p hp => by
      have hle : hyMap (fun x : ℝ => ⌈x⌉) (t p) ≤ -R.r := hintToReal_le_iff.mp ((hq1 p).mp hp)
      unfold click; rw [ite_eq_left hle]; rfl)
    (fun p hp => by
      have hnot : ¬ hyMap (fun x : ℝ => ⌈x⌉) (t p) ≤ -R.r := fun h => hp ((hq1 p).mpr (hintToReal_mono h))
      unfold click; rw [ite_eq_right hnot])

private theorem int_lt_add_one (z : Hy ℤ) : z < z + 1 := by
  obtain ⟨j, fz, hfz⟩ := hy_single_germ z
  rw [← hfz, show (1 : Hy ℤ) = germ j (fun _ => (1 : ℤ)) from (germ_const _ _).symm]
  change hyPred₂ (· < ·) _ (hyMap₂ (· + ·) _ _)
  rw [hyMap₂_germ, hyPred₂_iff]; exact Eventually.of_forall fun _ => by omega

private theorem ceil_hintToReal (z : Hy ℤ) : hyMap (fun x : ℝ => ⌈x⌉) (hintToReal z) = z := by
  obtain ⟨j, fz, hfz⟩ := hy_single_germ z
  rw [← hfz]; unfold hintToReal; rw [hyMap_germ, hyMap_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Int.ceil_intCast _)

private theorem emit_grained (X : E.Ray) (w : D.Ω)
    (sg : { s : W3.Grain G // ∀ x : Hy ℝ, HFinset.mem x s.points ↔ ∃ z : Hy ℤ, -R.r ≤ z ∧ z ≤ R.r + 1 ∧ x = hintToReal z }) :
    Grained (fun t => (g.click R X (hyMap (fun x : ℝ => ⌈x⌉) t)) w) sg.val := by
  have hr1 : R.r ≤ R.r + 1 := (int_lt_add_one R.r).le
  refine ⟨fun {t a} h => ?_, fun {t} ht => ?_, fun {t} ht => ?_⟩
  · let zt : Hy ℤ := hyMap (fun x : ℝ => ⌈x⌉) t
    let za : Hy ℤ := hyMap (fun x : ℝ => ⌈x⌉) a
    change (g.click R X zt) w ≤ (g.click R X za) w
    rcases le_or_gt za (-R.r) with ha_lo | ha_lo
    · rw [g.click_full R X ha_lo]; exact le_top
    · rcases lt_or_ge R.r zt with ht_hi | ht_hi
      · rw [g.click_empty R X ht_hi]; exact bot_le
      · by_cases hle : za ≤ zt
        · exact g.click_anti R X hle w
        · exfalso
          have hlt : zt < za := lt_of_not_ge hle
          have hmem : HFinset.mem (hintToReal (max zt (-R.r))) sg.val.points :=
            (sg.property _).mpr ⟨max zt (-R.r), le_max_right _ _,
              max_le (ht_hi.trans hr1) ((hint_neg_le_self R.nn).trans hr1), rfl⟩
          have ht_le : t ≤ hintToReal (max zt (-R.r)) :=
            (le_ceilR t).trans (hintToReal_mono (le_max_left _ _))
          have ha_le := h _ hmem ht_le
          have hza_le : za ≤ max zt (-R.r) := ceilR_le_int ha_le
          exact not_lt_of_ge hza_le (max_lt hlt ha_lo)
  · have hle : t ≤ hintToReal (-R.r) := ht _ ((sg.property _).mpr ⟨-R.r, le_rfl, (hint_neg_le_self R.nn).trans hr1, rfl⟩)
    rw [g.click_full R X (ceilR_le_int hle)]; rfl
  · have hlt : hintToReal (R.r + 1) < t := ht _ ((sg.property _).mpr ⟨R.r + 1, (hint_neg_le_self R.nn).trans hr1, le_rfl, rfl⟩)
    have hgt : R.r < hyMap (fun x : ℝ => ⌈x⌉) t :=
      hintToReal_lt_iff.mp (((hintToReal_lt_iff.mpr (int_lt_add_one R.r)).trans hlt).trans_le (le_ceilR t))
    rw [g.click_empty R X hgt]; rfl

/-- Transport a ray through `ProjGlass` using clipped integer cuts (`Lab/Glass.lean`). -/
def emit (X : E.Ray) : D.Ray where
  val w := by
    let sg := zseg_grain R.r R.nn R.mod
    exact {
      cut := fun t => (g.click R X (hyMap (fun x : ℝ => ⌈x⌉) t)) w
      legal := ErXtrClean.legal_iff.mpr fun Q t => by
        have h1 := g.click_plot_param R X (iconst Q.obj w) (fun q => ieval t q) ⟨t, rfl⟩
        convert h1 using 1; funext q
        have hcongr : ∀ w1 w2 : D.Ω, w1 = w2 →
            Law.code ((g.click R X (hyMap (fun x : ℝ => ⌈x⌉) (ieval t q))) w1).zone =
            Law.code ((g.click R X (hyMap (fun x : ℝ => ⌈x⌉) (ieval t q))) w2).zone := fun w1 w2 h => by subst h; rfl
        exact hcongr _ _ (const_eval w q).symm
      support := ⟨sg.choose, g.emit_grained R X w ⟨sg.choose, sg.choose_spec⟩⟩
    }
  legal Q u := by
    let sg := zseg_grain R.r R.nn R.mod
    refine ⟨fun P v t ht => ?_, fun _ => sg.choose, internalConst Q.obj sg.choose.points, fun q => ?_⟩
    · obtain ⟨uv, huv⟩ := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
      have h1 := g.click_plot_param R X uv t ht
      convert h1 using 1; funext p
      have he : ieval u (ieval v p) = ieval uv p := congrFun huv p
      have hcongr : ∀ w1 w2 : D.Ω, w1 = w2 →
          Law.code ((g.click R X (hyMap (fun x : ℝ => ⌈x⌉) (t p))) w1).zone =
          Law.code ((g.click R X (hyMap (fun x : ℝ => ⌈x⌉) (t p))) w2).zone := fun w1 w2 h => by subst h; rfl
      exact hcongr _ _ he
    · exact g.emit_grained R X (ieval u q) ⟨sg.choose, sg.choose_spec⟩

theorem emit_cut_int (X : E.Ray) (i : Hy ℤ) :
    (g.emit R X).cut (hintToReal i) = g.click R X i := by
  apply Cut.ext; intro w
  change (g.click R X (hyMap (fun x : ℝ => ⌈x⌉) (hintToReal i))) w = (g.click R X i) w
  rw [ceil_hintToReal]

theorem zbox (X : E.Ray) : (g.emit R X).ZBox R.r := fun w => by
  refine ⟨fun t => ?_, ⟨fun hlo => ?_, fun hhi => ?_⟩⟩
  · change (g.click R X (hyMap (fun x : ℝ => ⌈x⌉) (hintToReal (hyMap (fun x : ℝ => ⌈x⌉) t)))) w =
      (g.click R X (hyMap (fun x : ℝ => ⌈x⌉) t)) w
    rw [ceil_hintToReal]
  · change (g.click R X (hyMap (fun x : ℝ => ⌈x⌉) _)) w = ⊤
    rw [g.click_full R X (ceilR_le_int hlo)]; rfl
  · change (g.click R X (hyMap (fun x : ℝ => ⌈x⌉) _)) w = ⊥
    have hgt : R.r < hyMap (fun x : ℝ => ⌈x⌉) _ := hintToReal_lt_iff.mp (hhi.trans_le (le_ceilR _))
    rw [g.click_empty R X hgt]; rfl

theorem wire {X : E.Ray} (x : X.ZBox R.r) : (glassCable g.toGlass).Wire X (g.emit R X) := by
  refine ⟨⟨R.r, R.nn, R.tame, x⟩, ⟨R.r, R.nn, R.tame, g.zbox R X⟩, fun i => ?_⟩
  rw [g.emit_cut_int R X i]
  unfold click
  by_cases h1 : i ≤ -R.r
  · rw [ite_eq_left h1]
    have htop : X.cut (hintToReal i) = ⊤ := by apply Cut.ext; intro w; exact (x w).within.low (hintToReal_mono h1)
    rw [htop]; exact (glassCable g.toGlass).top
  · rw [ite_eq_right h1]
    by_cases h2 : R.r < i
    · rw [ite_eq_left h2]
      have hbot : X.cut (hintToReal i) = ⊥ := by apply Cut.ext; intro w; exact (x w).within.high (hintToReal_lt_iff.mpr h2)
      rw [hbot]; exact (glassCable g.toGlass).bot
    · rw [ite_eq_right h2]; rfl

end ProjGlass
end GlassSec

/-! ## 3. `everyPerm` and `Projector` (`Lab/Projector.lean`) -/

section ProjectorSec
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]

/-- Pointwise lift of a permutation `g : HPerm I` to `HPerm (Arr J I)`. -/
def everyPerm (J : Obj.{0}) {I : Obj.{0}} (g : HPerm I) : HPerm (Arr J I) := by
  let st := obj_pair_tok J I
  let j := st.choose
  let α := st.choose_spec.choose
  let β := st.choose_spec.choose_spec.choose
  have hJ : J.token = GermKit.g j α := st.choose_spec.choose_spec.choose_spec.1
  have hI : I.token = GermKit.g j β := st.choose_spec.choose_spec.choose_spec.2
  have hG : (HPerm I).token = GermKit.g j (fun k => Equiv (β k) (β k)) := by
    change (obj₂ Equiv I I).token = _; rw [obj₂, Obj.token_ofToken, hI]; rfl
  let pg := exists_pay ((tok_payload g).trans hG)
  have hA : (Arr J I).token = GermKit.g pg.choose.stage (fun k => α (pg.choose k) → β (pg.choose k)) :=
    arrTok (atStage hJ pg.choose) (atStage hI pg.choose)
  have hPA : (HPerm (Arr J I)).token = GermKit.g pg.choose.stage
      (fun k => Equiv (α (pg.choose k) → β (pg.choose k)) (α (pg.choose k) → β (pg.choose k))) := by
    change (obj₂ Equiv (Arr J I) (Arr J I)).token = _; rw [obj₂, Obj.token_ofToken, hA]; rfl
  exact pack hPA (fun k => Equiv.arrowCongr (Equiv.refl (α (pg.choose k))) (pg.choose_spec.choose k))

private def applyEquivD (d1 d2 : GermKit.D.{0}) : GermKit.D.{0} :=
  if h : d1.type = Equiv d2.type d2.type then ⟨d2.type, (cast h d1.val) d2.val⟩ else d2

private theorem applyEquivD_mk {α : Type} (e : Equiv α α) (x : α) :
    applyEquivD ⟨Equiv α α, e⟩ ⟨α, x⟩ = ⟨α, e x⟩ := by
  simp [applyEquivD]

private theorem hpermApply_map₂ {A : Obj.{0}} (g : HPerm A) (x : A) :
    payload (hpermApply g x) = GermKit.G.map₂ applyEquivD (payload g) (payload x) := by
  unfold hpermApply
  rw [show ∀ (d : GermKit.G GermKit.D.{0}) (h : GermKit.tok d = A.token),
    payload (fromPayload A d h) = d from fun d h => congrArg Subtype.val (A.store.apply_symm_apply ⟨d, h⟩)]
  let st := obj_single_tok A
  let j := st.choose
  let α := st.choose_spec.choose
  have hA : A.token = GermKit.g j α := st.choose_spec.choose_spec
  have hG : (HPerm A).token = GermKit.g j (fun k => Equiv (α k) (α k)) := by
    change (obj₂ Equiv A A).token = _; rw [obj₂, Obj.token_ofToken, hA]; rfl
  let pg := exists_pay ((tok_payload g).trans hG)
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  let px := exists_pay ((tok_payload x).trans (hA.trans (g_reidx rg α).symm))
  let rx := px.choose
  let xv := px.choose_spec.choose
  have hg : payload g = pay rx.stage (fun k => gv (rx k)) := payAt pg.choose_spec.choose_spec.symm rx
  have hx : payload x = pay rx.stage xv := px.choose_spec.choose_spec.symm
  have hlhs : pay rx.stage (fun k => gv (rx k) (xv k)) =
      GermKit.G.map₂ applyEquivD (pay rx.stage (fun k => gv (rx k))) (pay rx.stage xv) := by
    simp only [pay, GermKit.G.map₂_g]
    exact congrArg (GermKit.g rx.stage) (funext fun k => (applyEquivD_mk (gv (rx k)) (xv k)).symm)
  rw [← hg, ← hx] at hlhs
  exact hlhs

private theorem hpermApply_pay {A : Obj.{0}} {s : Stage} {γ : Sample → Type}
    {p : HPerm A} {ps : ∀ k, Equiv (γ k) (γ k)} (hp : payload p = pay s ps)
    {v : A} {vs : ∀ k, γ k} (hv : payload v = pay s vs) :
    payload (hpermApply p v) = pay s (fun k => ps k (vs k)) := by
  rw [hpermApply_map₂, hp, hv]
  simp only [pay, GermKit.G.map₂_g, applyEquivD_mk]

theorem everyPerm_apply (J : Obj.{0}) {I : Obj.{0}} (g : HPerm I) (x : Arr J I) (a : J) :
    ieval (hpermApply (everyPerm J g) x) a = hpermApply g (ieval x a) := by
  let st := obj_pair_tok J I
  let j := st.choose
  let α := st.choose_spec.choose
  let β := st.choose_spec.choose_spec.choose
  have hJ : J.token = GermKit.g j α := st.choose_spec.choose_spec.choose_spec.1
  have hI : I.token = GermKit.g j β := st.choose_spec.choose_spec.choose_spec.2
  have hG : (HPerm I).token = GermKit.g j (fun k => Equiv (β k) (β k)) := by
    change (obj₂ Equiv I I).token = _; rw [obj₂, Obj.token_ofToken, hI]; rfl
  let pg := exists_pay ((tok_payload g).trans hG)
  have hJ' := atStage hJ pg.choose
  have hI' := atStage hI pg.choose
  have hA : (Arr J I).token = GermKit.g pg.choose.stage (fun k => α (pg.choose k) → β (pg.choose k)) := arrTok hJ' hI'
  have hPA : (HPerm (Arr J I)).token = GermKit.g pg.choose.stage
      (fun k => Equiv (α (pg.choose k) → β (pg.choose k)) (α (pg.choose k) → β (pg.choose k))) := by
    change (obj₂ Equiv (Arr J I) (Arr J I)).token = _; rw [obj₂, Obj.token_ofToken, hA]; rfl
  have hEP_pay : payload (everyPerm J g) = pay pg.choose.stage
      (fun k => Equiv.arrowCongr (Equiv.refl (α (pg.choose k))) (pg.choose_spec.choose k)) := payPack hPA _
  obtain ⟨r1, xs, hxs⟩ := exists_pay ((tok_payload x).trans hA)
  obtain ⟨r2, as, has⟩ := exists_pay ((tok_payload a).trans (atStage hJ' r1))
  let r := r1.comp r2
  apply payload_inj
  have h1 := hpermApply_pay (payAt hEP_pay r) (payAt hxs.symm r2)
  have h2 := evalPay (atStage hI' r) h1 has.symm
  have h3 := evalPay (atStage hI' r) (payAt hxs.symm r2) has.symm
  have h4 := hpermApply_pay (payAt pg.choose_spec.choose_spec.symm r) h3
  exact h2.trans h4.symm

private instance instHFiniteHand {G : Scale} (t : Tilt G) (Ω : Obj.{0}) [HFinite Ω] :
    HFinite (t.Hand Ω) :=
  letI : HFinite t.Col := finite_fin _
  arr_finite

private instance instNonemptyHand {G : Scale} (t : Tilt G) (Ω : Obj.{0}) [Nonempty Ω] :
    Nonempty (t.Hand Ω) :=
  arr_nonempty

variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {p : G.R} {t : Tilt G} {s : Tray (room Ω pos)}

/-- Dithered projection structure (`Lab/Projector.lean`). -/
structure Projector (p : G.R) (s : Tray (room Ω pos)) (t : Tilt G) where
  δ : G.R
  codec : Codec t s.box δ
  tiny : W1.Much p.val δ.val (t.M * s.lab.mass).val

namespace Projector
variable (P : Projector p s t)

abbrev screen : Sector (t.Deck V) := P.codec.out

theorem error :
    W1.Much p.val (P.screen.obj.dim - P.codec.n * s.lab.mass).val (P.codec.n * s.lab.mass).val := by
  have he : |P.screen.obj.dim - P.codec.n * s.lab.mass| ≤ P.δ := P.codec.size
  have hM : 0 < t.M := t.M_pos
  have hms : 0 < s.lab.mass := s.lab.mass_pos
  have hmn : t.M ≤ P.codec.n := P.codec.many
  have hle_den : (t.M * s.lab.mass).val ≤ (P.codec.n * s.lab.mass).val :=
    mul_le_mul_of_nonneg_right hmn hms.le
  have hpos_den : (0 : Hy ℝ) < (t.M * s.lab.mass).val := mul_pos hM hms
  intro ⟨k, hk⟩
  apply P.tiny; refine ⟨k, ?_⟩
  rw [abs_of_pos hpos_den]
  have h1 : |(P.codec.n * s.lab.mass).val| = (P.codec.n * s.lab.mass).val :=
    abs_of_pos (lt_of_lt_of_le hpos_den hle_den)
  rw [h1] at hk
  have h2 : |(P.screen.obj.dim - P.codec.n * s.lab.mass).val| ≤ |P.δ.val| := by
    have hnn : (0 : Hy ℝ) ≤ P.δ.val := (abs_nonneg _).trans he
    rw [abs_of_nonneg hnn]; exact he
  calc (t.M * s.lab.mass).val ≤ (P.codec.n * s.lab.mass).val := hle_den
    _ ≤ max 2 |p.val| ^ k * |(P.screen.obj.dim - P.codec.n * s.lab.mass).val| := hk
    _ ≤ max 2 |p.val| ^ k * |P.δ.val| :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) k)

theorem positive : 0 < P.screen.obj.dim := by
  have hpos : (0 : Hy ℝ) < (P.codec.n * s.lab.mass).val :=
    mul_pos (lt_of_lt_of_le t.M_pos P.codec.many) s.lab.mass_pos
  have hlt : |(P.screen.obj.dim - P.codec.n * s.lab.mass).val| < (P.codec.n * s.lab.mass).val := by
    by_contra hge; push Not at hge
    apply P.error; refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, abs_of_pos hpos]; exact hge
  have h1 := (abs_lt.mp hlt).1
  change (0 : Hy ℝ) < P.screen.obj.dim.val
  change -((P.codec.n * s.lab.mass).val) < P.screen.obj.dim.val - (P.codec.n * s.lab.mass).val at h1
  linarith

variable [Testable (t.Hand Ω)]

def lab : Lab C :=
  letI : HFinite t.Col := finite_fin _
  letI : HFinite (t.Hand Ω) := arr_finite
  letI : Nonempty (t.Hand Ω) := arr_nonempty
  room (t.Hand Ω) P.positive

def throwCut (a : (room Ω pos).Cut) : P.lab.Cut :=
  ⟨P.codec.push a.val, P.codec.legal_push a.legal⟩

theorem throw_pull (a : (room Ω pos).Cut) (g : HPerm Ω) :
    P.throwCut (a.pull g) = (P.throwCut a).pull (everyPerm t.Col g) := by
  apply Cut.ext; intro x
  exact P.codec.natural a.val (hpermApply g) x (hpermApply (everyPerm t.Col g) x)
    fun i => (everyPerm_apply t.Col g x i).symm

private theorem leak_mass (D : Lab C) (a b : D.Cut) :
    D.mass * a.leak b = ErXtrClean.ravg (fun w => subLeak (a w) (b w)) := by
  unfold Cut.leak Lab.mean
  rw [mul_div_cancel₀ _ D.mass_pos.ne']

theorem upper (a b : (room Ω pos).Cut) :
    P.lab.mass * (P.throwCut a).leak (P.throwCut b) ≤
      P.codec.n * ((room Ω pos).mass * a.leak b) := by
  rw [leak_mass P.lab, leak_mass (room Ω pos)]
  exact P.codec.upper a.legal b.legal

theorem lower (a b : s.lab.Cut) :
    P.codec.n * ((room Ω pos).mass * (s.up a).leak (s.up b)) ≤
      P.lab.mass * (P.throwCut (s.up a)).leak (P.throwCut (s.up b)) + P.δ := by
  rw [leak_mass P.lab, leak_mass (room Ω pos)]
  exact P.codec.lower (s.up a).legal (s.up b).legal
    (fun w => ⟨sec_lo_le_up (s.box w) (a w), sec_up_le_hi (s.box w) (a w)⟩)
    (fun w => ⟨sec_lo_le_up (s.box w) (b w), sec_up_le_hi (s.box w) (b w)⟩)

theorem leak (a b : s.lab.Cut) :
    W1.AlmostEq p.val ((P.throwCut (s.up a)).leak (P.throwCut (s.up b))).val (a.leak b).val := by
  have hk : a.leak b ≤ 1 := by
    rw [Cut.leak_def]; linarith [Cut.unit a, Cut.dim_nonneg (a ⊓ b)]
  have hnn_ab : 0 ≤ a.leak b := a.leak_nonneg b
  have hl := P.lower a b
  have hu := P.upper (s.up a) (s.up b)
  have : HFinite t.Col := finite_fin _
  have : HFinite (t.Hand Ω) := arr_finite
  have : Nonempty (t.Hand Ω) := arr_nonempty
  have hPm : P.lab.mass = P.screen.obj.dim := room_mass P.positive
  rw [hPm, tray_leak_up s a b] at hl hu
  have hsh : (room Ω pos).mass * s.share = s.lab.mass := by
    unfold Tray.share; rw [mul_div_cancel₀ _ (room Ω pos).mass_pos.ne']
  rw [← mul_assoc ((room Ω pos).mass), hsh] at hl hu
  let A : Hy ℝ := P.screen.obj.dim.val
  let B : Hy ℝ := (P.codec.n * s.lab.mass).val
  let x : Hy ℝ := ((P.throwCut (s.up a)).leak (P.throwCut (s.up b))).val
  let y : Hy ℝ := (a.leak b).val
  have hA_pos : 0 < A := P.positive
  have hB_pos : 0 < B := mul_pos (lt_of_lt_of_le t.M_pos P.codec.many) s.lab.mass_pos
  have hAB : W1.Much p.val ((A - B) / B) 1 := by
    intro ⟨k, hk⟩; rw [abs_one, abs_div, abs_of_pos hB_pos] at hk
    apply P.error; refine ⟨k, ?_⟩
    rw [abs_of_pos hB_pos]
    have hmul := mul_le_mul_of_nonneg_right hk hB_pos.le
    rwa [one_mul, mul_assoc, div_mul_cancel₀ _ hB_pos.ne'] at hmul
  have hδB : W1.Much p.val (P.δ.val / B) 1 := by
    have hle : (t.M * s.lab.mass).val ≤ B := mul_le_mul_of_nonneg_right P.codec.many s.lab.mass_pos.le
    intro ⟨k, hk⟩; rw [abs_one, abs_div, abs_of_pos hB_pos] at hk
    apply P.tiny; refine ⟨k, ?_⟩
    have htm_pos : (0 : Hy ℝ) < (t.M * s.lab.mass).val := mul_pos t.M_pos s.lab.mass_pos
    rw [abs_of_pos htm_pos]
    have hmul := mul_le_mul_of_nonneg_right hk hB_pos.le
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ hB_pos.ne'] at hmul
    exact hle.trans hmul
  have hA_ge_half : B / 2 ≤ A := by
    have hlt : |A - B| < B / 2 := by
      by_contra hge; push Not at hge
      apply P.error; refine ⟨1, ?_⟩
      rw [pow_one, abs_of_pos hB_pos]
      have h2 : (2 : Hy ℝ) ≤ max 2 |p.val| := le_max_left _ _
      calc B = 2 * (B / 2) := by ring
        _ ≤ max 2 |p.val| * |A - B| := mul_le_mul h2 hge (by positivity) (by positivity)
    have h1 := (abs_lt.mp hlt).1
    have h3 : B / 2 < A := by
      rw [← sub_pos, show A - B / 2 = (A - B) + B / 2 by ring]
      exact neg_lt_iff_pos_add.mp h1
    exact h3.le
  have hAx_hi : A * x ≤ B * y := by
    have : P.screen.obj.dim * (P.throwCut (s.up a)).leak (P.throwCut (s.up b)) ≤
        P.codec.n * (s.lab.mass * a.leak b) := hu
    change A * x ≤ P.codec.n.val * (s.lab.mass.val * y) at this
    change _ ≤ (P.codec.n.val * s.lab.mass.val) * y; linarith
  have hAx_lo : B * y - P.δ.val ≤ A * x := by
    have : P.codec.n * (s.lab.mass * a.leak b) ≤
        P.screen.obj.dim * (P.throwCut (s.up a)).leak (P.throwCut (s.up b)) + P.δ := hl
    change P.codec.n.val * (s.lab.mass.val * y) ≤ A * x + P.δ.val at this
    change (P.codec.n.val * s.lab.mass.val) * y - P.δ.val ≤ _; linarith
  have habs_diff : |x - y| ≤ 2 * (|P.δ.val / B| + |(A - B) / B|) := by
    have h1 : |A * (x - y)| ≤ |P.δ.val| + |A - B| := by
      have heq : A * (x - y) = (A * x - B * y) + (A - B) * (-y) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_le]
        have hδnn : 0 ≤ P.δ.val := by linarith only [hAx_lo, hAx_hi]
        rw [abs_of_nonneg hδnn]; exact ⟨by linarith only [hAx_lo], by linarith only [hAx_hi, hδnn]⟩
      · rw [abs_mul, abs_neg, abs_of_nonneg (show (0 : Hy ℝ) ≤ y from hnn_ab)]
        exact mul_le_of_le_one_right (abs_nonneg _) hk
    rw [abs_mul, abs_of_pos hA_pos] at h1
    have h2 : (B / 2) * |x - y| ≤ A * |x - y| := mul_le_mul_of_nonneg_right hA_ge_half (abs_nonneg _)
    have h3 : (B / 2) * |x - y| ≤ |P.δ.val| + |A - B| := h2.trans h1
    rw [abs_div, abs_div, abs_of_pos hB_pos]
    have h4 := div_le_div_of_nonneg_right h3 hB_pos.le
    have h5 : (B / 2) * |x - y| / B = |x - y| / 2 := by field_simp [hB_pos.ne']
    rw [h5, add_div] at h4
    linarith only [h4]
  change W1.Much p.val (x - y) 1
  refine much_of_abs_le (much_mul_nat 2 (much_add (much_of_abs_le hδB (by rw [abs_abs]))
    (much_of_abs_le hAB (by rw [abs_abs])))) ?_
  have hnn2 : (0 : Hy ℝ) ≤ 2 * (|P.δ.val / B| + |(A - B) / B|) :=
    mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [show ((2 : ℕ) : Hy ℝ) = 2 by norm_num, abs_of_nonneg hnn2]
  exact habs_diff

def glass : ProjGlass s.lab P.lab p where
  showCut a := P.throwCut (s.up a)
  mono a b e x := P.codec.mono (s.up a).legal (s.up b).legal (fun w => sec_up_mono (s.box w) (e w)) x
  leak := P.leak
  plot_param {Q} u a ha := by
    have h1 := P.codec.legal_push_param (I := Q.obj) (X := fun q w => SectorOps.up (s.box w) (a q w))
      (fun P' v => C.zoneSpace.reindex ha v)
    obtain ⟨wArr, hwArr⟩ := zip_internal (internalId Q.obj) ⟨u, rfl⟩
    have h2 := h1 Q wArr
    convert h2 using 1; funext q
    have hq1 : left (ieval wArr q) = q := by rw [← congrFun hwArr q, left_zip]
    have hq2 : right (ieval wArr q) = ieval u q := by rw [← congrFun hwArr q, right_zip]
    change Law.code (P.codec.push (fun w => SectorOps.up (s.box w) (a q w)) (ieval u q)).zone =
      Law.code (P.codec.push (fun w => SectorOps.up (s.box w) (a (left (ieval wArr q)) w)) (right (ieval wArr q))).zone
    rw [hq1]
    exact congrArg (fun x => Law.code (P.codec.push (fun w => SectorOps.up (s.box w) (a q w)) x).zone) hq2.symm

theorem throw_mono {a b : (room Ω pos).Cut}
    (e : W1.Much p.val (a.leak b).val s.share.val) :
    wall p (P.throwCut a) ≤ wall p (P.throwCut b) := by
  rw [wall_le]
  have hu := P.upper a b
  have : HFinite t.Col := finite_fin _
  have : HFinite (t.Hand Ω) := arr_finite
  have : Nonempty (t.Hand Ω) := arr_nonempty
  have hPm : P.lab.mass = P.screen.obj.dim := room_mass P.positive
  rw [hPm] at hu
  let A : Hy ℝ := P.screen.obj.dim.val
  let B : Hy ℝ := (P.codec.n * s.lab.mass).val
  have hB_pos : 0 < B := mul_pos (lt_of_lt_of_le t.M_pos P.codec.many) s.lab.mass_pos
  have hA_ge_half : B / 2 ≤ A := by
    have hlt : |A - B| < B / 2 := by
      by_contra hge; push Not at hge
      apply P.error; refine ⟨1, ?_⟩
      rw [pow_one, abs_of_pos hB_pos]
      have h2 : (2 : Hy ℝ) ≤ max 2 |p.val| := le_max_left _ _
      calc B = 2 * (B / 2) := by ring
        _ ≤ max 2 |p.val| * |A - B| := mul_le_mul h2 hge (by positivity) (by positivity)
    have h1 := (abs_lt.mp hlt).1
    have h3 : B / 2 < A := by
      rw [← sub_pos, show A - B / 2 = (A - B) + B / 2 by ring]
      exact neg_lt_iff_pos_add.mp h1
    exact h3.le
  have hx_nn : (0 : Hy ℝ) ≤ ((P.throwCut a).leak (P.throwCut b)).val := (P.throwCut a).leak_nonneg _
  have hle : ((P.throwCut a).leak (P.throwCut b)).val ≤ 2 * ((a.leak b).val / s.share.val) := by
    have h1 : (B / 2) * ((P.throwCut a).leak (P.throwCut b)).val ≤
        P.codec.n.val * ((room Ω pos).mass.val * (a.leak b).val) :=
      (mul_le_mul_of_nonneg_right hA_ge_half hx_nn).trans hu
    have hrm_pos : (0 : Hy ℝ) < (room Ω pos).mass.val := (room Ω pos).mass_pos
    have hsh_pos : (0 : Hy ℝ) < s.share.val := s.share_pos
    have hsh : s.lab.mass.val = (room Ω pos).mass.val * s.share.val := by
      unfold Tray.share; change s.lab.mass.val = (room Ω pos).mass.val * (s.lab.mass.val / (room Ω pos).mass.val)
      rw [mul_div_cancel₀ _ hrm_pos.ne']
    have hB_eq : B = P.codec.n.val * ((room Ω pos).mass.val * s.share.val) := by
      change P.codec.n.val * s.lab.mass.val = _; rw [hsh]
    have h2 : (B / 2) * ((P.throwCut a).leak (P.throwCut b)).val ≤ B * ((a.leak b).val / s.share.val) := by
      refine h1.trans_eq ?_
      rw [hB_eq]; field_simp [hsh_pos.ne']
    have hdiv := div_le_div_of_nonneg_right h2 hB_pos.le
    have h3 : (B / 2) * ((P.throwCut a).leak (P.throwCut b)).val / B = ((P.throwCut a).leak (P.throwCut b)).val / 2 := by
      field_simp [hB_pos.ne']
    have h4 : B * ((a.leak b).val / s.share.val) / B = (a.leak b).val / s.share.val := by
      field_simp [hB_pos.ne']
    rw [h3, h4] at hdiv; linarith only [hdiv]
  have hm_div : W1.Much p.val ((a.leak b).val / s.share.val) 1 := by
    have hsh_pos : (0 : Hy ℝ) < s.share.val := s.share_pos
    intro ⟨k, hk⟩; rw [abs_one, abs_div, abs_of_pos hsh_pos] at hk
    apply e; refine ⟨k, ?_⟩
    rw [abs_of_pos hsh_pos]
    have hmul := mul_le_mul_of_nonneg_right hk hsh_pos.le
    rwa [one_mul, mul_assoc, div_mul_cancel₀ _ hsh_pos.ne'] at hmul
  exact much_of_abs_le (much_mul_nat 2 hm_div) (by
    rw [abs_of_nonneg hx_nn]
    exact hle.trans (le_abs_self _))

end Projector

/-- Raw-cut covariance relation `trayFollows` (`Lab/Projector.lean`). -/
def trayFollows (s : Tray (room Ω pos)) (p : G.R) (g : HPerm Ω) (X Y : s.lab.Ray) : Prop :=
  ∀ i : Hy ℤ, W1.Much p.val (((s.up (X.cut (hintToReal i))).pull g).gap (s.up (Y.cut (hintToReal i)))).val s.share.val

theorem Projector.follow [Testable (t.Hand Ω)] (P : Projector p s t)
    {X Y : s.lab.Ray} {g : HPerm Ω} {U W : P.lab.Ray}
    (x : (glassCable P.glass.toGlass).Wire X U) (y : (glassCable P.glass.toGlass).Wire Y W)
    (h : trayFollows s p g X Y) :
    Ray.Near p (U.pull (everyPerm t.Col g)) W := by
  have : HFinite t.Col := finite_fin _
  have : HFinite (t.Hand Ω) := arr_finite
  have : Nonempty (t.Hand Ω) := arr_nonempty
  apply Ray.near_of_high (by
    obtain ⟨r, nn, gr, bz⟩ := x.dst
    exact ⟨r, nn, gr, fun w => bz (hpermApply (everyPerm t.Col g) w)⟩) y.dst
  intro i
  have ha : wall p (P.throwCut (s.up (X.cut (hintToReal i)))) = wall p (U.cut (hintToReal i)) := x.cut i
  have hb : wall p (P.throwCut (s.up (Y.cut (hintToReal i)))) = wall p (W.cut (hintToReal i)) := y.cut i
  have hcp : (U.pull (everyPerm t.Col g)).cut (hintToReal i) = (U.cut (hintToReal i)).pull (everyPerm t.Col g) := rfl
  change wall p ((U.pull (everyPerm t.Col g)).cut (hintToReal i)) = wall p (W.cut (hintToReal i))
  rw [hcp, ← wall_pull ha, ← hb, ← P.throw_pull]
  have he := h i
  let ca := (s.up (X.cut (hintToReal i))).pull g
  let cb := s.up (Y.cut (hintToReal i))
  have he' : W1.Much p.val (ca.gap cb).val s.share.val := h i
  have hle1 : (ca.leak cb).val ≤ (ca.gap cb).val := by
    change (ca.leak cb).val ≤ (ca.leak cb).val + (cb.leak ca).val
    linarith [show (0 : Hy ℝ) ≤ (cb.leak ca).val from cb.leak_nonneg ca]
  have hle2 : (cb.leak ca).val ≤ (ca.gap cb).val := by
    change (cb.leak ca).val ≤ (ca.leak cb).val + (cb.leak ca).val
    linarith [show (0 : Hy ℝ) ≤ (ca.leak cb).val from ca.leak_nonneg cb]
  have hgnn : (0 : Hy ℝ) ≤ (ca.gap cb).val := by
    exact add_nonneg (ca.leak_nonneg cb) (cb.leak_nonneg ca)
  have habs1 : |(ca.leak cb).val| ≤ |(ca.gap cb).val| := by
    rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ (ca.leak cb).val from ca.leak_nonneg cb), abs_of_nonneg hgnn]
    exact hle1
  have habs2 : |(cb.leak ca).val| ≤ |(ca.gap cb).val| := by
    rw [abs_of_nonneg (show (0 : Hy ℝ) ≤ (cb.leak ca).val from cb.leak_nonneg ca), abs_of_nonneg hgnn]
    exact hle2
  have hm1 : W1.Much p.val (ca.leak cb).val s.share.val := fun ⟨k, hk⟩ =>
    he' ⟨k, hk.trans (mul_le_mul_of_nonneg_left habs1 (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) k))⟩
  have hm2 : W1.Much p.val (cb.leak ca).val s.share.val := fun ⟨k, hk⟩ =>
    he' ⟨k, hk.trans (mul_le_mul_of_nonneg_left habs2 (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) k))⟩
  exact le_antisymm (P.throw_mono hm1) (P.throw_mono hm2)

theorem tray_wide_follows {X Y : (room Ω pos).Ray} {g : HPerm Ω}
    (wide : s.Wide p) (lo : wall p (s.lo.pull g) = wall p s.lo)
    (hi : wall p (s.hi.pull g) = wall p s.hi)
    (x : X.Whole p) (y : Y.Whole p) (e : Ray.Near p (X.pull g) Y) :
    trayFollows s p g (s.see X) (s.see Y) := by
  intro i
  rw [tray_see_cut, tray_see_cut, tray_up_down, tray_up_down]
  have hpull_eq : ((X.cut (hintToReal i) ⊓ s.hi ⊔ s.lo).pull g) =
      ((X.pull g).cut (hintToReal i) ⊓ s.hi.pull g ⊔ s.lo.pull g) := rfl
  rw [hpull_eq]
  have heq : wall p ((X.pull g).cut (hintToReal i) ⊓ s.hi.pull g ⊔ s.lo.pull g) =
      wall p (Y.cut (hintToReal i) ⊓ s.hi ⊔ s.lo) := by
    rw [wall_sup, wall_inf, wall_sup, wall_inf]
    have hx_int : (X.pull g).Integral := fun w => x.integral (hpermApply g w)
    exact congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊓ ·) (Ray.Near.high e hx_int y.integral i) hi) lo
  have hgap : W1.Much p.val (((X.pull g).cut (hintToReal i) ⊓ s.hi.pull g ⊔ s.lo.pull g).gap
      (Y.cut (hintToReal i) ⊓ s.hi ⊔ s.lo)).val 1 := gap_wall.mpr heq
  intro ⟨k, hk⟩
  have h1 := much_mul_grow hgap wide
  have hpos : (0 : Hy ℝ) < s.share.val := s.share_pos
  apply h1
  refine ⟨k, ?_⟩
  rw [abs_one, abs_mul, show |s.share⁻¹.val| = s.share.val⁻¹ from abs_of_pos (inv_pos.mpr hpos)]
  rw [abs_of_pos hpos] at hk
  have hdiv := div_le_div_of_nonneg_right hk hpos.le
  rw [div_self hpos.ne', mul_div_assoc, div_eq_mul_inv] at hdiv
  exact hdiv

end ProjectorSec

/-! ## 4. `Slice` (`Lab/Slice.lean`) and `Room.Half` / `Tray.Packed` (`Lab/Project.lean`) -/

section SliceAndProject
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {p : G.R} {F : Bay E p} {R R' X X' Y Y' : E.Ray} {i j : Hy ℤ}

def width (R : E.Ray) (i j : Hy ℤ) : G.R :=
  (R.cut (hintToReal i)).dim - (R.cut (hintToReal j)).dim

structure Slice (F : Bay E p) (R R' : E.Ray) (i j : Hy ℤ) : Prop where
  wave : F.Wave R R'
  le : i ≤ j
  positive : 0 < width R i j
  wide : W1.Grow p.val (width R i j)⁻¹.val 1

namespace Slice
variable (s : Slice F R R' i j)

def sector (w : E.Ω) : Sector (E.V w) :=
  ⟨R.cut (hintToReal j) w, R.cut (hintToReal i) w, (R w).antitone (hintToReal_mono s.le)⟩

def tray : Tray E where
  box := s.sector
  legal_lo := (R.cut (hintToReal j)).legal
  legal_hi := (R.cut (hintToReal i)).legal
  pos := by
    have he : width R i j = ErXtrClean.ravg (fun w => (s.sector w).obj.dim) / E.mass := by
      unfold width Cut.dim Lab.mean
      rw [← sub_div, ← ravg_sub (E.cut_dim_approx (R.cut (hintToReal i))) (E.cut_dim_approx (R.cut (hintToReal j)))]
      exact congrArg (· / E.mass) (congrArg (ErXtrClean.ravg (I := E.Ω)) (funext fun w => (SectorOps.dim_obj (s.sector w)).symm))
    have hp := s.positive
    rw [he, div_pos_iff_of_pos_right E.mass_pos] at hp
    exact hp

theorem share : s.tray.share = width R i j := s.tray.share_eq
theorem thick : s.tray.Wide p := by unfold Tray.Wide; rw [s.share]; exact s.wide

def Exposes (_ : Slice F R R' i j) (a : E.Cut) : Prop :=
  ∀ k : Hy ℤ, Ports (wall p a) (R.high p k) (R'.high p (1 - k))

def link (a : E.Cut) (u : s.tray.lab.Cut) : Prop :=
  s.Exposes a ∧ wall p (s.tray.down a) = wall p u

theorem inf {a b : E.Cut} (x : s.Exposes a) (y : s.Exposes b) :
    wall p (s.tray.down (a ⊓ b)) = wall p (s.tray.down a ⊓ s.tray.down b) := by
  apply (tray_wide_up_eq s.thick).mp
  simp only [tray_up_inf, tray_up_down', wall_inf, wall_sup]
  change (wall p (a ⊓ b) ⊔ wall p s.tray.lo) ⊓ wall p s.tray.hi = _
  rw [wall_inf]
  have hlo : wall p s.tray.lo = R.high p j := rfl
  rw [hlo, Ports.inf_sup (s.wave.compl j) (x j) (y j)]
  rw [inf_inf_inf_comm _ (wall p s.tray.hi), inf_idem]

theorem sup {a b : E.Cut} (x : s.Exposes a) (y : s.Exposes b) :
    wall p (s.tray.down (a ⊔ b)) = wall p (s.tray.down a ⊔ s.tray.down b) := by
  apply (tray_wide_up_eq s.thick).mp
  simp only [tray_up_sup, tray_up_down, wall_inf, wall_sup]
  change (wall p (a ⊔ b) ⊓ wall p s.tray.hi) ⊔ wall p s.tray.lo = _
  rw [wall_sup]
  have hhi : wall p s.tray.hi = R.high p i := rfl
  rw [hhi, Ports.sup_inf (s.wave.compl i) (x i) (y i)]
  rw [sup_sup_sup_comm _ (wall p s.tray.lo), sup_idem]

theorem parse : Parse p p s.link where
  top := ⟨fun k => by simp [Ports, (s.wave.compl k).sup_eq_top], by simp⟩
  bot := ⟨fun _ => by simp [Ports], by simp⟩
  inf x y := ⟨fun k => Ports.inf (s.wave.compl k) (x.1 k) (y.1 k), by
    rw [s.inf x.1 y.1, wall_inf, wall_inf, x.2, y.2]⟩
  sup x y := ⟨fun k => Ports.sup (x.1 k) (y.1 k), by
    rw [s.sup x.1 y.1, wall_sup, wall_sup, x.2, y.2]⟩
  mono x y e := by
    rw [← x.2, ← y.2, ← tray_wide_up_wall s.thick]
    simp only [tray_up_down, wall_sup, wall_inf]
    exact sup_le_sup (inf_le_inf e le_rfl) le_rfl

def cable : Cable E p s.tray.lab p s.tray.share⁻¹.val where
  aligned := ⟨grow_self p.val, grow_self p.val⟩
  link := s.link
  top := s.parse.top
  bot := s.parse.bot
  go := s.parse.go
  budget := ⟨inv_nonneg.mpr s.tray.share_pos.le, s.thick⟩
  len {a u} x := by
    have hwd := wall_dim x.2
    have hle : (s.tray.down a).dim ≤ s.tray.share⁻¹ * a.dim := by
      have h1 := tray_dim_down s.tray a
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr s.tray.share_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ s.tray.share_pos.ne', one_mul] at hmul
    exact almostLE_trans (almostLE_of_almostEq (almostEq_symm hwd)) (almostLE_of_le hle)

theorem linked (x : F.Wave X X') : s.cable.Wire X (s.tray.see X) :=
  ⟨x.fst, tray_whole s.tray x.fst, fun t => ⟨fun k => x.split s.wave t k, rfl⟩⟩

theorem twin (x : F.Wave X X') : s.cable.Twin F X X' (s.tray.see X) (s.tray.see X') :=
  ⟨x, s.linked x, s.linked x.symm⟩

theorem energy (x : F.Wave X X') :
    W1.AlmostLE p.val (s.tray.see X).energy.val (s.tray.share⁻¹ * X.energy).val := by
  let idC : Curve G := ⟨fun t => t, fun _ _ e => e, fun _ e => e, fun _ _ hu => hu⟩
  have h := (s.twin x).energy (f := idC) (g := idC) rfl (fun _ e => e)
  have heq {D : Lab C} (Z : D.Ray) : Z.bend idC = Z := by
    apply Ray.ext; intro w; apply R12EngineLift.Flag.ext; intro t
    apply le_antisymm
    · exact (cut_flagRescore_le (X := Z w) (f := idC.run) (hf_mono := idC.mono)
        (hf_mod := fun hx => idC.mod hx) (hf_int := idC.internal)).mpr fun a ha => (Z w).antitone ha
    · exact le_cut_flagRescore (X := Z w) (f := idC.run) (hf_mono := idC.mono)
        (hf_mod := fun hx => idC.mod hx) (hf_int := idC.internal) le_rfl
  rw [heq (s.tray.see X), heq X] at h; exact h

theorem d2 (x : F.Wave X X') (y : F.Wave Y Y') :
    W1.AlmostLE p.val ((s.tray.see X).d2 (s.tray.see Y)).val (s.tray.share⁻¹ * X.d2 Y).val := by
  have z := s.twin (x.add y.symm)
  have he := almostEq_symm (((s.twin x).add (s.twin y).symm z (Ray.Near.refl (X + Y'))).symm.energy (ray_whole_mild z.fst.dst))
  have h1 : W1.AlmostLE p.val (s.tray.see (X + Y')).energy.val (s.tray.share⁻¹.val * (X + Y').energy.val) :=
    s.energy (x.add y.symm)
  have h2 := y.beam.d2 x.beam.fst
  have h3 := (s.twin y).out.beam.d2 (s.twin x).out.beam.fst
  have h4 : W1.AlmostEq p.val (s.tray.share⁻¹.val * (X + Y').energy.val) (s.tray.share⁻¹ * X.d2 Y).val :=
    almostEq_mul_left s.thick (almostEq_symm h2)
  exact almostLE_trans (almostLE_of_almostEq h3)
    (almostLE_trans (almostLE_of_almostEq he) (almostLE_trans h1 (almostLE_of_almostEq h4)))

theorem within (w : E.Ω) : ((s.tray.see R) w).Within (hintToReal i) (hintToReal j) := by
  refine ⟨fun {t} l => ?_, fun {t} l => ?_⟩
  · change SectorOps.down (s.tray.box w) ((R w).cut t) = ⊤
    apply SectorOps.up_injective (s.tray.box w)
    rw [SectorOps.up_down, sec_up_top]
    have hhi : (s.tray.box w).hi = (R w).cut (hintToReal i) := rfl
    rw [hhi, inf_eq_right.mpr ((R w).antitone l), ← hhi, sup_eq_left.mpr (s.tray.box w).le]
  · change SectorOps.down (s.tray.box w) ((R w).cut t) = ⊥
    apply SectorOps.up_injective (s.tray.box w)
    rw [sec_up_down', sec_up_bot]
    have hlo : (s.tray.box w).lo = (R w).cut (hintToReal j) := rfl
    rw [hlo, sup_eq_right.mpr ((R w).antitone l.le), ← hlo, inf_eq_left.mpr (s.tray.box w).le]

end Slice

section RoomHalf
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}

def fixedCut (pos : 0 < V.dim) (z : V.Sub) : (room Ω pos).Cut :=
  ⟨fun _ => z, legalFam_const_sub z⟩

/-- Half-density criterion on mixed cuts (`Lab/Project.lean`). -/
structure RoomHalf (a b : (room Ω pos).Cut) (ε : G.R) : Prop where
  low : 1 - ε ≤ a.dim + b.dim
  high (z : V.Sub) : let u := fixedCut (Ω := Ω) pos z; (a ⊓ u).dim + (b ⊓ u).dim ≤ u.dim + ε

theorem RoomHalf.stable {a b : (room Ω pos).Cut} {ε : G.R} (h : RoomHalf a b ε) :
    have : HFinite (Draw Ω) := finite_prod
    have : Nonempty (Draw Ω) := ⟨zip (zip (std true) (Classical.choice ‹Nonempty Ω›)) (Classical.choice ‹Nonempty Ω›)⟩
    Stable (deal a.val b.val) (ε * V.dim / 2) := by
  have : HFinite (Draw Ω) := finite_prod
  have : Nonempty (Draw Ω) := ⟨zip (zip (std true) (Classical.choice ‹Nonempty Ω›)) (Classical.choice ‹Nonempty Ω›)⟩
  apply stable_deal a.legal b.legal
  · have hl := h.low
    unfold Cut.dim Lab.mean at hl
    rw [room_mass pos, ← add_div, ← ravg_add ((room Ω pos).cut_dim_approx a) ((room Ω pos).cut_dim_approx b)] at hl
    have hmul := mul_le_mul_of_nonneg_right hl pos.le
    rw [div_mul_cancel₀ _ pos.ne', sub_mul, one_mul] at hmul
    have h2 := div_le_div_of_nonneg_right hmul (by norm_num : (0 : G.R) ≤ 2)
    rw [sub_div] at h2; exact h2
  · intro Z
    have hu := h.high Z
    dsimp only [Cut.dim, Lab.mean, fixedCut] at hu
    change ErXtrClean.ravg (fun w => (a w ⊓ Z).dim) / (room Ω pos).mass +
      ErXtrClean.ravg (fun w => (b w ⊓ Z).dim) / (room Ω pos).mass ≤
      ErXtrClean.ravg (fun _ : Ω => Z.dim) / (room Ω pos).mass + ε at hu
    have haZ : ∃ u, Approx (fun w => (a w ⊓ Z).dim) u := (room Ω pos).cut_dim_approx (a ⊓ fixedCut pos Z)
    have hbZ : ∃ u, Approx (fun w => (b w ⊓ Z).dim) u := (room Ω pos).cut_dim_approx (b ⊓ fixedCut pos Z)
    rw [room_mass pos, ravg_const, ← add_div, ← ravg_add haZ hbZ] at hu
    have hmul := mul_le_mul_of_nonneg_right hu pos.le
    rw [div_mul_cancel₀ _ pos.ne', add_mul, div_mul_cancel₀ _ pos.ne'] at hmul
    have h2 := div_le_div_of_nonneg_right hmul (by norm_num : (0 : G.R) ≤ 2)
    rw [add_div] at h2; exact h2

theorem RoomHalf.mono {a b : (room Ω pos).Cut} {ε δ : G.R} (h : RoomHalf a b ε) (e : ε ≤ δ) :
    RoomHalf a b δ :=
  ⟨by linarith only [h.low, e], fun z => (h.high z).trans (add_le_add le_rfl e)⟩

theorem half_compl {a b : (room Ω pos).Cut} (h : IsCompl (wall p a) (wall p b)) :
    ∃ ε : G.R, W1.Much p.val ε.val 1 ∧ RoomHalf a b ε := by
  have hx := (wall_eq_bot (E := room Ω pos)).mp (by rw [wall_inf]; exact h.inf_eq_bot)
  have hy := (wall_eq_top (E := room Ω pos)).mp (by rw [wall_sup]; exact h.sup_eq_top)
  change W1.Much p.val ((a ⊓ b).dim.val - 0) 1 at hx
  change W1.Much p.val ((a ⊔ b).dim.val - 1) 1 at hy
  rw [sub_zero] at hx
  refine ⟨(a ⊓ b).dim + (1 - (a ⊔ b).dim),
    much_add hx (much_of_abs_le hy (by rw [abs_sub_comm]; exact le_rfl)),
    ⟨?_, fun z => ?_⟩⟩
  · have hv := a.valuation b; have hnn := Cut.dim_nonneg (a ⊓ b); linarith only [hv, hnn]
  · dsimp only
    let u := fixedCut (Ω := Ω) pos z
    change (a ⊓ u).dim + (b ⊓ u).dim ≤ u.dim + ((a ⊓ b).dim + (1 - (a ⊔ b).dim))
    rw [← Cut.valuation (a ⊓ u) (b ⊓ u)]
    have hk := Cut.dim_mono (show (a ⊓ u) ⊓ (b ⊓ u) ≤ a ⊓ b from inf_le_inf inf_le_left inf_le_left)
    have hm := Cut.dim_mono (show (a ⊓ u) ⊔ (b ⊓ u) ≤ u from sup_le inf_le_right inf_le_right)
    have hu := Cut.unit (a ⊔ b)
    linarith only [hk, hm, hu]

/-- Ability to pad the sector with half-density cuts (`Lab/Project.lean`). -/
def trayPacked (s : Tray (room Ω pos)) (p : G.R) : Prop :=
  ∃ (a b : (room Ω pos).Cut) (ε : G.R), W1.Much p.val ε.val s.share.val ∧ a ≤ b ∧
    RoomHalf s.hi a ε ∧ RoomHalf s.lo b ε

theorem trayPacked_project {s : Tray (room Ω pos)} (h : trayPacked s p) (t : Tilt G)
    [htH : Testable (t.Hand Ω)] [htK : Testable (t.Key Ω)] [htD : Testable (t.Hand (Draw Ω))] [htM : Testable t.Mat]
    (big : W1.Much p.val t.B⁻¹.val s.share.val) :
    Nonempty (Projector p s t) := by
  obtain ⟨a, b, ε, hk, he, hx, hy⟩ := h
  let P : Ω → Sector V := fun w => ⟨a w, b w, he w⟩
  obtain ⟨c⟩ := DitherCodec.codec (t := t) (Ω := Ω) (S := s.box) (P := P)
    s.legal_hi s.legal_lo b.legal a.legal (ε * V.dim / 2) hx.stable hy.stable
  refine ⟨⟨_, c, ?_⟩⟩
  have hsh_eq : s.lab.mass = s.share * V.dim := by
    unfold Tray.share; rw [room_mass pos, div_mul_cancel₀ _ pos.ne']
  have hBpos : (0 : Hy ℝ) < t.B.val := t.B_pos
  have hMpos : (0 : Hy ℝ) < t.M.val := t.M_pos
  have hVpos : (0 : Hy ℝ) < V.dim.val := pos
  have hSpos : (0 : Hy ℝ) < s.share.val := s.share_pos
  have hBM_le : t.B.val / t.M.val ≤ t.B.val⁻¹ := by
    have hMge : t.B.val * t.B.val ≤ t.M.val := by
      have hMB : t.M.val = t.B.val + t.B.val * t.B.val := congrArg Subtype.val t.MB
      linarith only [hMB, hBpos]
    rw [div_le_iff₀ hMpos, inv_mul_eq_div, le_div_iff₀ hBpos]
    have hmul := mul_le_mul_of_nonneg_left hMge hBpos.le
    linarith only [hMge, hBpos]
  have hrew : (4 * (8 * t.B * V.dim + 10 * t.M * (ε * V.dim / 2))).val / (t.M * s.lab.mass).val ≤
      32 * (t.B⁻¹.val / s.share.val) + 20 * (ε.val / s.share.val) := by
    rw [hsh_eq]
    have heq : (4 * (8 * t.B.val * V.dim.val + 10 * t.M.val * (ε.val * V.dim.val / 2))) /
        (t.M.val * (s.share.val * V.dim.val)) =
        32 * ((t.B.val / t.M.val) / s.share.val) + 20 * (ε.val / s.share.val) := by
      field_simp [hBpos.ne', hMpos.ne', hVpos.ne', hSpos.ne']; ring
    change (4 * (8 * t.B.val * V.dim.val + 10 * t.M.val * (ε.val * V.dim.val / 2))) /
      (t.M.val * (s.share.val * V.dim.val)) ≤ _
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBM_le hSpos.le) (by norm_num)) le_rfl
  have hdiv_big : W1.Much p.val (t.B⁻¹.val / s.share.val) 1 := by
    intro ⟨k, h⟩; rw [abs_one, abs_div, abs_of_pos hSpos] at h
    apply big; refine ⟨k, ?_⟩; rw [abs_of_pos hSpos]
    have hmul := mul_le_mul_of_nonneg_right h hSpos.le
    rwa [one_mul, mul_assoc, div_mul_cancel₀ _ hSpos.ne'] at hmul
  have hdiv_eps : W1.Much p.val (ε.val / s.share.val) 1 := by
    intro ⟨k, h⟩; rw [abs_one, abs_div, abs_of_pos hSpos] at h
    apply hk; refine ⟨k, ?_⟩; rw [abs_of_pos hSpos]
    have hmul := mul_le_mul_of_nonneg_right h hSpos.le
    rwa [one_mul, mul_assoc, div_mul_cancel₀ _ hSpos.ne'] at hmul
  have htot : W1.Much p.val ((4 * (8 * t.B * V.dim + 10 * t.M * (ε * V.dim / 2))).val / (t.M * s.lab.mass).val) 1 := by
    have hnn_num : (0 : Hy ℝ) ≤ (4 * (8 * t.B * V.dim + 10 * t.M * (ε * V.dim / 2))).val := by
      have hε : (0 : Hy ℝ) ≤ ε.val := by
        have h1 := hx.low; have h2 := Cut.unit s.hi; have h3 := Cut.unit a
        change 1 - ε.val ≤ s.hi.dim.val + a.dim.val at h1
        have h4 := hx.high ⊥
        dsimp only [fixedCut] at h4
        change (s.hi ⊓ fixedCut pos ⊥).dim.val + (a ⊓ fixedCut pos ⊥).dim.val ≤ (fixedCut pos ⊥).dim.val + ε.val at h4
        have hbot : (fixedCut (Ω := Ω) pos ⊥).dim = 0 := by
          change ErXtrClean.ravg (fun _ : Ω => (⊥ : V.Sub).dim) / (room Ω pos).mass = 0
          rw [sub_bot_dim, ravg_const, zero_div]
        have hb1 : (s.hi ⊓ fixedCut pos ⊥).dim = 0 := by
          apply le_antisymm _ (Cut.dim_nonneg _); rw [← hbot]; exact Cut.dim_mono inf_le_right
        have hb2 : (a ⊓ fixedCut pos ⊥).dim = 0 := by
          apply le_antisymm _ (Cut.dim_nonneg _); rw [← hbot]; exact Cut.dim_mono inf_le_right
        rw [hbot, hb1, hb2] at h4; change 0 + 0 ≤ 0 + ε.val at h4; linarith only [h4]
      change 0 ≤ 4 * (8 * t.B.val * V.dim.val + 10 * t.M.val * (ε.val * V.dim.val / 2))
      positivity
    have hden_pos : (0 : Hy ℝ) < (t.M * s.lab.mass).val := mul_pos t.M_pos s.lab.mass_pos
    have hsum_m := much_add (much_mul_nat 32 hdiv_big) (much_mul_nat 20 hdiv_eps)
    refine much_of_abs_le hsum_m ?_
    rw [abs_of_nonneg (div_nonneg hnn_num hden_pos.le)]
    exact hrew.trans (le_abs_self _)
  have hden_pos : (0 : Hy ℝ) < (t.M * s.lab.mass).val := mul_pos t.M_pos s.lab.mass_pos
  intro ⟨k, h⟩; rw [abs_of_pos hden_pos] at h
  apply htot; refine ⟨k, ?_⟩
  rw [abs_one, abs_div, abs_of_pos hden_pos]
  have hdiv := div_le_div_of_nonneg_right h hden_pos.le
  rwa [div_self hden_pos.ne', mul_div_assoc] at hdiv

theorem Slice.packed {F : Bay (room Ω pos) p} {R R' : (room Ω pos).Ray} {i j : Hy ℤ}
    (s : Slice F R R' i j) : trayPacked s.tray p := by
  obtain ⟨ha, hk, hx⟩ := half_compl (s.wave.compl i)
  obtain ⟨hb, hl, hy⟩ := half_compl (s.wave.compl j)
  let a := R'.cut (hintToReal (1 - i))
  let b := R'.cut (hintToReal (1 - j))
  have hm_max : W1.Much p.val (max ha hb).val s.tray.share.val := by
    have h1 : W1.Much p.val (max ha hb).val 1 := by
      rcases le_total ha hb with h | h
      · rw [max_eq_right h]; exact hl
      · rw [max_eq_left h]; exact hk
    have hpos : (0 : Hy ℝ) < s.tray.share.val := s.tray.share_pos
    have h2 := much_mul_grow h1 s.thick
    intro ⟨k, h⟩; rw [abs_of_pos hpos] at h
    apply h2; refine ⟨k, ?_⟩
    rw [abs_one, abs_mul, show |s.tray.share⁻¹.val| = s.tray.share.val⁻¹ from abs_of_pos (inv_pos.mpr hpos)]
    have hdiv := div_le_div_of_nonneg_right h hpos.le
    rw [div_self hpos.ne', mul_div_assoc, div_eq_mul_inv] at hdiv
    exact hdiv
  refine ⟨a, b, max ha hb, hm_max, ?_, hx.mono (le_max_left _ _), hy.mono (le_max_right _ _)⟩
  intro w; exact (R' w).antitone (by
    rw [hintToReal_sub, hintToReal_one, hintToReal_sub, hintToReal_one]
    linarith [hintToReal_mono s.le])

theorem Slice.follows {F : Bay (room Ω pos) p} {R R' : (room Ω pos).Ray} {i j : Hy ℤ}
    (s : Slice F R R' i j) {g : HPerm Ω} (k : Ray.Near p (R.pull g) R)
    {X Y : (room Ω pos).Ray} (x : X.Whole p) (y : Y.Whole p) (e : Ray.Near p (X.pull g) Y) :
    trayFollows s.tray p g (s.tray.see X) (s.tray.see Y) := by
  have hpull_int : (R.pull g).Integral := fun w => s.wave.fst.integral (hpermApply g w)
  have heq := Ray.Near.high k hpull_int s.wave.fst.integral
  exact tray_wide_follows s.thick (heq j) (heq i) x y e

end RoomHalf

end SliceAndProject

end LabSliceAndProject

namespace LabCablesAndDp.Tray
open LabSliceAndProject

abbrev Follows {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    (s : Tray (room Ω pos)) (p : G.R) (g : HPerm Ω) (X Y : s.lab.Ray) : Prop :=
  trayFollows s p g X Y

abbrev Packed {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    (s : Tray (room Ω pos)) (p : G.R) : Prop :=
  trayPacked s p

theorem Packed.project {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
    {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj} {pos : 0 < V.dim}
    {p : G.R} {s : Tray (room Ω pos)} (h : s.Packed p) (t : Tilt G)
    [Testable (t.Hand Ω)] [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
    (big : W1.Much p.val t.B⁻¹.val s.share.val) :
    Nonempty (Projector p s t) :=
  trayPacked_project h t big

end LabCablesAndDp.Tray

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
