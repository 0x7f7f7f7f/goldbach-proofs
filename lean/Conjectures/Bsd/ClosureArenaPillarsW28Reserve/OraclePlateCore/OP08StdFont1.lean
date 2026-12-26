import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP03EngineBase1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP07EngineBase5

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP08StdFont1

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.F01StdFontCore`
- `Conjectures.Bsd.OraclePlateProof.F02StdFontOps`
- `Conjectures.Bsd.OraclePlateProof.F03StdFontLocalAndSupport`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.F01StdFontCore =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Clean standalone multi-stage `GermKit.G` realization of `std font` (`Engine.Alphabet`)
for `PlateBuild.build`. Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Core,Regions,Channels,Rewrite,Claim,Splice}.lean
- OAI/NumberTheory/EllipticRank/PlateBuild/Cast.lean
-/

noncomputable section F01StdFontCore

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

/-! ## 1. Concrete `font` Alphabet (`PlateBuild.Cast`) -/

/-- Targets are indexing types; single tag, coefficients integer vectors.
Sensors hold `(serial, handle)`. -/
def font : Alphabet where
  Tag := PUnit
  Target := Type
  Coef _ a := a → ℤ
  Sensor _ := ULift (ℕ × ℕ)

/-! ## 2. Generic `gSpace` on `GermKit.G α` (`α : Type 1`) -/

/-- Plot predicate for a family `f : P → GermKit.G α` over any `α : Type 1`. -/
def GPlot {α : Type 1} {I : Probe} (f : I → GermKit.G α) : Prop :=
  ∃ (j : Stage) (β : Sample → Type) (fv : ∀ k, β k → α),
    I.obj.token = GermKit.g j β ∧
    ∀ (i : I), ∃ (r : Reidx j) (iv : ∀ k, β (r k)),
      payload i = GermKit.pay r.stage iv ∧
      f i = GermKit.g r.stage (fun k => fv (r k) (iv k))

/-- Universal plot space for `GermKit.G α` (`α : Type 1`, inhabited). -/
def gSpace (α : Type 1) [Inhabited α] : Space.{2} where
  Carrier := ULift.{2, 1} (GermKit.G α)
  plot {I} f := GPlot (fun i => (f i).down)
  empty {I} h _ := by
    obtain ⟨j, β, hI⟩ := obj_single_tok I.obj
    exact ⟨j, β, fun _ _ => default, hI, fun i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J f ⟨j, β, fv, hI, hf⟩ r
    obtain ⟨j1, γ, hJ⟩ := obj_single_tok J.obj
    let m := j.joint j1
    let rI := Reidx.grow (Stage.le_joint_left j j1)
    let rJ := Reidx.grow (Stage.le_joint_right j j1)
    have hIm : I.obj.token = GermKit.g m (fun k => β (rI k)) := hI.trans (GermKit.g_reidx rI β).symm
    have hJm : J.obj.token = GermKit.g m (fun k => γ (rJ k)) := hJ.trans (GermKit.g_reidx rJ γ).symm
    have hJI : (Arr J.obj I.obj).token = GermKit.g m (fun k => γ (rJ k) → β (rI k)) := by
      rw [Arr, obj₂, Obj.token_ofToken, hJm, hIm]; rfl
    let pr := GermKit.exists_pay ((tok_payload r).trans hJI)
    let rr := pr.choose; let rv := pr.choose_spec.choose
    have hr_pay : payload r = GermKit.pay rr.stage rv := pr.choose_spec.choose_spec.symm
    refine ⟨rr.stage, fun k => γ (rJ (rr k)), fun k b => fv (rI (rr k)) (rv k b),
      hJm.trans (GermKit.g_reidx rr _).symm, fun a => ?_⟩
    let pa := GermKit.exists_pay ((tok_payload a).trans (hJm.trans (GermKit.g_reidx rr _).symm))
    let ra := pa.choose; let av := pa.choose_spec.choose
    have ha_pay : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
    refine ⟨ra, av, ha_pay, ?_⟩
    have hra := ieval_spec r a hJm hIm (rf := rr) hr_pay (rx := ra) ha_pay
    obtain ⟨rb, bv, hb_pay, hfb⟩ := hf (ieval r a)
    dsimp only at hfb ⊢; rw [hfb]
    let m2 := ra.stage.joint rb.stage
    let q1 := Reidx.grow (Stage.le_joint_left ra.stage rb.stage)
    let q2 := Reidx.grow (Stage.le_joint_right ra.stage rb.stage)
    have hreq : (fun k => rI (rr (ra (q1 k)))) =ᶠ[base m2] (fun k => rb (q2 k)) := by
      change ∀ᶠ w in full, rI (rr (ra (q1 (trim m2 w)))) = rb (q2 (trim m2 w))
      filter_upwards [q1.eqv, ra.eqv, rr.eqv, rI.eqv, q2.eqv, rb.eqv] with w e1 e2 e3 e4 e5 e6
      rw [show q1 (trim m2 w) = trim ra.stage w from e1,
          show ra (trim ra.stage w) = trim rr.stage w from e2,
          show rr (trim rr.stage w) = trim m w from e3,
          show rI (trim m w) = trim j w from e4,
          show q2 (trim m2 w) = trim rb.stage w from e5,
          show rb (trim rb.stage w) = trim j w from e6]
    have hdeq : GermKit.pay m2 (fun k => rv (ra (q1 k)) (av (q1 k))) =
        GermKit.pay m2 (fun k => bv (q2 k)) :=
      (GermKit.pay_reidx q1 _).trans ((hra.symm.trans hb_pay).trans (GermKit.pay_reidx q2 _).symm)
    calc GermKit.g rb.stage (fun k => fv (rb k) (bv k))
        = GermKit.g m2 (fun k => fv (rb (q2 k)) (bv (q2 k))) := (GermKit.g_reidx q2 _).symm
      _ = GermKit.g m2 (fun k => fv (rI (rr (ra (q1 k)))) (rv (ra (q1 k)) (av (q1 k)))) := by
          apply GermKit.geq.mpr
          filter_upwards [hreq, GermKit.geq.mp hdeq] with k hk hdk
          have hcast : ∀ {s1 s2 : Sample} {x1 : β s1} {x2 : β s2},
              s1 = s2 → (⟨β s1, x1⟩ : GermKit.D.{0}) = ⟨β s2, x2⟩ → fv s1 x1 = fv s2 x2 := by
            rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
          exact hcast hk.symm hdk.symm
      _ = GermKit.g ra.stage (fun k => fv (rI (rr (ra k))) (rv (ra k) (av k))) :=
          GermKit.g_reidx q1 (fun k => fv (rI (rr (ra k))) (rv (ra k) (av k)))
  patch := by
    rintro I p x y z ⟨j1, α1, f1, hI1, hx⟩ ⟨j2, α2, f2, hI2, hy⟩ hl hr
    let j := j1.joint j2
    let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
    let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
    have hI_j : I.obj.token = GermKit.g j (fun k => α1 (r1 k)) := hI1.trans (GermKit.g_reidx r1 α1).symm
    have hP_j : (IPred I.obj).token = GermKit.g j (fun k => α1 (r1 k) → Prop) := by
      change (Arr I.obj (fixed Prop)).token = _; rw [Arr, obj₂, Obj.token_ofToken, hI_j]; rfl
    let pp := GermKit.exists_pay ((tok_payload p).trans hP_j)
    let rp := pp.choose; let pv := pp.choose_spec.choose
    have hp_pay : payload p = GermKit.pay rp.stage pv := pp.choose_spec.choose_spec.symm
    have hα_eq : (fun k => α1 (r1 (rp k))) =ᶠ[base rp.stage] (fun k => α2 (r2 (rp k))) :=
      GermKit.geq.mp ((GermKit.g_reidx rp (fun k => α1 (r1 k))).trans
        ((GermKit.g_reidx r1 α1).trans
          ((hI1.symm.trans hI2).trans
            ((GermKit.g_reidx r2 α2).symm.trans
              (GermKit.g_reidx rp (fun k => α2 (r2 k))).symm))))
    let fv : ∀ k, α1 (r1 (rp k)) → α := fun k a =>
      if pv k a then f1 (r1 (rp k)) a
      else if h : α1 (r1 (rp k)) = α2 (r2 (rp k)) then f2 (r2 (rp k)) (cast h a)
      else default
    refine ⟨rp.stage, fun k => α1 (r1 (rp k)), fv, hI_j.trans (GermKit.g_reidx rp _).symm, fun i => ?_⟩
    let pi := GermKit.exists_pay ((tok_payload i).trans (hI_j.trans (GermKit.g_reidx rp _).symm))
    let ri := pi.choose; let iv := pi.choose_spec.choose
    have hpi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    refine ⟨ri, iv, hpi, ?_⟩
    have he_p := ieval_spec p i (hI_j.trans (GermKit.g_reidx rp _).symm)
      (fixed_token Prop rp.stage)
      (rf := ⟨rp.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
      hp_pay (rx := ri) hpi
    by_cases hpi_t : Truth (ieval p i)
    · dsimp only; rw [hl i hpi_t]
      rw [germ_eq_of_pay_fixed he_p, truth_iff_eventually] at hpi_t
      obtain ⟨rx, ix, hix, hfx⟩ := hx i
      dsimp only at hfx; rw [hfx]
      let m2 := ri.stage.joint rx.stage
      let q1 := Reidx.grow (Stage.le_joint_left ri.stage rx.stage)
      let q2 := Reidx.grow (Stage.le_joint_right ri.stage rx.stage)
      have hreq : (fun k => r1 (rp (ri (q1 k)))) =ᶠ[base m2] (fun k => rx (q2 k)) := by
        change ∀ᶠ w in full, r1 (rp (ri (q1 (trim m2 w)))) = rx (q2 (trim m2 w))
        filter_upwards [q1.eqv, ri.eqv, rp.eqv, r1.eqv, q2.eqv, rx.eqv] with w e1 e2 e3 e4 e5 e6
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2,
            show rp (trim rp.stage w) = trim j w from e3,
            show r1 (trim j w) = trim j1 w from e4,
            show q2 (trim m2 w) = trim rx.stage w from e5,
            show rx (trim rx.stage w) = trim j1 w from e6]
      have hdeq : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay m2 (fun k => ix (q2 k)) :=
        (GermKit.pay_reidx q1 _).trans ((hpi.symm.trans hix).trans (GermKit.pay_reidx q2 _).symm)
      have hpe : ∀ᶠ k in base m2, pv (ri (q1 k)) (iv (q1 k)) := by
        change ∀ᶠ w in full, pv (ri (trim ri.stage w)) (iv (trim ri.stage w)) at hpi_t
        change ∀ᶠ w in full, pv (ri (q1 (trim m2 w))) (iv (q1 (trim m2 w)))
        filter_upwards [hpi_t, q1.eqv] with w hw ew
        rw [show q1 (trim m2 w) = trim ri.stage w from ew]; exact hw
      calc GermKit.g rx.stage (fun k => f1 (rx k) (ix k))
          = GermKit.g m2 (fun k => f1 (rx (q2 k)) (ix (q2 k))) := (GermKit.g_reidx q2 _).symm
        _ = GermKit.g m2 (fun k => fv (ri (q1 k)) (iv (q1 k))) := by
            apply GermKit.geq.mpr
            filter_upwards [hreq, GermKit.geq.mp hdeq, hpe] with k hk hdk hpk
            dsimp only [fv]; rw [ite_eq_left hpk]
            have hcast : ∀ {s1 s2 : Sample} {x1 : α1 s1} {x2 : α1 s2},
                s1 = s2 → (⟨α1 s1, x1⟩ : GermKit.D.{0}) = ⟨α1 s2, x2⟩ → f1 s1 x1 = f1 s2 x2 := by
              rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
            exact hcast hk.symm hdk.symm
        _ = GermKit.g ri.stage (fun k => fv (ri k) (iv k)) :=
            GermKit.g_reidx q1 (fun k => fv (ri k) (iv k))
    · dsimp only; rw [hr i hpi_t]
      rw [germ_eq_of_pay_fixed he_p, not_truth_iff_eventually] at hpi_t
      obtain ⟨ry, iy, hiy, hfy⟩ := hy i
      dsimp only at hfy; rw [hfy]
      let m2 := ri.stage.joint ry.stage
      let q1 := Reidx.grow (Stage.le_joint_left ri.stage ry.stage)
      let q2 := Reidx.grow (Stage.le_joint_right ri.stage ry.stage)
      have hreq : (fun k => r2 (rp (ri (q1 k)))) =ᶠ[base m2] (fun k => ry (q2 k)) := by
        change ∀ᶠ w in full, r2 (rp (ri (q1 (trim m2 w)))) = ry (q2 (trim m2 w))
        filter_upwards [q1.eqv, ri.eqv, rp.eqv, r2.eqv, q2.eqv, ry.eqv] with w e1 e2 e3 e4 e5 e6
        rw [show q1 (trim m2 w) = trim ri.stage w from e1,
            show ri (trim ri.stage w) = trim rp.stage w from e2,
            show rp (trim rp.stage w) = trim j w from e3,
            show r2 (trim j w) = trim j2 w from e4,
            show q2 (trim m2 w) = trim ry.stage w from e5,
            show ry (trim ry.stage w) = trim j2 w from e6]
      have hdeq : GermKit.pay m2 (fun k => iv (q1 k)) = GermKit.pay m2 (fun k => iy (q2 k)) :=
        (GermKit.pay_reidx q1 _).trans ((hpi.symm.trans hiy).trans (GermKit.pay_reidx q2 _).symm)
      have hpe : ∀ᶠ k in base m2, ¬ pv (ri (q1 k)) (iv (q1 k)) := by
        change ∀ᶠ w in full, ¬ pv (ri (trim ri.stage w)) (iv (trim ri.stage w)) at hpi_t
        change ∀ᶠ w in full, ¬ pv (ri (q1 (trim m2 w))) (iv (q1 (trim m2 w)))
        filter_upwards [hpi_t, q1.eqv] with w hw ew
        rw [show q1 (trim m2 w) = trim ri.stage w from ew]; exact hw
      have hαe : ∀ᶠ k in base m2, α1 (r1 (rp (ri (q1 k)))) = α2 (r2 (rp (ri (q1 k)))) := by
        change ∀ᶠ w in full, α1 (r1 (rp (trim rp.stage w))) = α2 (r2 (rp (trim rp.stage w))) at hα_eq
        change ∀ᶠ w in full, α1 (r1 (rp (ri (q1 (trim m2 w))))) = α2 (r2 (rp (ri (q1 (trim m2 w)))))
        filter_upwards [hα_eq, q1.eqv, ri.eqv] with w hw ew1 ew2
        rw [show q1 (trim m2 w) = trim ri.stage w from ew1,
            show ri (trim ri.stage w) = trim rp.stage w from ew2]; exact hw
      calc GermKit.g ry.stage (fun k => f2 (ry k) (iy k))
          = GermKit.g m2 (fun k => f2 (ry (q2 k)) (iy (q2 k))) := (GermKit.g_reidx q2 _).symm
        _ = GermKit.g m2 (fun k => fv (ri (q1 k)) (iv (q1 k))) := by
            apply GermKit.geq.mpr
            filter_upwards [hreq, GermKit.geq.mp hdeq, hpe, hαe] with k hk hdk hpk hαk
            dsimp only [fv]; rw [ite_eq_right hpk, dite_eq_left hαk]
            have hcast : ∀ {s1 s2 : Sample} {x1 : α2 s1} {x2 : α2 s2},
                s1 = s2 → (⟨α2 s1, x1⟩ : GermKit.D.{0}) = ⟨α2 s2, x2⟩ → f2 s1 x1 = f2 s2 x2 := by
              rintro s1 s2 x1 x2 rfl hd; rw [GermKit.dyn_inj hd]
            exact hcast hk.symm (hdk.symm.trans
              ((GermKit.D.mk.injEq ..).mpr ⟨hαk, (cast_heq ..).symm⟩))
        _ = GermKit.g ri.stage (fun k => fv (ri k) (iv k)) :=
            GermKit.g_reidx q1 (fun k => fv (ri k) (iv k))

/-! ## 3. Core `std font` Types via `GermKit.G` -/

abbrev GOwner : Type 1 := GermKit.G font.Owner
abbrev GStore : Type 1 := GermKit.G font.Store
abbrev GSocket : Type 1 := GermKit.G font.Socket
abbrev GKey : Type 1 := GermKit.G font.Key
abbrev GRegion : Type 1 := GermKit.G (Set font.Store)
abbrev GClaim : Type 1 := GermKit.G font.Claim
abbrev GGuard : Type 1 := GermKit.G font.Guard
abbrev GBoard : Type 1 := GermKit.G font.Board
abbrev GOp : Type 1 := GermKit.G font.Op
abbrev GTarget : Type 1 := Obj.{0}

/-- Bijective encoding between `Obj.{0}` and `GTarget` (`PlateBuild.Cast.tgt/ix`). -/
def tgt (A : Obj.{0}) : GTarget := A
def ix (a : GTarget) : Obj.{0} := a

@[simp] theorem ix_tgt (A : Obj.{0}) : ix (tgt A) = A := rfl
@[simp] theorem tgt_ix (a : GTarget) : tgt (ix a) = a := rfl
theorem tgt_surj : Function.Surjective tgt := Function.surjective_id
theorem tgt_inj : Function.Injective tgt := Function.injective_id

/-- Sensor on any target: `(serial, handle)` (`font.Sensor _ = ULift (ℕ × ℕ)`). -/
structure GSensor (A : Obj.{0}) where
  serial : Hy ℕ
  handle : Hy ℕ

def issue (A : Obj.{0}) (n x : Hy ℕ) : GSensor A := ⟨n, x⟩
@[simp] theorem serial_issue (A n x) : (issue A n x).serial = n := rfl
@[simp] theorem handle_issue (A n x) : (issue A n x).handle = x := rfl

/-- Internal integer coefficient vector `A →ᵢ ℤˢ`. -/
abbrev GCoef (A : Obj.{0}) : Type 1 := ULift.{1, 0} (Arr A (fixed ℤ))

/-- Dependent hyper-expression on target `A : Obj.{0}`. -/
def GExpr (A : Obj.{0}) : Type 1 :=
  { e : GermKit.G (Σ a : Type, font.Expr a) // GermKit.G.map Sigma.fst e = A.token }

/-- Extract a sample-level representative of `x : GExpr A` at some stage `j`. -/
theorem GExpr.exists_rep {A : Obj.{0}} (x : GExpr A) :
    ∃ (j : Stage) (α : Sample → Type) (xv : ∀ k, font.Expr (α k)),
      A.token = GermKit.g j α ∧
      x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩) := by
  obtain ⟨j, ev, he⟩ := GermKit.g_surj _ x.1
  refine ⟨j, fun k => (ev k).1, fun k => (ev k).2, ?_, he.symm⟩
  calc A.token = GermKit.G.map Sigma.fst x.1 := x.2.symm
    _ = GermKit.G.map Sigma.fst (GermKit.g j ev) := by rw [← he]
    _ = GermKit.g j (fun k => (ev k).1) := rfl

/-- Build `GExpr A` from a sample-level family. -/
def GExpr.mkOf {A : Obj.{0}} {j : Stage} {α : Sample → Type}
    (hA : A.token = GermKit.g j α) (xv : ∀ k, font.Expr (α k)) : GExpr A :=
  ⟨GermKit.g j (fun k => ⟨α k, xv k⟩), hA.symm⟩

theorem GExpr.ext {A : Obj.{0}} {x y : GExpr A} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Helper: align two `GExpr A` representatives at a common stage with identical `α`. -/
theorem GExpr.pair_rep {A : Obj.{0}} (x y : GExpr A) :
    ∃ (j : Stage) (α : Sample → Type) (xv yv : ∀ k, font.Expr (α k)),
      A.token = GermKit.g j α ∧
      x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩) ∧
      y.1 = GermKit.g j (fun k => ⟨α k, yv k⟩) := by
  obtain ⟨j, ev1, ev2, h1, h2⟩ := GermKit.pair_surj x.1 y.1
  have hfst : (fun k => (ev1 k).1) =ᶠ[base j] (fun k => (ev2 k).1) :=
    GermKit.geq.mp (by
      have e1 : GermKit.g j (fun k => (ev1 k).1) = A.token := by
        rw [← x.2, ← h1]; rfl
      have e2 : GermKit.g j (fun k => (ev2 k).1) = A.token := by
        rw [← y.2, ← h2]; rfl
      exact e1.trans e2.symm)
  let yv : ∀ k, font.Expr (ev1 k).1 := fun k =>
    if he : (ev2 k).1 = (ev1 k).1 then cast (congrArg font.Expr he) (ev2 k).2 else 0
  refine ⟨j, fun k => (ev1 k).1, fun k => (ev1 k).2, yv, ?_, h1.symm, ?_⟩
  · rw [← x.2, ← h1]; rfl
  · rw [← h2]
    apply GermKit.geq.mpr
    refine hfst.mono fun k hk => ?_
    dsimp only [yv]; rw [dite_eq_left hk.symm]
    exact Sigma.ext hk.symm (cast_heq ..).symm

/-- Align three `GExpr A` representatives at a common stage with identical `α`. -/
theorem GExpr.triple_rep {A : Obj.{0}} (x y z : GExpr A) :
    ∃ (j : Stage) (α : Sample → Type) (xv yv zv : ∀ k, font.Expr (α k)),
      A.token = GermKit.g j α ∧
      x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩) ∧
      y.1 = GermKit.g j (fun k => ⟨α k, yv k⟩) ∧
      z.1 = GermKit.g j (fun k => ⟨α k, zv k⟩) := by
  obtain ⟨j1, α1, xv1, yv1, hA1, hx1, hy1⟩ := GExpr.pair_rep x y
  obtain ⟨j2, ez2, hz2⟩ := GermKit.g_surj _ z.1
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hAm : A.token = GermKit.g m (fun k => α1 (r1 k)) := hA1.trans (GermKit.g_reidx r1 α1).symm
  have hfst : (fun k => (ez2 (r2 k)).1) =ᶠ[base m] (fun k => α1 (r1 k)) :=
    GermKit.geq.mp (by
      have e2 : GermKit.g m (fun k => (ez2 (r2 k)).1) = A.token := by
        calc GermKit.g m (fun k => (ez2 (r2 k)).1)
            = GermKit.g j2 (fun k => (ez2 k).1) := GermKit.g_reidx r2 (fun k => (ez2 k).1)
          _ = GermKit.G.map Sigma.fst (GermKit.g j2 ez2) := rfl
          _ = GermKit.G.map Sigma.fst z.1 := by rw [hz2]
          _ = A.token := z.2
      exact e2.trans hAm)
  let zv : ∀ k, font.Expr (α1 (r1 k)) := fun k =>
    if he : (ez2 (r2 k)).1 = α1 (r1 k) then cast (congrArg font.Expr he) (ez2 (r2 k)).2 else 0
  refine ⟨m, fun k => α1 (r1 k), fun k => xv1 (r1 k), fun k => yv1 (r1 k), zv, hAm,
    hx1.trans (GermKit.g_reidx r1 _).symm,
    hy1.trans (GermKit.g_reidx r1 _).symm, ?_⟩
  rw [← hz2, ← GermKit.g_reidx r2 ez2]
  apply GermKit.geq.mpr
  refine hfst.mono fun k hk => ?_
  dsimp only [zv]; rw [dite_eq_left hk]
  exact Sigma.ext hk (cast_heq ..).symm

/-- `GExpr A` is an `AddCommGroup`. -/
def GExpr.zero {A : Obj.{0}} : GExpr A :=
  let s := obj_single_tok A
  GExpr.mkOf s.choose_spec.choose_spec (fun _ => 0)

def GExpr.add {A : Obj.{0}} (x y : GExpr A) : GExpr A :=
  let p := GExpr.pair_rep x y
  let j := p.choose
  let α := p.choose_spec.choose
  let xv := p.choose_spec.choose_spec.choose
  let yv := p.choose_spec.choose_spec.choose_spec.choose
  let hA := p.choose_spec.choose_spec.choose_spec.choose_spec.1
  GExpr.mkOf hA (fun k => xv k + yv k)

def GExpr.neg {A : Obj.{0}} (x : GExpr A) : GExpr A :=
  ⟨GermKit.G.map (fun p : Σ a : Type, font.Expr a => ⟨p.1, -p.2⟩) x.1, by
    have hmap : GermKit.G.map Sigma.fst
        (GermKit.G.map (fun p : Σ a : Type, font.Expr a => ⟨p.1, -p.2⟩) x.1) =
        GermKit.G.map Sigma.fst x.1 := by
      obtain ⟨j, ev, hx⟩ := GermKit.g_surj _ x.1
      rw [← hx]; rfl
    exact hmap.trans x.2⟩

theorem GExpr.add_spec {A : Obj.{0}} {j : Stage} {α : Sample → Type}
    {xv yv : ∀ k, font.Expr (α k)} {x y : GExpr A}
    (hx : x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩))
    (hy : y.1 = GermKit.g j (fun k => ⟨α k, yv k⟩)) :
    (GExpr.add x y).1 = GermKit.g j (fun k => ⟨α k, xv k + yv k⟩) := by
  dsimp only [GExpr.add, GExpr.mkOf]
  generalize_proofs p
  let j0 := p.choose
  let α0 := p.choose_spec.choose
  let xv0 := p.choose_spec.choose_spec.choose
  let yv0 := p.choose_spec.choose_spec.choose_spec.choose
  have h10 : x.1 = GermKit.g j0 (fun k => ⟨α0 k, xv0 k⟩) :=
    p.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have h20 : y.1 = GermKit.g j0 (fun k => ⟨α0 k, yv0 k⟩) :=
    p.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  let m := j0.joint j
  let r0 := Reidx.grow (Stage.le_joint_left j0 j)
  let r := Reidx.grow (Stage.le_joint_right j0 j)
  have he1 : (fun k => (⟨α0 (r0 k), xv0 (r0 k)⟩ : Σ a : Type, font.Expr a)) =ᶠ[base m]
      (fun k => ⟨α (r k), xv (r k)⟩) :=
    GermKit.geq.mp ((GermKit.g_reidx r0 _).trans (h10.symm.trans (hx.trans (GermKit.g_reidx r _).symm)))
  have he2 : (fun k => (⟨α0 (r0 k), yv0 (r0 k)⟩ : Σ a : Type, font.Expr a)) =ᶠ[base m]
      (fun k => ⟨α (r k), yv (r k)⟩) :=
    GermKit.geq.mp ((GermKit.g_reidx r0 _).trans (h20.symm.trans (hy.trans (GermKit.g_reidx r _).symm)))
  rw [← GermKit.g_reidx r0 (fun k => (⟨α0 k, xv0 k + yv0 k⟩ : Σ a : Type, font.Expr a)),
      ← GermKit.g_reidx r (fun k => (⟨α k, xv k + yv k⟩ : Σ a : Type, font.Expr a))]
  apply GermKit.geq.mpr
  refine (he1.and he2).mono fun k ⟨e1, e2⟩ => ?_
  have hfn : ∀ {a1 a2 : Type} {x1 y1 : font.Expr a1} {x2 y2 : font.Expr a2},
      (⟨a1, x1⟩ : Σ a : Type, font.Expr a) = ⟨a2, x2⟩ →
      (⟨a1, y1⟩ : Σ a : Type, font.Expr a) = ⟨a2, y2⟩ →
      (⟨a1, x1 + y1⟩ : Σ a : Type, font.Expr a) = ⟨a2, x2 + y2⟩ := by
    rintro a1 _ x1 y1 x2 y2 h1 h2
    obtain ⟨rfl, hx'⟩ := Sigma.mk.injEq .. |>.mp h1
    obtain ⟨_, hy'⟩ := Sigma.mk.injEq .. |>.mp h2
    rw [eq_of_heq hx', eq_of_heq hy']
  exact hfn e1 e2

theorem GExpr.zero_spec {A : Obj.{0}} {j : Stage} {α : Sample → Type}
    (hA : A.token = GermKit.g j α) :
    (GExpr.zero (A := A)).1 = GermKit.g j (fun k => ⟨α k, (0 : font.Expr (α k))⟩) := by
  dsimp only [GExpr.zero, GExpr.mkOf]
  generalize_proofs s
  let j0 := s.choose; let α0 := s.choose_spec.choose
  have h0 : A.token = GermKit.g j0 α0 := s.choose_spec.choose_spec
  let m := j0.joint j
  let r0 := Reidx.grow (Stage.le_joint_left j0 j)
  let r := Reidx.grow (Stage.le_joint_right j0 j)
  have he : (fun k => α0 (r0 k)) =ᶠ[base m] (fun k => α (r k)) :=
    GermKit.geq.mp ((GermKit.g_reidx r0 α0).trans (h0.symm.trans (hA.trans (GermKit.g_reidx r α).symm)))
  rw [← GermKit.g_reidx r0 _, ← GermKit.g_reidx r _]
  have hfn : ∀ {a1 a2 : Type}, a1 = a2 →
      (⟨a1, (0 : font.Expr a1)⟩ : Σ a : Type, font.Expr a) = ⟨a2, (0 : font.Expr a2)⟩ := by
    rintro a1 _ rfl; rfl
  exact GermKit.geq.mpr (he.mono fun k hk => hfn hk)

theorem GExpr.neg_spec {A : Obj.{0}} {j : Stage} {α : Sample → Type}
    {xv : ∀ k, font.Expr (α k)} {x : GExpr A}
    (hx : x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩)) :
    (GExpr.neg x).1 = GermKit.g j (fun k => ⟨α k, -xv k⟩) := by
  dsimp only [GExpr.neg]; rw [hx]; rfl

instance (A : Obj.{0}) : Zero (GExpr A) := ⟨GExpr.zero⟩
instance (A : Obj.{0}) : Add (GExpr A) := ⟨GExpr.add⟩
instance (A : Obj.{0}) : Neg (GExpr A) := ⟨GExpr.neg⟩
instance (A : Obj.{0}) : Sub (GExpr A) := ⟨fun x y => GExpr.add x (GExpr.neg y)⟩

instance (A : Obj.{0}) : AddCommGroup (GExpr A) :=
  let h0 : ∀ x : GExpr A, GExpr.add GExpr.zero x = x := fun x => by
    obtain ⟨j, α, xv, hA, hx⟩ := GExpr.exists_rep x
    exact GExpr.ext ((GExpr.add_spec (GExpr.zero_spec hA) hx).trans (by
      simp only [zero_add]; exact hx.symm))
  let hA_ : ∀ x y z : GExpr A, GExpr.add (GExpr.add x y) z = GExpr.add x (GExpr.add y z) := fun x y z => by
    obtain ⟨j, α, xv, yv, zv, _, hx, hy, hz⟩ := GExpr.triple_rep x y z
    exact GExpr.ext ((GExpr.add_spec (GExpr.add_spec hx hy) hz).trans (by
      have he : (fun k => (⟨α k, (xv k + yv k) + zv k⟩ : Σ a : Type, font.Expr a)) =
          (fun k => ⟨α k, xv k + (yv k + zv k)⟩) := funext fun k => by rw [add_assoc]
      exact (congrArg (GermKit.g j) he).trans (GExpr.add_spec hx (GExpr.add_spec hy hz)).symm))
  let hC : ∀ x y : GExpr A, GExpr.add x y = GExpr.add y x := fun x y => by
    obtain ⟨j, α, xv, yv, _, hx, hy⟩ := GExpr.pair_rep x y
    exact GExpr.ext ((GExpr.add_spec hx hy).trans (by
      have he : (fun k => (⟨α k, xv k + yv k⟩ : Σ a : Type, font.Expr a)) =
          (fun k => ⟨α k, yv k + xv k⟩) := funext fun k => by rw [add_comm]
      exact (congrArg (GermKit.g j) he).trans (GExpr.add_spec hy hx).symm))
  let hZ : ∀ x : GExpr A, GExpr.add x GExpr.zero = x := fun x => by
    obtain ⟨j, α, xv, hA, hx⟩ := GExpr.exists_rep x
    exact GExpr.ext ((GExpr.add_spec hx (GExpr.zero_spec hA)).trans (by
      simp only [add_zero]; exact hx.symm))
  let hN : ∀ x : GExpr A, GExpr.add (GExpr.neg x) x = GExpr.zero := fun x => by
    obtain ⟨j, α, xv, hA, hx⟩ := GExpr.exists_rep x
    exact GExpr.ext ((GExpr.add_spec (GExpr.neg_spec hx) hx).trans (by
      simp only [neg_add_cancel]; exact (GExpr.zero_spec hA).symm))
  { zero := GExpr.zero, add := GExpr.add, neg := GExpr.neg, sub := fun x y => GExpr.add x (GExpr.neg y),
    zero_add := h0, add_assoc := hA_, add_comm := hC, neg_add_cancel := hN, add_zero := hZ,
    sub_eq_add_neg := fun _ _ => rfl, nsmul := nsmulRec, zsmul := zsmulRec }

/-! ## 4. `GOp` Ring/Group, `GGuard`/`GBoard`/`GRegion` Lattice & Actions -/

private theorem first_le (j : Stage) : Stage.first ≤ j :=
  ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
    Eventually.of_forall fun w => by
      change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
        Sample.mk (Plane.trim Plane.Stage.first w.head) 0
      rw [Plane.trim_trim (Nat.zero_le _)]⟩

theorem gc_eq_g {α : Type 1} (c : α) (j : Stage) :
    GermKit.gc α c = GermKit.g j (fun _ => c) :=
  (GermKit.g_reidx (Reidx.grow (first_le j)) (fun _ => c)).symm

instance : Zero GOp := ⟨GermKit.gc font.Op 0⟩
instance : Add GOp := ⟨GermKit.G.map₂ (· + ·)⟩
instance : Neg GOp := ⟨GermKit.G.map (- ·)⟩
instance : Sub GOp := ⟨GermKit.G.map₂ (· - ·)⟩

instance : AddCommGroup GOp :=
  let h0 : ∀ u : GOp, GermKit.G.map₂ (· + ·) (GermKit.gc font.Op 0) u = u := fun u => by
    obtain ⟨j, uv, rfl⟩ := GermKit.g_surj _ u
    rw [gc_eq_g (0 : font.Op) j, GermKit.G.map₂_g]
    exact GermKit.geq.mpr (Eventually.of_forall fun _ => zero_add _)
  let hA_ : ∀ u v w : GOp, GermKit.G.map₂ (· + ·) (GermKit.G.map₂ (· + ·) u v) w =
      GermKit.G.map₂ (· + ·) u (GermKit.G.map₂ (· + ·) v w) := fun u v w => by
    obtain ⟨j1, uv, vv, hu, hv⟩ := GermKit.pair_surj u v
    obtain ⟨j2, wv, hw⟩ := GermKit.g_surj _ w
    let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
    let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
    rw [← hu, ← hv, ← hw, ← GermKit.g_reidx r1 uv, ← GermKit.g_reidx r1 vv, ← GermKit.g_reidx r2 wv]
    change GermKit.g (j1.joint j2) (fun k => (uv (r1 k) + vv (r1 k)) + wv (r2 k)) =
      GermKit.g (j1.joint j2) (fun k => uv (r1 k) + (vv (r1 k) + wv (r2 k)))
    exact GermKit.geq.mpr (Eventually.of_forall fun _ => add_assoc _ _ _)
  let hC : ∀ u v : GOp, GermKit.G.map₂ (· + ·) u v = GermKit.G.map₂ (· + ·) v u := fun u v => by
    obtain ⟨j, uv, vv, rfl, rfl⟩ := GermKit.pair_surj u v
    rw [GermKit.G.map₂_g, GermKit.G.map₂_g]
    exact GermKit.geq.mpr (Eventually.of_forall fun _ => add_comm _ _)
  let hZ : ∀ u : GOp, GermKit.G.map₂ (· + ·) u (GermKit.gc font.Op 0) = u := fun u => by
    obtain ⟨j, uv, rfl⟩ := GermKit.g_surj _ u
    rw [gc_eq_g (0 : font.Op) j, GermKit.G.map₂_g]
    exact GermKit.geq.mpr (Eventually.of_forall fun _ => add_zero _)
  let hN : ∀ u : GOp, GermKit.G.map₂ (· + ·) (GermKit.G.map (- ·) u) u = GermKit.gc font.Op 0 := fun u => by
    obtain ⟨j, uv, rfl⟩ := GermKit.g_surj _ u
    rw [gc_eq_g (0 : font.Op) j, GermKit.G.map_g, GermKit.G.map₂_g]
    exact GermKit.geq.mpr (Eventually.of_forall fun _ => neg_add_cancel _)
  let hS : ∀ u v : GOp, GermKit.G.map₂ (· - ·) u v = GermKit.G.map₂ (· + ·) u (GermKit.G.map (- ·) v) := fun u v => by
    obtain ⟨j, uv, vv, rfl, rfl⟩ := GermKit.pair_surj u v
    rw [GermKit.G.map_g, GermKit.G.map₂_g, GermKit.G.map₂_g]
    exact GermKit.geq.mpr (Eventually.of_forall fun _ => sub_eq_add_neg _ _)
  { zero := GermKit.gc font.Op 0, add := GermKit.G.map₂ (· + ·), neg := GermKit.G.map (- ·),
    sub := GermKit.G.map₂ (· - ·), zero_add := h0, add_assoc := hA_, add_comm := hC, neg_add_cancel := hN, add_zero := hZ, sub_eq_add_neg := hS, nsmul := nsmulRec, zsmul := zsmulRec }

instance : One GOp := ⟨GermKit.gc font.Op (fun _ => AddMonoidHom.id _)⟩
instance : Mul GOp := ⟨GermKit.G.map₂ fun u v a => (u a).comp (v a)⟩

/-- `G.map₂` predicate helper (ultrafilter lift of `∀ᶠ`). -/
def GPred₂ {α β : Type 1} (p : α → β → Prop) (x : GermKit.G α) (y : GermKit.G β) : Prop :=
  GermKit.G.map₂ p x y = GermKit.gc Prop True

theorem gPred₂_g {α β : Type 1} (p : α → β → Prop) (j : Stage) (xv : Sample → α) (yv : Sample → β) :
    GPred₂ p (GermKit.g j xv) (GermKit.g j yv) ↔ ∀ᶠ k in base j, p (xv k) (yv k) := by
  unfold GPred₂
  rw [GermKit.G.map₂_g, show GermKit.gc Prop True = GermKit.g j (fun _ => True) from
    (GermKit.g_reidx (Reidx.grow (first_le j)) (fun _ => True)).symm, GermKit.geq]
  exact ⟨fun h => h.mono fun _ hk => Eq.mp hk.symm trivial,
         fun h => h.mono fun _ hk => propext ⟨fun _ => trivial, fun _ => hk⟩⟩

instance : Membership GClaim GGuard := ⟨GPred₂ fun g c => c ∈ g⟩
instance : Membership GOwner GBoard := ⟨GPred₂ fun d o => o ∈ d⟩
instance : Membership GStore GRegion := ⟨GPred₂ fun U x => x ∈ U⟩
instance : HasSubset GRegion := ⟨GPred₂ (· ⊆ ·)⟩
instance : Compl GRegion := ⟨GermKit.G.map (·ᶜ)⟩
instance : Singleton GClaim GGuard := ⟨GermKit.G.map ({·})⟩
instance : Singleton GOwner GBoard := ⟨GermKit.G.map ({·})⟩

instance : SemilatticeSup GGuard where
  le := GPred₂ (· ⊆ ·)
  le_refl g := by obtain ⟨j, gv, rfl⟩ := GermKit.g_surj _ g; exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.Subset.refl _)
  le_trans g h k h1 h2 := by
    obtain ⟨j1, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
    obtain ⟨j2, kv, rfl⟩ := GermKit.g_surj _ k
    let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
    rw [← GermKit.g_reidx r1 gv] at h1 ⊢
    rw [← GermKit.g_reidx r1 hv] at h1 h2
    rw [← GermKit.g_reidx r2 kv] at h2 ⊢
    exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h1 |>.and ((gPred₂_g ..).mp h2)).mono fun _ ⟨a, b⟩ => a.trans b)
  le_antisymm g h h1 h2 := by
    obtain ⟨j, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
    exact GermKit.geq.mpr (((gPred₂_g ..).mp h1 |>.and ((gPred₂_g ..).mp h2)).mono fun _ ⟨a, b⟩ => Finset.Subset.antisymm a b)
  sup := GermKit.G.map₂ (· ∪ ·)
  le_sup_left g h := by
    obtain ⟨j, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
    exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.subset_union_left)
  le_sup_right g h := by
    obtain ⟨j, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
    exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.subset_union_right)
  sup_le g h k h1 h2 := by
    obtain ⟨j1, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
    obtain ⟨j2, kv, rfl⟩ := GermKit.g_surj _ k
    let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
    rw [← GermKit.g_reidx r1 gv] at h1 ⊢
    rw [← GermKit.g_reidx r1 hv] at h2 ⊢
    rw [← GermKit.g_reidx r2 kv] at h1 h2 ⊢
    exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h1 |>.and ((gPred₂_g ..).mp h2)).mono fun _ ⟨a, b⟩ => Finset.union_subset a b)

instance : OrderBot GGuard where
  bot := GermKit.gc font.Guard ∅
  bot_le g := by
    obtain ⟨j, gv, rfl⟩ := GermKit.g_surj _ g
    rw [gc_eq_g (∅ : font.Guard) j]
    exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.empty_subset _)

/-- Operations on `GGuard`, `GExpr`, `GSocket`. -/
def opPost (f : GSocket) (d : Hy ℝ) : GOp :=
  GermKit.G.map₂ (fun fv dv => Alphabet.post fv dv) f (germEquiv ℝ d)

def opPeek (f : GSocket) : GOp :=
  GermKit.G.map (fun fv => Alphabet.peek fv) f

def opCut (U : GRegion) : GOp :=
  GermKit.G.map (fun Uv => Alphabet.cut Uv) U

def plug (f : GSocket) : GOp := opPost f 0

def opLoad (u : GOp) (g : GGuard) : GGuard :=
  GermKit.G.map₂ Alphabet.Op.load u g

def guardShift (g : GGuard) (d : Hy ℝ) : GGuard :=
  GermKit.G.map₂ (fun gv dv => Alphabet.Guard.shift dv gv) g (germEquiv ℝ d)

def guardMove (g : GGuard) (f : GSocket) (d : Hy ℝ) : GGuard :=
  guardShift (opLoad (opPost f d) g) d

def opAct {A : Obj.{0}} (u : GOp) (x : GExpr A) : GExpr A :=
  ⟨GermKit.G.map₂ (fun uv p => ⟨p.1, uv p.1 p.2⟩) u x.1, by
    obtain ⟨j, uv, ev, hu, hx⟩ := GermKit.pair_surj u x.1
    rw [← hu, ← hx]; exact x.2.symm ▸ by rw [← hx]; rfl⟩

/-- `GSocket` operations. -/
def sockRange (f : GSocket) : GRegion :=
  GermKit.G.map (fun fv : font.Socket => Set.range fv) f

def sockComp (f g : GSocket) : GSocket :=
  GermKit.G.map₂ (fun fv gv : font.Socket => gv.trans fv) f g

def sockId : GSocket :=
  GermKit.gc font.Socket (Function.Embedding.refl _)

def sockApart (f g : GSocket) : Prop :=
  GPred₂ (fun fv gv : font.Socket => Set.range fv ⊆ (Set.range gv)ᶜ) f g

/-- Canonical disjoint sockets `L`, `R` (`Engine.Channels`). -/
def sockL : GSocket := GermKit.gc font.Socket (font.channel Bool false)
def sockR : GSocket := GermKit.gc font.Socket (font.channel Bool true)

theorem sockLR : sockApart sockL sockR := by
  unfold sockApart sockL sockR
  rw [gc_eq_g _ Stage.first, gc_eq_g _ Stage.first, gPred₂_g]
  refine Eventually.of_forall fun _ x ⟨y, hy⟩ ⟨z, hz⟩ => ?_
  have := @Alphabet.channel_joint font Bool _ (false, y) (true, z) (hy.trans hz.symm)
  simp at this

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F01StdFontCore
-- ===== end Conjectures.Bsd.OraclePlateProof.F01StdFontCore =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F02StdFontOps =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Algebraic laws, locality (`On`), `see`/`Claim` API, `Socket`/`Channel` gluing,
`support`/`Budget`/`Key` helpers for `std font` (`F01StdFontCore`).
Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Core,Regions,Channels,Rewrite,Claim,Localize,Support}.lean
-/

noncomputable section F02StdFontOps

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

/-! ## 1. `triple_surj` & `GPred` Helpers -/

theorem triple_surj {α β γ : Type 1} (a : GermKit.G α) (b : GermKit.G β) (c : GermKit.G γ) :
    ∃ j av bv cv, GermKit.g j av = a ∧ GermKit.g j bv = b ∧ GermKit.g j cv = c := by
  obtain ⟨j1, av1, bv1, rfl, rfl⟩ := GermKit.pair_surj a b
  obtain ⟨j2, cv2, rfl⟩ := GermKit.g_surj _ c
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  exact ⟨j1.joint j2, fun k => av1 (r1 k), fun k => bv1 (r1 k), fun k => cv2 (r2 k),
    GermKit.g_reidx r1 av1, GermKit.g_reidx r1 bv1, GermKit.g_reidx r2 cv2⟩

theorem quad_surj {α β γ δ : Type 1}
    (a : GermKit.G α) (b : GermKit.G β) (c : GermKit.G γ) (d : GermKit.G δ) :
    ∃ j av bv cv dv,
      GermKit.g j av = a ∧ GermKit.g j bv = b ∧ GermKit.g j cv = c ∧ GermKit.g j dv = d := by
  obtain ⟨j1, av1, bv1, cv1, rfl, rfl, rfl⟩ := triple_surj a b c
  obtain ⟨j2, dv2, rfl⟩ := GermKit.g_surj _ d
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  exact ⟨j1.joint j2, fun k => av1 (r1 k), fun k => bv1 (r1 k), fun k => cv1 (r1 k), fun k => dv2 (r2 k),
    GermKit.g_reidx r1 av1, GermKit.g_reidx r1 bv1, GermKit.g_reidx r1 cv1, GermKit.g_reidx r2 dv2⟩

theorem hy_to_g {α : Type} (x : Hy α) : ∃ j xv, germEquiv α x = GermKit.g j xv :=
  let ⟨j, xv, h⟩ := GermKit.g_surj α (germEquiv α x); ⟨j, xv, h.symm⟩

theorem germ_eq_of_eq {α : Type} {j : Stage} {x y : Sample → α} :
    GermKit.g j x = GermKit.g j y ↔ x =ᶠ[base j] y := GermKit.geq

/-- Align two `Hy ℝ` at a common stage. -/
theorem hyR_pair (d e : Hy ℝ) :
    ∃ j dv ev, germEquiv ℝ d = GermKit.g j dv ∧ germEquiv ℝ e = GermKit.g j ev :=
  let ⟨j, dv, ev, h1, h2⟩ := GermKit.pair_surj (germEquiv ℝ d) (germEquiv ℝ e)
  ⟨j, dv, ev, h1.symm, h2.symm⟩

/-- `sockApp` helper with explicit `font.Socket` type. -/
abbrev sockApp (f : GSocket) (x : GStore) : GStore :=
  GermKit.G.map₂ (fun (fv : font.Socket) (xv : font.Store) => fv xv) f x

/-- `opClaim` helper with explicit types. -/
abbrev opClaim (u : GOp) (c : GClaim) : GClaim :=
  GermKit.G.map₂ (fun (uv : font.Op) (cv : font.Claim) => Alphabet.Op.claim uv cv) u c

/-- `claimShift` helper with explicit types. -/
abbrev claimShift (d : Hy ℝ) (c : GClaim) : GClaim :=
  GermKit.G.map₂ (fun (dv : ℝ) (cv : font.Claim) => Alphabet.Claim.shift dv cv) (germEquiv ℝ d) c

/-! ## 2. `GGuard` Membership & `GSocket`/`GRegion` Lattice -/

theorem mem_sup_guard {c : GClaim} {g h : GGuard} : c ∈ g ⊔ h ↔ c ∈ g ∨ c ∈ h := by
  obtain ⟨j, cv, gv, hv, rfl, rfl, rfl⟩ := triple_surj c g h
  change GPred₂ (fun g' c' => c' ∈ g') (GermKit.g j (fun k => gv k ∪ hv k)) (GermKit.g j cv) ↔ _
  rw [gPred₂_g]
  change (∀ᶠ k in base j, cv k ∈ gv k ∪ hv k) ↔
    GPred₂ (fun g' c' => c' ∈ g') (GermKit.g j gv) (GermKit.g j cv) ∨
    GPred₂ (fun g' c' => c' ∈ g') (GermKit.g j hv) (GermKit.g j cv)
  rw [gPred₂_g, gPred₂_g]
  simp_rw [Finset.mem_union]
  exact Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim j))

theorem notMem_bot_guard {c : GClaim} : c ∉ (⊥ : GGuard) := by
  obtain ⟨j, cv, rfl⟩ := GermKit.g_surj _ c
  change ¬ GPred₂ (fun g' c' => c' ∈ g') (GermKit.gc font.Guard ∅) (GermKit.g j cv)
  rw [gc_eq_g (∅ : font.Guard) j, gPred₂_g]
  intro h; obtain ⟨_, hk⟩ := h.exists; exact Finset.notMem_empty _ hk

theorem mem_only_iff {c b : GClaim} : c ∈ ({b} : GGuard) ↔ c = b := by
  obtain ⟨j, cv, bv, rfl, rfl⟩ := GermKit.pair_surj c b
  change GPred₂ (fun g' c' => c' ∈ g') (GermKit.g j fun k => ({bv k} : font.Guard)) (GermKit.g j cv) ↔ _
  rw [gPred₂_g, GermKit.geq]
  exact eventually_congr (Eventually.of_forall fun _ => Finset.mem_singleton)

theorem only_le_iff {c : GClaim} {g : GGuard} : ({c} : GGuard) ≤ g ↔ c ∈ g := by
  obtain ⟨j, cv, gv, rfl, rfl⟩ := GermKit.pair_surj c g
  change GPred₂ (· ⊆ ·) (GermKit.g j fun k => ({cv k} : font.Guard)) (GermKit.g j gv) ↔
    GPred₂ (fun g' c' => c' ∈ g') (GermKit.g j gv) (GermKit.g j cv)
  rw [gPred₂_g, gPred₂_g]
  exact eventually_congr (Eventually.of_forall fun _ => Finset.singleton_subset_iff)

theorem guard_ext {g h : GGuard} (e : ∀ c : GClaim, c ∈ g ↔ c ∈ h) : g = h := by
  apply le_antisymm
  · obtain ⟨j, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
    apply (gPred₂_g ..).mpr
    by_contra hn
    have hex : ∀ᶠ k in base j, ∃ c, c ∈ gv k ∧ c ∉ hv k := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim j))).mp
        (Eventually.of_forall fun k => Classical.em (gv k ⊆ hv k))
      refine (hor.resolve_left hn).mono fun k hk => ?_
      exact Finset.not_subset.mp hk
    let cv : Sample → font.Claim := fun k =>
      if hk : ∃ c, c ∈ gv k ∧ c ∉ hv k then hk.choose else ⟨PUnit, ⟨(0, 0)⟩, 0, 0⟩
    have hc1 : GermKit.g j cv ∈ GermKit.g j gv :=
      (gPred₂_g ..).mpr (hex.mono fun k hk => by dsimp only [cv]; rw [dite_eq_left hk]; exact hk.choose_spec.1)
    have hc2 : GermKit.g j cv ∈ GermKit.g j hv := (e _).mp hc1
    have hc2' : ∀ᶠ k in base j, cv k ∈ hv k := (gPred₂_g ..).mp hc2
    obtain ⟨k, hk1, hk2⟩ := (hex.and hc2').exists
    dsimp only [cv] at hk2; rw [dite_eq_left hk1] at hk2
    exact hk1.choose_spec.2 hk2
  · obtain ⟨j, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
    apply (gPred₂_g ..).mpr
    by_contra hn
    have hex : ∀ᶠ k in base j, ∃ c, c ∈ hv k ∧ c ∉ gv k := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim j))).mp
        (Eventually.of_forall fun k => Classical.em (hv k ⊆ gv k))
      refine (hor.resolve_left hn).mono fun k hk => ?_
      exact Finset.not_subset.mp hk
    let cv : Sample → font.Claim := fun k =>
      if hk : ∃ c, c ∈ hv k ∧ c ∉ gv k then hk.choose else ⟨PUnit, ⟨(0, 0)⟩, 0, 0⟩
    have hc1 : GermKit.g j cv ∈ GermKit.g j hv :=
      (gPred₂_g ..).mpr (hex.mono fun k hk => by dsimp only [cv]; rw [dite_eq_left hk]; exact hk.choose_spec.1)
    have hc2 : GermKit.g j cv ∈ GermKit.g j gv := (e _).mpr hc1
    have hc2' : ∀ᶠ k in base j, cv k ∈ gv k := (gPred₂_g ..).mp hc2
    obtain ⟨k, hk1, hk2⟩ := (hex.and hc2').exists
    dsimp only [cv] at hk2; rw [dite_eq_left hk1] at hk2
    exact hk1.choose_spec.2 hk2

theorem guard_bot_le {g : GGuard} : g ≤ ⊥ ↔ g = ⊥ :=
  ⟨fun h => le_antisymm h bot_le, fun h => h.le⟩

theorem mem_load {u : GOp} {g : GGuard} {c : GClaim} :
    c ∈ opLoad u g ↔ ∃ b ∈ g, GermKit.G.map₂ Alphabet.Op.claim u b = c := by
  obtain ⟨j, uv, gv, cv, rfl, rfl, rfl⟩ := triple_surj u g c
  change GPred₂ (fun g' c' => c' ∈ g') (GermKit.g j fun k => Alphabet.Op.load (uv k) (gv k)) (GermKit.g j cv) ↔ _
  rw [gPred₂_g]
  constructor
  · intro h
    have hex : ∀ᶠ k in base j, ∃ b ∈ gv k, Alphabet.Op.claim (uv k) b = cv k :=
      h.mono fun k hk => Finset.mem_image.mp hk
    let bv : Sample → font.Claim := fun k =>
      if hk : ∃ b ∈ gv k, Alphabet.Op.claim (uv k) b = cv k then hk.choose else ⟨PUnit, ⟨(0, 0)⟩, 0, 0⟩
    refine ⟨GermKit.g j bv, ?_, ?_⟩
    · exact (gPred₂_g ..).mpr (hex.mono fun k hk => by
        dsimp only [bv]; rw [dite_eq_left hk]; exact hk.choose_spec.1)
    · rw [GermKit.G.map₂_g]
      exact GermKit.geq.mpr (hex.mono fun k hk => by
        dsimp only [bv]; rw [dite_eq_left hk]; exact hk.choose_spec.2)
  · rintro ⟨b, hb, hcb⟩
    obtain ⟨j2, bv, rfl⟩ := GermKit.g_surj _ b
    let m := j.joint j2
    let r1 := Reidx.grow (Stage.le_joint_left j j2)
    let r2 := Reidx.grow (Stage.le_joint_right j j2)
    have hgm : GermKit.g j gv = GermKit.g m (fun k => gv (r1 k)) := (GermKit.g_reidx r1 gv).symm
    have hbm : GermKit.g j2 bv = GermKit.g m (fun k => bv (r2 k)) := (GermKit.g_reidx r2 bv).symm
    have hum : GermKit.g j uv = GermKit.g m (fun k => uv (r1 k)) := (GermKit.g_reidx r1 uv).symm
    have hcm : GermKit.g j cv = GermKit.g m (fun k => cv (r1 k)) := (GermKit.g_reidx r1 cv).symm
    rw [hgm, hbm] at hb
    rw [hum, hbm, hcm, GermKit.G.map₂_g] at hcb
    have hbe := (gPred₂_g ..).mp hb
    have hce := GermKit.geq.mp hcb
    have hres : ∀ᶠ k in base m, cv (r1 k) ∈ Alphabet.Op.load (uv (r1 k)) (gv (r1 k)) :=
      (hbe.and hce).mono fun k ⟨h1, h2⟩ => Finset.mem_image.mpr ⟨bv (r2 k), h1, h2⟩
    change ∀ᶠ w in full, cv (r1 (trim m w)) ∈ Alphabet.Op.load (uv (r1 (trim m w))) (gv (r1 (trim m w))) at hres
    change ∀ᶠ w in full, cv (trim j w) ∈ Alphabet.Op.load (uv (trim j w)) (gv (trim j w))
    filter_upwards [hres, r1.eqv] with w hw ew
    rwa [show r1 (trim m w) = trim j w from ew] at hw

theorem mem_shift {g : GGuard} {d : Hy ℝ} {c : GClaim} :
    c ∈ guardShift g d ↔ ∃ b ∈ g, GermKit.G.map₂ (fun dv b' => Alphabet.Claim.shift dv b') (germEquiv ℝ d) b = c := by
  obtain ⟨j1, gv, cv, rfl, rfl⟩ := GermKit.pair_surj g c
  obtain ⟨j2, dv, hd⟩ := hy_to_g d
  let m := j1.joint j2; let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  rw [← GermKit.g_reidx r1 gv, ← GermKit.g_reidx r1 cv]
  have hdm : germEquiv ℝ d = GermKit.g m (fun k => dv (r2 k)) := hd.trans (GermKit.g_reidx r2 dv).symm
  unfold guardShift; rw [hdm]
  change GPred₂ (fun g' c' => c' ∈ g')
    (GermKit.g m fun k => Alphabet.Guard.shift (dv (r2 k)) (gv (r1 k)))
    (GermKit.g m fun k => cv (r1 k)) ↔ _
  rw [gPred₂_g]
  constructor
  · intro h
    have hex : ∀ᶠ k in base m, ∃ b ∈ gv (r1 k), Alphabet.Claim.shift (dv (r2 k)) b = cv (r1 k) :=
      h.mono fun k hk => Finset.mem_image.mp hk
    let bv : Sample → font.Claim := fun k =>
      if hk : ∃ b ∈ gv (r1 k), Alphabet.Claim.shift (dv (r2 k)) b = cv (r1 k) then hk.choose else ⟨PUnit, ⟨(0, 0)⟩, 0, 0⟩
    refine ⟨GermKit.g m bv, ?_, ?_⟩
    · exact (gPred₂_g ..).mpr (hex.mono fun k hk => by
        dsimp only [bv]; rw [dite_eq_left hk]; exact hk.choose_spec.1)
    · rw [GermKit.G.map₂_g]
      exact GermKit.geq.mpr (hex.mono fun k hk => by
        dsimp only [bv]; rw [dite_eq_left hk]; exact hk.choose_spec.2)
  · rintro ⟨b, hb, hcb⟩
    obtain ⟨j3, bv, rfl⟩ := GermKit.g_surj _ b
    let m2 := m.joint j3; let q1 := Reidx.grow (Stage.le_joint_left m j3); let q2 := Reidx.grow (Stage.le_joint_right m j3)
    have hgm : GermKit.g r1.stage (fun k => gv (r1 k)) = GermKit.g m2 (fun k => gv (r1 (q1 k))) :=
      (GermKit.g_reidx q1 (fun k => gv (r1 k))).symm
    have hdm2 : GermKit.g m (fun k => dv (r2 k)) = GermKit.g m2 (fun k => dv (r2 (q1 k))) :=
      (GermKit.g_reidx q1 (fun k => dv (r2 k))).symm
    have hcm : GermKit.g r1.stage (fun k => cv (r1 k)) = GermKit.g m2 (fun k => cv (r1 (q1 k))) :=
      (GermKit.g_reidx q1 (fun k => cv (r1 k))).symm
    have hbm2 : GermKit.g j3 bv = GermKit.g m2 (fun k => bv (q2 k)) := (GermKit.g_reidx q2 bv).symm
    rw [hgm, hbm2] at hb
    rw [hdm2, hbm2, hcm, GermKit.G.map₂_g] at hcb
    have hres : ∀ᶠ k in base m2,
        cv (r1 (q1 k)) ∈ Alphabet.Guard.shift (dv (r2 (q1 k))) (gv (r1 (q1 k))) :=
      (((gPred₂_g ..).mp hb).and (GermKit.geq.mp hcb)).mono fun k ⟨h1, h2⟩ =>
        Finset.mem_image.mpr ⟨bv (q2 k), h1, h2⟩
    change ∀ᶠ w in full, cv (r1 (q1 (trim m2 w))) ∈ Alphabet.Guard.shift (dv (r2 (q1 (trim m2 w)))) (gv (r1 (q1 (trim m2 w)))) at hres
    change ∀ᶠ w in full, cv (r1 (trim m w)) ∈ Alphabet.Guard.shift (dv (r2 (trim m w))) (gv (r1 (trim m w)))
    filter_upwards [hres, q1.eqv] with w hw ew
    rwa [show q1 (trim m2 w) = trim m w from ew] at hw

/-! ## 3. `Region` & `Socket` Helpers -/

theorem region_subset_refl (U : GRegion) : U ⊆ U := by
  obtain ⟨j, Uv, rfl⟩ := GermKit.g_surj _ U
  exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Set.Subset.refl _)

theorem region_subset_trans {U V W : GRegion} (h1 : U ⊆ V) (h2 : V ⊆ W) : U ⊆ W := by
  obtain ⟨j, Uv, Vv, Wv, rfl, rfl, rfl⟩ := triple_surj U V W
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h1 |>.and ((gPred₂_g ..).mp h2)).mono fun _ ⟨a, b⟩ => a.trans b)

theorem compl_compl_region (U : GRegion) : Uᶜᶜ = U := by
  obtain ⟨j, Uv, rfl⟩ := GermKit.g_surj _ U
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => compl_compl _)

theorem sockApart_symm {f g : GSocket} (h : sockApart f g) : sockApart g f := by
  obtain ⟨j, fv, gv, rfl, rfl⟩ := GermKit.pair_surj f g
  change GPred₂ (fun fv' gv' : font.Socket => Set.range fv' ⊆ (Set.range gv')ᶜ) _ _ at h ⊢
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h).mono fun _ hk _ hx hy => hk hy hx)

theorem flip_compl {f : GSocket} {U : GRegion} (h : U ⊆ (sockRange f)ᶜ) :
    sockRange f ⊆ Uᶜ := by
  obtain ⟨j, fv, Uv, rfl, rfl⟩ := GermKit.pair_surj f U
  change GPred₂ (· ⊆ ·) (GermKit.g j Uv) (GermKit.g j fun k => (Set.range (fv k))ᶜ) at h
  change GPred₂ (· ⊆ ·) (GermKit.g j fun k => Set.range (fv k)) (GermKit.g j fun k => (Uv k)ᶜ)
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h).mono fun _ hk _ hx hy => hk hy hx)

theorem sock_mem_range (f : GSocket) (x : GStore) :
    x ∈ sockRange f ↔ ∃ y : GStore, sockApp f y = x := by
  obtain ⟨j, fv, xv, rfl, rfl⟩ := GermKit.pair_surj f x
  change GPred₂ (fun U' x' => x' ∈ U') (GermKit.g j fun k => Set.range (fv k)) (GermKit.g j xv) ↔ _
  rw [gPred₂_g]
  constructor
  · intro h
    have hex : ∀ᶠ k in base j, ∃ y, fv k y = xv k := h
    let yv : Sample → font.Store := fun k =>
      if hk : ∃ y, fv k y = xv k then hk.choose else ⟨default, Sum.inl 0⟩
    refine ⟨GermKit.g j yv, ?_⟩
    rw [sockApp, GermKit.G.map₂_g]
    exact GermKit.geq.mpr (hex.mono fun k hk => by
      dsimp only [yv]; rw [dite_eq_left hk]; exact hk.choose_spec)
  · rintro ⟨y, hy⟩
    obtain ⟨j2, yv, rfl⟩ := GermKit.g_surj _ y
    let m := j.joint j2
    let r1 := Reidx.grow (Stage.le_joint_left j j2); let r2 := Reidx.grow (Stage.le_joint_right j j2)
    have hfm : GermKit.g j fv = GermKit.g m (fun k => fv (r1 k)) := (GermKit.g_reidx r1 fv).symm
    have hym : GermKit.g j2 yv = GermKit.g m (fun k => yv (r2 k)) := (GermKit.g_reidx r2 yv).symm
    have hxm : GermKit.g j xv = GermKit.g m (fun k => xv (r1 k)) := (GermKit.g_reidx r1 xv).symm
    rw [hfm, hym, hxm, sockApp, GermKit.G.map₂_g] at hy
    have hres : ∀ᶠ k in base m, xv (r1 k) ∈ Set.range (fv (r1 k)) :=
      (GermKit.geq.mp hy).mono fun k hk => ⟨yv (r2 k), hk⟩
    change ∀ᶠ w in full, xv (r1 (trim m w)) ∈ Set.range (fv (r1 (trim m w))) at hres
    change ∀ᶠ w in full, xv (trim j w) ∈ Set.range (fv (trim j w))
    filter_upwards [hres, r1.eqv] with w hw ew
    rwa [show r1 (trim m w) = trim j w from ew] at hw

theorem sock_mem_self (f : GSocket) (x : GStore) :
    sockApp f x ∈ sockRange f :=
  (sock_mem_range f _).mpr ⟨x, rfl⟩

theorem sockComp_apply (f g : GSocket) (x : GStore) :
    sockApp (sockComp f g) x = sockApp f (sockApp g x) := by
  obtain ⟨j, fv, gv, xv, rfl, rfl, rfl⟩ := triple_surj f g x
  unfold sockApp sockComp
  simp only [GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => rfl)

theorem sockApart_comp_left {f i : GSocket} (h : sockApart f i) (g : GSocket) :
    sockApart (sockComp f g) i := by
  obtain ⟨j, fv, iv, gv, rfl, rfl, rfl⟩ := triple_surj f i g
  change GPred₂ (fun fv' gv' : font.Socket => Set.range fv' ⊆ (Set.range gv')ᶜ) (GermKit.g j fv) (GermKit.g j iv) at h
  change GPred₂ (fun fv' gv' : font.Socket => Set.range fv' ⊆ (Set.range gv')ᶜ)
    (GermKit.g j fun k => (gv k).trans (fv k)) (GermKit.g j iv)
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h).mono fun _ hk _ ⟨y, hy⟩ => hk ⟨gv _ y, hy⟩)

theorem sock_from_pair {f i : GSocket} (a : sockApart f i) :
    ∃ k : GSocket, sockComp k sockL = f ∧ sockComp k sockR = i := by
  obtain ⟨j, fv, iv, rfl, rfl⟩ := GermKit.pair_surj f i
  have ha : ∀ᶠ k in base j, Set.range (fv k) ⊆ (Set.range (iv k))ᶜ := (gPred₂_g ..).mp a
  let kv : Sample → font.Socket := fun k =>
    if hk : Set.range (fv k) ⊆ (Set.range (iv k))ᶜ then
      ⟨fun x =>
        if h1 : ∃ y, font.channel Bool false y = x then fv k h1.choose
        else if h2 : ∃ y, font.channel Bool true y = x then iv k h2.choose
        else x,
       by
         intro x1 x2 heq
         dsimp only at heq
         by_cases hx1 : ∃ y, font.channel Bool false y = x1
         · by_cases hx2 : ∃ y, font.channel Bool false y = x2
           · simp only [dite_eq_left hx1, dite_eq_left hx2] at heq
             have := (fv k).injective heq
             rw [← hx1.choose_spec, ← hx2.choose_spec, this]
           · have hx2' : ∃ y, font.channel Bool true y = x2 := by
               obtain ⟨b, y, hy⟩ := @Alphabet.channel_surj font Bool _ _ x2
               cases b with
               | false => exact (hx2 ⟨y, hy⟩).elim
               | true => exact ⟨y, hy⟩
             simp only [dite_eq_left hx1, dite_eq_right hx2, dite_eq_left hx2'] at heq
             exact (hk ⟨hx1.choose, rfl⟩ ⟨hx2'.choose, heq.symm⟩).elim
         · have hx1' : ∃ y, font.channel Bool true y = x1 := by
             obtain ⟨b, y, hy⟩ := @Alphabet.channel_surj font Bool _ _ x1
             cases b with
             | false => exact (hx1 ⟨y, hy⟩).elim
             | true => exact ⟨y, hy⟩
           by_cases hx2 : ∃ y, font.channel Bool false y = x2
           · simp only [dite_eq_right hx1, dite_eq_left hx1', dite_eq_left hx2] at heq
             exact (hk ⟨hx2.choose, rfl⟩ ⟨hx1'.choose, heq⟩).elim
           · have hx2' : ∃ y, font.channel Bool true y = x2 := by
               obtain ⟨b, y, hy⟩ := @Alphabet.channel_surj font Bool _ _ x2
               cases b with
               | false => exact (hx2 ⟨y, hy⟩).elim
               | true => exact ⟨y, hy⟩
             simp only [dite_eq_right hx1, dite_eq_left hx1', dite_eq_right hx2, dite_eq_left hx2'] at heq
             have := (iv k).injective heq
             rw [← hx1'.choose_spec, ← hx2'.choose_spec, this]⟩
    else Function.Embedding.refl _
  refine ⟨GermKit.g j kv, ?_, ?_⟩
  · unfold sockComp sockL; rw [gc_eq_g _ j, GermKit.G.map₂_g]
    refine GermKit.geq.mpr (ha.mono fun k hk => Function.Embedding.ext fun y => ?_)
    have h1 : ∃ z, font.channel Bool false z = font.channel Bool false y := ⟨y, rfl⟩
    change kv k (font.channel Bool false y) = fv k y
    dsimp only [kv]; rw [dite_eq_left hk]
    show (if h1' : ∃ z, font.channel Bool false z = font.channel Bool false y then fv k h1'.choose
          else if h2' : ∃ z, font.channel Bool true z = font.channel Bool false y then iv k h2'.choose
          else font.channel Bool false y) = fv k y
    rw [dite_eq_left h1]
    exact congrArg (fv k) ((font.channel Bool false).injective h1.choose_spec)
  · unfold sockComp sockR; rw [gc_eq_g _ j, GermKit.G.map₂_g]
    refine GermKit.geq.mpr (ha.mono fun k hk => Function.Embedding.ext fun y => ?_)
    have h1 : ¬ ∃ z, font.channel Bool false z = font.channel Bool true y := fun ⟨z, hz⟩ => by
      have := @Alphabet.channel_joint font Bool _ (false, z) (true, y) hz; simp at this
    have h2 : ∃ z, font.channel Bool true z = font.channel Bool true y := ⟨y, rfl⟩
    change kv k (font.channel Bool true y) = iv k y
    dsimp only [kv]; rw [dite_eq_left hk]
    show (if h1' : ∃ z, font.channel Bool false z = font.channel Bool true y then fv k h1'.choose
          else if h2' : ∃ z, font.channel Bool true z = font.channel Bool true y then iv k h2'.choose
          else font.channel Bool true y) = iv k y
    rw [dite_eq_right h1, dite_eq_left h2]
    exact congrArg (iv k) ((font.channel Bool true).injective h2.choose_spec)

theorem sock_split (i : GSocket) :
    ∃ k : GSocket, sockComp k i = sockR ∧ ∀ x : GStore, x ∈ (sockRange i)ᶜ →
      sockApp k x = sockApp sockL x := by
  obtain ⟨j, iv, rfl⟩ := GermKit.g_surj _ i
  let l := font.channel Bool false
  let r := font.channel Bool true
  have hlr : ∀ x y, l x ≠ r y := fun x y e => by
    have := @Alphabet.channel_joint font Bool _ (false, x) (true, y) e; simp at this
  let kv : Sample → font.Socket := fun k =>
    ⟨fun x => if h : x ∈ Set.range (iv k) then r h.choose else l x,
     by
       intro x y he; dsimp only at he
       split at he <;> split at he
       · rename_i h g
         exact h.choose_spec.symm.trans ((congrArg (iv k) (r.injective he)).trans g.choose_spec)
       · exact (hlr y _ he.symm).elim
       · exact (hlr x _ he).elim
       · exact l.injective he⟩
  refine ⟨GermKit.g j kv, ?_, ?_⟩
  · unfold sockComp sockR; rw [gc_eq_g _ j, GermKit.G.map₂_g]
    refine GermKit.geq.mpr (Eventually.of_forall fun k => Function.Embedding.ext fun x => ?_)
    have h := Set.mem_range_self (f := iv k) x
    change (if h : iv k x ∈ Set.range (iv k) then r h.choose else l (iv k x)) = r x
    rw [dite_eq_left h, (iv k).injective h.choose_spec]
  · intro x hx
    obtain ⟨j2, xv, rfl⟩ := GermKit.g_surj _ x
    let m := j.joint j2
    let r1 := Reidx.grow (Stage.le_joint_left j j2); let r2 := Reidx.grow (Stage.le_joint_right j j2)
    have hkm : GermKit.g j kv = GermKit.g m (fun k => kv (r1 k)) := (GermKit.g_reidx r1 kv).symm
    have him : GermKit.g j iv = GermKit.g m (fun k => iv (r1 k)) := (GermKit.g_reidx r1 iv).symm
    have hxm : GermKit.g j2 xv = GermKit.g m (fun k => xv (r2 k)) := (GermKit.g_reidx r2 xv).symm
    rw [him, hxm] at hx; rw [hkm, hxm]
    change GPred₂ (fun U' x' => x' ∈ U')
      (GermKit.g m fun k => (Set.range (iv (r1 k)))ᶜ)
      (GermKit.g m fun k => xv (r2 k)) at hx
    have hne : ∀ᶠ k in base m, xv (r2 k) ∉ Set.range (iv (r1 k)) := (gPred₂_g ..).mp hx
    unfold sockApp sockL; rw [gc_eq_g _ m, GermKit.G.map₂_g, GermKit.G.map₂_g]
    exact GermKit.geq.mpr (hne.mono fun k hk => dite_eq_right hk)

/-! ## 4. Algebraic Laws of `GOp`, `GExpr`, `GGuard` -/

private theorem post_comp_post_pt (f g : font.Socket) (d d' : ℝ) {a : font.Target} (x : font.Expr a) :
    Alphabet.Expr.post f d (Alphabet.Expr.post g d' x) =
      Alphabet.Expr.post (g.trans f) (d + d') x := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i b x _ _ ih =>
    simp only [map_add, Alphabet.Expr.post_single, ih]
    congr 1
    have hkey : Alphabet.Key.rename f d (Alphabet.Key.rename g d' i) =
        Alphabet.Key.rename (g.trans f) (d + d') i := by
      simp only [Alphabet.Key.rename]
      congr 1; ring
    rw [hkey]

theorem opPost_mul_opPost (f g : GSocket) (d d' : Hy ℝ) :
    opPost f d * opPost g d' = opPost (sockComp f g) (d + d') := by
  obtain ⟨j1, fv, gv, rfl, rfl⟩ := GermKit.pair_surj f g
  obtain ⟨j2, dv, d'v, hd, hd'⟩ := hyR_pair d d'
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hfm : GermKit.g j1 fv = GermKit.g m (fun k => fv (r1 k)) := (GermKit.g_reidx r1 fv).symm
  have hgm : GermKit.g j1 gv = GermKit.g m (fun k => gv (r1 k)) := (GermKit.g_reidx r1 gv).symm
  have hdm : germEquiv ℝ d = GermKit.g m (fun k => dv (r2 k)) := hd.trans (GermKit.g_reidx r2 dv).symm
  have hd'm : germEquiv ℝ d' = GermKit.g m (fun k => d'v (r2 k)) := hd'.trans (GermKit.g_reidx r2 d'v).symm
  have hsum : germEquiv ℝ (d + d') = GermKit.g m (fun k => dv (r2 k) + d'v (r2 k)) := by
    apply (germEquiv ℝ).symm.injective
    rw [Equiv.symm_apply_apply]
    change d + d' = germ m (fun k => dv (r2 k) + d'v (r2 k))
    have hd_g : d = germ m (fun k => dv (r2 k)) := by
      rw [← (germEquiv ℝ).symm_apply_apply d, hdm]; rfl
    have hd'_g : d' = germ m (fun k => d'v (r2 k)) := by
      rw [← (germEquiv ℝ).symm_apply_apply d', hd'm]; rfl
    rw [hd_g, hd'_g]
    exact (hyMap₂_germ (· + ·) m (fun k => dv (r2 k)) (fun k => d'v (r2 k)))
  rw [hfm, hgm]
  unfold opPost sockComp; rw [hdm, hd'm, hsum]
  change GermKit.G.map₂ (fun (a b : font.Op) t => (a t).comp (b t))
      (GermKit.G.map₂ (fun fv dv => Alphabet.post fv dv) (GermKit.g m fun k => fv (r1 k))
        (GermKit.g m fun k => dv (r2 k)))
      (GermKit.G.map₂ (fun fv dv => Alphabet.post fv dv) (GermKit.g m fun k => gv (r1 k))
        (GermKit.g m fun k => d'v (r2 k))) =
    GermKit.G.map₂ (fun fv dv => Alphabet.post fv dv)
      (GermKit.G.map₂ (fun (a b : font.Socket) => b.trans a) (GermKit.g m fun k => fv (r1 k))
        (GermKit.g m fun k => gv (r1 k)))
      (GermKit.g m fun k => dv (r2 k) + d'v (r2 k))
  simp only [GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun k => by
    funext a; apply AddMonoidHom.ext; intro x
    exact post_comp_post_pt (fv (r1 k)) (gv (r1 k)) (dv (r2 k)) (d'v (r2 k)) x)

theorem post_after_plug (f i : GSocket) (d : Hy ℝ) :
    opPost f d * plug i = opPost (sockComp f i) d := by
  unfold plug; rw [opPost_mul_opPost, add_zero]

theorem plug_after_post (f i : GSocket) (d : Hy ℝ) :
    plug f * opPost i d = opPost (sockComp f i) d := by
  unfold plug; rw [opPost_mul_opPost, zero_add]

theorem plug_plug (f i : GSocket) : plug f * plug i = plug (sockComp f i) :=
  post_after_plug f i 0

theorem opPeek_post (f : GSocket) :
    opPeek f * opPost f 0 = 1 := by
  obtain ⟨j, fv, rfl⟩ := GermKit.g_surj _ f
  unfold opPeek opPost
  rw [show germEquiv ℝ (0 : Hy ℝ) = GermKit.g j (fun _ => (0 : ℝ)) from
    (GermKit.g_reidx (Reidx.grow (by exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩, Eventually.of_forall fun w => by change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 = Sample.mk (Plane.trim Plane.Stage.first w.head) 0; rw [Plane.trim_trim (Nat.zero_le _)]⟩ : Stage.first ≤ j)) (fun _ => (0 : ℝ))).symm]
  change GermKit.G.map₂ (fun (a b : font.Op) t => (a t).comp (b t))
      (GermKit.G.map (fun fv => Alphabet.peek fv) (GermKit.g j fv))
      (GermKit.G.map₂ (fun fv dv => Alphabet.post fv dv) (GermKit.g j fv) (GermKit.g j fun _ => (0 : ℝ))) =
    GermKit.gc font.Op (fun _ => AddMonoidHom.id _)
  rw [gc_eq_g (fun _ => AddMonoidHom.id _ : font.Op) j, GermKit.G.map_g, GermKit.G.map₂_g, GermKit.G.map₂_g]
  refine GermKit.geq.mpr (Eventually.of_forall fun k => ?_)
  funext a; apply AddMonoidHom.ext; intro x; apply DFinsupp.ext; intro key
  exact Alphabet.Expr.post_apply (fv k) 0 x key

private theorem opAct_val {A : Obj.{0}} (u : GOp) (x : GExpr A) :
    (opAct u x).1 = GermKit.G.map₂ (fun (uv : font.Op) (p : Σ a : Type, font.Expr a) => ⟨p.1, uv p.1 p.2⟩) u x.1 := rfl

theorem opAct_one {A : Obj.{0}} (x : GExpr A) : opAct 1 x = x := by
  obtain ⟨j, α, xv, _, hx⟩ := GExpr.exists_rep x
  apply GExpr.ext
  rw [opAct_val, show (1 : GOp) = GermKit.g j (fun _ => fun _ => AddMonoidHom.id _) from gc_eq_g _ j, hx,
      GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => rfl)

theorem opAct_zero {A : Obj.{0}} (x : GExpr A) : opAct 0 x = 0 := by
  obtain ⟨j, α, xv, hA, hx⟩ := GExpr.exists_rep x
  apply GExpr.ext
  rw [opAct_val, show (0 : GOp) = GermKit.g j (fun _ => 0) from gc_eq_g _ j, hx,
      show (0 : GExpr A).1 = (GExpr.zero (A := A)).1 from rfl, GExpr.zero_spec hA, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => rfl)

theorem opAct_mul {A : Obj.{0}} (u v : GOp) (x : GExpr A) :
    opAct (u * v) x = opAct u (opAct v x) := by
  obtain ⟨j1, uv, vv, hu, hv⟩ := GermKit.pair_surj u v
  obtain ⟨j2, α, xv, _, hx⟩ := GExpr.exists_rep x
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hum : u = GermKit.g m (fun k => uv (r1 k)) := hu.symm.trans (GermKit.g_reidx r1 uv).symm
  have hvm : v = GermKit.g m (fun k => vv (r1 k)) := hv.symm.trans (GermKit.g_reidx r1 vv).symm
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r2 k), xv (r2 k)⟩) := hx.trans (GermKit.g_reidx r2 _).symm
  apply GExpr.ext
  rw [opAct_val, opAct_val, opAct_val, hum, hvm, hxm]
  change GermKit.G.map₂ _ (GermKit.G.map₂ (fun (a b : font.Op) t => (a t).comp (b t)) _ _) _ =
    GermKit.G.map₂ _ _ (GermKit.G.map₂ _ _ _)
  simp only [GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => rfl)

theorem opAct_add {A : Obj.{0}} (u v : GOp) (x : GExpr A) :
    opAct (u + v) x = opAct u x + opAct v x := by
  obtain ⟨j1, uv, vv, hu, hv⟩ := GermKit.pair_surj u v
  obtain ⟨j2, α, xv, _, hx⟩ := GExpr.exists_rep x
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hu' : u = GermKit.g m (fun k => uv (r1 k)) := hu.symm.trans (GermKit.g_reidx r1 uv).symm
  have hv' : v = GermKit.g m (fun k => vv (r1 k)) := hv.symm.trans (GermKit.g_reidx r1 vv).symm
  have hx' : x.1 = GermKit.g m (fun k => ⟨α (r2 k), xv (r2 k)⟩) :=
    hx.trans (GermKit.g_reidx r2 _).symm
  apply GExpr.ext
  have hl : (opAct (u + v) x).1 = GermKit.g m (fun k => ⟨α (r2 k), uv (r1 k) _ (xv (r2 k)) + vv (r1 k) _ (xv (r2 k))⟩) := by
    rw [opAct_val, hu', hv', hx']
    change GermKit.G.map₂ _ (GermKit.G.map₂ (· + ·) _ _) _ = _
    simp only [GermKit.G.map₂_g]; rfl
  have h1 : (opAct u x).1 = GermKit.g m (fun k => ⟨α (r2 k), uv (r1 k) _ (xv (r2 k))⟩) := by
    rw [opAct_val, hu', hx', GermKit.G.map₂_g]
  have h2 : (opAct v x).1 = GermKit.g m (fun k => ⟨α (r2 k), vv (r1 k) _ (xv (r2 k))⟩) := by
    rw [opAct_val, hv', hx', GermKit.G.map₂_g]
  exact hl.trans (GExpr.add_spec h1 h2).symm

theorem opAct_neg {A : Obj.{0}} (u : GOp) (x : GExpr A) :
    opAct (-u) x = -(opAct u x) := by
  obtain ⟨j1, uv, hu⟩ := GermKit.g_surj _ u
  obtain ⟨j2, α, xv, _, hx⟩ := GExpr.exists_rep x
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hu' : u = GermKit.g m (fun k => uv (r1 k)) := hu.symm.trans (GermKit.g_reidx r1 uv).symm
  have hx' : x.1 = GermKit.g m (fun k => ⟨α (r2 k), xv (r2 k)⟩) :=
    hx.trans (GermKit.g_reidx r2 _).symm
  apply GExpr.ext
  have h1 : (opAct u x).1 = GermKit.g m (fun k => ⟨α (r2 k), uv (r1 k) _ (xv (r2 k))⟩) := by
    rw [opAct_val, hu', hx', GermKit.G.map₂_g]
  have hn : (-(opAct u x)).1 = GermKit.g m (fun k => ⟨α (r2 k), -(uv (r1 k) _ (xv (r2 k)))⟩) :=
    GExpr.neg_spec h1
  rw [hn, opAct_val, hu', hx']
  change GermKit.G.map₂ _ (GermKit.G.map (- ·) _) _ = _
  rw [GermKit.G.map_g, GermKit.G.map₂_g]; rfl

theorem opAct_sub {A : Obj.{0}} (u v : GOp) (x : GExpr A) :
    opAct (u - v) x = opAct u x - opAct v x := by
  rw [sub_eq_add_neg, opAct_add, opAct_neg, sub_eq_add_neg]

theorem opLoad_bot (u : GOp) : opLoad u ⊥ = ⊥ := by
  obtain ⟨j, uv, rfl⟩ := GermKit.g_surj _ u
  change GermKit.G.map₂ Alphabet.Op.load (GermKit.g j uv) (GermKit.gc font.Guard ∅) = GermKit.gc font.Guard ∅
  rw [gc_eq_g (∅ : font.Guard) j, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun k => Finset.image_empty (Alphabet.Op.claim (uv k)))

theorem opLoad_sup (u : GOp) (g h : GGuard) :
    opLoad u (g ⊔ h) = opLoad u g ⊔ opLoad u h := by
  obtain ⟨j, uv, gv, hv, rfl, rfl, rfl⟩ := triple_surj u g h
  change GermKit.G.map₂ Alphabet.Op.load (GermKit.g j uv) (GermKit.G.map₂ (· ∪ ·) (GermKit.g j gv) (GermKit.g j hv)) =
    GermKit.G.map₂ (· ∪ ·) (GermKit.G.map₂ Alphabet.Op.load (GermKit.g j uv) (GermKit.g j gv))
      (GermKit.G.map₂ Alphabet.Op.load (GermKit.g j uv) (GermKit.g j hv))
  simp only [GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun k => Finset.image_union (f := Alphabet.Op.claim (uv k)) (gv k) (hv k))

theorem opLoad_mul (u v : GOp) (g : GGuard) :
    opLoad (u * v) g = opLoad u (opLoad v g) := by
  obtain ⟨j, uv, vv, gv, rfl, rfl, rfl⟩ := triple_surj u v g
  change GermKit.G.map₂ Alphabet.Op.load (GermKit.G.map₂ (fun a b t => (a t).comp (b t)) (GermKit.g j uv) (GermKit.g j vv)) (GermKit.g j gv) =
    GermKit.G.map₂ Alphabet.Op.load (GermKit.g j uv) (GermKit.G.map₂ Alphabet.Op.load (GermKit.g j vv) (GermKit.g j gv))
  simp only [GermKit.G.map₂_g]
  refine GermKit.geq.mpr (Eventually.of_forall fun k => ?_)
  change Finset.image _ _ = Finset.image _ (Finset.image _ _)
  rw [Finset.image_image]; rfl

theorem opLoad_one (g : GGuard) : opLoad 1 g = g := by
  obtain ⟨j, gv, rfl⟩ := GermKit.g_surj _ g
  change GermKit.G.map₂ Alphabet.Op.load (GermKit.gc font.Op (fun _ => AddMonoidHom.id _)) (GermKit.g j gv) = _
  rw [gc_eq_g (fun _ => AddMonoidHom.id _ : font.Op) j, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun k => Finset.image_id)

theorem opLoad_mono (u : GOp) {g h : GGuard} (l : g ≤ h) :
    opLoad u g ≤ opLoad u h := by
  obtain ⟨j, uv, gv, hv, rfl, rfl, rfl⟩ := triple_surj u g h
  change GPred₂ (· ⊆ ·) (GermKit.g j gv) (GermKit.g j hv) at l
  change GPred₂ (· ⊆ ·) (GermKit.g j fun k => Alphabet.Op.load (uv k) (gv k))
    (GermKit.g j fun k => Alphabet.Op.load (uv k) (hv k))
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp l).mono fun _ hs => Finset.image_subset_image hs)

theorem guardShift_sup (g h : GGuard) (d : Hy ℝ) :
    guardShift (g ⊔ h) d = guardShift g d ⊔ guardShift h d := by
  obtain ⟨j1, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
  obtain ⟨j2, dv, hd⟩ := hy_to_g d
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hgm : GermKit.g j1 gv = GermKit.g m (fun k => gv (r1 k)) := (GermKit.g_reidx r1 gv).symm
  have hhm : GermKit.g j1 hv = GermKit.g m (fun k => hv (r1 k)) := (GermKit.g_reidx r1 hv).symm
  have hdm : germEquiv ℝ d = GermKit.g m (fun k => dv (r2 k)) := hd.trans (GermKit.g_reidx r2 dv).symm
  rw [hgm, hhm]; unfold guardShift; rw [hdm]
  change GermKit.G.map₂ (fun g' d' => Alphabet.Guard.shift d' g') (GermKit.G.map₂ (· ∪ ·) _ _) _ =
    GermKit.G.map₂ (· ∪ ·) (GermKit.G.map₂ (fun g' d' => Alphabet.Guard.shift d' g') _ _)
      (GermKit.G.map₂ (fun g' d' => Alphabet.Guard.shift d' g') _ _)
  simp only [GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun k =>
    Finset.image_union (f := Alphabet.Claim.shift (dv (r2 k))) (gv (r1 k)) (hv (r1 k)))

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F02StdFontOps
-- ===== end Conjectures.Bsd.OraclePlateProof.F02StdFontOps =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F03StdFontLocalAndSupport =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

`see`/`Claim` API, locality (`On`), `GBoard`/`GOwner`/`GMessage` decoding,
`seed`/`sample`/`request`, and `GFinset`/`Light` support for `std font`.
Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Claim,Localize,Decode,Board,Support,Splice,Generic}.lean
-/

noncomputable section F03StdFontLocalAndSupport

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

private theorem first_le' (j : Stage) : Stage.first ≤ j :=
  ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
    Eventually.of_forall fun w => by
      change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
        Sample.mk (Plane.trim Plane.Stage.first w.head) 0
      rw [Plane.trim_trim (Nat.zero_le _)]⟩

private theorem gc_prop_eq_g (j : Stage) :
    GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
  (GermKit.g_reidx (Reidx.grow (first_le' j)) (fun _ => True)).symm

private theorem map_down_up {α : Type} (x : GermKit.G α) :
    GermKit.G.map ULift.down (GermKit.G.map ULift.up.{1, 0} x) = x := by
  obtain ⟨j, v, rfl⟩ := GermKit.g_surj _ x; rfl

/-! ## 1. `see` and `Claim` API (`Engine/Claim.lean`) -/

/-- Construct a hyper-claim `see r d x` from sensor, offset, and expression. -/
def see {A : Obj.{0}} (r : GSensor A) (d : Hy ℝ) (x : GExpr A) : GClaim :=
  let sn : GermKit.G (ULift.{1} ℕ) := GermKit.G.map ULift.up (germEquiv ℕ r.serial)
  let hn : GermKit.G (ULift.{1} ℕ) := GermKit.G.map ULift.up (germEquiv ℕ r.handle)
  let dr : GermKit.G (ULift.{1} ℝ) := GermKit.G.map ULift.up (germEquiv ℝ d)
  let p := quad_surj sn hn dr x.1
  let j := p.choose
  let nsv := p.choose_spec.choose
  let hnv := p.choose_spec.choose_spec.choose
  let dv := p.choose_spec.choose_spec.choose_spec.choose
  let ev := p.choose_spec.choose_spec.choose_spec.choose_spec.choose
  GermKit.g j (fun k => ⟨(ev k).1, ⟨((nsv k).down, (hnv k).down)⟩, (dv k).down, (ev k).2⟩)

theorem see_eq_g {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} {x : GExpr A}
    {j : Stage} {α : Sample → Type} {nsv hnv : Sample → ℕ} {dv : Sample → ℝ}
    {xv : ∀ k, font.Expr (α k)}
    (hs : germEquiv ℕ r.serial = GermKit.g j nsv)
    (hh : germEquiv ℕ r.handle = GermKit.g j hnv)
    (hd : germEquiv ℝ d = GermKit.g j dv)
    (hx : x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩)) :
    see r d x = GermKit.g j (fun k => ⟨α k, ⟨(nsv k, hnv k)⟩, dv k, xv k⟩) := by
  dsimp only [see]
  generalize_proofs p
  let j0 := p.choose
  let n0 := p.choose_spec.choose
  let h0 := p.choose_spec.choose_spec.choose
  let d0 := p.choose_spec.choose_spec.choose_spec.choose
  let e0 := p.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hsn : GermKit.g j0 n0 = GermKit.G.map ULift.up (germEquiv ℕ r.serial) :=
    p.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hhn : GermKit.g j0 h0 = GermKit.G.map ULift.up (germEquiv ℕ r.handle) :=
    p.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hdr : GermKit.g j0 d0 = GermKit.G.map ULift.up (germEquiv ℝ d) :=
    p.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have he : GermKit.g j0 e0 = x.1 :=
    p.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
  let m := j0.joint j
  let r0 := Reidx.grow (Stage.le_joint_left j0 j)
  let r1 := Reidx.grow (Stage.le_joint_right j0 j)
  have en : (fun k => n0 (r0 k)) =ᶠ[base m] (fun k => ULift.up (nsv (r1 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx r0 n0).trans (hsn.trans (by rw [hs, GermKit.G.map_g]; exact (GermKit.g_reidx r1 _).symm)))
  have eh : (fun k => h0 (r0 k)) =ᶠ[base m] (fun k => ULift.up (hnv (r1 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx r0 h0).trans (hhn.trans (by rw [hh, GermKit.G.map_g]; exact (GermKit.g_reidx r1 _).symm)))
  have ed : (fun k => d0 (r0 k)) =ᶠ[base m] (fun k => ULift.up (dv (r1 k))) :=
    GermKit.geq.mp ((GermKit.g_reidx r0 d0).trans (hdr.trans (by rw [hd, GermKit.G.map_g]; exact (GermKit.g_reidx r1 _).symm)))
  have ee : (fun k => e0 (r0 k)) =ᶠ[base m] (fun k => (⟨α (r1 k), xv (r1 k)⟩ : Σ a : Type, font.Expr a)) :=
    GermKit.geq.mp ((GermKit.g_reidx r0 e0).trans (he.trans (hx.trans (GermKit.g_reidx r1 _).symm)))
  rw [← GermKit.g_reidx r0 _, ← GermKit.g_reidx r1 _]
  apply GermKit.geq.mpr
  filter_upwards [en, eh, ed, ee] with k kn kh kd ke
  have hmk : ∀ {a1 a2 : Type} {x1 : font.Expr a1} {x2 : font.Expr a2} {s1 s2 : ULift (ℕ × ℕ)} {d1 d2 : ℝ},
      (⟨a1, x1⟩ : Σ a : Type, font.Expr a) = ⟨a2, x2⟩ → s1 = s2 → d1 = d2 →
      (⟨a1, s1, d1, x1⟩ : font.Claim) = ⟨a2, s2, d2, x2⟩ := by
    rintro a1 _ x1 x2 s1 s2 d1 d2 h1 rfl rfl
    obtain ⟨rfl, hx'⟩ := (Sigma.mk.injEq ..).mp h1
    rw [eq_of_heq hx']
  exact hmk ke (by rw [congrArg ULift.down kn, congrArg ULift.down kh]) (congrArg ULift.down kd)

/-- Extract canonical components of any `c : GClaim`. -/
def claimTarget (c : GClaim) : GTarget :=
  Obj.ofToken (GermKit.G.map (fun cv : font.Claim => cv.target) c)

def claimOffset (c : GClaim) : Hy ℝ :=
  let p := GermKit.g_surj _ c
  (germEquiv ℝ).symm (GermKit.g p.choose (fun k => (p.choose_spec.choose k).offset))

theorem claim_form (c : GClaim) :
    ∃ (A : Obj.{0}) (r : GSensor A) (d : Hy ℝ) (x : GExpr A), see r d x = c := by
  obtain ⟨j, cv, rfl⟩ := GermKit.g_surj _ c
  let A : Obj.{0} := Obj.ofToken (GermKit.g j fun k => (cv k).target)
  let r : GSensor A := ⟨germ j fun k => (cv k).sensor.down.1, germ j fun k => (cv k).sensor.down.2⟩
  let d : Hy ℝ := germ j fun k => (cv k).offset
  let x : GExpr A := ⟨GermKit.g j fun k => ⟨(cv k).target, (cv k).expr⟩, (Obj.token_ofToken _).symm⟩
  refine ⟨A, r, d, x, ?_⟩
  rw [see_eq_g (r := r) (d := d) (x := x) (j := j) (α := fun k => (cv k).target)
    (nsv := fun k => (cv k).sensor.down.1) (hnv := fun k => (cv k).sensor.down.2)
    (dv := fun k => (cv k).offset) (xv := fun k => (cv k).expr)
    ((germEquiv ℕ).apply_symm_apply _) ((germEquiv ℕ).apply_symm_apply _)
    ((germEquiv ℝ).apply_symm_apply _) rfl]
  rfl

theorem see_rep {A : Obj.{0}} (r : GSensor A) (d : Hy ℝ) (x : GExpr A) :
    ∃ (j : Stage) (α : Sample → Type) (nsv hnv : Sample → ℕ) (dv : Sample → ℝ) (xv : ∀ k, font.Expr (α k)),
      A.token = GermKit.g j α ∧
      germEquiv ℕ r.serial = GermKit.g j nsv ∧
      germEquiv ℕ r.handle = GermKit.g j hnv ∧
      germEquiv ℝ d = GermKit.g j dv ∧
      x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩) ∧
      see r d x = GermKit.g j (fun k => ⟨α k, ⟨(nsv k, hnv k)⟩, dv k, xv k⟩) := by
  let sn : GermKit.G (ULift.{1} ℕ) := GermKit.G.map ULift.up (germEquiv ℕ r.serial)
  let hn : GermKit.G (ULift.{1} ℕ) := GermKit.G.map ULift.up (germEquiv ℕ r.handle)
  let dr : GermKit.G (ULift.{1} ℝ) := GermKit.G.map ULift.up (germEquiv ℝ d)
  obtain ⟨j, n0, h0, d0, e0, hsn, hhn, hdr, he⟩ := quad_surj sn hn dr x.1
  refine ⟨j, fun k => (e0 k).1, fun k => (n0 k).down, fun k => (h0 k).down, fun k => (d0 k).down, fun k => (e0 k).2,
    ?_, ?_, ?_, ?_, he.symm, ?_⟩
  · calc A.token = GermKit.G.map Sigma.fst x.1 := x.2.symm
      _ = GermKit.G.map Sigma.fst (GermKit.g j e0) := by rw [← he]
      _ = GermKit.g j (fun k => (e0 k).1) := rfl
  · change germEquiv ℕ r.serial = GermKit.G.map ULift.down (GermKit.g j n0)
    rw [hsn]; exact (map_down_up (germEquiv ℕ r.serial)).symm
  · change germEquiv ℕ r.handle = GermKit.G.map ULift.down (GermKit.g j h0)
    rw [hhn]; exact (map_down_up (germEquiv ℕ r.handle)).symm
  · change germEquiv ℝ d = GermKit.G.map ULift.down (GermKit.g j d0)
    rw [hdr]; exact (map_down_up (germEquiv ℝ d)).symm
  · exact see_eq_g
      (by change germEquiv ℕ r.serial = GermKit.G.map ULift.down (GermKit.g j n0); rw [hsn]; exact (map_down_up _).symm)
      (by change germEquiv ℕ r.handle = GermKit.G.map ULift.down (GermKit.g j h0); rw [hhn]; exact (map_down_up _).symm)
      (by change germEquiv ℝ d = GermKit.G.map ULift.down (GermKit.g j d0); rw [hdr]; exact (map_down_up _).symm)
      he.symm

theorem see_injective {A : Obj.{0}} {r r' : GSensor A} {d d' : Hy ℝ} {x x' : GExpr A}
    (e : see r d x = see r' d' x') : r = r' ∧ d = d' ∧ x = x' := by
  obtain ⟨j1, α1, ns1, hh1, d1, x1, _, hns1, hhh1, hd1, hx1, he1⟩ := see_rep r d x
  obtain ⟨j2, α2, ns2, hh2, d2, x2, _, hns2, hhh2, hd2, hx2, he2⟩ := see_rep r' d' x'
  let m := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2); let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have heq : GermKit.g m (fun k => (⟨α1 (q1 k), ⟨(ns1 (q1 k), hh1 (q1 k))⟩, d1 (q1 k), x1 (q1 k)⟩ : font.Claim)) =
      GermKit.g m (fun k => ⟨α2 (q2 k), ⟨(ns2 (q2 k), hh2 (q2 k))⟩, d2 (q2 k), x2 (q2 k)⟩) :=
    (GermKit.g_reidx q1 _).trans (he1.symm.trans (e.trans (he2.trans (GermKit.g_reidx q2 _).symm)))
  have hpt := GermKit.geq.mp heq
  have hser : r.serial = r'.serial := by
    apply (germEquiv ℕ).injective
    rw [hns1, hns2, ← GermKit.g_reidx q1 ns1, ← GermKit.g_reidx q2 ns2]
    exact GermKit.geq.mpr (hpt.mono fun _ hk => congrArg (fun c : font.Claim => c.sensor.down.1) hk)
  have hhan : r.handle = r'.handle := by
    apply (germEquiv ℕ).injective
    rw [hhh1, hhh2, ← GermKit.g_reidx q1 hh1, ← GermKit.g_reidx q2 hh2]
    exact GermKit.geq.mpr (hpt.mono fun _ hk => congrArg (fun c : font.Claim => c.sensor.down.2) hk)
  have hdv : d = d' := by
    apply (germEquiv ℝ).injective
    rw [hd1, hd2, ← GermKit.g_reidx q1 d1, ← GermKit.g_reidx q2 d2]
    exact GermKit.geq.mpr (hpt.mono fun _ hk => congrArg Alphabet.Claim.offset hk)
  have hxv : x = x' := by
    apply GExpr.ext
    rw [hx1, hx2, ← GermKit.g_reidx q1 _, ← GermKit.g_reidx q2 _]
    exact GermKit.geq.mpr (hpt.mono fun _ hk => by
      have h1 : ∀ {c1 c2 : font.Claim}, c1 = c2 →
          (⟨c1.target, c1.expr⟩ : Σ a : Type, font.Expr a) = ⟨c2.target, c2.expr⟩ := by
        rintro _ _ rfl; rfl
      exact h1 hk)
  cases r; cases r'; dsimp only at hser hhan; subst hser; subst hhan
  exact ⟨rfl, hdv, hxv⟩

theorem opRun_see {A : Obj.{0}} (u : GOp) (r : GSensor A) (d : Hy ℝ) (x : GExpr A) :
    opClaim u (see r d x) = see r d (opAct u x) := by
  obtain ⟨j1, α, nsv, hnv, dv, xv, _, hs, hh, hd, hx, he⟩ := see_rep r d x
  obtain ⟨j2, uv, rfl⟩ := GermKit.g_surj _ u
  let m := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2); let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hu_m : GermKit.g j2 uv = GermKit.g m (fun k => uv (q2 k)) := (GermKit.g_reidx q2 uv).symm
  have hx_m : x.1 = GermKit.g m (fun k => ⟨α (q1 k), xv (q1 k)⟩) := hx.trans (GermKit.g_reidx q1 _).symm
  have hact : (opAct (GermKit.g j2 uv) x).1 =
      GermKit.g m (fun k => ⟨α (q1 k), uv (q2 k) (α (q1 k)) (xv (q1 k))⟩) := by
    change GermKit.G.map₂ (fun (u' : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u' p.1 p.2⟩ : Σ a : Type, font.Expr a))
      (GermKit.g j2 uv) x.1 = _
    rw [hu_m, hx_m, GermKit.G.map₂_g]
  have he_m : see r d x = GermKit.g m
      (fun k => (⟨α (q1 k), ⟨(nsv (q1 k), hnv (q1 k))⟩, dv (q1 k), xv (q1 k)⟩ : font.Claim)) :=
    he.trans (GermKit.g_reidx q1 _).symm
  rw [he_m, see_eq_g (j := m) (hs.trans (GermKit.g_reidx q1 nsv).symm)
        (hh.trans (GermKit.g_reidx q1 hnv).symm) (hd.trans (GermKit.g_reidx q1 dv).symm) hact]
  rw [opClaim, hu_m, GermKit.G.map₂_g]; rfl

theorem shift_see {A : Obj.{0}} (e : Hy ℝ) (r : GSensor A) (d : Hy ℝ) (x : GExpr A) :
    claimShift e (see r d x) = see r (d + e) x := by
  obtain ⟨j1, α, nsv, hnv, dv, xv, _, hs, hh, hd, hx, he⟩ := see_rep r d x
  obtain ⟨j2, ev, hev⟩ := hy_to_g e
  let m := j1.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2); let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hsum : germEquiv ℝ (d + e) = GermKit.g m (fun k => dv (q1 k) + ev (q2 k)) := by
    apply (germEquiv ℝ).symm.injective; rw [Equiv.symm_apply_apply]
    have hd_g : d = germ m (fun k => dv (q1 k)) := by
      rw [← (germEquiv ℝ).symm_apply_apply d, hd, ← GermKit.g_reidx q1 dv]; rfl
    have he_g : e = germ m (fun k => ev (q2 k)) := by
      rw [← (germEquiv ℝ).symm_apply_apply e, hev, ← GermKit.g_reidx q2 ev]; rfl
    rw [hd_g, he_g]; exact hyMap₂_germ (· + ·) m (fun k => dv (q1 k)) (fun k => ev (q2 k))
  have he_m : see r d x = GermKit.g m
      (fun k => (⟨α (q1 k), ⟨(nsv (q1 k), hnv (q1 k))⟩, dv (q1 k), xv (q1 k)⟩ : font.Claim)) :=
    he.trans (GermKit.g_reidx q1 _).symm
  have hev_m : germEquiv ℝ e = GermKit.g m (fun k => ev (q2 k)) := hev.trans (GermKit.g_reidx q2 ev).symm
  rw [he_m, see_eq_g (j := m) (hs.trans (GermKit.g_reidx q1 nsv).symm)
        (hh.trans (GermKit.g_reidx q1 hnv).symm) hsum (hx.trans (GermKit.g_reidx q1 _).symm)]
  rw [claimShift, hev_m, GermKit.G.map₂_g]; rfl

theorem opLoad_only (u : GOp) (c : GClaim) : opLoad u {c} = {opClaim u c} := by
  obtain ⟨j, uv, cv, rfl, rfl⟩ := GermKit.pair_surj u c
  change GermKit.G.map₂ Alphabet.Op.load (GermKit.g j uv) (GermKit.G.map ({·}) (GermKit.g j cv)) =
    GermKit.G.map ({·}) (GermKit.G.map₂ Alphabet.Op.claim (GermKit.g j uv) (GermKit.g j cv))
  simp only [GermKit.G.map_g, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => Finset.image_singleton ..)

theorem opRun_mem {u : GOp} {g : GGuard} {c : GClaim} (h : c ∈ g) :
    opClaim u c ∈ opLoad u g :=
  mem_load.mpr ⟨c, h, rfl⟩

/-! ## 2. Locality (`On`) for `GExpr` and `GGuard` (`Engine/Localize.lean`) -/

def GExpr.On {A : Obj.{0}} (x : GExpr A) (U : GRegion) : Prop :=
  GermKit.G.map₂ (fun (p : Σ a : Type, font.Expr a) (Uv : Set font.Store) =>
    ∀ k : font.Key, k.store ∉ Uv → p.2 k = 0) x.1 U = GermKit.gc Prop True

def GGuard.On (g : GGuard) (U : GRegion) : Prop :=
  GermKit.G.map₂ (fun (gv : font.Guard) (Uv : Set font.Store) =>
    ∀ c ∈ gv, ∀ k : font.Key, k.store ∉ Uv → c.expr k = 0) g U = GermKit.gc Prop True

theorem gguard_on_iff {j : Stage} {gv : Sample → font.Guard} {Uv : Sample → Set font.Store}
    {g : GGuard} {U : GRegion}
    (hg : g = GermKit.g j gv) (hU : U = GermKit.g j Uv) :
    g.On U ↔ ∀ᶠ k in base j, ∀ c ∈ gv k, ∀ key : font.Key, key.store ∉ Uv k → c.expr key = 0 := by
  unfold GGuard.On; rw [hg, hU, GermKit.G.map₂_g, gc_prop_eq_g j, GermKit.geq]
  exact ⟨fun h => h.mono fun _ hk => Eq.mp hk.symm trivial,
         fun h => h.mono fun _ hk => propext ⟨fun _ => trivial, fun _ => hk⟩⟩

theorem gexpr_on_iff {A : Obj.{0}} {j : Stage} {α : Sample → Type}
    {xv : ∀ k, font.Expr (α k)} {Uv : Sample → Set font.Store}
    {x : GExpr A} {U : GRegion}
    (hx : x.1 = GermKit.g j (fun k => ⟨α k, xv k⟩))
    (hU : U = GermKit.g j Uv) :
    x.On U ↔ ∀ᶠ k in base j, ∀ key : font.Key, key.store ∉ Uv k → xv k key = 0 := by
  unfold GExpr.On; rw [hx, hU, GermKit.G.map₂_g, gc_prop_eq_g j, GermKit.geq]
  exact ⟨fun h => h.mono fun _ hk => Eq.mp hk.symm trivial,
         fun h => h.mono fun _ hk => propext ⟨fun _ => trivial, fun _ => hk⟩⟩

theorem expr_on_zero {A : Obj.{0}} {U : GRegion} : (0 : GExpr A).On U := by
  obtain ⟨j, Uv, rfl⟩ := GermKit.g_surj _ U
  obtain ⟨j2, α, hA⟩ := obj_single_tok A
  let r1 := Reidx.grow (Stage.le_joint_left j j2); let r2 := Reidx.grow (Stage.le_joint_right j j2)
  have h0 : (0 : GExpr A).1 = GermKit.g (j.joint j2) (fun k => ⟨α (r2 k), (0 : font.Expr (α (r2 k)))⟩) :=
    GExpr.zero_spec (hA.trans (GermKit.g_reidx r2 α).symm)
  rw [gexpr_on_iff h0 (GermKit.g_reidx r1 Uv).symm]
  exact Eventually.of_forall fun _ _ _ => rfl

theorem expr_on_add {A : Obj.{0}} {x y : GExpr A} {U : GRegion}
    (hx : x.On U) (hy : y.On U) : (x + y).On U := by
  obtain ⟨j1, α, xv, yv, _, hx1, hy1⟩ := GExpr.pair_rep x y
  obtain ⟨j2, Uv, rfl⟩ := GermKit.g_surj _ U
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hxm := hx1.trans (GermKit.g_reidx r1 _).symm
  have hym := hy1.trans (GermKit.g_reidx r1 _).symm
  have hUm := (GermKit.g_reidx r2 Uv).symm
  have h1 := (gexpr_on_iff hxm hUm).mp hx
  have h2 := (gexpr_on_iff hym hUm).mp hy
  have hadd : (x + y).1 = GermKit.g (j1.joint j2) (fun k => ⟨α (r1 k), xv (r1 k) + yv (r1 k)⟩) :=
    GExpr.add_spec hxm hym
  rw [gexpr_on_iff hadd hUm]
  exact (h1.and h2).mono fun k ⟨e1, e2⟩ key hk => by
    show (xv (r1 k) + yv (r1 k)) key = 0
    have hadd : (xv (r1 k) + yv (r1 k)) key = xv (r1 k) key + yv (r1 k) key := rfl
    rw [hadd, e1 key hk, e2 key hk, add_zero]

theorem expr_on_neg {A : Obj.{0}} {x : GExpr A} {U : GRegion} (hx : x.On U) : (-x).On U := by
  obtain ⟨j1, α, xv, _, hx1⟩ := GExpr.exists_rep x
  obtain ⟨j2, Uv, rfl⟩ := GermKit.g_surj _ U
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hxm := hx1.trans (GermKit.g_reidx r1 _).symm
  have hUm := (GermKit.g_reidx r2 Uv).symm
  have h1 := (gexpr_on_iff hxm hUm).mp hx
  have hneg : (-x).1 = GermKit.g (j1.joint j2) (fun k => ⟨α (r1 k), -xv (r1 k)⟩) :=
    GExpr.neg_spec hxm
  rw [gexpr_on_iff hneg hUm]
  exact h1.mono fun k e1 key hk => by
    show (-xv (r1 k)) key = 0
    have hn : (-xv (r1 k)) key = -(xv (r1 k) key) := rfl
    rw [hn, e1 key hk, neg_zero]

theorem expr_on_sub {A : Obj.{0}} {x y : GExpr A} {U : GRegion}
    (hx : x.On U) (hy : y.On U) : (x - y).On U := by
  rw [sub_eq_add_neg]; exact expr_on_add hx (expr_on_neg hy)

theorem expr_on_mono {A : Obj.{0}} {x : GExpr A} {U V : GRegion}
    (hx : x.On U) (l : U ⊆ V) : x.On V := by
  obtain ⟨j1, α, xv, _, hx1⟩ := GExpr.exists_rep x
  obtain ⟨j2, Uv, Vv, hU, hV⟩ := GermKit.pair_surj U V
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r1 k), xv (r1 k)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hUm : U = GermKit.g m (fun k => Uv (r2 k)) := hU.symm.trans (GermKit.g_reidx r2 Uv).symm
  have hVm : V = GermKit.g m (fun k => Vv (r2 k)) := hV.symm.trans (GermKit.g_reidx r2 Vv).symm
  rw [hUm, hVm] at l
  have hl := (gPred₂_g ..).mp l
  rw [gexpr_on_iff hxm hVm]
  exact ((gexpr_on_iff hxm hUm).mp hx |>.and hl).mono fun _ ⟨e1, e2⟩ key hk =>
    e1 key (fun hm => hk (e2 hm))

theorem expr_on_post {A : Obj.{0}} (x : GExpr A) (f : GSocket) (d : Hy ℝ) :
    (opAct (opPost f d) x).On (sockRange f) := by
  obtain ⟨j1, α, xv, _, hx⟩ := GExpr.exists_rep x
  obtain ⟨j2, fv, rfl⟩ := GermKit.g_surj _ f
  obtain ⟨j3, dv, hd⟩ := hy_to_g d
  let m12 := j1.joint j2; let m := m12.joint j3
  let q12 := Reidx.grow (Stage.le_joint_left m12 j3); let q3 := Reidx.grow (Stage.le_joint_right m12 j3)
  let r1 := (Reidx.grow (Stage.le_joint_left j1 j2)).comp q12
  let r2 := (Reidx.grow (Stage.le_joint_right j1 j2)).comp q12
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r1 k), xv (r1 k)⟩) := hx.trans (GermKit.g_reidx r1 _).symm
  have hfm : GermKit.g j2 fv = GermKit.g m (fun k => fv (r2 k)) := (GermKit.g_reidx r2 fv).symm
  have hdm : germEquiv ℝ d = GermKit.g m (fun k => dv (q3 k)) := hd.trans (GermKit.g_reidx q3 dv).symm
  have hact : (opAct (opPost (GermKit.g j2 fv) d) x).1 =
      GermKit.g m (fun k => ⟨α (r1 k), Alphabet.Expr.post (fv (r2 k)) (dv (q3 k)) (xv (r1 k))⟩) := by
    change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
      (GermKit.G.map₂ (fun f' d' => Alphabet.post f' d') _ _) _ = _
    rw [hfm, hdm, hxm, GermKit.G.map₂_g, GermKit.G.map₂_g]; rfl
  have hrm : sockRange (GermKit.g j2 fv) = GermKit.g m (fun k => Set.range (fv (r2 k))) := by
    unfold sockRange; rw [hfm, GermKit.G.map_g]
  rw [gexpr_on_iff hact hrm]
  exact Eventually.of_forall fun _ key hk => Alphabet.Expr.post_off _ _ _ key hk

theorem expr_on_cut_eq {A : Obj.{0}} {x : GExpr A} {U : GRegion} (hx : x.On U) :
    opAct (opCut U) x = x := by
  obtain ⟨j1, α, xv, _, hx1⟩ := GExpr.exists_rep x
  obtain ⟨j2, Uv, rfl⟩ := GermKit.g_surj _ U
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r1 k), xv (r1 k)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hUm : GermKit.g j2 Uv = GermKit.g m (fun k => Uv (r2 k)) := (GermKit.g_reidx r2 Uv).symm
  have h1 := (gexpr_on_iff hxm hUm).mp hx
  apply GExpr.ext
  change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
    (GermKit.G.map (fun U' => Alphabet.cut U') _) _ = _
  rw [hUm, hxm, GermKit.G.map_g, GermKit.G.map₂_g]
  refine GermKit.geq.mpr (h1.mono fun k hk => ?_)
  dsimp only; congr 1
  exact DFinsupp.ext (f := Alphabet.Expr.cut (Uv (r2 k)) (xv (r1 k))) (g := xv (r1 k)) fun key => by
    have hc : Alphabet.Expr.cut (Uv (r2 k)) (xv (r1 k)) key =
        if key.store ∈ Uv (r2 k) then xv (r1 k) key else 0 := Alphabet.Expr.cut_apply _ _ _
    rw [hc]
    by_cases hm : key.store ∈ Uv (r2 k)
    · exact ite_eq_left hm
    · exact (ite_eq_right hm).trans (hk key hm).symm

theorem expr_on_cut_zero {A : Obj.{0}} {x : GExpr A} {U : GRegion} (hx : x.On Uᶜ) :
    opAct (opCut U) x = 0 := by
  obtain ⟨j1, α, xv, hA, hx1⟩ := GExpr.exists_rep x
  obtain ⟨j2, Uv, rfl⟩ := GermKit.g_surj _ U
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r1 k), xv (r1 k)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hUm : GermKit.g j2 Uv = GermKit.g m (fun k => Uv (r2 k)) := (GermKit.g_reidx r2 Uv).symm
  have hCm : (GermKit.g j2 Uv)ᶜ = GermKit.g m (fun k => (Uv (r2 k))ᶜ) := by
    change GermKit.G.map (·ᶜ) _ = _; rw [hUm, GermKit.G.map_g]
  have h1 := (gexpr_on_iff hxm hCm).mp hx
  apply GExpr.ext
  change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
    (GermKit.G.map (fun U' => Alphabet.cut U') _) _ = (GExpr.zero (A := A)).1
  rw [hUm, hxm, GermKit.G.map_g, GermKit.G.map₂_g,
      GExpr.zero_spec (hA.trans (GermKit.g_reidx r1 α).symm)]
  refine GermKit.geq.mpr (h1.mono fun k hk => ?_)
  dsimp only; congr 1
  exact DFinsupp.ext (f := Alphabet.Expr.cut (Uv (r2 k)) (xv (r1 k))) (g := (0 : font.Expr (α (r1 k)))) fun key => by
    have hc : Alphabet.Expr.cut (Uv (r2 k)) (xv (r1 k)) key =
        if key.store ∈ Uv (r2 k) then xv (r1 k) key else 0 := Alphabet.Expr.cut_apply _ _ _
    rw [hc]
    by_cases hm : key.store ∈ Uv (r2 k)
    · exact (ite_eq_left hm).trans (hk key (fun hc => hc hm))
    · exact ite_eq_right hm

theorem expr_on_peek_zero {A : Obj.{0}} {x : GExpr A} {f : GSocket} (hx : x.On (sockRange f)ᶜ) :
    opAct (opPeek f) x = 0 := by
  obtain ⟨j1, α, xv, hA, hx1⟩ := GExpr.exists_rep x
  obtain ⟨j2, fv, rfl⟩ := GermKit.g_surj _ f
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r1 k), xv (r1 k)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hfm : GermKit.g j2 fv = GermKit.g m (fun k => fv (r2 k)) := (GermKit.g_reidx r2 fv).symm
  have hCm : (sockRange (GermKit.g j2 fv))ᶜ = GermKit.g m (fun k => (Set.range (fv (r2 k)))ᶜ) := by
    change GermKit.G.map (·ᶜ) (GermKit.G.map (fun f' : font.Socket => Set.range f') _) = _
    rw [hfm, GermKit.G.map_g, GermKit.G.map_g]
  have h1 := (gexpr_on_iff hxm hCm).mp hx
  apply GExpr.ext
  change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
    (GermKit.G.map (fun f' => Alphabet.peek f') _) _ = (GExpr.zero (A := A)).1
  rw [hfm, hxm, GermKit.G.map_g, GermKit.G.map₂_g,
      GExpr.zero_spec (hA.trans (GermKit.g_reidx r1 α).symm)]
  refine GermKit.geq.mpr (h1.mono fun k hk => ?_)
  dsimp only; congr 1
  exact DFinsupp.ext (f := Alphabet.Expr.peek (fv (r2 k)) (xv (r1 k))) (g := (0 : font.Expr (α (r1 k)))) fun key =>
    hk (Alphabet.Key.rename (fv (r2 k)) 0 key) (fun hc => hc ⟨key.store, rfl⟩)

theorem expr_on_post_congr {A : Obj.{0}} {x : GExpr A} {U : GRegion} (hx : x.On U)
    {f i : GSocket} (d : Hy ℝ)
    (e : ∀ j : GStore, j ∈ U → sockApp f j = sockApp i j) :
    opAct (opPost f d) x = opAct (opPost i d) x := by
  obtain ⟨j1, α, xv, _, hx1⟩ := GExpr.exists_rep x
  obtain ⟨j2, fv, iv, Uv, hf, hi, hU⟩ := triple_surj f i U
  obtain ⟨j3, dv, hd⟩ := hy_to_g d
  let m12 := j1.joint j2; let m := m12.joint j3
  let q12 := Reidx.grow (Stage.le_joint_left m12 j3); let q3 := Reidx.grow (Stage.le_joint_right m12 j3)
  let r1 := (Reidx.grow (Stage.le_joint_left j1 j2)).comp q12
  let r2 := (Reidx.grow (Stage.le_joint_right j1 j2)).comp q12
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r1 k), xv (r1 k)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hfm : f = GermKit.g m (fun k => fv (r2 k)) := hf.symm.trans (GermKit.g_reidx r2 fv).symm
  have him : i = GermKit.g m (fun k => iv (r2 k)) := hi.symm.trans (GermKit.g_reidx r2 iv).symm
  have hUm : U = GermKit.g m (fun k => Uv (r2 k)) := hU.symm.trans (GermKit.g_reidx r2 Uv).symm
  have hdm : germEquiv ℝ d = GermKit.g m (fun k => dv (q3 k)) := hd.trans (GermKit.g_reidx q3 dv).symm
  have h1 := (gexpr_on_iff hxm hUm).mp hx
  have hev : ∀ᶠ k in base m, ∀ s ∈ Uv (r2 k), fv (r2 k) s = iv (r2 k) s := by
    by_contra hn
    have hex : ∀ᶠ k in base m, ∃ s ∈ Uv (r2 k), fv (r2 k) s ≠ iv (r2 k) s := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim m))).mp
        (Eventually.of_forall fun k => Classical.em (∀ s ∈ Uv (r2 k), fv (r2 k) s = iv (r2 k) s))
      refine (hor.resolve_left hn).mono fun k hk => ?_
      push Not at hk; exact hk
    let sv : Sample → font.Store := fun k =>
      if hk : ∃ s ∈ Uv (r2 k), fv (r2 k) s ≠ iv (r2 k) s then hk.choose else ⟨default, Sum.inl 0⟩
    have hmem : GermKit.g m sv ∈ U := by
      rw [hUm]; exact (gPred₂_g ..).mpr (hex.mono fun k hk => by dsimp only [sv]; rw [dite_eq_left hk]; exact hk.choose_spec.1)
    have heq := e _ hmem
    rw [hfm, him, sockApp, sockApp, GermKit.G.map₂_g, GermKit.G.map₂_g] at heq
    obtain ⟨k, hk1, hk2⟩ := (hex.and (GermKit.geq.mp heq)).exists
    dsimp only [sv] at hk2; rw [dite_eq_left hk1] at hk2
    exact hk1.choose_spec.2 hk2
  apply GExpr.ext
  change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
    (GermKit.G.map₂ (fun f' d' => Alphabet.post f' d') _ _) _ =
    GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
    (GermKit.G.map₂ (fun f' d' => Alphabet.post f' d') _ _) _
  rw [hfm, him, hdm, hxm, GermKit.G.map₂_g, GermKit.G.map₂_g, GermKit.G.map₂_g, GermKit.G.map₂_g]
  refine GermKit.geq.mpr ((h1.and hev).mono fun k ⟨hsupp, hfi⟩ => ?_)
  dsimp only; congr 1
  have hpt : ∀ {s : Alphabet} {a : s.Target} (f1 f2 : s.Socket) (d1 : ℝ) (U1 : Set s.Store)
      (hU : ∀ x ∈ U1, f1 x = f2 x) (y : s.Expr a),
      (∀ key : s.Key, key.store ∉ U1 → y key = 0) →
      Alphabet.Expr.post f1 d1 y = Alphabet.Expr.post f2 d1 y := by
    intro s a f1 f2 d1 U1 hU y hy
    induction y using DFinsupp.induction with
    | h0 => rw [map_zero, map_zero]
    | ha key b y hky hb ih =>
      have hkU : key.store ∈ U1 := by
        by_contra hn
        have := hy key hn
        rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hky, add_zero] at this
        exact hb this
      have hy' : ∀ key' : s.Key, key'.store ∉ U1 → y key' = 0 := fun key' hn' => by
        by_cases he' : key' = key
        · subst he'; exact hky
        · have := hy key' hn'
          rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne he', zero_add] at this
          exact this
      rw [map_add, map_add, Alphabet.Expr.post_single, Alphabet.Expr.post_single, ih hy']
      congr 1
      exact congrArg (fun st => DFinsupp.single (β := fun k : s.Key => s.Coef k.tag a) ⟨key.tag, key.time + d1, st⟩ b) (hU key.store hkU)
  exact hpt (fv (r2 k)) (iv (r2 k)) (dv (q3 k)) (Uv (r2 k)) hfi (xv (r1 k)) hsupp

theorem guard_expr_see_on {A : Obj.{0}} (r : GSensor A) (d : Hy ℝ) (x : GExpr A) {U : GRegion} :
    GGuard.On {see r d x} U ↔ x.On U := by
  obtain ⟨j1, α, nsv, hnv, dv, xv, _, _, _, _, hx, he⟩ := see_rep r d x
  obtain ⟨j2, Uv, rfl⟩ := GermKit.g_surj _ U
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hxm : x.1 = GermKit.g m (fun k => ⟨α (r1 k), xv (r1 k)⟩) := hx.trans (GermKit.g_reidx r1 _).symm
  have hUm : GermKit.g j2 Uv = GermKit.g m (fun k => Uv (r2 k)) := (GermKit.g_reidx r2 Uv).symm
  have hsm : ({see r d x} : GGuard) = GermKit.g m
      (fun k => ({⟨α (r1 k), ⟨(nsv (r1 k), hnv (r1 k))⟩, dv (r1 k), xv (r1 k)⟩} : font.Guard)) := by
    change GermKit.G.map ({·}) (see r d x) = _
    rw [he, ← GermKit.g_reidx r1 _, GermKit.G.map_g]; rfl
  rw [gguard_on_iff hsm hUm, gexpr_on_iff hxm hUm]
  exact eventually_congr (Eventually.of_forall fun _ => by
    constructor
    · intro h key hk; exact h _ (Finset.mem_singleton_self _) key hk
    · intro h c hc key hk; rw [Finset.mem_singleton.mp hc]; exact h key hk)

theorem guard_on_bot {U : GRegion} : GGuard.On ⊥ U := by
  obtain ⟨j, Uv, rfl⟩ := GermKit.g_surj _ U
  have hb : (⊥ : GGuard) = GermKit.g j (fun _ => (∅ : font.Guard)) := gc_eq_g (∅ : font.Guard) j
  rw [gguard_on_iff hb rfl]
  exact Eventually.of_forall fun _ _ hc => (Finset.notMem_empty _ hc).elim

theorem guard_on_sup {g h : GGuard} {U : GRegion} :
    (g ⊔ h).On U ↔ g.On U ∧ h.On U := by
  obtain ⟨j, gv, hv, Uv, rfl, rfl, rfl⟩ := triple_surj g h U
  rw [gguard_on_iff (hg := by
        change GermKit.G.map₂ (· ∪ ·) (GermKit.g j gv) (GermKit.g j hv) = GermKit.g j (fun k => gv k ∪ hv k)
        exact GermKit.G.map₂_g ..) rfl,
      gguard_on_iff rfl rfl, gguard_on_iff rfl rfl, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun k =>
    ⟨fun h => ⟨fun c hc => h c (Finset.mem_union_left _ hc),
               fun c hc => h c (Finset.mem_union_right _ hc)⟩,
     fun ⟨h1, h2⟩ c hc => (Finset.mem_union.mp hc).elim (h1 c) (h2 c)⟩)

theorem guard_on_mono {g : GGuard} {U V : GRegion} (hg : g.On U) (l : U ⊆ V) : g.On V := by
  obtain ⟨j, gv, Uv, Vv, rfl, rfl, rfl⟩ := triple_surj g U V
  have hl := (gPred₂_g ..).mp l
  rw [gguard_on_iff rfl rfl] at hg ⊢
  exact (hg.and hl).mono fun _ ⟨h1, h2⟩ c hc key hk => h1 c hc key (fun hm => hk (h2 hm))

theorem guard_on_post (g : GGuard) (f : GSocket) (d : Hy ℝ) :
    (opLoad (opPost f d) g).On (sockRange f) := by
  obtain ⟨j1, gv, fv, rfl, rfl⟩ := GermKit.pair_surj g f
  obtain ⟨j2, dv, hd⟩ := hy_to_g d
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hgm : GermKit.g j1 gv = GermKit.g m (fun k => gv (r1 k)) := (GermKit.g_reidx r1 gv).symm
  have hfm : GermKit.g j1 fv = GermKit.g m (fun k => fv (r1 k)) := (GermKit.g_reidx r1 fv).symm
  have hdm : germEquiv ℝ d = GermKit.g m (fun k => dv (r2 k)) := hd.trans (GermKit.g_reidx r2 dv).symm
  have hlg : opLoad (opPost (GermKit.g j1 fv) d) (GermKit.g j1 gv) =
      GermKit.g m (fun k => Alphabet.Op.load (Alphabet.post (fv (r1 k)) (dv (r2 k))) (gv (r1 k))) := by
    unfold opLoad opPost; rw [hgm, hfm, hdm, GermKit.G.map₂_g, GermKit.G.map₂_g]
  have hrm : sockRange (GermKit.g j1 fv) = GermKit.g m (fun k => Set.range (fv (r1 k))) := by
    unfold sockRange; rw [hfm, GermKit.G.map_g]
  rw [gguard_on_iff hlg hrm]
  refine Eventually.of_forall fun _ c hc key hk => ?_
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc
  exact Alphabet.Expr.post_off _ _ _ key hk

theorem guard_on_cut_eq {g : GGuard} {U : GRegion} (hg : g.On U) :
    opLoad (opCut U) g = g := by
  obtain ⟨j, gv, Uv, rfl, rfl⟩ := GermKit.pair_surj g U
  rw [gguard_on_iff rfl rfl] at hg
  change GermKit.G.map₂ Alphabet.Op.load (GermKit.G.map (fun U' => Alphabet.cut U') (GermKit.g j Uv))
    (GermKit.g j gv) = GermKit.g j gv
  rw [GermKit.G.map_g, GermKit.G.map₂_g]
  refine GermKit.geq.mpr (hg.mono fun k hk => ?_)
  apply Finset.ext; intro c
  constructor
  · intro hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    have he : Alphabet.Op.claim (Alphabet.cut (Uv k)) b = b := by
      cases b with | mk t s off ex =>
      simp only [Alphabet.Op.claim, Alphabet.cut]; congr 1
      apply DFinsupp.ext; intro key
      change (if key.store ∈ Uv k then ex key else 0) = ex key
      split
      · rfl
      · rename_i hn; exact (hk _ hb key hn).symm
    rwa [he]
  · intro hc
    refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
    cases c with | mk t s off ex =>
    simp only [Alphabet.Op.claim, Alphabet.cut]; congr 1
    apply DFinsupp.ext; intro key
    change (if key.store ∈ Uv k then ex key else 0) = ex key
    split
    · rfl
    · rename_i hn; exact (hk _ hc key hn).symm

theorem guard_on_congr {g : GGuard} {U : GRegion} (hg : g.On U) {u v : GOp}
    (e : ∀ (A : Obj.{0}) (x : GExpr A), x.On U → opAct u x = opAct v x) :
    opLoad u g = opLoad v g := by
  obtain ⟨j, gv, Uv, rfl, rfl⟩ := GermKit.pair_surj g U
  obtain ⟨j2, uv, vv, hu, hv⟩ := GermKit.pair_surj u v
  let m := j.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j j2); let r2 := Reidx.grow (Stage.le_joint_right j j2)
  have hgm : GermKit.g j gv = GermKit.g m (fun k => gv (r1 k)) := (GermKit.g_reidx r1 gv).symm
  have hUm : GermKit.g j Uv = GermKit.g m (fun k => Uv (r1 k)) := (GermKit.g_reidx r1 Uv).symm
  have hum : u = GermKit.g m (fun k => uv (r2 k)) := hu.symm.trans (GermKit.g_reidx r2 uv).symm
  have hvm : v = GermKit.g m (fun k => vv (r2 k)) := hv.symm.trans (GermKit.g_reidx r2 vv).symm
  have h1 := (gguard_on_iff hgm hUm).mp hg
  have hev : ∀ᶠ k in base m, ∀ c ∈ gv (r1 k), Alphabet.Op.claim (uv (r2 k)) c = Alphabet.Op.claim (vv (r2 k)) c := by
    by_contra hn
    have hex : ∀ᶠ k in base m, ∃ c ∈ gv (r1 k), Alphabet.Op.claim (uv (r2 k)) c ≠ Alphabet.Op.claim (vv (r2 k)) c := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim m))).mp
        (Eventually.of_forall fun k => Classical.em (∀ c ∈ gv (r1 k), Alphabet.Op.claim (uv (r2 k)) c = Alphabet.Op.claim (vv (r2 k)) c))
      refine (hor.resolve_left hn).mono fun k hk => ?_
      push Not at hk; exact hk
    let cv : Sample → font.Claim := fun k =>
      if hk : ∃ c ∈ gv (r1 k), Alphabet.Op.claim (uv (r2 k)) c ≠ Alphabet.Op.claim (vv (r2 k)) c
      then hk.choose else ⟨PUnit, ⟨(0, 0)⟩, 0, 0⟩
    have hcm : ∀ᶠ k in base m, cv k ∈ gv (r1 k) :=
      hex.mono fun k hk => by dsimp only [cv]; rw [dite_eq_left hk]; exact hk.choose_spec.1
    let A : Obj.{0} := Obj.ofToken (GermKit.g m fun k => (cv k).target)
    let x : GExpr A := ⟨GermKit.g m fun k => ⟨(cv k).target, (cv k).expr⟩, (Obj.token_ofToken _).symm⟩
    have hxU : x.On (GermKit.g j Uv) :=
      (gexpr_on_iff (j := m) rfl hUm).mpr ((h1.and hcm).mono fun k ⟨h1k, h2k⟩ => h1k _ h2k)
    have heq := e A x hxU
    have heq1 := congrArg Subtype.val heq
    change GermKit.G.map₂ (fun (u' : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u' p.1 p.2⟩ : Σ a : Type, font.Expr a)) u x.1 =
      GermKit.G.map₂ (fun (v' : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, v' p.1 p.2⟩ : Σ a : Type, font.Expr a)) v x.1 at heq1
    rw [hum, hvm, GermKit.G.map₂_g, GermKit.G.map₂_g] at heq1
    obtain ⟨k, hk1, hk2⟩ := (hex.and (GermKit.geq.mp heq1)).exists
    have hcv : cv k = hk1.choose := dite_eq_left hk1
    have hne : Alphabet.Op.claim (uv (r2 k)) (cv k) ≠ Alphabet.Op.claim (vv (r2 k)) (cv k) := by
      rw [hcv]; exact hk1.choose_spec.2
    apply hne
    have hclaim : ∀ (u1 u2 : font.Op) (c : font.Claim),
        (⟨c.target, u1 c.target c.expr⟩ : Σ a : Type, font.Expr a) = ⟨c.target, u2 c.target c.expr⟩ →
        Alphabet.Op.claim u1 c = Alphabet.Op.claim u2 c := by
      rintro u1 u2 ⟨t, s, off, ex⟩ h
      simp only [Alphabet.Op.claim]
      congr 1
      exact eq_of_heq ((Sigma.mk.injEq ..).mp h).2
    exact hclaim _ _ _ hk2
  change GermKit.G.map₂ Alphabet.Op.load u (GermKit.g j gv) =
    GermKit.G.map₂ Alphabet.Op.load v (GermKit.g j gv)
  rw [hum, hvm, hgm, GermKit.G.map₂_g, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (hev.mono fun k hk => Finset.image_congr hk)

/-! ## 3. `GFinset` Lightness, `GMessage`, `GOwner`, `GBoard` (`Decode`, `Board`, `Generic`) -/

abbrev GFinset (α : Type 1) := GermKit.G (Finset α)

def gCard {α : Type 1} (s : GFinset α) : Hy ℕ :=
  let p := GermKit.g_surj _ s
  (germEquiv ℕ).symm (GermKit.g p.choose fun k => (p.choose_spec.choose k).card)

theorem gCard_g {α : Type 1} (j : Stage) (v : Sample → Finset α) :
    gCard (GermKit.g j v) = germ j (fun k => (v k).card) := by
  dsimp only [gCard]
  generalize_proofs p
  let j0 := p.choose; let v0 := p.choose_spec.choose
  have h0 : GermKit.g j0 v0 = GermKit.g j v := p.choose_spec.choose_spec
  apply (germEquiv ℕ).injective
  rw [show germEquiv ℕ ((germEquiv ℕ).symm _) = _ from (germEquiv ℕ).apply_symm_apply _,
      show germEquiv ℕ (germ j _) = GermKit.g j _ from (germEquiv ℕ).apply_symm_apply _]
  let m := j0.joint j
  let r0 := Reidx.grow (Stage.le_joint_left j0 j)
  let r1 := Reidx.grow (Stage.le_joint_right j0 j)
  have he := GermKit.geq.mp ((GermKit.g_reidx r0 v0).trans (h0.trans (GermKit.g_reidx r1 v).symm))
  rw [← GermKit.g_reidx r0 (fun k => (v0 k).card), ← GermKit.g_reidx r1 (fun k => (v k).card)]
  exact GermKit.geq.mpr (he.mono fun _ hk => congrArg Finset.card hk)

def GLight {α : Type 1} (G : Scale) (s : GFinset α) : Prop :=
  G.Mod (hnatToReal (gCard s))

def GMessage : Type 1 := GermKit.G font.Message

def ownerLevel (j : GOwner) : Hy ℕ :=
  let p := GermKit.g_surj _ j
  (germEquiv ℕ).symm (GermKit.g p.choose fun k => (p.choose_spec.choose k).level)

def ownerNonce (j : GOwner) : Hy ℕ :=
  let p := GermKit.g_surj _ j
  (germEquiv ℕ).symm (GermKit.g p.choose fun k => (p.choose_spec.choose k).nonce)

def ownerSocket (j : GOwner) : GSocket :=
  GermKit.G.map Alphabet.Owner.socket j

def boardArea (D : GBoard) : GRegion :=
  GermKit.G.map (fun Dv : font.Board => {x : font.Store | x.owner ∈ Dv}) D

def ownerArea (j : GOwner) : GRegion :=
  GermKit.G.map (fun jv : font.Owner => {x : font.Store | x.owner = jv}) j

theorem owner_socket_in (j : GOwner) : sockRange (ownerSocket j) ⊆ ownerArea j := by
  obtain ⟨k, jv, rfl⟩ := GermKit.g_surj _ j
  unfold sockRange ownerSocket ownerArea
  rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ _ ⟨_, hx⟩ => by rw [← hx]; rfl)

theorem board_area_mono {D E : GBoard} (l : GPred₂ (· ⊆ ·) D E) : boardArea D ⊆ boardArea E := by
  obtain ⟨j, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold boardArea; rw [GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp l).mono fun _ h _ hx => h hx)

theorem owner_apart {i j : GOwner} (n : i ≠ j) : sockApart (ownerSocket i) (ownerSocket j) := by
  obtain ⟨k, iv, jv, rfl, rfl⟩ := GermKit.pair_surj i j
  have hne : ∀ᶠ t in base k, iv t ≠ jv t := by
    by_contra h
    have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
      (Eventually.of_forall fun t => Classical.em (iv t = jv t))
    exact n (GermKit.geq.mpr (hor.resolve_right h))
  unfold sockApart ownerSocket; rw [GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr (hne.mono fun t ht _ ⟨x, hx⟩ ⟨y, hy⟩ =>
    ht (congrArg Alphabet.Store.owner (hx.trans hy.symm)))

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F03StdFontLocalAndSupport
-- ===== end Conjectures.Bsd.OraclePlateProof.F03StdFontLocalAndSupport =====
