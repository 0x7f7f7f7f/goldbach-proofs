import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP08StdFont1

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP09StdFont2

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.F04StdFontMarketAndCard`
- `Conjectures.Bsd.OraclePlateProof.F04bStdFontCardAndToll`
- `Conjectures.Bsd.OraclePlateProof.F05StdFontBoardAndModel`
- `Conjectures.Bsd.OraclePlateProof.F05bHObjFixed`
- `Conjectures.Bsd.OraclePlateProof.F05cPlateFixed`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.F04StdFontMarketAndCard =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Clean verbatim `Obs.Vanish` helpers, `GBudget`, `GStable`, `GMarket`,
`SSA` (`mix`, `ssa`, `delta`, `shrink`, `chain`), `Knows`, `Action`,
`GCard`, and `toll` (`toll_pair`, `toll_at`, `toll_nonneg`, `cross_comm`,
`skew`, `toll_into`, `toll_shrink`, `toll_free`) over `std font`.
Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Budget,Market,SSA,Entail,EntailLinear,Action,Card,Toll,Solution}.lean
-/

noncomputable section F04StdFontMarketAndCard

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

/-! ## 0. `Obs.Vanish` Algebra Helpers -/

theorem rVal_zero_neg {G : Scale} : G.Negligible (rVal (0 : G.R)) := by
  have he : G.mkR (rVal (0 : G.R)) (rVal_mod 0) = G.mkR 0 G.mod_zero := mkR_rVal 0
  simpa only [sub_zero] using (Scale.mkR_eq_iff _ _).mp he

theorem rVal_add_neg {G : Scale} (x y : G.R) :
    G.Negligible (rVal (x + y) - (rVal x + rVal y)) := by
  have he : G.mkR (rVal (x + y)) (rVal_mod (x + y)) =
      G.mkR (rVal x + rVal y) (G.mod_add (rVal_mod x) (rVal_mod y)) := by
    rw [mkR_rVal]
    change x + y = G.mkR (rVal x) (rVal_mod x) + G.mkR (rVal y) (rVal_mod y)
    rw [mkR_rVal, mkR_rVal]
  exact (Scale.mkR_eq_iff _ _).mp he

theorem rVal_neg_neg {G : Scale} (x : G.R) :
    G.Negligible (rVal (-x) + rVal x) := by
  have he : G.mkR (rVal (-x)) (rVal_mod (-x)) = G.mkR (-rVal x) (G.mod_neg (rVal_mod x)) := by
    rw [mkR_rVal]
    change -x = -(G.mkR (rVal x) (rVal_mod x))
    rw [mkR_rVal]
  simpa only [sub_neg_eq_add] using (Scale.mkR_eq_iff _ _).mp he

theorem scale_base_le {D G : Scale} (h : D ≤ G) :
    ∃ c : ℕ, max 2 |D.v| ≤ max 2 |G.v| ^ c := by
  obtain ⟨n, hn⟩ := h
  change |D.v| ≤ max 2 |G.v| ^ n * |1| at hn
  rw [abs_one, mul_one] at hn
  have hB1 : (1 : Hy ℝ) ≤ max 2 |G.v| := le_trans (by norm_num) (le_max_left _ _)
  have hB2 : (2 : Hy ℝ) ≤ max 2 |G.v| := le_max_left _ _
  refine ⟨n + 1, max_le ?_ (hn.trans (pow_le_pow_right₀ hB1 (Nat.le_succ n)))⟩
  exact hB2.trans (by
    simpa [pow_one] using pow_le_pow_right₀ hB1 (Nat.succ_le_succ (Nat.zero_le n)))

theorem rVal_unit_not_neg {G : Scale} (o : Obs G) : ¬ G.Negligible (rVal o.unit) := fun hn => by
  have he : o.unit = 0 := by
    rw [← mkR_rVal o.unit]
    exact (Scale.mkR_eq_iff (rVal_mod o.unit) G.mod_zero).mpr (by simpa only [sub_zero] using hn)
  exact (ne_of_gt o.pos) he

theorem neg_to_much {G : Scale} (o : Obs G) {z : Hy ℝ} (hz : G.Negligible z) :
    Much o.q.v z (rVal o.unit) := by
  intro ⟨k, hk⟩
  obtain ⟨m, hm⟩ := not_not.mp (rVal_unit_not_neg o)
  obtain ⟨c, hc⟩ := scale_base_le o.le
  change |1| ≤ max 2 |G.v| ^ m * |rVal o.unit| at hm
  change |rVal o.unit| ≤ max 2 |o.q.v| ^ k * |z| at hk
  have hB : (0 : Hy ℝ) ≤ max 2 |G.v| := le_trans (by norm_num) (le_max_left _ _)
  have hqB : (0 : Hy ℝ) ≤ max 2 |o.q.v| := le_trans (by norm_num) (le_max_left _ _)
  refine hz ⟨m + c * k, ?_⟩
  rw [pow_add, pow_mul, mul_assoc]
  exact hm.trans (mul_le_mul_of_nonneg_left
    (hk.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hqB hc k) (abs_nonneg z)))
    (pow_nonneg hB m))

theorem much_add {g z w u : Hy ℝ} (hz : Much g z u) (hw : Much g w u) :
    Much g (z + w) u := by
  intro ⟨n, hn⟩
  have hB2 : (2 : Hy ℝ) ≤ max 2 |g| := le_max_left _ _
  have hB1 : (1 : Hy ℝ) ≤ max 2 |g| := le_trans (by norm_num) hB2
  have h1 : max 2 |g| ^ (n + 1) * |z| < |u| := by
    by_contra hge; exact hz ⟨n + 1, le_of_not_gt hge⟩
  have h2 : max 2 |g| ^ (n + 1) * |w| < |u| := by
    by_contra hge; exact hw ⟨n + 1, le_of_not_gt hge⟩
  have hlow : 2 * |u| ≤ max 2 |g| ^ (n + 1) * |z + w| := by
    calc 2 * |u|
        ≤ max 2 |g| * (max 2 |g| ^ n * |z + w|) :=
          mul_le_mul hB2 hn (abs_nonneg u) (by linarith)
      _ = max 2 |g| ^ (n + 1) * |z + w| := by rw [pow_succ']; ring
  have hhi : max 2 |g| ^ (n + 1) * |z + w| ≤
      max 2 |g| ^ (n + 1) * |z| + max 2 |g| ^ (n + 1) * |w| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le z w) (pow_nonneg (by linarith) _)
  linarith

theorem vanish_zero {G : Scale} (o : Obs G) : o.Vanish 0 :=
  neg_to_much o rVal_zero_neg

theorem vanish_add {G : Scale} {o : Obs G} {x y : G.R} (hx : o.Vanish x) (hy : o.Vanish y) :
    o.Vanish (x + y) := by
  have h := much_add (much_add hx hy) (neg_to_much o (rVal_add_neg x y))
  have heq : rVal x + rVal y + (rVal (x + y) - (rVal x + rVal y)) = rVal (x + y) := by ring
  rwa [heq] at h

theorem vanish_neg {G : Scale} {o : Obs G} {x : G.R} (hx : o.Vanish x) :
    o.Vanish (-x) := by
  have hx' : Much o.q.v (-rVal x) (rVal o.unit) := fun ⟨n, hn⟩ =>
    hx ⟨n, by simpa only [abs_neg] using hn⟩
  have h := much_add hx' (neg_to_much o (rVal_neg_neg x))
  have heq : -rVal x + (rVal (-x) + rVal x) = rVal (-x) := by ring
  rwa [heq] at h

theorem vanish_sub {G : Scale} {o : Obs G} {x y : G.R} (hx : o.Vanish x) (hy : o.Vanish y) :
    o.Vanish (x - y) := by
  rw [sub_eq_add_neg]; exact vanish_add hx (vanish_neg hy)

theorem vanish_of_le {G : Scale} {o : Obs G} {x y : G.R}
    (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : o.Vanish y) : o.Vanish x := by
  have hx_neg : G.Negligible (max (0 - rVal x) 0) := by
    have h0' : G.mkR 0 G.mod_zero ≤ G.mkR (rVal x) (rVal_mod x) := by rwa [mkR_rVal]
    exact h0'
  have hxy_neg : G.Negligible (max (rVal x - rVal y) 0) := by
    have h1' : G.mkR (rVal x) (rVal_mod x) ≤ G.mkR (rVal y) (rVal_mod y) := by rwa [mkR_rVal, mkR_rVal]
    exact h1'
  have habs : |rVal x| ≤ |rVal y| + (max (0 - rVal x) 0 + max (rVal x - rVal y) 0) := by
    rcases le_or_gt 0 (rVal x) with hpx | hnx
    · rw [abs_of_nonneg hpx]
      have h1 : rVal x - rVal y ≤ max (rVal x - rVal y) 0 := le_max_left _ _
      have h2 : rVal y ≤ |rVal y| := le_abs_self _
      have h3 : 0 ≤ max (0 - rVal x) 0 := le_max_right _ _
      linarith
    · rw [abs_of_neg hnx]
      have h1 : 0 - rVal x ≤ max (0 - rVal x) 0 := le_max_left _ _
      have h2 : 0 ≤ |rVal y| := abs_nonneg _
      have h3 : 0 ≤ max (rVal x - rVal y) 0 := le_max_right _ _
      linarith
  have hz : Much o.q.v (max (0 - rVal x) 0 + max (rVal x - rVal y) 0) (rVal o.unit) :=
    neg_to_much o (Scale.negligible_add hx_neg hxy_neg)
  have hy_abs : Much o.q.v |rVal y| (rVal o.unit) := fun ⟨n, hn⟩ =>
    hy ⟨n, by simpa only [abs_abs] using hn⟩
  have hsum := much_add hy_abs hz
  intro ⟨n, hn⟩
  have h1 : 0 ≤ max (0 - rVal x) 0 + max (rVal x - rVal y) 0 := by
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  exact hsum ⟨n, hn.trans (mul_le_mul_of_nonneg_left
    (habs.trans (by rw [abs_of_nonneg (add_nonneg (abs_nonneg _) h1)]))
    (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _))⟩

theorem vanish_of_top {G : Scale} (o : Obs G) {x : G.R} (hx : (⊤ : Obs G).Vanish x) :
    o.Vanish x := by
  rw [vanish_top.mp hx]; exact vanish_zero o

/-! ## 1. `GBudget` & `Stable` (`Engine/Budget.lean`, `EntailLinear.lean`) -/

/-- Limits for sensors, expressions, and guards over `std font`. -/
structure GBudget (G : Scale) where
  sense : ∀ {A : Obj.{0}}, GSensor A → Prop
  Good : ∀ {A : Obj.{0}}, GExpr A → Prop
  good_zero : ∀ {A : Obj.{0}}, Good (0 : GExpr A)
  good_add : ∀ {A : Obj.{0}} {x y : GExpr A}, Good x → Good y → Good (x + y)
  good_neg : ∀ {A : Obj.{0}} {x : GExpr A}, Good x → Good (-x)
  good_cut : ∀ {A : Obj.{0}} {x : GExpr A} (U : GRegion), Good x → Good (opAct (opCut U) x)
  good_post : ∀ {A : Obj.{0}} {x : GExpr A} (f : GSocket) {d : Hy ℝ},
    G.Mod d → Good x → Good (opAct (opPost f d) x)
  good_peek : ∀ {A : Obj.{0}} {x : GExpr A} (f : GSocket), Good x → Good (opAct (opPeek f) x)
  Ok : GGuard → Prop
  ok_light : ∀ {g : GGuard}, Ok g → GLight G g
  ok_bot : Ok ⊥
  ok_sup : ∀ {g h : GGuard}, Ok g → Ok h → Ok (g ⊔ h)
  ok_down : ∀ {g h : GGuard}, Ok g → h ≤ g → Ok h
  ok_see : ∀ {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} {x : GExpr A},
    Ok {see r d x} ↔ sense r ∧ G.Mod d ∧ Good x
  ok_load : ∀ {g : GGuard} (u : GOp), Ok g →
    (∀ {A : Obj.{0}} {x : GExpr A}, Good x → Good (opAct u x)) → Ok (opLoad u g)
  ok_shift : ∀ {g : GGuard} {d : Hy ℝ}, Ok g → G.Mod d → Ok (guardShift g d)
  ok_mem_see : ∀ {g : GGuard} {c : GClaim}, Ok g → c ∈ g →
    ∃ (A : Obj.{0}) (r : GSensor A) (d : Hy ℝ) (x : GExpr A),
      see r d x = c ∧ sense r ∧ G.Mod d ∧ Good x

namespace GBudget

variable {G : Scale} {B : GBudget G}

theorem good_sub {A : Obj.{0}} {x y : GExpr A} (hx : B.Good x) (hy : B.Good y) :
    B.Good (x - y) := by
  rw [sub_eq_add_neg]; exact B.good_add hx (B.good_neg hy)

theorem good_inPlug {A : Obj.{0}} {x : GExpr A} (hx : B.Good x) (f : GSocket) :
    B.Good (opAct (plug f) x) :=
  B.good_post f G.mod_zero hx

theorem ok_inPlug {g : GGuard} (hg : B.Ok g) (f : GSocket) :
    B.Ok (opLoad (plug f) g) :=
  B.ok_load (plug f) hg (fun hx => B.good_inPlug hx f)

theorem ok_move {g : GGuard} (hg : B.Ok g) (f : GSocket) {d : Hy ℝ} (md : G.Mod d) :
    B.Ok (guardMove g f d) :=
  B.ok_shift (B.ok_load (opPost f d) hg (fun hx => B.good_post f md hx)) md

theorem see_ok {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} {x : GExpr A}
    (hr : B.sense r) (md : G.Mod d) (hx : B.Good x) : B.Ok {see r d x} :=
  B.ok_see.mpr ⟨hr, md, hx⟩

end GBudget

/-- Operation preserves `GBudget.Good`. -/
def GStable {G : Scale} (B : GBudget G) (u : GOp) : Prop :=
  ∀ {A : Obj.{0}} {x : GExpr A}, B.Good x → B.Good (opAct u x)

namespace GStable

variable {G : Scale} {B : GBudget G} {u v : GOp}

theorem load (su : GStable B u) {g : GGuard} (hg : B.Ok g) : B.Ok (opLoad u g) :=
  B.ok_load u hg (fun hx => su hx)

theorem zero : GStable B 0 := fun _ => by rw [opAct_zero]; exact B.good_zero
theorem one : GStable B 1 := fun hx => by rw [opAct_one]; exact hx
theorem add (su : GStable B u) (sv : GStable B v) : GStable B (u + v) := fun hx => by
  rw [opAct_add]; exact B.good_add (su hx) (sv hx)
theorem neg (su : GStable B u) : GStable B (-u) := fun hx => by
  rw [opAct_neg]; exact B.good_neg (su hx)
theorem sub (su : GStable B u) (sv : GStable B v) : GStable B (u - v) := fun hx => by
  rw [opAct_sub]; exact GBudget.good_sub (su hx) (sv hx)
theorem mul (su : GStable B u) (sv : GStable B v) : GStable B (u * v) := fun hx => by
  rw [opAct_mul]; exact su (sv hx)
theorem post (f : GSocket) {d : Hy ℝ} (md : G.Mod d) : GStable B (opPost f d) :=
  fun hx => B.good_post f md hx
theorem plug (f : GSocket) : GStable B (StdEngine.plug f) := fun hx => GBudget.good_inPlug hx f
theorem peek (f : GSocket) : GStable B (opPeek f) := fun hx => B.good_peek f hx
theorem cut (U : GRegion) : GStable B (opCut U) := fun hx => B.good_cut U hx

end GStable

/-! ## 2. `tilt`, `GMarket`, `SSA`, `Knows`, `Action`, `GCard`, `toll` -/

/-- Tilt operator `1 + u * peek f`. -/
def tilt (f : GSocket) (u : GOp) : GOp := 1 + u * opPeek f

theorem tilt_zero (f : GSocket) : tilt f 0 = 1 := by
  unfold tilt
  obtain ⟨j, fv, rfl⟩ := GermKit.g_surj _ f
  change GermKit.G.map₂ (· + ·) (GermKit.gc font.Op (fun _ => AddMonoidHom.id _))
    (GermKit.G.map₂ (fun (a b : font.Op) t => (a t).comp (b t)) (GermKit.gc font.Op 0) _) =
    GermKit.gc font.Op (fun _ => AddMonoidHom.id _)
  rw [gc_eq_g (0 : font.Op) j, gc_eq_g (fun _ => AddMonoidHom.id _ : font.Op) j]
  unfold opPeek; simp only [GermKit.G.map_g, GermKit.G.map₂_g]
  refine GermKit.geq.mpr (Eventually.of_forall fun _ => ?_)
  funext a; apply AddMonoidHom.ext; intro x; simp

theorem opAct_app_zero {A : Obj.{0}} (u : GOp) : opAct u (0 : GExpr A) = 0 := by
  obtain ⟨j1, uv, hu⟩ := GermKit.g_surj _ u
  obtain ⟨j2, α, hA⟩ := obj_single_tok A
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hum : u = GermKit.g m (fun k => uv (r1 k)) := hu.symm.trans (GermKit.g_reidx r1 uv).symm
  have h0m : (0 : GExpr A).1 = GermKit.g m (fun k => ⟨α (r2 k), (0 : font.Expr (α (r2 k)))⟩) :=
    GExpr.zero_spec (hA.trans (GermKit.g_reidx r2 α).symm)
  apply GExpr.ext
  change GermKit.G.map₂ (fun (u' : font.Op) (p : Σ t : Type, font.Expr t) => (⟨p.1, u' p.1 p.2⟩ : Σ t : Type, font.Expr t)) u (0 : GExpr A).1 = (0 : GExpr A).1
  rw [hum, h0m, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => by dsimp only; congr 1; exact map_zero ..)

theorem opAct_tilt_plug {A : Obj.{0}} (f : GSocket) (u : GOp) (x : GExpr A) :
    opAct (tilt f u * plug f) x = opAct (plug f + u) x := by
  rw [opAct_mul, tilt, opAct_add, opAct_one, opAct_mul, opAct_add,
      show opAct (opPeek f) (opAct (plug f) x) = x by
        rw [← opAct_mul, plug, opPeek_post, opAct_one]]

theorem opAct_tilt_off {A : Obj.{0}} {f : GSocket} {x : GExpr A}
    (hx : x.On (sockRange f)ᶜ) (u : GOp) : opAct (tilt f u) x = x := by
  rw [tilt, opAct_add, opAct_one, opAct_mul, expr_on_peek_zero hx, opAct_app_zero, add_zero]

theorem opAct_map_add {A : Obj.{0}} (w : GOp) (a b : GExpr A) :
    opAct w (a + b) = opAct w a + opAct w b := by
  obtain ⟨j1, α, av, bv, _, ha, hb⟩ := GExpr.pair_rep a b
  obtain ⟨j2, wv, hw⟩ := GermKit.g_surj _ w
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have ham : a.1 = GermKit.g m (fun k => (⟨α (r1 k), av (r1 k)⟩ : Σ t : font.Target, font.Expr t)) :=
    ha.trans (GermKit.g_reidx r1 _).symm
  have hbm : b.1 = GermKit.g m (fun k => (⟨α (r1 k), bv (r1 k)⟩ : Σ t : font.Target, font.Expr t)) :=
    hb.trans (GermKit.g_reidx r1 _).symm
  have hwm : w = GermKit.g m (fun k => wv (r2 k)) :=
    hw.symm.trans (GermKit.g_reidx r2 wv).symm
  apply GExpr.ext
  have h1 : (opAct w a).1 = GermKit.g m (fun k => (⟨α (r1 k), wv (r2 k) (α (r1 k)) (av (r1 k))⟩ : Σ t : font.Target, font.Expr t)) := by
    change GermKit.G.map₂ (fun (u' : font.Op) (p : Σ t : font.Target, font.Expr t) => (⟨p.1, u' p.1 p.2⟩ : Σ t : font.Target, font.Expr t)) w a.1 = _
    rw [hwm, ham, GermKit.G.map₂_g]
  have h2 : (opAct w b).1 = GermKit.g m (fun k => (⟨α (r1 k), wv (r2 k) (α (r1 k)) (bv (r1 k))⟩ : Σ t : font.Target, font.Expr t)) := by
    change GermKit.G.map₂ (fun (u' : font.Op) (p : Σ t : font.Target, font.Expr t) => (⟨p.1, u' p.1 p.2⟩ : Σ t : font.Target, font.Expr t)) w b.1 = _
    rw [hwm, hbm, GermKit.G.map₂_g]
  have hab : (a + b).1 = GermKit.g m (fun k => (⟨α (r1 k), av (r1 k) + bv (r1 k)⟩ : Σ t : font.Target, font.Expr t)) :=
    GExpr.add_spec ham hbm
  have h12 : (opAct w (a + b)).1 = GermKit.g m (fun k => (⟨α (r1 k), wv (r2 k) (α (r1 k)) (av (r1 k) + bv (r1 k))⟩ : Σ t : font.Target, font.Expr t)) := by
    change GermKit.G.map₂ (fun (u' : font.Op) (p : Σ t : font.Target, font.Expr t) => (⟨p.1, u' p.1 p.2⟩ : Σ t : font.Target, font.Expr t)) w (a + b).1 = _
    rw [hwm, hab, GermKit.G.map₂_g]
  have hstep : GermKit.g m (fun k => (⟨α (r1 k), wv (r2 k) (α (r1 k)) (av (r1 k) + bv (r1 k))⟩ : Σ t : font.Target, font.Expr t)) =
      GermKit.g m (fun k => (⟨α (r1 k), wv (r2 k) (α (r1 k)) (av (r1 k)) + wv (r2 k) (α (r1 k)) (bv (r1 k))⟩ : Σ t : font.Target, font.Expr t)) :=
    GermKit.geq.mpr (Eventually.of_forall fun k =>
      congrArg (Sigma.mk (α (r1 k))) (map_add (wv (r2 k) (α (r1 k))) (av (r1 k)) (bv (r1 k))))
  exact h12.trans (hstep.trans (GExpr.add_spec h1 h2).symm)

theorem sockApart_sub {f i : GSocket} (h : sockApart f i) :
    sockRange f ⊆ (sockRange i)ᶜ := by
  obtain ⟨j, fv, iv, rfl, rfl⟩ := GermKit.pair_surj f i
  change GPred₂ (fun fv' iv' : font.Socket => Set.range fv' ⊆ (Set.range iv')ᶜ) _ _ at h
  unfold sockRange
  change GPred₂ (fun (U' V' : Set font.Store) => U' ⊆ V')
    (GermKit.G.map (fun fv' : font.Socket => Set.range fv') (GermKit.g j fv))
    (GermKit.G.map (·ᶜ) (GermKit.G.map (fun iv' : font.Socket => Set.range iv') (GermKit.g j iv)))
  rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr ((gPred₂_g ..).mp h)

theorem gc_zero_eq_g (j : Stage) :
    GermKit.gc ℝ (0 : ℝ) = GermKit.g j (fun _ => (0 : ℝ)) :=
  (GermKit.g_reidx (Reidx.grow (⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
    Eventually.of_forall fun w => by
      change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
        Sample.mk (Plane.trim Plane.Stage.first w.head) 0
      rw [Plane.trim_trim (Nat.zero_le _)]⟩ : Stage.first ≤ j)) (fun _ => (0 : ℝ))).symm

theorem region_univ_on_expr {A : Obj.{0}} (x : GExpr A) :
    x.On (GermKit.gc (Set font.Store) Set.univ) := by
  obtain ⟨j, α, xv, _, hx⟩ := GExpr.exists_rep x
  rw [gexpr_on_iff hx (gc_eq_g Set.univ j)]
  exact Eventually.of_forall fun _ _ hk => (hk (Set.mem_univ _)).elim

theorem region_univ_on_guard (g : GGuard) :
    g.On (GermKit.gc (Set font.Store) Set.univ) := by
  obtain ⟨j, gv, rfl⟩ := GermKit.g_surj _ g
  rw [gguard_on_iff rfl (gc_eq_g Set.univ j)]
  exact Eventually.of_forall fun _ _ _ _ hk => (hk (Set.mem_univ _)).elim

theorem guard_load_tilt_plug (f : GSocket) (u : GOp) (g : GGuard) :
    opLoad (tilt f u * plug f) g = opLoad (plug f + u) g :=
  guard_on_congr (region_univ_on_guard g) fun _ x _ => opAct_tilt_plug f u x

theorem guard_load_tilt_off {f : GSocket} {g : GGuard} (hg : g.On (sockRange f)ᶜ) (u : GOp) :
    opLoad (tilt f u) g = g :=
  (guard_on_congr hg fun _ x hx => by
    rw [opAct_tilt_off hx u, opAct_one]).trans (opLoad_one g)

/-- Finite-length price calculus on admissible guards over `std font`. -/
structure GMarket {G : Scale} (B : GBudget G) where
  cost : GGuard → G.R
  cost_empty : cost ⊥ = 0
  mono : ∀ {g h : GGuard}, B.Ok h → g ≤ h → cost g ≤ cost h
  null : ∀ {g : GGuard}, B.Ok g → ∀ {A : Obj.{0}} {r : GSensor A}, B.sense r →
    ∀ {d : Hy ℝ}, G.Mod d → cost (g ⊔ {see r d 0}) ≤ cost g
  diff : ∀ {g : GGuard}, B.Ok g → ∀ {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} {x y : GExpr A},
    see r d x ∈ g → see r d y ∈ g → cost (g ⊔ {see r d (x - y)}) ≤ cost g
  earlier : ∀ {g : GGuard}, B.Ok g → ∀ {A : Obj.{0}} {r : GSensor A} {d e : Hy ℝ} {x : GExpr A},
    see r d x ∈ g → G.Mod e → e ≤ d → cost (g ⊔ {see r e x}) ≤ cost g
  close : ∀ {A : Obj.{0}} {r : GSensor A}, B.sense r → ∀ {d : Hy ℝ}, G.Tiny d →
    ∀ {x : GExpr A}, B.Good x → cost {see r 0 x} ≤ cost {see r d x}
  triangle : ∀ {g h : GGuard}, B.Ok g → B.Ok h → ∀ {U : GRegion}, g.On Uᶜ →
    cost g + cost (opLoad (opCut U) h) ≤ cost (g ⊔ h)
  separate : ∀ {g h : GGuard}, B.Ok g → B.Ok h → ∀ {U : GRegion}, g.On U → h.On Uᶜ →
    cost (g ⊔ h) = cost g + cost h
  move : ∀ {g : GGuard}, B.Ok g → ∀ (f : GSocket) {d : Hy ℝ}, G.Mod d →
    cost (guardMove g f d) = cost g
  shear : ∀ {g : GGuard}, B.Ok g → ∀ {f i : GSocket}, sockApart f i →
    ∀ {d : Hy ℝ}, G.Mod d → 0 ≤ d →
      cost (opLoad (1 + opPost i d * opPeek f) g) ≤ cost g ∧
      cost (opLoad (1 - opPost i d * opPeek f) g) ≤ cost g
  receipt : ∀ {g h : GGuard}, B.Ok g → B.Ok h →
    (∀ c ∈ h, ∀ k, B.Ok k → g ≤ k → cost (k ⊔ {c}) ≤ cost k) →
    cost (g ⊔ h) = cost g

namespace GMarket

variable {G : Scale} {B : GBudget G} (M : GMarket B)

theorem inPlug {g : GGuard} (hg : B.Ok g) (f : GSocket) :
    M.cost (opLoad (plug f) g) = M.cost g := by
  have h := M.move hg f G.mod_zero
  have hs : guardShift (opLoad (plug f) g) 0 = opLoad (plug f) g := by
    obtain ⟨j, gv, hgv⟩ := GermKit.g_surj _ (opLoad (plug f) g)
    rw [← hgv]; unfold guardShift
    rw [show germEquiv ℝ (0 : Hy ℝ) = GermKit.g j (fun _ => (0 : ℝ)) from by
      rw [show (0 : Hy ℝ) = std 0 from rfl, germEquiv_std]; exact gc_zero_eq_g j]
    rw [GermKit.G.map₂_g]
    refine GermKit.geq.mpr (Eventually.of_forall fun k => ?_)
    have hi : @Alphabet.Claim.shift font 0 = id := by funext c; cases c; simp [Alphabet.Claim.shift]
    change Finset.image (Alphabet.Claim.shift 0) (gv k) = gv k
    rw [hi, Finset.image_id]
  unfold guardMove at h
  rw [show opPost f 0 = plug f from rfl, hs] at h
  exact h

/-- Conditional price. -/
def delta (g h : GGuard) : G.R := M.cost (g ⊔ h) - M.cost g

theorem nonneg {g h : GGuard} (hg : B.Ok g) (hh : B.Ok h) : 0 ≤ M.delta g h :=
  sub_nonneg.mpr (M.mono (B.ok_sup hg hh) le_sup_left)

theorem chain (g h k : GGuard) :
    M.delta g (h ⊔ k) = M.delta g h + M.delta (g ⊔ h) k := by
  unfold delta; rw [sup_assoc]; ring

theorem delta_mono {g h k : GGuard} (hg : B.Ok g) (hh : B.Ok h) (l : k ≤ h) :
    M.delta g k ≤ M.delta g h :=
  sub_le_sub (M.mono (B.ok_sup hg hh) (sup_le_sup le_rfl l)) le_rfl

/-- Shear a disjoint pair of tests to a correlated pair. -/
theorem mix {g h : GGuard} (hg : B.Ok g) (hh : B.Ok h) {f i : GSocket} (a : sockApart f i) :
    M.cost (opLoad (plug f) g ⊔ opLoad (plug i + plug f) h) ≤ M.cost g + M.cost h := by
  let u : GOp := tilt i (plug f)
  have ef : opLoad u (opLoad (plug f) g) = opLoad (plug f) g :=
    guard_load_tilt_off (guard_on_mono (guard_on_post g f 0) (sockApart_sub a)) (plug f)
  have ei : opLoad u (opLoad (plug i) h) = opLoad (plug i + plug f) h := by
    rw [← opLoad_mul]; exact guard_load_tilt_plug i (plug f) h
  have ok := B.ok_sup (GBudget.ok_inPlug hg f) (GBudget.ok_inPlug hh i)
  have e := (M.shear ok (sockApart_symm a) G.mod_zero le_rfl).1
  change M.cost (opLoad u (opLoad (plug f) g ⊔ opLoad (plug i) h)) ≤ _ at e
  rw [opLoad_sup, ef, ei,
      M.separate (GBudget.ok_inPlug hg f) (GBudget.ok_inPlug hh i)
        (guard_on_post g f 0) (guard_on_mono (guard_on_post h i 0) (sockApart_sub (sockApart_symm a))),
      M.inPlug hg f, M.inPlug hh i] at e
  exact e

/-- Submodularity of guard prices (`Market.ssa`). -/
theorem ssa {g h k : GGuard} (hg : B.Ok g) (hh : B.Ok h) (l : k ≤ g) (r : k ≤ h) :
    M.cost k + M.cost (g ⊔ h) ≤ M.cost g + M.cost h := by
  have hk := B.ok_down hg l
  let u : GOp := plug sockR + plug sockL
  let q : GGuard := opLoad (plug sockL) g ⊔ opLoad u h
  have ok : B.Ok q := B.ok_sup (GBudget.ok_inPlug hg sockL)
    (GStable.load (GStable.add (GStable.plug sockR) (GStable.plug sockL)) hh)
  have free : M.cost (q ⊔ opLoad (plug sockR) k) = M.cost q := by
    apply M.receipt ok (GBudget.ok_inPlug hk sockR)
    intro b m t ht lt
    obtain ⟨c, v, rfl⟩ := mem_load.mp m
    have hm1 : opClaim u c ∈ t := only_le_iff.mp ((only_le_iff.mpr (mem_sup_guard.mpr (Or.inr (opRun_mem (only_le_iff.mp ((only_le_iff.mpr v).trans r)))))).trans lt)
    have hm2 : opClaim (plug sockL) c ∈ t := only_le_iff.mp ((only_le_iff.mpr (mem_sup_guard.mpr (Or.inl (opRun_mem (only_le_iff.mp ((only_le_iff.mpr v).trans l)))))).trans lt)
    obtain ⟨A, sen, d, x, rfl⟩ := claim_form c
    rw [opRun_see] at hm1 hm2
    show M.cost (t ⊔ {opClaim (plug sockR) (see sen d x)}) ≤ M.cost t
    rw [opRun_see]
    have hsub : opAct u x - opAct (plug sockL) x = opAct (plug sockR) x := by
      rw [opAct_add, add_sub_cancel_right]
    rw [← hsub]
    exact M.diff ht hm1 hm2
  have slice : opLoad (opCut (sockRange sockL)) q = opLoad (plug sockL) (g ⊔ h) := by
    unfold q
    rw [opLoad_sup, opLoad_sup,
        show opLoad (opCut (sockRange sockL)) (opLoad (plug sockL) g) = opLoad (plug sockL) g from
          guard_on_cut_eq (guard_on_post g sockL 0)]
    have hcut_u : opLoad (opCut (sockRange sockL)) (opLoad u h) = opLoad (plug sockL) h := by
      rw [← opLoad_mul]
      exact guard_on_congr (region_univ_on_guard h) fun _ x _ => by
        rw [opAct_mul, opAct_add]
        have hR : opAct (opCut (sockRange sockL)) (opAct (plug sockR) x) = 0 :=
          expr_on_cut_zero (expr_on_mono (expr_on_post x sockR 0) (sockApart_sub (sockApart_symm sockLR)))
        have hL : opAct (opCut (sockRange sockL)) (opAct (plug sockL) x) = opAct (plug sockL) x :=
          expr_on_cut_eq (expr_on_post x sockL 0)
        rw [opAct_map_add, hR, hL, zero_add]
    rw [hcut_u]
  have e := M.triangle (GBudget.ok_inPlug hk sockR) ok
    (guard_on_mono (guard_on_post k sockR 0) (sockApart_sub (sockApart_symm sockLR)))
  rw [sup_comm, free, slice, M.inPlug hk sockR, M.inPlug (B.ok_sup hg hh) sockL] at e
  exact e.trans (M.mix hg hh sockLR)

theorem shrink {g h k : GGuard} (hg : B.Ok g) (hh : B.Ok h) (l : k ≤ g) :
    M.delta g h ≤ M.delta k h := by
  have e := M.ssa hg (B.ok_sup (B.ok_down hg l) hh) l le_sup_left
  rw [← sup_assoc, sup_eq_left.mpr l] at e
  unfold delta; linarith

end GMarket

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F04StdFontMarketAndCard
-- ===== end Conjectures.Bsd.OraclePlateProof.F04StdFontMarketAndCard =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F04bStdFontCardAndToll =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Clean verbatim `GMarket.Knows` calculus, `GMarket.Action`, `GCard`,
`width`/`cross`/`toll` (`toll_pair`, `toll_at`, `toll_nonneg`, `cross_comm`,
`skew`, `toll_into`, `toll_shrink`, `toll_free`) over `std font`.
Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Entail,EntailLinear,Action,Card,Toll,Solution}.lean
-/

noncomputable section F04bStdFontCardAndToll

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

namespace GMarket

variable {G : Scale} {B : GBudget G} {M : GMarket B} {o : Obs G} {g h k : GGuard}

/-! ## 1. `Knows` Entailment Calculus (`Engine/{Entail,EntailLinear}.lean`) -/

/-- Learning `h` adds `o`-negligible cost over `g`. -/
structure Knows (M : GMarket B) (o : Obs G) (g h : GGuard) : Prop where
  left : B.Ok g
  right : B.Ok h
  bill : o.Vanish (M.delta g h)

namespace Knows

theorem approx (p : M.Knows o g h) : o.Vanish (M.cost (g ⊔ h) - M.cost g) := p.bill

theorem exactTop (p : M.Knows ⊤ g h) : M.cost (g ⊔ h) = M.cost g :=
  sub_eq_zero.mp (vanish_top.mp p.approx)

theorem free (hg : B.Ok g) (hh : B.Ok h) (l : M.cost (g ⊔ h) ≤ M.cost g) : M.Knows o g h :=
  ⟨hg, hh, by
    have heq : M.delta g h = 0 := le_antisymm (sub_nonpos.mpr l) (M.nonneg hg hh)
    rw [heq]; exact vanish_zero o⟩

theorem ofTop (p : M.Knows ⊤ g h) : M.Knows o g h := free p.left p.right p.exactTop.le

theorem of_le (hg : B.Ok g) (l : h ≤ g) : M.Knows o g h :=
  free hg (B.ok_down hg l) (by rw [sup_eq_left.mpr l])

theorem refl (hg : B.Ok g) : M.Knows o g g := of_le hg le_rfl

theorem down (p : M.Knows o g h) (l : k ≤ h) : M.Knows o g k :=
  ⟨p.left, B.ok_down p.right l,
    vanish_of_le (M.nonneg p.left (B.ok_down p.right l)) (M.delta_mono p.left p.right l) p.bill⟩

theorem fst (p : M.Knows o g (h ⊔ k)) : M.Knows o g h := p.down le_sup_left
theorem snd (p : M.Knows o g (h ⊔ k)) : M.Knows o g k := p.down le_sup_right

theorem up (p : M.Knows o g h) (hk : B.Ok k) (l : g ≤ k) : M.Knows o k h :=
  ⟨hk, p.right, vanish_of_le (M.nonneg hk p.right) (M.shrink hk p.right l) p.bill⟩

theorem thenBoth (p : M.Knows o g h) (q : M.Knows o (g ⊔ h) k) : M.Knows o g (h ⊔ k) :=
  ⟨p.left, B.ok_sup p.right q.right, by rw [M.chain]; exact vanish_add p.bill q.bill⟩

theorem both (p : M.Knows o g h) (q : M.Knows o g k) : M.Knows o g (h ⊔ k) :=
  p.thenBoth (q.up (B.ok_sup p.left p.right) le_sup_left)

theorem trans (p : M.Knows o g h) (q : M.Knows o h k) : M.Knows o g k :=
  (p.thenBoth (q.up (B.ok_sup p.left p.right) le_sup_right)).snd

theorem batchTop (hg : B.Ok g) (hh : B.Ok h)
    (p : ∀ c ∈ h, M.Knows ⊤ g {c}) : M.Knows o g h :=
  free hg hh (M.receipt hg hh fun c m k hk l => by
    have ht : M.cost (k ⊔ {c}) - M.cost k ≤ M.cost (g ⊔ {c}) - M.cost g :=
      M.shrink hk (B.ok_down hh (only_le_iff.mpr m)) l
    have h0 : M.cost (g ⊔ {c}) - M.cost g = 0 := vanish_top.mp (p c m).bill
    rw [h0] at ht
    linarith).le

theorem reciprocal (p : M.Knows o g h) (q : M.Knows o h g) :
    o.Vanish (M.cost g - M.cost h) := by
  have b := q.approx; rw [sup_comm] at b
  have heq : M.cost g - M.cost h = (M.cost (g ⊔ h) - M.cost h) - (M.cost (g ⊔ h) - M.cost g) := by ring
  rw [heq]; exact vanish_sub b p.approx

theorem inPlug (p : M.Knows o g h) (f : GSocket) :
    M.Knows o (opLoad (plug f) g) (opLoad (plug f) h) := by
  refine ⟨GBudget.ok_inPlug p.left f, GBudget.ok_inPlug p.right f, ?_⟩
  unfold delta
  rw [← opLoad_sup, M.inPlug (B.ok_sup p.left p.right) f, M.inPlug p.left f]
  exact p.approx

variable {A : Obj.{0}} {r : GSensor A} {x y : GExpr A} {d : Hy ℝ}

theorem good (p : M.Knows o g {see r d x}) : B.Good x := (B.ok_see.mp p.right).2.2
theorem sense (p : M.Knows o g {see r d x}) : B.sense r := (B.ok_see.mp p.right).1
theorem offset (p : M.Knows o g {see r d x}) : G.Mod d := (B.ok_see.mp p.right).2.1

theorem null (hg : B.Ok g) (hr : B.sense r) (md : G.Mod d) :
    M.Knows o g {see r d 0} :=
  free hg (GBudget.see_ok hr md B.good_zero) (M.null hg hr md)

theorem sub (p : M.Knows o g {see r d x}) (q : M.Knows o g {see r d y}) :
    M.Knows o g {see r d (x - y)} :=
  (p.both q).trans (.free (B.ok_sup p.right q.right)
    (GBudget.see_ok p.sense p.offset (GBudget.good_sub p.good q.good))
    (M.diff (B.ok_sup p.right q.right)
      (mem_sup_guard.mpr (Or.inl (mem_only_iff.mpr rfl)))
      (mem_sup_guard.mpr (Or.inr (mem_only_iff.mpr rfl)))))

theorem neg (p : M.Knows o g {see r d x}) : M.Knows o g {see r d (-x)} := by
  simpa using (null p.left p.sense p.offset).sub p

theorem add (p : M.Knows o g {see r d x}) (q : M.Knows o g {see r d y}) :
    M.Knows o g {see r d (x + y)} := by
  simpa using p.sub q.neg

theorem earlier (p : M.Knows o g {see r d x}) {e : Hy ℝ} (me : G.Mod e) (l : e ≤ d) :
    M.Knows o g {see r e x} :=
  p.trans (.free p.right (GBudget.see_ok p.sense me p.good)
    (M.earlier p.right (mem_only_iff.mpr rfl) me l))

theorem load_zero (hg : B.Ok g) (hh : B.Ok h) :
    M.Knows o g (opLoad 0 h) := by
  apply batchTop hg (GStable.load GStable.zero hh)
  intro c hc
  obtain ⟨b, hb, rfl⟩ := mem_load.mp hc
  obtain ⟨A', r', d', x', rfl, hr', md', _⟩ := B.ok_mem_see hh hb
  change M.Knows ⊤ g {opClaim 0 (see r' d' x')}
  rw [opRun_see, opAct_zero]
  exact null hg hr' md'

theorem load_sub {u v : GOp} (p : M.Knows o g (opLoad u h)) (q : M.Knows o g (opLoad v h))
    (hh : B.Ok h) (su : GStable B u) (sv : GStable B v) :
    M.Knows o g (opLoad (u - v) h) := by
  apply (p.both q).trans
  have ok := B.ok_sup p.right q.right
  apply batchTop ok (GStable.load (GStable.sub su sv) hh)
  intro c hc
  obtain ⟨b, hb, rfl⟩ := mem_load.mp hc
  obtain ⟨A', r', d', x', rfl, _, _, _⟩ := B.ok_mem_see hh hb
  have m1 : see r' d' (opAct u x') ∈ opLoad u h := by rw [← opRun_see]; exact opRun_mem hb
  have m2 : see r' d' (opAct v x') ∈ opLoad v h := by rw [← opRun_see]; exact opRun_mem hb
  change M.Knows ⊤ (opLoad u h ⊔ opLoad v h) {opClaim (u - v) (see r' d' x')}
  rw [opRun_see, opAct_sub]
  exact (of_le ok ((only_le_iff.mpr m1).trans le_sup_left)).sub
    (of_le ok ((only_le_iff.mpr m2).trans le_sup_right))

theorem load_add {u v : GOp} (p : M.Knows o g (opLoad u h)) (q : M.Knows o g (opLoad v h))
    (hh : B.Ok h) (su : GStable B u) (sv : GStable B v) :
    M.Knows o g (opLoad (u + v) h) := by
  have heq : u + v = u - (0 - v) := by abel
  rw [heq]
  exact p.load_sub ((load_zero p.left hh).load_sub q hh GStable.zero sv) hh su
    (GStable.sub GStable.zero sv)

end Knows

/-! ## 2. `GMarket.Action` (`Engine/Action.lean`) -/

theorem opAct_map_neg {A : Obj.{0}} (w : GOp) (y : GExpr A) :
    opAct w (-y) = -opAct w y :=
  eq_neg_of_add_eq_zero_left (by rw [← opAct_map_add, neg_add_cancel, opAct_app_zero])

private theorem tilt_add_load {f : GSocket} (u v : GOp) (g : GGuard)
    (l : ∀ (A : Obj.{0}) (x : GExpr A), (opAct v x).On (sockRange f)ᶜ) :
    opLoad (tilt f (u + v)) g = opLoad (tilt f u * tilt f v) g :=
  guard_on_congr (region_univ_on_guard g) fun _ x _ => by
    rw [opAct_mul]
    simp only [tilt, opAct_add, opAct_one, opAct_mul]
    have hz : opAct (opPeek f) (opAct v (opAct (opPeek f) x)) = 0 :=
      expr_on_peek_zero (l _ (opAct (opPeek f) x))
    rw [opAct_map_add (opPeek f), hz, add_zero]
    abel

/-- Admissible input assignment supported in `U`. -/
structure Action (M : GMarket B) (U : GRegion) (u : GOp) : Prop where
  stable : GStable B u
  inside : ∀ {A : Obj.{0}} (x : GExpr A), (opAct u x).On U
  iso : ∀ {f : GSocket}, U ⊆ (sockRange f)ᶜ → ∀ {g : GGuard}, B.Ok g →
    M.cost (opLoad (tilt f u) g) = M.cost g

namespace Action

variable {U V : GRegion} {u v : GOp}

theorem on_load (p : M.Action U u) (g : GGuard) : (opLoad u g).On U := by
  obtain ⟨j1, uv, gv, hu, hg⟩ := GermKit.pair_surj u g
  obtain ⟨j2, Uv, hU⟩ := GermKit.g_surj _ U
  let m := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hum : u = GermKit.g m (fun k => uv (r1 k)) := hu.symm.trans (GermKit.g_reidx r1 uv).symm
  have hgm : g = GermKit.g m (fun k => gv (r1 k)) := hg.symm.trans (GermKit.g_reidx r1 gv).symm
  have hUm : U = GermKit.g m (fun k => Uv (r2 k)) := hU.symm.trans (GermKit.g_reidx r2 Uv).symm
  have hlg : opLoad u g = GermKit.g m (fun k => Alphabet.Op.load (uv (r1 k)) (gv (r1 k))) := by
    unfold opLoad; rw [hum, hgm, GermKit.G.map₂_g]
  rw [gguard_on_iff hlg hUm]
  by_contra hn
  have hex : ∀ᶠ k in base m, ∃ c ∈ Alphabet.Op.load (uv (r1 k)) (gv (r1 k)),
      ∃ key : font.Key, key.store ∉ Uv (r2 k) ∧ c.expr key ≠ 0 := by
    have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim m))).mp
      (Eventually.of_forall fun k => Classical.em (∀ c ∈ Alphabet.Op.load (uv (r1 k)) (gv (r1 k)),
        ∀ key : font.Key, key.store ∉ Uv (r2 k) → c.expr key = 0))
    refine (hor.resolve_left hn).mono fun k hk => ?_
    push Not at hk; exact hk
  let cv : Sample → font.Claim := fun k =>
    if hk : ∃ c ∈ Alphabet.Op.load (uv (r1 k)) (gv (r1 k)),
        ∃ key : font.Key, key.store ∉ Uv (r2 k) ∧ c.expr key ≠ 0
    then hk.choose else ⟨PUnit, ⟨(0, 0)⟩, 0, 0⟩
  have hbv : ∀ᶠ k in base m, ∃ b ∈ gv (r1 k), Alphabet.Op.claim (uv (r1 k)) b = cv k :=
    hex.mono fun k hk => by
      have hm := hk.choose_spec.1
      dsimp only [cv]; rw [dite_eq_left hk]
      exact Finset.mem_image.mp hm
  let bv : Sample → font.Claim := fun k =>
    if hk : ∃ b ∈ gv (r1 k), Alphabet.Op.claim (uv (r1 k)) b = cv k then hk.choose
    else ⟨PUnit, ⟨(0, 0)⟩, 0, 0⟩
  let A : Obj.{0} := Obj.ofToken (GermKit.g m fun k => (bv k).target)
  let x : GExpr A := ⟨GermKit.g m fun k => (⟨(bv k).target, (bv k).expr⟩ : Σ t : font.Target, font.Expr t), (Obj.token_ofToken _).symm⟩
  have hact : (opAct u x).1 = GermKit.g m (fun k => (⟨(bv k).target, uv (r1 k) (bv k).target (bv k).expr⟩ : Σ t : font.Target, font.Expr t)) := by
    change GermKit.G.map₂ (fun (u' : font.Op) (p : Σ t : font.Target, font.Expr t) => (⟨p.1, u' p.1 p.2⟩ : Σ t : font.Target, font.Expr t)) u x.1 = _
    rw [hum, show x.1 = GermKit.g m (fun k => (⟨(bv k).target, (bv k).expr⟩ : Σ t : font.Target, font.Expr t)) from rfl,
        GermKit.G.map₂_g]
  have hon := (gexpr_on_iff hact hUm).mp (p.inside x)
  obtain ⟨k, hk1, hk2, hk3⟩ := (hex.and (hbv.and hon)).exists
  obtain ⟨key, hkeyU, hne⟩ := hk1.choose_spec.2
  have hbe : Alphabet.Op.claim (uv (r1 k)) (bv k) = cv k := by
    dsimp only [bv]; rw [dite_eq_left hk2]; exact hk2.choose_spec.2
  have hcve : cv k = hk1.choose := by dsimp only [cv]; rw [dite_eq_left hk1]
  rw [hcve] at hbe
  apply hne
  have hclaim_eq : ∀ {c1 c2 : font.Claim} (h : c1 = c2),
      (∀ key' : font.Key, key'.store ∉ Uv (r2 k) → c1.expr key' = 0) →
      ∀ key' : font.Key, key'.store ∉ Uv (r2 k) → c2.expr key' = 0 := by
    rintro c1 _ rfl h'; exact h'
  exact hclaim_eq hbe hk3 key hkeyU

theorem mono (p : M.Action U u) (l : U ⊆ V) : M.Action V u :=
  ⟨p.stable, fun x => expr_on_mono (p.inside x) l,
    fun {_} m {_} hg => p.iso (region_subset_trans l m) hg⟩

theorem zero : M.Action U 0 :=
  ⟨GStable.zero, fun _ => by rw [opAct_zero]; exact expr_on_zero,
    fun {_} _ {_} _ => by rw [tilt_zero, opLoad_one]⟩

theorem add (p : M.Action U u) (q : M.Action U v) : M.Action U (u + v) :=
  ⟨GStable.add p.stable q.stable, fun x => by rw [opAct_add]; exact expr_on_add (p.inside x) (q.inside x),
    fun {f} l {g} hg => by
      have hst : GStable B (tilt f v) :=
        GStable.add GStable.one (GStable.mul q.stable (GStable.peek f))
      rw [tilt_add_load u v g (fun _ x => expr_on_mono (q.inside x) l), opLoad_mul,
          p.iso l (GStable.load hst hg),
          q.iso l hg]⟩

theorem neg (p : M.Action U u) : M.Action U (-u) := by
  have r : ∀ {A : Obj.{0}} (x : GExpr A), (opAct (-u) x).On U :=
    fun x => by rw [opAct_neg]; exact expr_on_neg (p.inside x)
  refine ⟨GStable.neg p.stable, r, fun {f} l {g} hg => ?_⟩
  have hst : GStable B (tilt f (-u)) :=
    GStable.add GStable.one (GStable.mul (GStable.neg p.stable) (GStable.peek f))
  rw [← p.iso l (GStable.load hst hg), ← opLoad_mul,
      ← tilt_add_load u (-u) g (fun _ x => expr_on_mono (r x) l)]
  rw [add_neg_cancel, tilt_zero, opLoad_one]

theorem sub (p : M.Action U u) (q : M.Action U v) : M.Action U (u - v) := by
  rw [sub_eq_add_neg]; exact p.add q.neg

theorem posted (i : GSocket) {d : Hy ℝ} (md : G.Mod d) (hd : 0 ≤ d) :
    M.Action (sockRange i) (opPost i d) := by
  refine ⟨GStable.post i md, fun x => expr_on_post x i d, fun {f} l {g} hg => ?_⟩
  have a : sockApart f i := by
    have hfl := flip_compl l
    obtain ⟨j, fv, iv, rfl, rfl⟩ := GermKit.pair_surj f i
    unfold sockRange at hfl
    change GPred₂ (fun U' V' : Set font.Store => U' ⊆ V')
      (GermKit.G.map (fun fv' : font.Socket => Set.range fv') (GermKit.g j fv))
      (GermKit.G.map (·ᶜ) (GermKit.G.map (fun iv' : font.Socket => Set.range iv') (GermKit.g j iv))) at hfl
    rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g] at hfl
    exact hfl
  refine le_antisymm (M.shear hg a md hd).1 ?_
  have hst : GStable B (tilt f (opPost i d)) :=
    GStable.add GStable.one (GStable.mul (GStable.post i md) (GStable.peek f))
  have e := (M.shear (GStable.load hst hg) a md hd).2
  have ht : opLoad (1 - opPost i d * opPeek f) (opLoad (tilt f (opPost i d)) g) =
      opLoad (tilt f (-opPost i d) * tilt f (opPost i d)) g := by
    rw [← opLoad_mul]
    exact guard_on_congr (region_univ_on_guard _) fun _ x _ => by
      simp only [opAct_mul, opAct_sub, opAct_one, tilt, opAct_add, opAct_neg]
      abel
  rw [ht, ← tilt_add_load (-opPost i d) (opPost i d) g
        (fun _ x => expr_on_mono (expr_on_post x i d) l),
      neg_add_cancel, tilt_zero, opLoad_one] at e
  exact e

theorem plug (f : GSocket) : M.Action (sockRange f) (StdEngine.plug f) :=
  posted f G.mod_zero le_rfl

end Action

/-! ## 3. `GCard`, `width`, `cross`, `toll` (`Engine/{Card,Toll}.lean`) -/

/-- Guard and output expression on target `A : Obj.{0}`. -/
structure GCard {G : Scale} (B : GBudget G) (A : Obj.{0}) where
  g : GGuard
  x : GExpr A
  ok : B.Ok g
  good : B.Good x

theorem GCard.ext {G : Scale} {B : GBudget G} {A : Obj.{0}} {E F : GCard B A}
    (hg : E.g = F.g) (hx : E.x = F.x) : E = F := by
  cases E; cases F; dsimp only at hg hx; subst hg; subst hx; rfl

namespace GCard

variable {G : Scale} {B : GBudget G} {A : Obj.{0}} (E : GCard B A)

def into (f : GSocket) : GCard B A :=
  ⟨opLoad (plug f) E.g, opAct (plug f) E.x, GBudget.ok_inPlug E.ok f, GBudget.good_inPlug E.good f⟩

def On (U : GRegion) : Prop := E.g.On U ∧ E.x.On U

theorem on_into (f : GSocket) : (E.into f).On (sockRange f) :=
  ⟨guard_on_post E.g f 0, expr_on_post E.x f 0⟩

@[simp] theorem into_into (f i : GSocket) : (E.into f).into i = E.into (sockComp i f) := by
  apply GCard.ext
  · simp only [into, ← opLoad_mul, plug_plug]
  · simp only [into, ← opAct_mul, plug_plug]

theorem On.mono {E : GCard B A} {U V : GRegion} (h : E.On U) (l : U ⊆ V) : E.On V :=
  ⟨guard_on_mono h.1 l, expr_on_mono h.2 l⟩

theorem On.congr {E : GCard B A} {U : GRegion} (h : E.On U) {f i : GSocket}
    (e : ∀ j : GStore, j ∈ U → sockApp f j = sockApp i j) : E.into f = E.into i :=
  GCard.ext
    (guard_on_congr h.1 fun _ _ hx => expr_on_post_congr hx 0 e)
    (expr_on_post_congr h.2 0 e)

/-- Guard with lock to another expression. -/
def lock (r : GSensor A) (y : GExpr A) : GGuard := E.g ⊔ {see r 0 (E.x - y)}

/-- Guard with output test. -/
def full (r : GSensor A) : GGuard := E.g ⊔ {see r 0 E.x}

@[simp] theorem lock_zero (r : GSensor A) : E.lock r 0 = E.full r := by simp [lock, full]

theorem plug_lock (f : GSocket) (r : GSensor A) (y : GExpr A) :
    opLoad (plug f) (E.lock r y) = (E.into f).lock r (opAct (plug f) y) := by
  unfold lock into
  rw [opLoad_sup, opLoad_only, opRun_see]
  refine congrArg (fun z => opLoad (plug f) E.g ⊔ z) (congrArg (fun c => ({c} : GGuard)) (congrArg (see r 0) ?_))
  rw [sub_eq_add_neg, opAct_map_add, opAct_map_neg, sub_eq_add_neg]

theorem plug_full (f : GSocket) (r : GSensor A) :
    opLoad (plug f) (E.full r) = (E.into f).full r := by
  unfold full into; rw [opLoad_sup, opLoad_only, opRun_see]

theorem ok_lock {r : GSensor A} (hr : B.sense r) {y : GExpr A} (hy : B.Good y) :
    B.Ok (E.lock r y) :=
  B.ok_sup E.ok (GBudget.see_ok hr G.mod_zero (GBudget.good_sub E.good hy))

theorem ok_full {r : GSensor A} (hr : B.sense r) : B.Ok (E.full r) :=
  B.ok_sup E.ok (GBudget.see_ok hr G.mod_zero E.good)

theorem On.cut_lock {E : GCard B A} {U : GRegion} (h : E.On U) (r : GSensor A)
    {y : GExpr A} (hy : y.On Uᶜ) :
    opLoad (opCut U) (E.lock r y) = E.full r := by
  unfold lock full
  rw [opLoad_sup, opLoad_only, opRun_see, guard_on_cut_eq h.1]
  refine congrArg (fun z => E.g ⊔ z) (congrArg (fun c => ({c} : GGuard)) (congrArg (see r 0) ?_))
  rw [sub_eq_add_neg, opAct_map_add, opAct_map_neg, expr_on_cut_eq h.2, expr_on_cut_zero hy,
      neg_zero, add_zero]

end GCard

/-- Conditional price of sensing output (`width`). -/
def width {A : Obj.{0}} (r : GSensor A) (E : GCard B A) : G.R :=
  M.cost (E.full r) - M.cost E.g

/-- Cross price of locking `E` and `F`. -/
def cross {A : Obj.{0}} (r : GSensor A) (E F : GCard B A) : G.R :=
  M.cost (E.g ⊔ F.lock r E.x)

/-- Fee for testing card `E` against `F`. -/
def toll {A : Obj.{0}} (r : GSensor A) (E F : GCard B A) : G.R :=
  M.cross r (E.into sockL) (F.into sockR) - M.cost E.g - M.cost (F.full r)

theorem full_into {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E : GCard B A) (i : GSocket) :
    M.cost ((E.into i).full r) = M.cost (E.full r) := by
  rw [← GCard.plug_full, M.inPlug (E.ok_full hr) i]

theorem cross_into {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E F : GCard B A) (i : GSocket) :
    M.cross r (E.into i) (F.into i) = M.cross r E F := by
  unfold cross
  rw [← M.inPlug (B.ok_sup E.ok (F.ok_lock hr E.good)) i, opLoad_sup, F.plug_lock]; rfl

theorem toll_pair {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E F : GCard B A)
    {f i : GSocket} (a : sockApart f i) :
    M.toll r E F = M.cross r (E.into f) (F.into i) - M.cost E.g - M.cost (F.full r) := by
  obtain ⟨k, rfl, rfl⟩ := sock_from_pair a
  rw [← GCard.into_into, ← GCard.into_into, M.cross_into hr]; rfl

theorem toll_at {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E F : GCard B A)
    {i : GSocket} (u : E.On (sockRange i)ᶜ) :
    M.toll r E F = M.delta E.g ((F.into i).lock r E.x) - M.cost (F.full r) := by
  obtain ⟨k, rk, lk⟩ := sock_split i
  unfold toll
  rw [← u.congr lk, ← rk, ← GCard.into_into, M.cross_into hr]; rfl

theorem toll_nonneg {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E F : GCard B A) :
    0 ≤ M.toll r E F := by
  rw [M.toll_pair hr E F sockLR]
  have out := (E.on_into sockL).mono (sockApart_sub sockLR)
  have h := M.triangle (E.into sockL).ok ((F.into sockR).ok_lock hr (E.into sockL).good) out.1
  rw [(F.on_into sockR).cut_lock r out.2, M.full_into hr,
      show M.cost (E.into sockL).g = M.cost E.g from M.inPlug E.ok sockL] at h
  unfold cross; linarith

theorem cross_comm {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E F : GCard B A) :
    M.cross r E F = M.cross r F E := by
  have dir : ∀ (E F : GCard B A),
      M.Knows ⊤ (E.g ⊔ F.lock r E.x) (F.g ⊔ E.lock r F.x) := fun E F => by
    have p := Knows.refl (M := M) (o := ⊤) (B.ok_sup E.ok (F.ok_lock hr E.good))
    have p1 : M.Knows ⊤ (E.g ⊔ F.lock r E.x) E.g := p.fst
    have p2 : M.Knows ⊤ (E.g ⊔ F.lock r E.x) F.g := p.snd.fst
    have p3 : M.Knows ⊤ (E.g ⊔ F.lock r E.x) {see r 0 (E.x - F.x)} := by
      simpa only [neg_sub] using p.snd.snd.neg
    exact p2.both (p1.both p3)
  exact sub_eq_zero.mp (vanish_top.mp ((dir E F).reciprocal (dir F E)))

theorem skew {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E F : GCard B A) :
    M.toll r E F - M.toll r F E = M.width r E - M.width r F := by
  rw [M.toll_pair hr E F sockLR, M.toll_pair hr F E (sockApart_symm sockLR), M.cross_comm hr]
  unfold width; ring

theorem toll_into {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) (E F : GCard B A) (f : GSocket) :
    M.toll r (E.into f) F = M.toll r E F := by
  rw [M.toll_pair hr _ _ sockLR, M.toll_pair hr _ _ (sockApart_comp_left sockLR f),
      GCard.into_into, show M.cost (E.into f).g = M.cost E.g from M.inPlug E.ok f]

theorem toll_shrink {A : Obj.{0}} {r : GSensor A} (hr : B.sense r) {E E' : GCard B A}
    (p : M.Knows o E.g E'.g) (hx : E.x = E'.x) (F : GCard B A)
    (z : o.Vanish (M.toll r E' F)) :
    o.Vanish (M.toll r E F) := by
  let q := (F.into sockR).lock r (opAct (plug sockL) E'.x)
  have ok : B.Ok q := (F.into sockR).ok_lock hr (GBudget.good_inPlug E'.good sockL)
  let A' := opLoad (plug sockL) E.g
  let B' := opLoad (plug sockL) E'.g
  have k' : M.Knows o A' B' := p.inPlug sockL
  have l : M.toll r E F ≤ M.toll r E' F + M.delta A' B' := by
    unfold toll cross
    rw [← M.inPlug E.ok sockL, ← M.inPlug E'.ok sockL,
        show (E.into sockL).x = (E'.into sockL).x by simp [GCard.into, hx]]
    change M.delta A' q - _ ≤ M.delta B' q - _ + M.delta A' B'
    have d := M.delta_mono k'.left (B.ok_sup k'.right ok) le_sup_right
    rw [M.chain] at d
    linarith [M.shrink (B.ok_sup k'.left k'.right) ok le_sup_right]
  exact vanish_of_le (M.toll_nonneg hr E F) l (vanish_add z k'.bill)

end GMarket

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F04bStdFontCardAndToll
-- ===== end Conjectures.Bsd.OraclePlateProof.F04bStdFontCardAndToll =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F05StdFontBoardAndModel =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Exact 5-field fixed `HXSysFixed` (matching `OAI` `HX/Basic.lean:86-97` & `Engine/Model.lean:58-62`),
`PlateFixed`, `PlateFixed.Strict`, `PlateFixed.Theorem`, and `GMarket.toll_free` +
`Engine.{Solution,Board,Validity,Persist,Home,Live,Generic,Hit}` foundation over `std font`.

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/Basic.lean (lines 86-97)
- OAI/NumberTheory/EllipticRank/Engine/{Solution,Board,Validity,Persist,Home,Live,Generic,Hit}.lean
-/

noncomputable section F05StdFontBoardAndModel

namespace Conjectures.Bsd.OraclePlateProof.HXFixed

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open scoped Classical

/-- Family legality matching `OAI` `Legal` / `InitialFixedIntegrator.LegalFam`:
every pullback along an internal arrow from a sparse `Probe` is a plot. -/
def LegalFam.{u, v} {I : Obj.{0}} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop :=
  ∀ (P : Probe) (r : Arr P.obj I),
    @Plot P (fun p => α (ieval r p)) S (fun p => inferInstance) (fun p => x (ieval r p))

/-- Exact 5-field fixed `HXSys` (`OAI` `HX/Basic.lean:86-97` & `Engine/Model.lean:58-62`):
adds `(hA : FamilyInternal A)`, `(hx : Plot x)`, `(hU : Plot U)` on `tuple_eval`,
`tuple_ext`, and `repr_pi`, plus joint 2-variable `select2`-compatible `legal_tuple`
and `legal_piZone` (resolving the `W2cHxCore.lean:320-338` degeneracy). -/
structure HXSysFixed (G : Scale) (kx : Sig G) where
  Pin : Obs G → kx.Wire → Type 1
  group : ∀ s A, AddCommGroup (Pin s A)
  Zone : kx.Wire → Type 1
  repr : ∀ {A} (s : Obs G), Zone A → AddSubgroup (Pin s A)
  length : ∀ {A}, Zone A → G.R
  act : ∀ {s A B}, kx.Arr A B → Pin s A → Pin s B
  act_add : ∀ {s A B} (f : kx.Arr A B) (x y : Pin s A),
    act f (x + y) = act f x + act f y
  act_id : ∀ {s A} (x : Pin s A), act (Knobs.id A) x = x
  act_comp : ∀ {s A B D} (g : kx.Arr B D) (f : kx.Arr A B) (x : Pin s A),
    act (Knobs.Arr.comp g f) x = act g (act f x)
  act_add_map : ∀ {s A B} (f g : kx.Arr A B) (x : Pin s A),
    act (f + g) x = act f x + act g x
  ext : ∀ {A} (U V : Zone A), repr ⊤ U = repr ⊤ V → U = V
  length_mono : ∀ {A} (U V : Zone A), repr ⊤ U ≤ repr ⊤ V → length U ≤ length V
  detect : ∀ {A} (s) (U V : Zone A),
    repr ⊤ U ≤ repr ⊤ V → (repr s V ≤ repr s U ↔ s.Vanish (length V - length U))
  botZone : ∀ A, Zone A
  imageZone : ∀ {A B}, Zone A → kx.Arr A B → Zone B
  cutZone : ∀ {A B}, Zone A → kx.Arr A B → Zone A
  prodZone : ∀ {A B}, Zone A → Zone B → Zone (Knobs.prod A B)
  repr_bot : ∀ (A s), repr s (botZone A) = ⊥
  repr_image : ∀ {A B} (U : Zone A) (f : kx.Arr A B) {s} (y : Pin s B),
    y ∈ repr s (imageZone U f) ↔ ∃ x ∈ repr s U, act f x = y
  repr_cut : ∀ {A B} (U : Zone A) (f : kx.Arr A B) {s} (x : Pin s A),
    x ∈ repr s (cutZone U f) ↔ x ∈ repr s U ∧ act f x = 0
  repr_prod : ∀ {A B} (U : Zone A) (V : Zone B) {s} (z : Pin s (Knobs.prod A B)),
    z ∈ repr s (prodZone U V) ↔
      act (Knobs.fst A B) z ∈ repr s U ∧ act (Knobs.snd A B) z ∈ repr s V
  rank_length : ∀ {A B} (U : Zone A) (f : kx.Arr A B),
    length (cutZone U f) + length (imageZone U f) = length U
  pinSpace : Obs G → Space.{2}
  zoneSpace : Space.{2}
  pinLaw : ∀ s A, Law (Pin s A) (pinSpace s)
  zoneLaw : ∀ A, Law (Zone A) zoneSpace
  pinAll : ∀ s A, AllLegal (Pin s A)
  zoneAll : ∀ A, AllLegal (Zone A)
  lift_image : ∀ {s} {I : Probe} {A B : I → kx.Wire} {U : ∀ i, Zone (A i)}
      {f : ∀ i, kx.Arr (A i) (B i)} {y : ∀ i, Pin s (B i)},
    Plot A → Plot B → Plot U → Plot f → Plot y →
    (∀ i, y i ∈ repr s (imageZone (U i) (f i))) →
    ∃ x : ∀ i, Pin s (A i), Plot x ∧ ∀ i, x i ∈ repr s (U i) ∧ act (f i) (x i) = y i
  tuple : ∀ {s : Obs G} {I : NSA.Obj.{0}}, s.q.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Pin s (A i)) → Pin s (Knobs.pi A)
  piZone : ∀ {I : NSA.Obj.{0}}, G.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (Knobs.pi A)
  legal_tuple : ∀ {s : Obs G} {P : Probe} {I : P → NSA.Obj.{0}}
      (hs : ∀ p, s.q.Small (I p)) {A : ∀ p, I p → kx.Wire}
      {x : ∀ p i, Pin s (A p i)},
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      @Plot Q (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw)
        (fun q => A (ieval u q) (k q))) →
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      @Plot Q (fun q => Pin s (A (ieval u q) (k q))) (pinSpace s)
        (fun q => pinLaw s (A (ieval u q) (k q))) (fun q => x (ieval u q) (k q))) →
    @Plot P (fun p => Pin s (Knobs.pi (A p))) (pinSpace s)
      (fun p => pinLaw s (Knobs.pi (A p))) (fun p => tuple (hs p) (x p))
  legal_piZone : ∀ {P : Probe} {I : P → NSA.Obj.{0}}
      (hG : ∀ p, G.Small (I p)) {A : ∀ p, I p → kx.Wire}
      {U : ∀ p i, Zone (A p i)},
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      @Plot Q (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw)
        (fun q => A (ieval u q) (k q))) →
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      @Plot Q (fun q => Zone (A (ieval u q) (k q))) zoneSpace
        (fun q => zoneLaw (A (ieval u q) (k q))) (fun q => U (ieval u q) (k q))) →
    @Plot P (fun p => Zone (Knobs.pi (A p))) zoneSpace
      (fun p => zoneLaw (Knobs.pi (A p))) (fun p => piZone (hG p) (U p))
  tuple_eval : ∀ {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I)
      {A : I → kx.Wire} (hA : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) A)
      {x : ∀ i, Pin s (A i)}
      (hx : @LegalFam I (fun i => Pin s (A i)) (pinSpace s) (fun i => pinLaw s (A i)) x) (i : I),
    act (Knobs.eval A i) (tuple hs x) = x i
  tuple_ext : ∀ {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I)
      {A : I → kx.Wire} (hA : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) A)
      (x y : Pin s (Knobs.pi A)),
    (∀ i, act (Knobs.eval A i) x = act (Knobs.eval A i) y) → x = y
  repr_pi : ∀ {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) (hG : G.Small I)
      {A : I → kx.Wire} (hA : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) A)
      {U : ∀ i, Zone (A i)}
      (hU : @LegalFam I (fun i => Zone (A i)) zoneSpace (fun i => zoneLaw (A i)) U)
      (x : Pin s (Knobs.pi A)),
    x ∈ repr s (piZone hG U) ↔ ∀ i, act (Knobs.eval A i) x ∈ repr s (U i)

instance {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (s : Obs G) (A : kx.Wire) :
    AddCommGroup (C.Pin s A) := C.group s A

instance {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (s : Obs G) (A : kx.Wire) :
    Law (C.Pin s A) (C.pinSpace s) := C.pinLaw s A

instance {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (A : kx.Wire) :
    Law (C.Zone A) C.zoneSpace := C.zoneLaw A

namespace HXSysFixed

variable {G : Scale} {kx : Sig G} (C : HXSysFixed G kx)

instance (A : kx.Wire) : PartialOrder (C.Zone A) where
  le U V := ∀ s : Obs G, C.repr s U ≤ C.repr s V
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 s := (h1 s).trans (h2 s)
  le_antisymm U V h1 h2 := C.ext U V (le_antisymm (h1 ⊤) (h2 ⊤))

theorem act_zero_map {s : Obs G} {A B : kx.Wire} (x : C.Pin s A) :
    C.act (0 : kx.Arr A B) x = 0 := by
  have h := C.act_add_map (0 : kx.Arr A B) 0 x
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act (0 : kx.Arr A B) x) h
  simpa only [sub_self, add_sub_cancel_right] using this.symm

theorem act_neg_map {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act (-f) x = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add_map, neg_add_cancel, C.act_zero_map])

theorem act_sub_map {s : Obs G} {A B : kx.Wire} (f g : kx.Arr A B) (x : C.Pin s A) :
    C.act (f - g) x = C.act f x - C.act g x := by
  rw [sub_eq_add_neg, C.act_add_map, C.act_neg_map, sub_eq_add_neg]

theorem act_zero {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) :
    C.act f (0 : C.Pin s A) = 0 := by
  have h := C.act_add (s := s) f 0 0
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act f (0 : C.Pin s A)) h
  simpa only [sub_self, add_sub_cancel_right] using this.symm

theorem act_neg {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act f (-x) = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add, neg_add_cancel, C.act_zero])

theorem act_sub {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x y : C.Pin s A) :
    C.act f (x - y) = C.act f x - C.act f y := by
  rw [sub_eq_add_neg, C.act_add, C.act_neg, sub_eq_add_neg]

def pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.Pin s (Knobs.prod A B) :=
  C.act (Knobs.inl A B) x + C.act (Knobs.inr A B) y

theorem fst_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.fst A B) (C.pairPin x y) = x := by
  have hc := kx.coherent
  simp only [pairPin, C.act_add, ← C.act_comp, hc.fst_inl, hc.fst_inr, C.act_id, C.act_zero_map, add_zero]

theorem snd_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.snd A B) (C.pairPin x y) = y := by
  have hc := kx.coherent
  simp only [pairPin, C.act_add, ← C.act_comp, hc.snd_inl, hc.snd_inr, C.act_id, C.act_zero_map, zero_add]

def zoneInf {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.cutZone (C.prodZone U V) (Knobs.sub A)) (Knobs.fst A A)

def zoneSup {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.prodZone U V) (Knobs.add A)

theorem repr_zoneInf {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneInf U V) ↔ x ∈ C.repr s U ∧ x ∈ C.repr s V := by
  rw [zoneInf, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_cut, C.repr_prod] at hz
    have heq : C.act (Knobs.fst A A) z = C.act (Knobs.snd A A) z := by
      have hsub := hz.2; rw [Knobs.sub, C.act_sub_map] at hsub
      exact sub_eq_zero.mp hsub
    exact ⟨hz.1.1, heq ▸ hz.1.2⟩
  · rintro ⟨hxU, hxV⟩
    refine ⟨C.pairPin x x, ?_, C.fst_pairPin x x⟩
    rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.sub,
      C.act_sub_map, C.fst_pairPin, C.snd_pairPin, sub_self]
    exact ⟨⟨hxU, hxV⟩, rfl⟩

theorem repr_zoneSup {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneSup U V) ↔ ∃ u ∈ C.repr s U, ∃ v ∈ C.repr s V, u + v = x := by
  rw [zoneSup, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_prod] at hz
    exact ⟨_, hz.1, _, hz.2, by rw [Knobs.add, C.act_add_map]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨C.pairPin u v, (C.repr_prod U V _).mpr ⟨by simpa [C.fst_pairPin] using hu,
      by simpa [C.snd_pairPin] using hv⟩,
      by rw [Knobs.add, C.act_add_map, C.fst_pairPin, C.snd_pairPin]⟩

theorem zone_dim_bot (A : kx.Wire) : C.length (C.botZone A) = 0 := by
  have h := C.rank_length (C.botZone A) (Knobs.id A)
  have hc : C.cutZone (C.botZone A) (Knobs.id A) = C.botZone A :=
    C.ext _ _ (by ext x; simp [C.repr_cut, C.repr_bot, C.act_id])
  have hi : C.imageZone (C.botZone A) (Knobs.id A) = C.botZone A :=
    C.ext _ _ (by ext x; simp [C.repr_image, C.repr_bot, C.act_id, eq_comm])
  rw [hc, hi] at h
  have h0 : C.length (C.botZone A) + 0 = C.length (C.botZone A) + C.length (C.botZone A) := by
    rw [add_zero]; exact h.symm
  exact (add_left_cancel h0).symm

theorem zone_dim_nonneg {A : kx.Wire} (U : C.Zone A) : 0 ≤ C.length U := by
  rw [← C.zone_dim_bot A]
  exact C.length_mono _ _ (by rw [C.repr_bot]; exact bot_le)

end HXSysFixed

end Conjectures.Bsd.OraclePlateProof.HXFixed

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

namespace GMarket

variable {G : Scale} {B : GBudget G} {M : GMarket B} {o : Obs G}

/-- Shear in a solution (`Market.toll_free`): locked guard adds no more than
`o`-vanishing cost beyond bare guard plus output on fresh socket `i`. -/
theorem toll_free {A : Obj.{0}} {E F : GCard B A} {r : GSensor A}
    {i : GSocket} {u : GOp}
    (fresh : E.On (sockRange i)ᶜ) (a : M.Action (sockRange i)ᶜ u)
    (p : M.Knows o E.g (opLoad u F.g))
    (e : M.Knows o E.g {see r 0 (opAct u F.x - E.x)}) :
    o.Vanish (M.toll r E F) := by
  have hr := e.sense
  let q := (F.into i).lock r E.x
  have ok : B.Ok q := (F.into i).ok_lock hr E.good
  let t := E.g ⊔ (F.into i).full r
  have ht : B.Ok t := B.ok_sup E.ok ((F.into i).ok_full hr)
  have k : M.Knows o t (opLoad (tilt i u) (E.g ⊔ q)) := by
    have rfl' := Knows.refl (M := M) (o := o) ht
    rw [opLoad_sup, guard_load_tilt_off fresh.1 u]
    apply rfl'.fst.both
    unfold q GCard.lock
    rw [opLoad_sup, opLoad_only, opRun_see]
    have hsub : opAct (tilt i u) ((F.into i).x - E.x) =
        opAct (plug i) F.x + opAct u F.x - E.x := by
      have hlin : ∀ (w : GOp) (y z : GExpr A), opAct w (y - z) = opAct w y - opAct w z := by
        intro w y z
        rw [sub_eq_add_neg, opAct_map_add, opAct_map_neg, sub_eq_add_neg]
      rw [hlin, opAct_tilt_off fresh.2 u]
      change opAct (tilt i u) (opAct (plug i) F.x) - E.x = _
      rw [← opAct_mul, opAct_tilt_plug, opAct_add]
    rw [hsub, add_sub_assoc]
    have hload : opLoad (tilt i u) (F.into i).g = opLoad (plug i + u) F.g := by
      change opLoad (tilt i u) (opLoad (plug i) F.g) = _
      rw [← opLoad_mul]; exact guard_load_tilt_plug i u F.g
    rw [hload]
    have priv : M.Knows o t (opLoad (plug i) F.g) := rfl'.snd.fst
    exact (priv.load_add (p.up ht le_sup_left) F.ok (GStable.plug i) a.stable).both
      (rfl'.snd.snd.add (e.up ht le_sup_left))
  have w : M.cost t = M.cost E.g + M.cost (F.full r) := by
    unfold t
    rw [M.separate E.ok ((F.into i).ok_full hr) fresh.1 (by
      rw [compl_compl_region]
      exact guard_on_sup.mpr ⟨(F.on_into i).1, (guard_expr_see_on r 0 (F.into i).x).mpr (F.on_into i).2⟩),
      M.full_into hr]
  have l := M.mono (B.ok_sup k.left k.right) le_sup_right
  rw [a.iso (region_subset_refl _) (B.ok_sup E.ok ok)] at l
  have fee : M.toll r E F = M.cost (E.g ⊔ q) - M.cost t := by
    rw [M.toll_at hr E F fresh, w]; unfold delta q; ring
  exact vanish_of_le (M.toll_nonneg hr E F) (by linarith) k.approx

end GMarket

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F05StdFontBoardAndModel
-- ===== end Conjectures.Bsd.OraclePlateProof.F05StdFontBoardAndModel =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F05bHObjFixed =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Exact `HXSysFixed` zone lattice, `HObjFixed`, `HSubFixed`, `HHomFixed`, `HIsoFixed`,
`piFixed`, `onFixed`, and `PlateFixed` / `PlateFixed.Strict` / `PlateFixed.Theorem`
(matching `H04bActZAndPlate.lean` and `OAI` `HX/Basic.lean:86-97` verbatim over the
5-field fixed `HXSysFixed`).

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/{Basic,Zone,ZoneDim,Object,Sub,Prod,Pi,Rel,Graph,Hom,Iso}.lean
- OAI/NumberTheory/EllipticRank/HX/{Little,Plate}.lean
-/

noncomputable section F05bHObjFixed

namespace Conjectures.Bsd.OraclePlateProof.HXFixed

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open scoped Classical

variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {s : Obs G}

/-! ## 1. Zone Lattice, `ObsOrder`, `IsModularLattice` on `HXSysFixed` -/

namespace HXSysFixed

variable (C)

theorem le_zone_iff {A : kx.Wire} {U V : C.Zone A} :
    U ≤ V ↔ ∀ ⦃s : Obs G⦄ ⦃x : C.Pin s A⦄, x ∈ C.repr s U → x ∈ C.repr s V := Iff.rfl

theorem zone_ext {A : kx.Wire} {U V : C.Zone A}
    (h : ∀ x : C.Pin ⊤ A, x ∈ C.repr ⊤ U ↔ x ∈ C.repr ⊤ V) : U = V :=
  C.ext U V (AddSubgroup.ext h)

instance zoneBot (A : kx.Wire) : Bot (C.Zone A) := ⟨C.botZone A⟩
instance zoneMin (A : kx.Wire) : Min (C.Zone A) := ⟨C.zoneInf⟩
instance zoneMax (A : kx.Wire) : Max (C.Zone A) := ⟨C.zoneSup⟩

instance zoneOrderBot (A : kx.Wire) : OrderBot (C.Zone A) where
  bot_le U s x hx := by
    change x ∈ C.repr s (C.botZone A) at hx
    rw [C.repr_bot] at hx
    rw [hx]; exact (C.repr s U).zero_mem

instance zoneSemilatticeInf (A : kx.Wire) : SemilatticeInf (C.Zone A) where
  inf := C.zoneInf
  inf_le_left _ _ _ _ hx := ((C.repr_zoneInf _ _ _ _).mp hx).1
  inf_le_right _ _ _ _ hx := ((C.repr_zoneInf _ _ _ _).mp hx).2
  le_inf _ _ _ h1 h2 _ _ hx := (C.repr_zoneInf _ _ _ _).mpr ⟨h1 _ hx, h2 _ hx⟩

instance zoneSemilatticeSup (A : kx.Wire) : SemilatticeSup (C.Zone A) where
  sup := C.zoneSup
  le_sup_left U V s x hx := (C.repr_zoneSup U V s x).mpr ⟨x, hx, 0, (C.repr s V).zero_mem, add_zero x⟩
  le_sup_right U V s x hx := (C.repr_zoneSup U V s x).mpr ⟨0, (C.repr s U).zero_mem, x, hx, zero_add x⟩
  sup_le U V W h1 h2 s x hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup U V s x).mp hx
    exact (C.repr s W).add_mem (h1 s hu) (h2 s hv)

instance zoneLattice (A : kx.Wire) : Lattice (C.Zone A) :=
  { C.zoneSemilatticeSup A, C.zoneSemilatticeInf A with }

instance zoneObsOrder (A : kx.Wire) : ObsOrder (C.Zone A) G where
  holds s U V := C.repr s U ≤ C.repr s V
  holdsTop U V := by
    constructor
    · intro h
      have hi : U ⊓ V = U := C.zone_ext fun x => by
        change x ∈ C.repr ⊤ (C.zoneInf U V) ↔ x ∈ C.repr ⊤ U
        rw [C.repr_zoneInf]
        exact ⟨And.left, fun hx => ⟨hx, h hx⟩⟩
      intro s x hx
      have hx' : x ∈ C.repr s (U ⊓ V) := by rwa [hi]
      exact ((C.repr_zoneInf U V s x).mp hx').2
    · intro h; exact h ⊤
  spec s _ _ h := h s
  transitive _ _ _ _ h1 h2 := h1.trans h2

def zoneDim {A : kx.Wire} (U : C.Zone A) : G.R := C.length U
def zoneLeak {A : kx.Wire} (U V : C.Zone A) : G.R := C.zoneDim U - C.zoneDim (U ⊓ V)

theorem zone_leAt_iff_vanish {A : kx.Wire} {U V : C.Zone A} :
    LeAt s U V ↔ s.Vanish (C.zoneLeak U V) := by
  have hsub : C.repr ⊤ (U ⊓ V) ≤ C.repr ⊤ U := fun _ hx => ((C.repr_zoneInf U V ⊤ _).mp hx).1
  refine Iff.trans ?_ (C.detect s (U ⊓ V) U hsub)
  constructor
  · intro g x hx; exact (C.repr_zoneInf U V s x).mpr ⟨hx, g hx⟩
  · intro g x hx; exact ((C.repr_zoneInf U V s x).mp (g hx)).2

theorem zone_leak_eq_zero {A : kx.Wire} {U V : C.Zone A} :
    C.zoneLeak U V = 0 ↔ U ≤ V := by
  rw [← vanish_top, ← C.zone_leAt_iff_vanish]
  exact ObsOrder.holdsTop U V

theorem zone_dim_mono {A : kx.Wire} {U V : C.Zone A} (h : U ≤ V) :
    C.zoneDim U ≤ C.zoneDim V := C.length_mono U V (h ⊤)

theorem zone_dim_ker_add_image {A B : kx.Wire} (U : C.Zone A) (f : kx.Arr A B) :
    C.zoneDim (C.cutZone U f) + C.zoneDim (C.imageZone U f) = C.zoneDim U :=
  C.rank_length U f

theorem pairPin_eq {A B : kx.Wire} {s : Obs G} (z : C.Pin s (Knobs.prod A B)) :
    C.pairPin (C.act (Knobs.fst A B) z) (C.act (Knobs.snd A B) z) = z := by
  have hsum := kx.coherent.sum_id A B
  change C.act (Knobs.inl A B) (C.act (Knobs.fst A B) z) +
    C.act (Knobs.inr A B) (C.act (Knobs.snd A B) z) = z
  rw [← C.act_comp, ← C.act_comp, ← C.act_add_map, hsum, C.act_id]

theorem zone_prod_image_fst {A B : kx.Wire} (U : C.Zone A) (V : C.Zone B) :
    C.imageZone (C.prodZone U V) (Knobs.fst A B) = U :=
  C.zone_ext fun x => by
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ((C.repr_prod U V z).mp hz).1
    · intro hx
      exact ⟨C.pairPin x 0, (C.repr_prod U V _).mpr
        ⟨by rw [C.fst_pairPin]; exact hx, by rw [C.snd_pairPin]; exact (C.repr ⊤ V).zero_mem⟩,
        C.fst_pairPin x 0⟩

theorem zone_prod_image_snd {A B : kx.Wire} (U : C.Zone A) (V : C.Zone B) :
    C.imageZone (C.prodZone U V) (Knobs.snd A B) = V :=
  C.zone_ext fun y => by
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ((C.repr_prod U V z).mp hz).2
    · intro hy
      exact ⟨C.pairPin 0 y, (C.repr_prod U V _).mpr
        ⟨by rw [C.fst_pairPin]; exact (C.repr ⊤ U).zero_mem, by rw [C.snd_pairPin]; exact hy⟩,
        C.snd_pairPin 0 y⟩

theorem zone_dim_eq_of_image {A B : kx.Wire} (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A B)
    (him : C.imageZone U f = V)
    (hinj : ∀ x ∈ C.repr ⊤ U, C.act f x = 0 → x = 0) :
    C.zoneDim U = C.zoneDim V := by
  have hk : C.cutZone U f = C.botZone A := C.zone_ext fun x => by
    rw [C.repr_cut, C.repr_bot]
    exact ⟨fun ⟨hx, hf⟩ => hinj x hx hf,
      fun h0 => by subst h0; exact ⟨(C.repr ⊤ U).zero_mem, C.act_zero f⟩⟩
  have hrl := C.zone_dim_ker_add_image U f
  rw [hk, him] at hrl
  change C.length (C.botZone A) + C.zoneDim V = C.zoneDim U at hrl
  rw [C.zone_dim_bot, zero_add] at hrl
  exact hrl.symm

theorem zone_dim_prod {A B : kx.Wire} (U : C.Zone A) (V : C.Zone B) :
    C.zoneDim (C.prodZone U V) = C.zoneDim U + C.zoneDim V := by
  have hrl := C.zone_dim_ker_add_image (C.prodZone U V) (Knobs.snd A B)
  rw [C.zone_prod_image_snd] at hrl
  have hker : C.zoneDim (C.cutZone (C.prodZone U V) (Knobs.snd A B)) = C.zoneDim U := by
    apply C.zone_dim_eq_of_image _ U (Knobs.fst A B)
    · apply C.zone_ext; intro x; rw [C.repr_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ((C.repr_prod U V z).mp ((C.repr_cut _ _ z).mp hz).1).1
      · intro hx
        refine ⟨C.pairPin x 0, ?_, C.fst_pairPin x 0⟩
        rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
        exact ⟨⟨hx, (C.repr ⊤ V).zero_mem⟩, rfl⟩
    · intro z hz hf
      have hs : C.act (Knobs.snd A B) z = 0 := ((C.repr_cut _ _ z).mp hz).2
      rw [← C.pairPin_eq z, hf, hs]
      change C.act (Knobs.inl A B) 0 + C.act (Knobs.inr A B) 0 = 0
      simp [C.act_zero]
  linarith

theorem zone_dim_inf_add_sup {A : kx.Wire} (U V : C.Zone A) :
    C.zoneDim (U ⊓ V) + C.zoneDim (U ⊔ V) = C.zoneDim U + C.zoneDim V := by
  have hrl := C.zone_dim_ker_add_image (C.prodZone U V) (Knobs.add A)
  have hprod := C.zone_dim_prod U V
  have hker : C.zoneDim (C.cutZone (C.prodZone U V) (Knobs.add A)) = C.zoneDim (U ⊓ V) := by
    apply C.zone_dim_eq_of_image _ (U ⊓ V) (Knobs.fst A A)
    · apply C.zone_ext; intro x; rw [C.repr_image]
      change _ ↔ x ∈ C.repr ⊤ (C.zoneInf U V)
      rw [C.repr_zoneInf]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [C.repr_cut, C.repr_prod] at hz
        have hadd := hz.2; rw [Knobs.add, C.act_add_map] at hadd
        have heq : C.act (Knobs.snd A A) z = -C.act (Knobs.fst A A) z :=
          eq_neg_of_add_eq_zero_right hadd
        exact ⟨hz.1.1, by have := (C.repr ⊤ V).neg_mem (heq ▸ hz.1.2); rwa [neg_neg] at this⟩
      · rintro ⟨hxU, hxV⟩
        refine ⟨C.pairPin x (-x), ?_, C.fst_pairPin x (-x)⟩
        rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.add,
          C.act_add_map, C.fst_pairPin, C.snd_pairPin, add_neg_cancel]
        exact ⟨⟨hxU, (C.repr ⊤ V).neg_mem hxV⟩, rfl⟩
    · intro z hz hf
      have ha := ((C.repr_cut _ _ z).mp hz).2
      rw [Knobs.add, C.act_add_map, hf, zero_add] at ha
      rw [← C.pairPin_eq z, hf, ha]
      change C.act (Knobs.inl A A) 0 + C.act (Knobs.inr A A) 0 = 0
      simp [C.act_zero]
  change C.zoneDim (C.cutZone (C.prodZone U V) (Knobs.add A)) + C.zoneDim (U ⊔ V) = _ at hrl
  linarith

instance zoneModular (A : kx.Wire) : IsModularLattice (C.Zone A) where
  sup_inf_le_assoc_of_le := fun {U} V {W} h s a ha => by
    obtain ⟨z, g⟩ := (C.repr_zoneInf (U ⊔ V) W s a).mp ha
    obtain ⟨x, hx, y, hy, rfl⟩ := (C.repr_zoneSup U V s a).mp z
    exact (C.repr_zoneSup U (V ⊓ W) s _).mpr
      ⟨x, hx, y, (C.repr_zoneInf V W s y).mpr
        ⟨hy, by
          have := (C.repr s W).sub_mem g (h s hx)
          simpa only [add_sub_cancel_left] using this⟩, rfl⟩

end HXSysFixed

/-! ## 2. Subquotient Objects, Subspaces, Products & Hyperproducts (`HObjFixed`) -/

structure HObjFixed (C : HXSysFixed G kx) where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : den ≤ num

namespace HObjFixed

variable {X Y Z : HObjFixed C}

def El (X : HObjFixed C) (s : Obs G) : Type 1 :=
  (C.repr s X.num) ⧸ (C.repr s X.den).addSubgroupOf (C.repr s X.num)

instance (X : HObjFixed C) : AddCommGroup (X.El s) :=
  inferInstanceAs (AddCommGroup ((C.repr s X.num) ⧸
    (C.repr s X.den).addSubgroupOf (C.repr s X.num)))

def view (X : HObjFixed C) (p : C.Pin s X.wire) (h : p ∈ C.repr s X.num) : X.El s :=
  QuotientAddGroup.mk (⟨p, h⟩ : C.repr s X.num)

theorem el_ind {motive : X.El s → Prop} (x : X.El s)
    (hview : ∀ p h, motive (X.view p h)) : motive x :=
  QuotientAddGroup.induction_on x (fun p => hview p.1 p.2)

theorem view_eq {p q : C.Pin s X.wire} {h : p ∈ C.repr s X.num} {k : q ∈ C.repr s X.num} :
    X.view p h = X.view q k ↔ p - q ∈ C.repr s X.den :=
  QuotientAddGroup.eq_iff_sub_mem

theorem view_zero (X : HObjFixed C) : X.view 0 (C.repr s X.num).zero_mem = (0 : X.El s) := rfl

theorem view_eq_zero {p : C.Pin s X.wire} {h : p ∈ C.repr s X.num} :
    X.view p h = 0 ↔ p ∈ C.repr s X.den := by
  rw [← view_zero, view_eq, sub_zero]

def dim (X : HObjFixed C) : G.R := C.zoneDim X.num - C.zoneDim X.den

protected structure HSub (X : HObjFixed C) where
  zone : C.Zone X.wire
  lo : X.den ≤ zone
  hi : zone ≤ X.num

namespace HSub

variable {U V : X.HSub} {x y : X.El s}

theorem zone_injective : Function.Injective (@zone G kx C X) := by
  rintro ⟨z, _, _⟩ ⟨z', _, _⟩ h
  change z = z' at h; subst z; rfl

def contains (U : X.HSub) (x : X.El s) : Prop :=
  ∃ p, ∃ h : p ∈ C.repr s U.zone, x = X.view p (U.hi s h)

theorem view_mem {p : C.Pin s X.wire} {h : p ∈ C.repr s X.num} :
    U.contains (X.view p h) ↔ p ∈ C.repr s U.zone := by
  constructor
  · rintro ⟨q, k, e⟩
    have := (C.repr s U.zone).add_mem (U.lo s (view_eq.mp e)) k
    simpa only [sub_add_cancel] using this
  · intro hp; exact ⟨p, hp, rfl⟩

theorem zero_mem (U : X.HSub) : U.contains (0 : X.El s) :=
  ⟨0, (C.repr s U.zone).zero_mem, rfl⟩

theorem mem_add (U : X.HSub) (hx : U.contains x) (hy : U.contains y) :
    U.contains (x + y) := by
  obtain ⟨p, h, rfl⟩ := hx; obtain ⟨q, k, rfl⟩ := hy
  exact ⟨p + q, (C.repr s U.zone).add_mem h k, rfl⟩

theorem neg_mem (U : X.HSub) (hx : U.contains x) : U.contains (-x) := by
  obtain ⟨p, h, rfl⟩ := hx
  exact ⟨-p, (C.repr s U.zone).neg_mem h, rfl⟩

theorem sub_mem (U : X.HSub) (hx : U.contains x) (hy : U.contains y) :
    U.contains (x - y) := by
  rw [sub_eq_add_neg]; exact U.mem_add hx (U.neg_mem hy)

theorem ext (h : ∀ x : X.El ⊤, U.contains x ↔ V.contains x) : U = V := by
  apply zone_injective; apply C.zone_ext; intro p
  constructor
  · intro hp; exact view_mem.mp ((h (X.view p (U.hi ⊤ hp))).mp (view_mem.mpr hp))
  · intro hp; exact view_mem.mp ((h (X.view p (V.hi ⊤ hp))).mpr (view_mem.mpr hp))

instance : PartialOrder X.HSub where
  le U V := ∀ ⦃s⦄ ⦃x : X.El s⦄, U.contains x → V.contains x
  le_refl _ _ _ := id
  le_trans _ _ _ h1 h2 _ _ hx := h2 (h1 hx)
  le_antisymm _ _ h1 h2 := ext fun _ => ⟨fun x => h1 x, fun x => h2 x⟩

instance : Bot X.HSub := ⟨⟨X.den, le_rfl, X.le⟩⟩
instance : Top X.HSub := ⟨⟨X.num, X.le, le_rfl⟩⟩

theorem mem_bot : (⊥ : X.HSub).contains x ↔ x = 0 := by
  induction x using el_ind with
  | hview p h => exact view_mem.trans view_eq_zero.symm

theorem mem_top : (⊤ : X.HSub).contains x := by
  induction x using el_ind with
  | hview p h => exact view_mem.mpr h

instance : BoundedOrder X.HSub where
  bot_le U _ _ hx := by rw [mem_bot.mp hx]; exact U.zero_mem
  le_top _ _ _ _ := mem_top

instance : Min X.HSub := ⟨fun U V => ⟨U.zone ⊓ V.zone, le_inf U.lo V.lo, inf_le_left.trans U.hi⟩⟩
instance : Max X.HSub := ⟨fun U V => ⟨U.zone ⊔ V.zone, U.lo.trans le_sup_left, sup_le U.hi V.hi⟩⟩

theorem mem_inf : (U ⊓ V).contains x ↔ U.contains x ∧ V.contains x := by
  induction x using el_ind with
  | hview p h => simp only [view_mem]; exact C.repr_zoneInf U.zone V.zone s p

instance : SemilatticeInf X.HSub where
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ hx := (mem_inf.mp hx).1
  inf_le_right _ _ _ _ hx := (mem_inf.mp hx).2
  le_inf _ _ _ h1 h2 _ _ hx := mem_inf.mpr ⟨h1 hx, h2 hx⟩

instance : SemilatticeSup X.HSub where
  sup := (· ⊔ ·)
  le_sup_left U V _ _ hx := by
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, (le_sup_left : U.zone ≤ U.zone ⊔ V.zone) _ hp, rfl⟩
  le_sup_right U V _ _ hx := by
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, (le_sup_right : V.zone ≤ U.zone ⊔ V.zone) _ hp, rfl⟩
  sup_le U V W h1 h2 _ _ hx := by
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup U.zone V.zone _ p).mp hp
    have hW1 : u ∈ C.repr _ W.zone := view_mem.mp (h1 (view_mem.mpr hu : U.contains (X.view u (U.hi _ hu))))
    have hW2 : v ∈ C.repr _ W.zone := view_mem.mp (h2 (view_mem.mpr hv : V.contains (X.view v (V.hi _ hv))))
    exact view_mem.mpr ((C.repr _ W.zone).add_mem hW1 hW2)

instance : Lattice X.HSub := { (inferInstance : SemilatticeSup X.HSub), (inferInstance : SemilatticeInf X.HSub) with }

end HSub

end HObjFixed

end Conjectures.Bsd.OraclePlateProof.HXFixed

end F05bHObjFixed
-- ===== end Conjectures.Bsd.OraclePlateProof.F05bHObjFixed =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F05cPlateFixed =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Products, hyperproducts, HHom, HIso, and PlateFixed / PlateFixed.Strict /
PlateFixed.Theorem over the 5-field fixed HXSysFixed.

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/{Prod,Pi,Rel,Graph,Hom,Iso}.lean
- OAI/NumberTheory/EllipticRank/HX/{Little,Plate}.lean
-/

noncomputable section F05cPlateFixed

namespace Conjectures.Bsd.OraclePlateProof.HXFixed

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open scoped Classical

variable {G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {s : Obs G}

namespace HObjFixed

variable {X Y Z : HObjFixed C}

/-! ## 3. Products, Hyperproducts & Power Objects -/

abbrev prod (X Y : HObjFixed C) : HObjFixed C where
  wire := Knobs.prod X.wire Y.wire
  num := C.prodZone X.num Y.num
  den := C.prodZone X.den Y.den
  le s z hz := by
    rw [C.repr_prod] at hz ⊢
    exact ⟨X.le s hz.1, Y.le s hz.2⟩

def elFst (z : (X.prod Y).El s) : X.El s :=
  QuotientAddGroup.lift ((C.repr s (X.prod Y).den).addSubgroupOf (C.repr s (X.prod Y).num))
    { toFun := fun p => X.view (C.act (Knobs.fst X.wire Y.wire) p.1) (((C.repr_prod _ _ _).mp p.2).1)
      map_zero' := view_eq_zero.mpr (by
        change C.act (Knobs.fst X.wire Y.wire) 0 ∈ C.repr s X.den
        rw [C.act_zero]; exact (C.repr s X.den).zero_mem)
      map_add' := fun p q => view_eq.mpr (by
        change C.act (Knobs.fst X.wire Y.wire) (p.1 + q.1) - (C.act (Knobs.fst X.wire Y.wire) p.1 + C.act (Knobs.fst X.wire Y.wire) q.1) ∈ C.repr s X.den
        rw [C.act_add, sub_self]; exact (C.repr s X.den).zero_mem) }
    (fun p hp => by
      change X.view _ _ = 0
      rw [view_eq_zero]
      exact ((C.repr_prod X.den Y.den _).mp hp).1) z

def elSnd (z : (X.prod Y).El s) : Y.El s :=
  QuotientAddGroup.lift ((C.repr s (X.prod Y).den).addSubgroupOf (C.repr s (X.prod Y).num))
    { toFun := fun p => Y.view (C.act (Knobs.snd X.wire Y.wire) p.1) (((C.repr_prod _ _ _).mp p.2).2)
      map_zero' := view_eq_zero.mpr (by
        change C.act (Knobs.snd X.wire Y.wire) 0 ∈ C.repr s Y.den
        rw [C.act_zero]; exact (C.repr s Y.den).zero_mem)
      map_add' := fun p q => view_eq.mpr (by
        change C.act (Knobs.snd X.wire Y.wire) (p.1 + q.1) - (C.act (Knobs.snd X.wire Y.wire) p.1 + C.act (Knobs.snd X.wire Y.wire) q.1) ∈ C.repr s Y.den
        rw [C.act_add, sub_self]; exact (C.repr s Y.den).zero_mem) }
    (fun p hp => by
      change Y.view _ _ = 0
      rw [view_eq_zero]
      exact ((C.repr_prod X.den Y.den _).mp hp).2) z

def elPair (x : X.El s) (y : Y.El s) : (X.prod Y).El s :=
  if h : ∃ z : (X.prod Y).El s, elFst z = x ∧ elSnd z = y then h.choose else 0

theorem elPair_fst (x : X.El s) (y : Y.El s) : elFst (elPair x y) = x := by
  have hex : ∃ z : (X.prod Y).El s, elFst z = x ∧ elSnd z = y := by
    induction x using el_ind with | hview p hp =>
    induction y using el_ind with | hview q hq =>
    refine ⟨(X.prod Y).view (C.pairPin p q)
      ((C.repr_prod X.num Y.num _).mpr ⟨by rwa [C.fst_pairPin], by rwa [C.snd_pairPin]⟩), ?_, ?_⟩
    · change X.view (C.act (Knobs.fst _ _) (C.pairPin p q)) _ = X.view p hp
      rw [view_eq, C.fst_pairPin, sub_self]; exact (C.repr s X.den).zero_mem
    · change Y.view (C.act (Knobs.snd _ _) (C.pairPin p q)) _ = Y.view q hq
      rw [view_eq, C.snd_pairPin, sub_self]; exact (C.repr s Y.den).zero_mem
  rw [elPair, dite_eq_left hex]; exact hex.choose_spec.1

theorem elPair_snd (x : X.El s) (y : Y.El s) : elSnd (elPair x y) = y := by
  have hex : ∃ z : (X.prod Y).El s, elFst z = x ∧ elSnd z = y := by
    induction x using el_ind with | hview p hp =>
    induction y using el_ind with | hview q hq =>
    refine ⟨(X.prod Y).view (C.pairPin p q)
      ((C.repr_prod X.num Y.num _).mpr ⟨by rwa [C.fst_pairPin], by rwa [C.snd_pairPin]⟩), ?_, ?_⟩
    · change X.view (C.act (Knobs.fst _ _) (C.pairPin p q)) _ = X.view p hp
      rw [view_eq, C.fst_pairPin, sub_self]; exact (C.repr s X.den).zero_mem
    · change Y.view (C.act (Knobs.snd _ _) (C.pairPin p q)) _ = Y.view q hq
      rw [view_eq, C.snd_pairPin, sub_self]; exact (C.repr s Y.den).zero_mem
  rw [elPair, dite_eq_left hex]; exact hex.choose_spec.2

theorem elFst_view {p : C.Pin s (X.prod Y).wire} (hp : p ∈ C.repr s (X.prod Y).num) :
    elFst ((X.prod Y).view p hp) = X.view (C.act (Knobs.fst X.wire Y.wire) p)
      (((C.repr_prod X.num Y.num p).mp hp).1) := rfl

theorem elSnd_view {p : C.Pin s (X.prod Y).wire} (hp : p ∈ C.repr s (X.prod Y).num) :
    elSnd ((X.prod Y).view p hp) = Y.view (C.act (Knobs.snd X.wire Y.wire) p)
      (((C.repr_prod X.num Y.num p).mp hp).2) := rfl

theorem elProd_ext {z w : (X.prod Y).El s} (h1 : elFst z = elFst w) (h2 : elSnd z = elSnd w) :
    z = w := by
  induction z using el_ind with | hview p hp =>
  induction w using el_ind with | hview q hq =>
  rw [view_eq]
  exact (C.repr_prod X.den Y.den (p - q)).mpr
    ⟨by rw [C.act_sub]; exact view_eq.mp h1, by rw [C.act_sub]; exact view_eq.mp h2⟩

theorem elPair_elFst_elSnd (z : (X.prod Y).El s) : elPair (elFst z) (elSnd z) = z :=
  elProd_ext (elPair_fst ..) (elPair_snd ..)

theorem elPair_add (x1 x2 : X.El s) (y1 y2 : Y.El s) :
    elPair (x1 + x2) (y1 + y2) = elPair x1 y1 + elPair x2 y2 := by
  have hf : ∀ a b : (X.prod Y).El s, elFst (a + b) = elFst a + elFst b := fun a b => map_add _ a b
  have hs : ∀ a b : (X.prod Y).El s, elSnd (a + b) = elSnd a + elSnd b := fun a b => map_add _ a b
  exact elProd_ext
    (by rw [elPair_fst, hf, elPair_fst, elPair_fst])
    (by rw [elPair_snd, hs, elPair_snd, elPair_snd])

/-- Linear morphisms between `HObjFixed` objects (additive maps respecting top-observation graphs). -/
structure HHom (X Y : HObjFixed C) where
  toFun : ∀ {s : Obs G}, X.El s → Y.El s
  map_add' : ∀ {s : Obs G} (x y : X.El s), toFun (x + y) = toFun x + toFun y
  imageSub : X.HSub → Y.HSub
  preimageSub : Y.HSub → X.HSub
  mem_image' : ∀ {U : X.HSub} {s : Obs G} {y : Y.El s},
    (imageSub U).contains y ↔ ∃ x : X.El s, U.contains x ∧ toFun x = y
  mem_preimage' : ∀ {V : Y.HSub} {s : Obs G} {x : X.El s},
    (preimageSub V).contains x ↔ V.contains (toFun x)

instance : CoeFun (HHom X Y) (fun _ => ∀ {s : Obs G}, X.El s → Y.El s) := ⟨HHom.toFun⟩

namespace HHom

theorem apply_zero (f : HHom X Y) : f (0 : X.El s) = 0 := by
  have h := f.map_add' (0 : X.El s) 0
  rw [add_zero] at h
  have := congrArg (fun y => y - f 0) h
  simpa only [sub_self, add_sub_cancel_right] using this.symm

theorem apply_neg (f : HHom X Y) (x : X.El s) : f (-x) = -f x :=
  eq_neg_of_add_eq_zero_left (by rw [← f.map_add', neg_add_cancel, f.apply_zero])

theorem apply_sub (f : HHom X Y) (x y : X.El s) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, f.map_add', f.apply_neg, sub_eq_add_neg]

def image (f : HHom X Y) (U : X.HSub) : Y.HSub := f.imageSub U
def preimage (f : HHom X Y) (V : Y.HSub) : X.HSub := f.preimageSub V
def ker (f : HHom X Y) : X.HSub := f.preimage ⊥
def range (f : HHom X Y) : Y.HSub := f.image ⊤

theorem mem_image (f : HHom X Y) {U : X.HSub} {y : Y.El s} :
    (f.image U).contains y ↔ ∃ x : X.El s, U.contains x ∧ f x = y := f.mem_image'

theorem mem_preimage (f : HHom X Y) {V : Y.HSub} {x : X.El s} :
    (f.preimage V).contains x ↔ V.contains (f x) := f.mem_preimage'

theorem mem_ker (f : HHom X Y) {x : X.El s} :
    f.ker.contains x ↔ f x = 0 := f.mem_preimage.trans HSub.mem_bot

theorem mem_range (f : HHom X Y) {y : Y.El s} :
    f.range.contains y ↔ ∃ x : X.El s, f x = y :=
  f.mem_image.trans (by simp [HSub.mem_top])

theorem image_mono (f : HHom X Y) {U V : X.HSub} (h : U ≤ V) : f.image U ≤ f.image V :=
  fun _ _ hy => let ⟨x, hx, he⟩ := f.mem_image.mp hy; f.mem_image.mpr ⟨x, h hx, he⟩

theorem image_le (f : HHom X Y) {U : X.HSub} {V : Y.HSub} :
    f.image U ≤ V ↔ U ≤ f.preimage V := by
  constructor
  · intro h _ x hx; exact f.mem_preimage.mpr (h (f.mem_image.mpr ⟨x, hx, rfl⟩))
  · intro h _ y hy; obtain ⟨x, hx, rfl⟩ := f.mem_image.mp hy; exact f.mem_preimage.mp (h hx)

theorem ker_le_preimage (f : HHom X Y) (V : Y.HSub) : f.ker ≤ f.preimage V :=
  fun _ _ hx => f.mem_preimage.mpr (by rw [f.mem_ker.mp hx]; exact V.zero_mem)

theorem image_preimage (f : HHom X Y) (V : Y.HSub) : f.image (f.preimage V) = f.range ⊓ V :=
  HSub.ext fun y => by
    rw [f.mem_image, HSub.mem_inf, f.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, f.mem_preimage.mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hV⟩; exact ⟨x, f.mem_preimage.mpr hV, rfl⟩

theorem preimage_inf (f : HHom X Y) (U V : Y.HSub) :
    f.preimage (U ⊓ V) = f.preimage U ⊓ f.preimage V :=
  HSub.ext fun _ => by simp only [f.mem_preimage, HSub.mem_inf]

theorem ext {f g : HHom X Y} (h : ∀ {s : Obs G} (x : X.El s), f x = g x) : f = g := by
  cases f with | mk ff ma im pr mi mp =>
  cases g with | mk gf mg in' pn ni np =>
  have hf : @ff = @gf := funext fun s => funext fun x => h x
  subst hf
  have hi : im = in' := funext fun U => HSub.ext fun y => (mi).trans (ni).symm
  have hp : pr = pn := funext fun V => HSub.ext fun x => (mp).trans (np).symm
  subst hi; subst hp; rfl

def id (X : HObjFixed C) : HHom X X where
  toFun x := x
  map_add' _ _ := rfl
  imageSub U := U
  preimageSub V := V
  mem_image' := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  mem_preimage' := Iff.rfl

def zero (X Y : HObjFixed C) : HHom X Y where
  toFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  imageSub _ := ⊥
  preimageSub _ := ⊤
  mem_image' := ⟨fun h => ⟨0, HSub.zero_mem _, (HSub.mem_bot.mp h).symm⟩,
    fun ⟨_, _, e⟩ => HSub.mem_bot.mpr e.symm⟩
  mem_preimage' := ⟨fun _ => HSub.zero_mem _, fun _ => HSub.mem_top⟩

def comp (g : HHom Y Z) (f : HHom X Y) : HHom X Z where
  toFun x := g (f x)
  map_add' x y := by rw [f.map_add', g.map_add']
  imageSub U := g.image (f.image U)
  preimageSub W := f.preimage (g.preimage W)
  mem_image' := by
    intro U s z
    rw [g.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; obtain ⟨x, hx, rfl⟩ := f.mem_image.mp hy; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨f x, f.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
  mem_preimage' := by
    intro W s x; rw [f.mem_preimage, g.mem_preimage]

@[simp] theorem id_apply (x : X.El s) : HHom.id X x = x := rfl
@[simp] theorem zero_apply (x : X.El s) : HHom.zero X Y x = 0 := rfl
@[simp] theorem comp_apply (g : HHom Y Z) (f : HHom X Y) (x : X.El s) :
    g.comp f x = g (f x) := rfl
theorem comp_id (f : HHom X Y) : f.comp (HHom.id X) = f := ext fun _ => rfl
theorem id_comp (f : HHom X Y) : (HHom.id Y).comp f = f := ext fun _ => rfl
theorem comp_assoc {W : HObjFixed C} (h : HHom Z W) (g : HHom Y Z) (f : HHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ => rfl
theorem image_comp (g : HHom Y Z) (f : HHom X Y) (U : X.HSub) :
    (g.comp f).image U = g.image (f.image U) := rfl

end HHom

structure HIso (X Y : HObjFixed C) where
  hom : HHom X Y
  inv : HHom Y X
  inv_hom : ∀ {s : Obs G} (x : X.El s), inv (hom x) = x
  hom_inv : ∀ {s : Obs G} (y : Y.El s), hom (inv y) = y

/-- Hyperproduct of `HObjFixed` objects with `LegalFam` guards matching `HXSysFixed`! -/
private theorem piZone_le_of_top {I : Obj.{0}} (hI : G.Small I) {W : I → kx.Wire}
    (hW : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) W)
    {U V : ∀ i, C.Zone (W i)}
    (hU : @LegalFam I (fun i => C.Zone (W i)) C.zoneSpace (fun i => C.zoneLaw (W i)) U)
    (hV : @LegalFam I (fun i => C.Zone (W i)) C.zoneSpace (fun i => C.zoneLaw (W i)) V)
    (hle : ∀ i, U i ≤ V i) : C.piZone hI U ≤ C.piZone hI V :=
  (ObsOrder.holdsTop (C.piZone hI U) (C.piZone hI V)).mp fun x hx =>
    (C.repr_pi (s := ⊤) hI hI hW hV x).mpr fun i =>
      hle i ⊤ ((C.repr_pi (s := ⊤) hI hI hW hU x).mp hx i)

private theorem eval_image_pi_le {I : Obj.{0}} (hI : G.Small I) {W : I → kx.Wire}
    (hW : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) W)
    (U : ∀ i, C.Zone (W i))
    (hU : @LegalFam I (fun i => C.Zone (W i)) C.zoneSpace (fun i => C.zoneLaw (W i)) U) (i : I) :
    C.imageZone (C.piZone hI U) (Knobs.eval W i) ≤ U i :=
  (ObsOrder.holdsTop _ _).mp fun _ hy => by
    obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ _).mp hy
    exact (C.repr_pi (s := ⊤) hI hI hW hU x).mp hx i

private theorem eval_mem_pi_zone {I : Obj.{0}} (hI : G.Small I) {W : I → kx.Wire}
    (hW : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) W)
    (U : ∀ i, C.Zone (W i))
    (hU : @LegalFam I (fun i => C.Zone (W i)) C.zoneSpace (fun i => C.zoneLaw (W i)) U)
    {s : Obs G} {x : C.Pin s (Knobs.pi W)}
    (hx : x ∈ C.repr s (C.piZone hI U)) (i : I) :
    C.act (Knobs.eval W i) x ∈ C.repr s (U i) :=
  eval_image_pi_le hI hW U hU i s ((C.repr_image _ _ _).mpr ⟨x, hx, rfl⟩)

abbrev pi {I : Obj.{0}} (hI : G.Small I) (A : I → HObjFixed C)
    (hW : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) (fun i => (A i).wire))
    (hN : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).num))
    (hD : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).den)) : HObjFixed C where
  wire := Knobs.pi (fun i => (A i).wire)
  num := C.piZone hI (fun i => (A i).num)
  den := C.piZone hI (fun i => (A i).den)
  le := piZone_le_of_top hI hW hD hN (fun i => (A i).le)

def evalHom {I : Obj.{0}} (hI : G.Small I) (A : I → HObjFixed C)
    (hW : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) (fun i => (A i).wire))
    (hN : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).num))
    (hD : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).den)) (i : I) :
    HHom (pi hI A hW hN hD) (A i) where
  toFun {s} :=
    QuotientAddGroup.lift ((C.repr s (pi hI A hW hN hD).den).addSubgroupOf (C.repr s (pi hI A hW hN hD).num))
      { toFun := fun p => (A i).view (C.act (Knobs.eval (fun j => (A j).wire) i) p.1)
          (eval_mem_pi_zone hI hW (fun j => (A j).num) hN p.2 i)
        map_zero' := view_eq_zero.mpr (by
          change C.act (Knobs.eval (fun j => (A j).wire) i) 0 ∈ C.repr s (A i).den
          rw [C.act_zero]; exact (C.repr s (A i).den).zero_mem)
        map_add' := fun p q => view_eq.mpr (by
          change C.act (Knobs.eval (fun j => (A j).wire) i) (p.1 + q.1) -
            (C.act (Knobs.eval (fun j => (A j).wire) i) p.1 + C.act (Knobs.eval (fun j => (A j).wire) i) q.1) ∈ C.repr s (A i).den
          rw [C.act_add, sub_self]; exact (C.repr s (A i).den).zero_mem) }
      (fun p hp => by
        change (A i).view _ _ = 0
        rw [view_eq_zero]
        exact eval_mem_pi_zone hI hW (fun j => (A j).den) hD hp i)
  map_add' {s} x y := map_add _ x y
  imageSub U :=
    let Z := C.zoneSup (C.imageZone U.zone (Knobs.eval (fun j => (A j).wire) i)) (A i).den
    ⟨Z, fun s y hy => (C.repr_zoneSup _ _ _ _).mpr ⟨0, (C.repr s _).zero_mem, y, hy, zero_add y⟩,
      fun s y hy => by
        obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup _ _ _ _).mp hy
        obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ _).mp hu
        exact (C.repr s (A i).num).add_mem (eval_mem_pi_zone hI hW (fun j => (A j).num) hN (U.hi s hx) i)
          ((A i).le s hv)⟩
  preimageSub V :=
    let PW := Knobs.pi (fun j => (A j).wire)
    let W := C.imageZone (C.cutZone (C.prodZone (pi hI A hW hN hD).num V.zone)
      (Knobs.Arr.comp (Knobs.eval (fun j => (A j).wire) i) (Knobs.fst PW (A i).wire) - Knobs.snd PW (A i).wire))
      (Knobs.fst PW (A i).wire)
    ⟨W,
      fun s x hx => by
        refine (C.repr_image _ _ _).mpr ⟨C.pairPin x (C.act (Knobs.eval (fun j => (A j).wire) i) x), ?_,
          C.fst_pairPin ..⟩
        refine (C.repr_cut _ _ _).mpr ⟨(C.repr_prod _ _ _).mpr
          ⟨by rw [C.fst_pairPin]; exact (pi hI A hW hN hD).le s hx,
           by rw [C.snd_pairPin]; exact V.lo s (eval_mem_pi_zone hI hW (fun j => (A j).den) hD hx i)⟩, ?_⟩
        rw [C.act_sub_map, C.act_comp, C.fst_pairPin, C.snd_pairPin, sub_self],
      fun s x hx => by
        obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ _).mp hx
        exact ((C.repr_prod _ _ z).mp ((C.repr_cut _ _ z).mp hz).1).1⟩
  mem_image' := by
    intro U s y
    constructor
    · intro hy
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨u, hu, v, hv, hp_eq⟩ := (C.repr_zoneSup _ _ _ _).mp hp
      obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ _).mp hu
      refine ⟨(pi hI A hW hN hD).view x (U.hi s hx), HSub.view_mem.mpr hx, ?_⟩
      change (A i).view (C.act (Knobs.eval _ i) x) _ = (A i).view p _
      rw [view_eq, ← hp_eq]
      have : C.act (Knobs.eval (fun j => (A j).wire) i) x - (C.act (Knobs.eval (fun j => (A j).wire) i) x + v) = -v := by abel
      rw [this]; exact (C.repr s (A i).den).neg_mem hv
    · rintro ⟨x, hx, rfl⟩
      induction x using el_ind with | hview p hp =>
      exact HSub.view_mem.mpr ((C.repr_zoneSup _ _ _ _).mpr
        ⟨_, (C.repr_image _ _ _).mpr ⟨p, HSub.view_mem.mp hx, rfl⟩, 0, (C.repr s (A i).den).zero_mem, add_zero _⟩)
  mem_preimage' := by
    intro V s x
    induction x using el_ind with | hview p hp =>
    rw [HSub.view_mem]
    have hl : (QuotientAddGroup.lift
        ((C.repr s (pi hI A hW hN hD).den).addSubgroupOf (C.repr s (pi hI A hW hN hD).num))
        { toFun := fun q => (A i).view (C.act (Knobs.eval (fun j => (A j).wire) i) q.1)
            (eval_mem_pi_zone hI hW (fun j => (A j).num) hN q.2 i)
          map_zero' := view_eq_zero.mpr (by
            change C.act (Knobs.eval (fun j => (A j).wire) i) 0 ∈ C.repr s (A i).den
            rw [C.act_zero]; exact (C.repr s (A i).den).zero_mem)
          map_add' := fun q1 q2 => view_eq.mpr (by
            change C.act (Knobs.eval (fun j => (A j).wire) i) (q1.1 + q2.1) -
              (C.act (Knobs.eval (fun j => (A j).wire) i) q1.1 + C.act (Knobs.eval (fun j => (A j).wire) i) q2.1) ∈ C.repr s (A i).den
            rw [C.act_add, sub_self]; exact (C.repr s (A i).den).zero_mem) }
        (fun q hq => by
          change (A i).view _ _ = 0
          rw [view_eq_zero]
          exact eval_mem_pi_zone hI hW (fun j => (A j).den) hD hq i))
        ((pi hI A hW hN hD).view p hp) =
        (A i).view (C.act (Knobs.eval (fun j => (A j).wire) i) p)
          (eval_mem_pi_zone hI hW (fun j => (A j).num) hN hp i) := rfl
    rw [hl, HSub.view_mem, C.repr_image]
    constructor
    · rintro ⟨z, hz, he⟩
      have hz' := (C.repr_cut _ _ z).mp hz
      have hzp := (C.repr_prod _ _ z).mp hz'.1
      have hsub := hz'.2
      rw [C.act_sub_map, C.act_comp] at hsub
      exact he ▸ (sub_eq_zero.mp hsub ▸ hzp.2)
    · intro hV
      refine ⟨C.pairPin p (C.act (Knobs.eval (fun j => (A j).wire) i) p), ?_, C.fst_pairPin ..⟩
      refine (C.repr_cut _ _ _).mpr ⟨(C.repr_prod _ _ _).mpr
        ⟨by rw [C.fst_pairPin]; exact hp, by rw [C.snd_pairPin]; exact hV⟩, ?_⟩
      rw [C.act_sub_map, C.act_comp, C.fst_pairPin, C.snd_pairPin, sub_self]

def elEval {I : Obj.{0}} (hI : G.Small I) {A : I → HObjFixed C}
    (hW : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) (fun i => (A i).wire))
    (hN : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).num))
    (hD : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).den))
    (x : (pi hI A hW hN hD).El s) (i : I) : (A i).El s :=
  evalHom hI A hW hN hD i x

def piSub {I : Obj.{0}} (hI : G.Small I) {A : I → HObjFixed C}
    (hW : @LegalFam I (fun _ => kx.Wire) kx.wireSpace (fun _ => kx.wireLaw) (fun i => (A i).wire))
    (hN : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).num))
    (hD : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (A i).den))
    (U : ∀ i, (A i).HSub)
    (hU : @LegalFam I (fun i => C.Zone (A i).wire) C.zoneSpace
      (fun i => C.zoneLaw (A i).wire) (fun i => (U i).zone)) :
    (pi hI A hW hN hD).HSub where
  zone := C.piZone hI (fun i => (U i).zone)
  lo := piZone_le_of_top hI hW hD hU (fun i => (U i).lo)
  hi := piZone_le_of_top hI hW hU hN (fun i => (U i).hi)

def pow (X : HObjFixed C) {I : Obj.{0}} (hI : G.Small I) : HObjFixed C :=
  pi hI (fun _ => X)
    (fun P _ => kx.allWire.legal_all X.wire P)
    (fun P _ => (C.zoneAll X.wire).legal_all X.num P)
    (fun P _ => (C.zoneAll X.wire).legal_all X.den P)

end HObjFixed

/-! ## 4. `PlateFixed`, `PlateFixed.Strict`, and `PlateFixed.Theorem` -/

open Conjectures.Bsd.OraclePlateProof.HX.Little

/-- Realize a `Little.Wire D` as a power of `X : HObjFixed C` along `h : D ≤ G`. -/
abbrev onFixed {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (h : D ≤ G) (X : HObjFixed C)
    (A : Wire D) : HObjFixed C :=
  X.pow ⟨A.small.finite, Scale.mod_mono h A.small.card⟩

/-- Exact `Plate` interface over 5-field fixed `HXSysFixed` (`OAI` `HX/Plate.lean`). -/
structure PlateFixed {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} (h : D ≤ G) (X : HObjFixed C) where
  run : ∀ {A B : Wire D}, LArr A B → HObjFixed.HHom (onFixed h X A) (onFixed h X B)
  run_zero : ∀ {A B : Wire D}, run (0 : LArr A B) = HObjFixed.HHom.zero _ _
  run_id : ∀ {A : Wire D}, run (lid A) = HObjFixed.HHom.id _
  run_comp : ∀ {A B F : Wire D} (g : LArr B F) (f : LArr A B),
    run (g.comp f) = (run g).comp (run f)
  run_sub : ∀ {A B : Wire D} (f g : LArr A B) {s : Obs G} (x : (onFixed h X A).El s),
    run (f - g) x = run f x - run g x
  subSpace : Space.{2}
  subLaw : ∀ A : Wire D, Law ((onFixed h X A).HSub) subSpace
  natSpace : Space.{1}
  natLaw : Law (Hy ℕ) natSpace
  rSpace : Space.{1}
  rLaw : Law D.R rSpace
  Tight : ∀ {A : Wire D}, (onFixed h X A).HSub → Prop
  length : ∀ {A : Wire D}, (onFixed h X A).HSub → D.R
  tight_bot : ∀ (A : Wire D), Tight (A := A) ⊥
  tight_top : ∀ (A : Wire D), Tight (A := A) ⊤
  tight_inf : ∀ {A : Wire D} {U V : (onFixed h X A).HSub}, Tight U → Tight V → Tight (U ⊓ V)
  tight_sup : ∀ {A : Wire D} {U V : (onFixed h X A).HSub}, Tight U → Tight V → Tight (U ⊔ V)
  tight_image : ∀ {A B : Wire D} (f : LArr A B) {U}, Tight U → Tight ((run f).image U)
  tight_preimage : ∀ {A B : Wire D} (f : LArr A B) {V}, Tight V → Tight ((run f).preimage V)
  piSub : ∀ {I : Obj.{0}} (hID : D.Small I) (hIG : G.Small I)
    (W : I → Wire D) (hW : FamilyInternal W),
    (∀ i, (onFixed h X (W i)).HSub) → (onFixed h X (Little.pi W)).HSub
  mem_piSub : ∀ {I : Obj.{0}} (hID : D.Small I) (hIG : G.Small I)
    (W : I → Wire D) (hW : FamilyInternal W)
    (U : ∀ i, (onFixed h X (W i)).HSub) {s : Obs G} (x : (onFixed h X (Little.pi W)).El s),
    (piSub hID hIG W hW U).contains x ↔ ∀ i, (U i).contains (run (Little.eval W i) x)
  tight_pi : ∀ {I : Obj.{0}} (hID : D.Small I) (hIG : G.Small I)
    {W : I → Wire D} (hW : FamilyInternal W)
    {U : ∀ i, (onFixed h X (W i)).HSub},
    (∀ i, Tight (U i)) →
    (∀ (P : Probe) (r : Arr P.obj I),
      @Plot P (fun p => (onFixed h X (W (ieval r p))).HSub) subSpace (fun p => subLaw (W (ieval r p)))
        (fun p => U (ieval r p))) →
    Tight (piSub hID hIG W hW U)
  plot_length : ∀ {P : Probe} {A : P → Wire D} {U : ∀ p, (onFixed h X (A p)).HSub},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun p => (onFixed h X (A p)).HSub) subSpace (fun p => subLaw (A p)) U →
    (∀ p, Tight (U p)) →
    @Plot P (fun _ => D.R) rSpace (fun _ => rLaw) (fun p => length (U p))
  length_bot : ∀ (A : Wire D), @length A ⊥ = 0
  length_mono : ∀ {A : Wire D} {U V : (onFixed h X A).HSub},
    Tight U → Tight V → U ≤ V → length U ≤ length V
  length_modular : ∀ {A : Wire D} {U V : (onFixed h X A).HSub},
    Tight U → Tight V → length (U ⊓ V) + length (U ⊔ V) = length U + length V
  length_split : ∀ {A B : Wire D} (f : LArr A B) {U} (_t : Tight U),
    length (U ⊓ (run f).ker) + length ((run f).image U) = length U
  browse : ℕ → ∀ (A : Wire D), Hy ℕ → (onFixed h X A).HSub
  plot_browse : ∀ (n : ℕ) {P : Probe} {A : P → Wire D} {i : P → Hy ℕ},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun _ => Hy ℕ) natSpace (fun _ => natLaw) i →
    @Plot P (fun p => (onFixed h X (A p)).HSub) subSpace (fun p => subLaw (A p))
      (fun p => browse n (A p) (i p))
  enum_all : ∀ {P : Probe} {A : P → Wire D}
    {U : ∀ p, (onFixed h X (A p)).HSub},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun p => (onFixed h X (A p)).HSub) subSpace (fun p => subLaw (A p)) U →
    (∀ p, Tight (U p)) →
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : Arr P.obj (fixed ℕ), ∀ p, browse n (A p) (ieval i p) = U p

namespace PlateFixed

/-- Strict `HXSysFixed` realization of a `PlateFixed` (matching `HX.Plate.Strict` verbatim!). -/
structure Strict {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
    (p : PlateFixed h X) where
  K : HXSysFixed D (Little.sig D)
  pass : ∀ {A : Wire D}, (onFixed h X A).HSub → K.Zone A
  plot_pass : ∀ {P : Probe} {A : P → Wire D} {U : ∀ q, (onFixed h X (A q)).HSub},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun q => (onFixed h X (A q)).HSub) p.subSpace (fun q => p.subLaw (A q)) U →
    (∀ q, p.Tight (U q)) →
    @Plot P (fun q => K.Zone (A q)) K.zoneSpace (fun q => K.zoneLaw (A q)) (fun q => pass (U q))
  dim_pass : ∀ {A : Wire D} {U : (onFixed h X A).HSub} (_t : p.Tight U),
    K.length (pass U) = p.length U
  pass_inf : ∀ {A : Wire D} {U V : (onFixed h X A).HSub} (_t : p.Tight U) (_v : p.Tight V),
    pass (U ⊓ V) = K.zoneInf (pass U) (pass V)
  pass_image : ∀ {A B : Wire D} (f : LArr A B) {U} (_t : p.Tight U),
    pass ((p.run f).image U) = K.imageZone (pass U) f
  onto : ∀ {P : Probe} {A : P → Wire D} {V : ∀ q, K.Zone (A q)},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    @Plot P (fun q => K.Zone (A q)) K.zoneSpace (fun q => K.zoneLaw (A q)) V →
    ∃ U : ∀ i, (onFixed h X (A i)).HSub,
      @Plot P (fun i => (onFixed h X (A i)).HSub) p.subSpace (fun i => p.subLaw (A i)) U ∧
      (∀ i, p.Tight (U i)) ∧ ∀ i, pass (U i) = V i

/-- Target theorem: every `PlateFixed` admits a strict `HXSysFixed` realization. -/
def Theorem : Prop :=
  ∀ {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
    (p : PlateFixed h X), Nonempty p.Strict

end PlateFixed

end Conjectures.Bsd.OraclePlateProof.HXFixed

end F05cPlateFixed
-- ===== end Conjectures.Bsd.OraclePlateProof.F05cPlateFixed =====
