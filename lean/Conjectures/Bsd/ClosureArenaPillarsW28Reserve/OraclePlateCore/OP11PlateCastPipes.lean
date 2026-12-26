import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP10StdFont3
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP09StdFont2

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP11PlateCastPipes

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.F06c1EnginePoints`
- `Conjectures.Bsd.OraclePlateProof.F06c2EngineOps`
- `Conjectures.Bsd.OraclePlateProof.P01a1PlateBuildCast`
- `Conjectures.Bsd.OraclePlateProof.P01a2PlateBuildGood`
- `Conjectures.Bsd.OraclePlateProof.P01bPlateBuildInk`
- `Conjectures.Bsd.OraclePlateProof.P01cPlateBuildBudgetAndPipes`
- `Conjectures.Bsd.OraclePlateProof.P01c2PlateBuildPipes`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.F06c1EnginePoints =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `GMotor'`, `Point`, `snap`, `act`, `Ticket`, `pts`, `solver`, `owned`,
`generic`, `pts_le`, `dim`, `detect`, and `Band` over `std font` (`F01..F06b4`).

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Signals,Point,Ticket,Generic,Detection,Band}.lean
-/

noncomputable section F06c1EnginePoints

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.HXFixed
open Conjectures.Bsd.OraclePlateProof.Engine
open Conjectures.Bsd.OraclePlateProof.StdEngine.GMarket
open scoped Classical

/-! ## 1. `GMotor'` Interface (Extending `GMotor` with `hSplice`, `hcostRep`, `send_faithful`) -/

/-- Extended motor interface carrying the splicing and cost-representative
witnesses required by `Valid'.persist`/`Silent'.knows` and wire faithfulness. -/
structure GMotor' (D : Scale) (B : GBudget D) extends GMotor D B where
  hSplice : ∀ {D' : GBoard}, gFinLight D D' →
    (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D')
  hcostRep : toGMarket.PrefixPrices
  send_faithful : ∀ {I : Obj.{0}} (_hID : D.Small I) {W : I → Little.Wire D}
    (_hW : Little.FamilyInternal W) (x : GExpr (Little.pi W).ix),
    (∀ i, send (Little.eval W i) x = 0) → x = 0

namespace GMotor'

variable {D : Scale} {B : GBudget D} (H : GMotor' D B) {o : Obs D}
variable {A B' C : Little.Wire D}

/-! ## 2. Basic `send` & `Knows`/`Silent'` Helpers -/

theorem send_neg (f : Little.LArr A B') (x : GExpr A.ix) :
    H.send f (-x) = -H.send f x :=
  eq_neg_of_add_eq_zero_left (by rw [← H.send_add, neg_add_cancel, H.send_zero])

theorem zero_send (x : GExpr A.ix) :
    H.send (0 : Little.LArr A B') x = 0 := by
  have h := H.send_plus (0 : Little.LArr A B') 0 x
  rw [add_zero] at h
  have := congrArg (fun y => y - H.send (0 : Little.LArr A B') x) h
  simpa only [sub_self, add_sub_cancel_right] using this.symm

theorem ok_eye {x : GExpr A.ix} (hx : B.Good x) :
    B.Ok {see (H.eye A) 0 x} :=
  GBudget.see_ok (H.sense_eye A) D.mod_zero hx

theorem live_send {x : GExpr A.ix} (p : H.Live' o x) (f : Little.LArr A B') :
    H.Live' o (H.send f x) :=
  let ⟨E, d, h⟩ := p.cover
  ⟨H.safe_send f p.good, E, d, H.send_on f h⟩

theorem knows_send {g : GGuard} {x : GExpr A.ix}
    (p : H.Knows o g {see (H.eye A) 0 x}) (f : Little.LArr A B') :
    H.Knows o g {see (H.eye B') 0 (H.send f x)} := by
  have hx : B.Good x := (B.ok_see.mp p.right).2.2
  exact p.trans (GMarket.Knows.free p.right (H.ok_eye (H.safe_send f hx))
    (H.wire f p.right (only_le_iff.mp le_rfl)))

theorem silent_send {x : GExpr A.ix}
    (p : H.Silent' o {see (H.eye A) 0 x}) (f : Little.LArr A B') :
    H.Silent' o {see (H.eye B') 0 (H.send f x)} :=
  p.trans (H.knows_send (GMarket.Knows.refl p.ok) f)

theorem opAct_sub_expr (u : GOp) {I : Obj.{0}} (x y : GExpr I) :
    opAct u (x - y) = opAct u x - opAct u y := by
  rw [sub_eq_add_neg, opAct_map_add, opAct_map_neg, sub_eq_add_neg]

/-! ## 3. `Point`, `snap`, and `act` (`Engine/Point.lean`) -/

private def mkSub {P : Type 1} [AddCommGroup P] (p : P → Prop) (z : p 0)
    (hadd : ∀ {x y : P}, p x → p y → p (x + y)) (hneg : ∀ {x : P}, p x → p (-x)) :
    AddSubgroup P :=
  ⟨⟨⟨{x | p x}, hadd⟩, z⟩, hneg⟩

def signals (o : Obs D) (A : Little.Wire D) : AddSubgroup (GExpr A.ix) :=
  mkSub (fun x => H.Live' o x) GMarket.Live'.zero GMarket.Live'.add GMarket.Live'.neg

def unseen (o : Obs D) (A : Little.Wire D) : AddSubgroup (H.signals o A) :=
  mkSub (fun x => H.Silent' o {see (H.eye A) 0 x.1})
    (GMarket.Silent'.null H.hSplice (H.sense_eye A) D.mod_zero)
    (fun {x y} hx hy => GMarket.Silent'.add H.hSplice hx hy)
    (fun {x} hx => GMarket.Silent'.neg hx)

/-- Live wire expressions modulo silence as tested by `eye`. -/
abbrev Point (o : Obs D) (A : Little.Wire D) : Type 1 :=
  H.signals o A ⧸ H.unseen o A

instance instAddCommGroupPoint (o : Obs D) (A : Little.Wire D) :
    AddCommGroup (H.Point o A) := by
  unfold Point; infer_instance

/-- Map a live expression to its point (zero on non-live expressions). -/
def snap (o : Obs D) {A : Little.Wire D} (x : GExpr A.ix) : H.Point o A :=
  if h : x ∈ H.signals o A then QuotientAddGroup.mk (⟨x, h⟩ : H.signals o A) else 0

theorem snap_zero (o : Obs D) (A : Little.Wire D) :
    H.snap o (0 : GExpr A.ix) = 0 := by
  rw [snap, dite_eq_left (H.signals o A).zero_mem]; rfl

theorem snap_eq {x y : GExpr A.ix} (hx : H.Live' o x) (hy : H.Live' o y) :
    H.snap o x = H.snap o y ↔ H.Silent' o {see (H.eye A) 0 (x - y)} := by
  have hx' : x ∈ H.signals o A := hx
  have hy' : y ∈ H.signals o A := hy
  rw [snap, snap, dite_eq_left hx', dite_eq_left hy']
  exact QuotientAddGroup.eq_iff_sub_mem (N := H.unseen o A) (x := ⟨x, hx'⟩) (y := ⟨y, hy'⟩)

theorem snap_add {x y : GExpr A.ix} (hx : H.Live' o x) (hy : H.Live' o y) :
    H.snap o (x + y) = H.snap o x + H.snap o y := by
  have hx' : x ∈ H.signals o A := hx
  have hy' : y ∈ H.signals o A := hy
  have hxy' : x + y ∈ H.signals o A := hx.add hy
  rw [snap, snap, snap, dite_eq_left hxy', dite_eq_left hx', dite_eq_left hy']; rfl

theorem snap_sub {x y : GExpr A.ix} (hx : H.Live' o x) (hy : H.Live' o y) :
    H.snap o (x - y) = H.snap o x - H.snap o y := by
  have hx' : x ∈ H.signals o A := hx
  have hy' : y ∈ H.signals o A := hy
  have hxy' : x - y ∈ H.signals o A := hx.sub hy
  rw [snap, snap, snap, dite_eq_left hxy', dite_eq_left hx', dite_eq_left hy']; rfl

theorem snap_eq_zero {x : GExpr A.ix} (hx : H.Live' o x) :
    H.snap o x = 0 ↔ H.Silent' o {see (H.eye A) 0 x} := by
  rw [← H.snap_zero o A, H.snap_eq hx GMarket.Live'.zero, sub_zero]

theorem point_rep (a : H.Point o A) :
    ∃ x : GExpr A.ix, H.Live' o x ∧ H.snap o x = a :=
  QuotientAddGroup.induction_on a fun x =>
    ⟨x.1, x.2, by rw [snap, dite_eq_left x.2]⟩

def act {o : Obs D} {A B' : Little.Wire D} (f : Little.LArr A B') (a : H.Point o A) :
    H.Point o B' :=
  H.snap o (H.send f (H.point_rep a).choose)

theorem act_snap {x : GExpr A.ix} (hx : H.Live' o x) (f : Little.LArr A B') :
    H.act f (H.snap o x) = H.snap o (H.send f x) := by
  obtain ⟨hy, he⟩ := (H.point_rep (H.snap o x)).choose_spec
  rw [act, H.snap_eq (H.live_send hy f) (H.live_send hx f), ← H.send_sub]
  exact H.silent_send ((H.snap_eq hy hx).mp he) f

theorem act_add (f : Little.LArr A B') (a a' : H.Point o A) :
    H.act f (a + a') = H.act f a + H.act f a' := by
  obtain ⟨x, hx, rfl⟩ := H.point_rep a
  obtain ⟨y, hy, rfl⟩ := H.point_rep a'
  rw [← H.snap_add hx hy, H.act_snap (hx.add hy), H.act_snap hx, H.act_snap hy,
      H.send_add, H.snap_add (H.live_send hx f) (H.live_send hy f)]

theorem act_id (a : H.Point o A) : H.act (Little.lid A) a = a := by
  obtain ⟨x, hx, rfl⟩ := H.point_rep a
  rw [H.act_snap hx, H.send_id]

theorem act_add_map (f k : Little.LArr A B') (a : H.Point o A) :
    H.act (f + k) a = H.act f a + H.act k a := by
  obtain ⟨x, hx, rfl⟩ := H.point_rep a
  rw [H.act_snap hx, H.act_snap hx, H.act_snap hx, H.send_plus,
      H.snap_add (H.live_send hx f) (H.live_send hx k)]

theorem act_comp (k : Little.LArr B' C) (f : Little.LArr A B') (a : H.Point o A) :
    H.act (k.comp f) a = H.act k (H.act f a) := by
  obtain ⟨x, hx, rfl⟩ := H.point_rep a
  rw [H.act_snap hx, H.act_snap hx, H.act_snap (H.live_send hx f), H.send_comp]

theorem act_zero_map (a : H.Point o A) : H.act (0 : Little.LArr A B') a = 0 := by
  have h := H.act_add_map (0 : Little.LArr A B') 0 a
  rw [add_zero] at h
  have := congrArg (fun y => y - H.act (0 : Little.LArr A B') a) h
  simpa only [sub_self, add_sub_cancel_right] using this.symm

theorem act_neg_map (f : Little.LArr A B') (a : H.Point o A) :
    H.act (-f) a = -H.act f a :=
  eq_neg_of_add_eq_zero_left (by rw [← H.act_add_map, neg_add_cancel, H.act_zero_map])

theorem act_sub_map (f k : Little.LArr A B') (a : H.Point o A) :
    H.act (f - k) a = H.act f a - H.act k a := by
  rw [sub_eq_add_neg, H.act_add_map, H.act_neg_map, sub_eq_add_neg]

theorem act_zero (f : Little.LArr A B') : H.act f (0 : H.Point o A) = 0 := by
  rw [← H.snap_zero o A, H.act_snap GMarket.Live'.zero, H.send_zero, H.snap_zero]

/-! ## 4. `Ticket`, `pts`, `solver`, `owned`, `mem_pts` (`Engine/Ticket.lean`) -/

/-- Card with wire output (`Motor.Ticket`). -/
abbrev Ticket (_H : GMotor' D B) (A : Little.Wire D) := GCard B A.ix

/-- Subgroup of points delivered by ticket `E` at precision `o`. -/
def pts (E : H.Ticket A) (o : Obs D) : AddSubgroup (H.Point o A) :=
  mkSub
    (fun p => ∃ u : GOp, H.Plays' o u ∧ H.Silent' o (opLoad u E.g) ∧
      H.snap o (opAct u E.x) = p)
    ⟨0, GMarket.Plays'.zero,
      GMarket.Silent'.load_zero H.hSplice E.ok,
      by rw [opAct_zero, H.snap_zero]⟩
    (by
      rintro _ _ ⟨u, a, g, rfl⟩ ⟨v, d, h, rfl⟩
      refine ⟨u - (-v), a.sub (by simpa using GMarket.Plays'.zero.sub d), ?_, ?_⟩
      · have hnv : H.Silent' o (opLoad (-v) E.g) := by
          simpa using (GMarket.Silent'.load_zero H.hSplice E.ok).load_sub
            H.hSplice h E.ok GStable.zero d.stable
        exact g.load_sub H.hSplice hnv E.ok a.stable (GStable.neg d.stable)
      · have h1 : u - (-v) = u + v := by abel
        rw [h1, opAct_add, H.snap_add (a.live E.good) (d.live E.good)])
    (by
      rintro _ ⟨u, a, g, rfl⟩
      have hnu : H.Plays' o (-u) := by simpa using GMarket.Plays'.zero.sub a
      have hng : H.Silent' o (opLoad (-u) E.g) := by
        simpa using (GMarket.Silent'.load_zero H.hSplice E.ok).load_sub
          H.hSplice g E.ok GStable.zero a.stable
      refine ⟨-u, hnu, hng, ?_⟩
      rw [opAct_neg]
      exact eq_neg_of_add_eq_zero_left (by
        rw [← H.snap_add (a.live E.good).neg (a.live E.good), neg_add_cancel, H.snap_zero]))

theorem plays_mem (E : H.Ticket A) {u : GOp} (a : H.Plays' o u)
    (g : H.Silent' o (opLoad u E.g)) :
    H.snap o (opAct u E.x) ∈ H.pts E o :=
  ⟨u, a, g, rfl⟩

theorem snap_mem {E : H.Ticket A} {x : GExpr A.ix} (hx : H.Live' o x) :
    H.snap o x ∈ H.pts E o ↔ H.Hit' o (H.eye A) E x :=
  ⟨fun ⟨u, a, g, k⟩ => ⟨u, a, g, (H.snap_eq (a.live E.good) hx).mp k⟩,
   fun ⟨u, a, g, k⟩ => ⟨u, a, g, (H.snap_eq (a.live E.good) hx).mpr k⟩⟩

/-- Witnessed socket owner for a member with a fresh specified nonce. -/
theorem owned {E : H.Ticket A} {p : H.Point o A} (m : p ∈ H.pts E o) (n : Hy ℕ) :
    ∃ j : GOwner, gNonce j = n ∧ H.Ready' o (ownerSocket j) ∧
      H.Silent' o (opLoad (plug (ownerSocket j)) E.g) ∧
      H.snap o (opAct (plug (ownerSocket j)) E.x) = p := by
  obtain ⟨x, hx, rfl⟩ := H.point_rep p
  obtain ⟨E0, v, l⟩ := hx.cover
  have z := (v.hit_iff H.hSplice H.hcostRep (H.sense_eye A) hx.good l).mp ((H.snap_mem hx).mp m)
  obtain ⟨w, g⟩ := v.mint H.hSplice (H.sense_eye A) hx.good l z n
  exact ⟨E.mint E0 (H.eye A) x n, mint_nonce .., w, g.fst,
    (H.snap_eq (w.plays.live E.good) hx).mpr g.snd⟩

theorem mem_pts {E : H.Ticket A} {p : H.Point o A} :
    p ∈ H.pts E o ↔ ∃ i : GSocket, H.Ready' o i ∧
      H.Silent' o (opLoad (plug i) E.g) ∧
      H.snap o (opAct (plug i) E.x) = p :=
  ⟨fun m => let ⟨j, _, h⟩ := H.owned m 0; ⟨ownerSocket j, h⟩,
   fun ⟨_, w, g, h⟩ => h ▸ H.plays_mem E w.plays g⟩

/-! ## 5. Generic Point, `pts_le`, `dim`, `detect` (`Engine/Detection.lean`) -/

def generic (o : Obs D) (E : H.Ticket A) : H.Point o A :=
  H.snap o (opAct (plug (sample E.g)) E.x)

theorem generic_mem (E : H.Ticket A) : H.generic o E ∈ H.pts E o :=
  H.plays_mem E (GMarket.ready'_sample E.ok).plays (GMarket.silent'_sample E.ok)

theorem generic_test (E F : H.Ticket A) :
    H.generic o E ∈ H.pts F o ↔ o.Vanish (H.toll (H.eye A) E F) := by
  have h := (GMarket.ready'_sample (M := H.toGMarket) (o := o) E.ok).plays.live E.good
  have v := GMarket.valid'_seed (M := H.toGMarket) (o := o) E.ok
  have hself : seed E.g ∈ ({seed E.g} : GBoard) := by
    obtain ⟨k, jv, hjv⟩ := GermKit.g_surj _ (seed E.g)
    rw [← hjv]
    change GPred₂ (fun d o => o ∈ d) (GermKit.G.map ({·}) (GermKit.g k jv)) (GermKit.g k jv)
    rw [GermKit.G.map_g]; exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.mem_singleton_self _)
  have l : (opAct (plug (sample E.g)) E.x).On (boardArea {seed E.g}) :=
    expr_on_mono (expr_on_post E.x (sample E.g) 0) (owner_socket_sub hself)
  have t : v.tag H.hSplice h.good = E.into (sample E.g) :=
    GCard.ext ((board_jobs_only _).trans (seed_job _)) rfl
  rw [generic, H.snap_mem h, v.hit_iff H.hSplice H.hcostRep (H.sense_eye A) h.good l,
      t, H.toll_into (H.sense_eye A)]

theorem pts_le (E F : H.Ticket A) :
    H.pts E o ≤ H.pts F o ↔ o.Vanish (H.toll (H.eye A) E F) := by
  have hr := H.sense_eye A
  refine ⟨fun l => (H.generic_test E F).mp (l (H.generic_mem E)), fun z p m => ?_⟩
  obtain ⟨i, w, g, rfl⟩ := H.mem_pts.mp m
  have h := w.plays.live E.good
  obtain ⟨E0, v, l⟩ := w
  have loc := GCard.On.mono (E.on_into i) l
  rw [H.snap_mem h, v.hit_iff H.hSplice H.hcostRep hr h.good loc.2]
  have hk := g.knows H.hSplice H.hcostRep v loc.1
  have := H.toll_shrink hr (E' := E.into i) (E := v.tag H.hSplice h.good) hk rfl F
  rw [H.toll_into hr] at this
  exact this z

def dim (E : H.Ticket A) : D.R := H.width (H.eye A) E

theorem detect (E F : H.Ticket A) (o : Obs D) (l : H.pts E ⊤ ≤ H.pts F ⊤) :
    H.dim E ≤ H.dim F ∧ H.pts E o ≤ H.pts F o ∧
    (H.pts F o ≤ H.pts E o ↔ o.Vanish (H.dim F - H.dim E)) := by
  rw [H.pts_le, vanish_top] at l
  have t := H.skew (H.sense_eye A) F E
  rw [l, sub_zero] at t
  unfold dim
  rw [H.pts_le, H.pts_le, l, t]
  exact ⟨sub_nonneg.mp (t ▸ H.toll_nonneg (H.sense_eye A) F E), vanish_zero o, Iff.rfl⟩

/-! ## 6. `Band` (`Engine/Band.lean`) -/

/-- A zone presented by a `Ticket`. -/
structure Band (H : GMotor' D B) (A : Little.Wire D) where
  pts : ∀ o : Obs D, AddSubgroup (H.Point o A)
  dim : D.R
  ex : ∃ E : H.Ticket A, pts = H.pts E ∧ dim = H.dim E

def band (H : GMotor' D B) {A : Little.Wire D} (E : H.Ticket A) : H.Band A :=
  ⟨H.pts E, H.dim E, E, rfl, rfl⟩

@[simp] theorem band_pts (E : H.Ticket A) : (H.band E).pts = H.pts E := rfl
@[simp] theorem band_dim (E : H.Ticket A) : (H.band E).dim = H.dim E := rfl

theorem Band.rep {A : Little.Wire D} (U : H.Band A) :
    ∃ E : H.Ticket A, U = H.band E := by
  obtain ⟨_, _, E, rfl, rfl⟩ := U; exact ⟨E, rfl⟩

theorem Band.detect {A : Little.Wire D} (U V : H.Band A) (o : Obs D)
    (h : U.pts ⊤ ≤ V.pts ⊤) :
    U.dim ≤ V.dim ∧ U.pts o ≤ V.pts o ∧
      (V.pts o ≤ U.pts o ↔ o.Vanish (V.dim - U.dim)) := by
  obtain ⟨E, rfl⟩ := U.rep; obtain ⟨F, rfl⟩ := V.rep
  exact H.detect E F o h

theorem Band.ext {A : Little.Wire D} (U V : H.Band A) (h : U.pts ⊤ = V.pts ⊤) :
    U = V := by
  have e : U.pts = V.pts :=
    funext fun o => le_antisymm (Band.detect H U V o h.le).2.1 (Band.detect H V U o h.ge).2.1
  have d : U.dim = V.dim := le_antisymm (Band.detect H U V ⊤ h.le).1 (Band.detect H V U ⊤ h.ge).1
  cases U; cases V; dsimp only at e d; subst e; subst d; rfl

def Band.bottom (H : GMotor' D B) (A : Little.Wire D) : H.Band A :=
  H.band ⟨⊥, 0, B.ok_bot, B.good_zero⟩

theorem Band.pts_bottom (A : Little.Wire D) (o : Obs D) :
    (Band.bottom H A).pts o = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨u, _, _, rfl⟩
  change H.snap o (opAct u 0) ∈ (⊥ : AddSubgroup (H.Point o A))
  rw [opAct_app_zero, H.snap_zero]; exact AddSubgroup.zero_mem _

def Band.byTop (H : GMotor' D B) {A : Little.Wire D} (P : H.Point ⊤ A → Prop) : H.Band A :=
  if h : ∃ U : H.Band A, ∀ a, a ∈ U.pts ⊤ ↔ P a then h.choose else Band.bottom H A

theorem Band.byTop_eq {A : Little.Wire D} {P : H.Point ⊤ A → Prop} {U : H.Band A}
    (h : ∀ a, a ∈ U.pts ⊤ ↔ P a) : Band.byTop H P = U := by
  have k : ∃ U : H.Band A, ∀ a, a ∈ U.pts ⊤ ↔ P a := ⟨U, h⟩
  rw [Band.byTop, dite_eq_left k]
  apply Band.ext; ext a; rw [k.choose_spec a, h a]

end GMotor'

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F06c1EnginePoints
-- ===== end Conjectures.Bsd.OraclePlateProof.F06c1EnginePoints =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F06c2EngineOps =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `image`, `cutBy`, `product`, `regionHome`/`exprHome`/`guardHome`,
`Valid'.covers`, `Live'.covers`, `Ready'.glue`, and `Silent'.gather_plug`
over `std font` (`GMotor'`, `F01..F06c1`).

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Locked,Maps,Product,Home,LiveMany,Glue}.lean
-/

noncomputable section F06c2EngineOps

namespace Conjectures.Bsd.OraclePlateProof.StdEngine

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.HXFixed
open Conjectures.Bsd.OraclePlateProof.Engine
open Conjectures.Bsd.OraclePlateProof.StdEngine.GMarket
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

/-! ## 1. `GCard.plus`, `image`, `cutBy`, and `product` -/

namespace GMarket.GCard

variable {D : Scale} {B : GBudget D} {A : Obj.{0}}

def plus (E : GCard B A) {g : GGuard} (hg : B.Ok g) : GCard B A :=
  ⟨E.g ⊔ g, E.x, B.ok_sup E.ok hg, E.good⟩

end GMarket.GCard

namespace GMotor'

variable {D : Scale} {B : GBudget D} (H : GMotor' D B) {o : Obs D}
variable {A B' C : Little.Wire D}

theorem plays_more {E : H.Ticket A} {g : GGuard} {u : GOp}
    (pu : H.Plays' o u) (silent : H.Silent' o (opLoad u E.g)) (hg : B.Ok g)
    (more : H.Silent' o (opLoad u g)) :
    H.snap o (opAct u E.x) ∈ H.pts (E.plus hg) o :=
  H.plays_mem (E.plus hg) pu (by
    change H.Silent' o (opLoad u (E.g ⊔ g))
    rw [opLoad_sup]; exact silent.both H.hSplice more)

theorem knows_cancel {g h k : GGuard} {U : GRegion} (p : H.Knows o (g ⊔ h) k)
    (a : g.On U) (b : h.On Uᶜ) (c : k.On U) : H.Knows o g k := by
  have hg := B.ok_down p.left le_sup_left
  have hh := B.ok_down p.left le_sup_right
  refine ⟨hg, p.right, ?_⟩
  have z := p.approx
  rw [sup_right_comm, H.separate (B.ok_sup hg p.right) hh (guard_on_sup.mpr ⟨a, c⟩) b,
      H.separate hg hh a b, add_sub_add_right_eq_sub] at z
  exact z

theorem knows_tilted {g h : GGuard} {f : GSocket} {u : GOp} (p : H.Knows o g h)
    (a : H.Action (sockRange f)ᶜ u) :
    H.Knows o (opLoad (tilt f u) g) (opLoad (tilt f u) h) := by
  have l : (sockRange f)ᶜ ⊆ (sockRange f)ᶜ := by
    obtain ⟨k, fv, rfl⟩ := GermKit.g_surj _ f
    unfold sockRange
    change GPred₂ (fun U V : Set font.Store => U ⊆ V)
      (GermKit.G.map (fun U : Set font.Store => Uᶜ) (GermKit.G.map (fun f' : font.Socket => Set.range f') _))
      (GermKit.G.map (fun U : Set font.Store => Uᶜ) (GermKit.G.map (fun f' : font.Socket => Set.range f') _))
    rw [GermKit.G.map_g, GermKit.G.map_g, gPred₂_g]
    exact Eventually.of_forall fun _ => Set.Subset.refl _
  have ht : GStable B (tilt f u) := GStable.add GStable.one (GStable.mul a.stable (GStable.peek f))
  refine ⟨GStable.load ht p.left, GStable.load ht p.right, ?_⟩
  unfold GMarket.delta
  rw [← opLoad_sup, a.iso l (B.ok_sup p.left p.right), a.iso l p.left]
  exact p.approx

theorem knows_act {g h : GGuard} {f : GSocket} {u : GOp} (p : H.Knows o g h)
    (a : H.Action (sockRange f)ᶜ u) : H.Knows o (opLoad u g) (opLoad u h) := by
  have ok := B.ok_sup (GStable.load a.stable p.left) (GBudget.ok_inPlug p.left f)
  have priv := p.inPlug f
  have htp : ∀ {k : GGuard}, opLoad (tilt f u) (opLoad (plug f) k) = opLoad (plug f + u) k :=
    fun {k} => by
      rw [← opLoad_mul]
      exact guard_on_congr (region_univ_on_guard k) fun _ x _ => by
        rw [opAct_tilt_plug, opAct_add]
  have mix := H.knows_tilted priv a
  rw [htp, htp] at mix
  have hplug : GStable B (plug f) := GStable.post f D.mod_zero
  have z := ((GMarket.Knows.of_le ok le_sup_right).load_add
    (GMarket.Knows.of_le ok le_sup_left) p.left hplug a.stable).trans mix
  have d := z.load_sub (priv.up ok le_sup_right) p.right (GStable.add hplug a.stable) hplug
  rw [add_sub_cancel_left] at d
  have hcc : (sockRange f)ᶜᶜ = sockRange f := by
    obtain ⟨k, fv, rfl⟩ := GermKit.g_surj _ f
    unfold sockRange
    change GermKit.G.map (·ᶜ) (GermKit.G.map (·ᶜ) (GermKit.G.map (fun f' : font.Socket => Set.range f') _)) = _
    rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g]
    exact GermKit.geq.mpr (Eventually.of_forall fun _ => compl_compl _)
  exact H.knows_cancel d (a.on_load g) (by rw [hcc]; exact guard_on_post g f 0) (a.on_load h)

theorem knows_play {g h : GGuard} {u : GOp} (p : H.Knows o g h) (q : H.Plays' o u) :
    H.Knows o (opLoad u g) (opLoad u h) :=
  let ⟨E0, _, a⟩ := q; let ⟨_, l⟩ := board_fresh E0; H.knows_act p (a.mono l)

theorem locked {E : H.Ticket A} {g : GGuard} {u : GOp}
    (k : H.Knows o (E.full (H.eye A)) g) (pu : H.Plays' o u)
    (silent : H.Silent' o (opLoad u E.g)) (hg : B.Ok g) :
    H.snap o (opAct u E.x) ∈ H.pts (E.plus hg) o ↔ H.Silent' o (opLoad u g) := by
  refine ⟨?_, H.plays_more pu silent hg⟩
  rintro ⟨v, pv, h, e⟩
  change H.Silent' o (opLoad v (E.g ⊔ g)) at h
  rw [opLoad_sup] at h
  have lock := (H.snap_eq (pv.live E.good) (pu.live E.good)).mp e
  have diff : H.Silent' o (opLoad (v - u) (E.full (H.eye A))) := by
    rw [GCard.full, opLoad_sup, opLoad_only, opRun_see, opAct_sub]
    exact (h.fst.load_sub H.hSplice silent E.ok pv.stable pu.stable).both H.hSplice lock
  have hdiff_g := diff.trans (H.knows_play k (pv.sub pu))
  have hres := h.snd.load_sub H.hSplice hdiff_g hg pv.stable (pv.sub pu).stable
  have heq : v - (v - u) = u := by abel
  rwa [heq] at hres

theorem pts_plus {E : H.Ticket A} {g : GGuard} (hg : B.Ok g) :
    H.pts (E.plus hg) o ≤ H.pts E o := by
  rintro _ ⟨u, p, h, rfl⟩
  change H.Silent' o (opLoad u (E.g ⊔ g)) at h
  rw [opLoad_sup] at h
  exact H.plays_mem E p h.fst

theorem dim_plus {E : H.Ticket A} {g : GGuard}
    (k : H.Knows ⊤ (E.full (H.eye A)) g) (hg : B.Ok g) :
    H.dim (E.plus hg) = H.dim E - H.delta E.g g := by
  have e : (E.plus hg).full (H.eye A) = E.full (H.eye A) ⊔ g := sup_right_comm ..
  unfold dim GMarket.width GMarket.delta
  rw [e, k.exactTop]
  change H.cost (E.full (H.eye A)) - H.cost (E.g ⊔ g) =
    (H.cost (E.full (H.eye A)) - H.cost E.g) - (H.cost (E.g ⊔ g) - H.cost E.g)
  ring

def image (E : H.Ticket A) (f : Little.LArr A B') : H.Ticket B' :=
  ⟨E.g, H.send f E.x, E.ok, H.safe_send f E.good⟩

def cutBy (E : H.Ticket A) (f : Little.LArr A B') : H.Ticket A :=
  E.plus (H.ok_eye (H.safe_send f E.good))

theorem pts_image (E : H.Ticket A) (f : Little.LArr A B') (p : H.Point o B') :
    p ∈ H.pts (H.image E f) o ↔ ∃ a ∈ H.pts E o, H.act f a = p := by
  constructor
  · intro m
    obtain ⟨i, w, g, rfl⟩ := H.mem_pts.mp m
    refine ⟨H.snap o (opAct (plug i) E.x), H.plays_mem E w.plays g, ?_⟩
    rw [H.act_snap (w.plays.live E.good), ← H.plug_send]; rfl
  · rintro ⟨_, m, rfl⟩
    obtain ⟨i, w, g, rfl⟩ := H.mem_pts.mp m
    rw [H.act_snap (w.plays.live E.good), ← H.plug_send]
    exact H.plays_mem (H.image E f) w.plays g

theorem wired (E : H.Ticket A) (f : Little.LArr A B') (o : Obs D) :
    H.Knows o (E.full (H.eye A)) {see (H.eye B') 0 (H.send f E.x)} :=
  H.knows_send (GMarket.Knows.of_le (E.ok_full (H.sense_eye A)) le_sup_right) f

theorem pts_cutBy (E : H.Ticket A) (f : Little.LArr A B') (a : H.Point o A) :
    a ∈ H.pts (H.cutBy E f) o ↔ a ∈ H.pts E o ∧ H.act f a = 0 := by
  by_cases m : a ∈ H.pts E o
  · rw [and_iff_right m]
    obtain ⟨i, w, g, rfl⟩ := H.mem_pts.mp m
    rw [cutBy, H.locked (H.wired E f o) w.plays g (H.ok_eye (H.safe_send f E.good)),
        H.act_snap (w.plays.live E.good), ← H.plug_send,
        (H.snap_eq_zero (w.plays.live (H.safe_send f E.good))), opLoad_only, opRun_see]
  · exact iff_of_false (fun k => m (H.pts_plus _ k)) (fun k => m k.1)

theorem dim_cutBy (E : H.Ticket A) (f : Little.LArr A B') :
    H.dim (H.cutBy E f) = H.dim E - H.dim (H.image E f) := by
  rw [cutBy, H.dim_plus (H.wired E f ⊤) (H.ok_eye (H.safe_send f E.good))]
  rfl

def Band.image (U : H.Band A) (f : Little.LArr A B') : H.Band B' :=
  Band.byTop H (fun p => ∃ a ∈ U.pts ⊤, H.act f a = p)

def Band.cut (U : H.Band A) (f : Little.LArr A B') : H.Band A :=
  Band.byTop H (fun a => a ∈ U.pts ⊤ ∧ H.act f a = 0)

theorem Band.image_band (E : H.Ticket A) (f : Little.LArr A B') :
    Band.image H (H.band E) f = H.band (H.image E f) :=
  Band.byTop_eq H (H.pts_image E f)

theorem Band.cut_band (E : H.Ticket A) (f : Little.LArr A B') :
    Band.cut H (H.band E) f = H.band (H.cutBy E f) :=
  Band.byTop_eq H (H.pts_cutBy E f)

theorem Band.pts_image (U : H.Band A) (f : Little.LArr A B') (p : H.Point o B') :
    p ∈ (Band.image H U f).pts o ↔ ∃ a ∈ U.pts o, H.act f a = p := by
  obtain ⟨E, rfl⟩ := U.rep; rw [Band.image_band]; exact H.pts_image E f p

theorem Band.pts_cut (U : H.Band A) (f : Little.LArr A B') (a : H.Point o A) :
    a ∈ (Band.cut H U f).pts o ↔ a ∈ U.pts o ∧ H.act f a = 0 := by
  obtain ⟨E, rfl⟩ := U.rep; rw [Band.cut_band]; exact H.pts_cutBy E f a

theorem Band.rank_length (U : H.Band A) (f : Little.LArr A B') :
    (Band.cut H U f).dim + (Band.image H U f).dim = U.dim := by
  obtain ⟨E, rfl⟩ := U.rep
  rw [Band.cut_band, Band.image_band, band_dim, band_dim, band_dim, H.dim_cutBy]
  ring

theorem point_prod_ext {p q : H.Point o (Little.prod A B')}
    (l : H.act (Little.fst A B') p = H.act (Little.fst A B') q)
    (r : H.act (Little.snd A B') p = H.act (Little.snd A B') q) : p = q := by
  rw [← H.act_id p, ← H.act_id q, ← Little.sum_id A B',
      H.act_add_map, H.act_add_map, H.act_comp, H.act_comp, H.act_comp, H.act_comp, l, r]

def pair (x : GExpr A.ix) (y : GExpr B'.ix) : GExpr (Little.prod A B').ix :=
  H.send (Little.inl A B') x + H.send (Little.inr A B') y

theorem fst_pair (x : GExpr A.ix) (y : GExpr B'.ix) :
    H.send (Little.fst A B') (H.pair x y) = x := by
  rw [pair, H.send_add, ← H.send_comp, ← H.send_comp,
      show Scale.MatZ.comp (Little.fst A B') (Little.inl A B') = Little.lid A from
        Little.fst_pair (Little.lid A) 0,
      show Scale.MatZ.comp (Little.fst A B') (Little.inr A B') = 0 from
        Little.fst_pair 0 (Little.lid B'),
      H.send_id, H.zero_send, add_zero]

theorem snd_pair (x : GExpr A.ix) (y : GExpr B'.ix) :
    H.send (Little.snd A B') (H.pair x y) = y := by
  rw [pair, H.send_add, ← H.send_comp, ← H.send_comp,
      show Scale.MatZ.comp (Little.snd A B') (Little.inl A B') = 0 from
        Little.snd_pair (Little.lid A) 0,
      show Scale.MatZ.comp (Little.snd A B') (Little.inr A B') = Little.lid B' from
        Little.snd_pair 0 (Little.lid B'),
      H.zero_send, H.send_id, zero_add]

def product (E : H.Ticket A) (F : H.Ticket B') : H.Ticket (Little.prod A B') :=
  let w := E.into sockL
  let v := F.into sockR
  ⟨w.g ⊔ v.g, H.pair w.x v.x, B.ok_sup w.ok v.ok,
   B.good_add (H.safe_send _ w.good) (H.safe_send _ v.good)⟩

theorem pts_product (E : H.Ticket A) (F : H.Ticket B')
    (p : H.Point o (Little.prod A B')) :
    p ∈ H.pts (H.product E F) o ↔
      H.act (Little.fst A B') p ∈ H.pts E o ∧ H.act (Little.snd A B') p ∈ H.pts F o := by
  have hg (k : GSocket) :
      H.Silent' o (opLoad (plug k) (H.product E F).g) ↔
      H.Silent' o (opLoad (plug (sockComp k sockL)) E.g) ∧
      H.Silent' o (opLoad (plug (sockComp k sockR)) F.g) := by
    simp only [product, GCard.into, opLoad_sup, ← opLoad_mul, plug_plug]
    exact ⟨fun h => ⟨h.fst, h.snd⟩, fun ⟨h1, h2⟩ => h1.both H.hSplice h2⟩
  have heval {k : GSocket} (w : H.Ready' o k) :
      H.act (Little.fst A B') (H.snap o (opAct (plug k) (H.product E F).x)) =
        H.snap o (opAct (plug (sockComp k sockL)) E.x) ∧
      H.act (Little.snd A B') (H.snap o (opAct (plug k) (H.product E F).x)) =
        H.snap o (opAct (plug (sockComp k sockR)) F.x) := by
    have h := w.plays.live (H.product E F).good
    rw [H.act_snap h, H.act_snap h, ← H.plug_send, ← H.plug_send]
    simp only [product, GCard.into, H.fst_pair, H.snd_pair, ← opAct_mul, plug_plug, and_self]
  constructor
  · intro m
    obtain ⟨k, w, h, rfl⟩ := H.mem_pts.mp m
    rw [(heval w).1, (heval w).2]
    exact ⟨H.plays_mem E (w.comp sockL).plays ((hg k).mp h).1,
           H.plays_mem F (w.comp sockR).plays ((hg k).mp h).2⟩
  · rintro ⟨l, r⟩
    obtain ⟨i, ni, wi, hi, ei⟩ := H.owned l 0
    obtain ⟨j, nj, wj, hj, ej⟩ := H.owned r 1
    have hne : i ≠ j := fun he => by
      have h01 : germ Stage.first (fun _ => (0 : ℕ)) = germ Stage.first (fun _ => (1 : ℕ)) := by
        rw [germ_const, germ_const]
        exact ni.symm.trans ((congrArg gNonce he).trans nj)
      have h01' : GermKit.g Stage.first (fun _ => (0 : ℕ)) = GermKit.g Stage.first (fun _ => (1 : ℕ)) := by
        have := congrArg (germEquiv ℕ) h01
        rwa [show germEquiv ℕ (germ Stage.first (fun _ => (0 : ℕ))) = GermKit.g Stage.first (fun _ => (0 : ℕ))
               from (germEquiv ℕ).apply_symm_apply _,
             show germEquiv ℕ (germ Stage.first (fun _ => (1 : ℕ))) = GermKit.g Stage.first (fun _ => (1 : ℕ))
               from (germEquiv ℕ).apply_symm_apply _] at this
      obtain ⟨_, ht⟩ := (GermKit.geq.mp h01').exists
      exact Nat.zero_ne_one ht
    obtain ⟨k, w, kl, kr⟩ := wi.pair wj (owner_apart hne)
    refine H.mem_pts.mpr ⟨k, w, (hg k).mpr ?_, H.point_prod_ext ?_ ?_⟩
    · rw [kl, kr]; exact ⟨hi, hj⟩
    · rw [(heval w).1, kl, ei]
    · rw [(heval w).2, kr, ej]

def Band.prod (U : H.Band A) (V : H.Band B') : H.Band (Little.prod A B') :=
  Band.byTop H (fun p => H.act (Little.fst A B') p ∈ U.pts ⊤ ∧ H.act (Little.snd A B') p ∈ V.pts ⊤)

theorem Band.prod_band (E : H.Ticket A) (F : H.Ticket B') :
    Band.prod H (H.band E) (H.band F) = H.band (H.product E F) :=
  Band.byTop_eq H (H.pts_product E F)

theorem Band.pts_prod (U : H.Band A) (V : H.Band B') (p : H.Point o (Little.prod A B')) :
    p ∈ (Band.prod H U V).pts o ↔
      H.act (Little.fst A B') p ∈ U.pts o ∧ H.act (Little.snd A B') p ∈ V.pts o := by
  obtain ⟨E, rfl⟩ := U.rep; obtain ⟨F, rfl⟩ := V.rep
  rw [Band.prod_band]; exact H.pts_product E F p

end GMotor'

/-! ## 2. Pure Sample-Level `regionHome`, `exprHome`, `guardHome` (`Engine/Home.lean`) -/

def rawParents (o : font.Owner) : font.Board :=
  (Function.invFun font.messageCode o.handle).parents.image
    (fun q : font.Owner => ⟨q.time + o.time, q.level, q.nonce, q.handle⟩)

def rawMust (U : Set font.Store) : Set font.Owner :=
  { j | ∀ D : font.Board, (∀ o ∈ D, rawParents o ⊆ D) → (∀ x ∈ U, x.owner ∈ D) → j ∈ D }

def rawRegionHome (U : Set font.Store) : font.Board :=
  if h : Set.Finite (rawMust U) then h.toFinset else ∅

def regionHome (U : GRegion) : GBoard := GermKit.G.map rawRegionHome U

def rawExprFootprint {a : Type} (x : font.Expr a) : Set font.Store :=
  { s | ∃ (t : font.Tag) (tm : ℝ), x ⟨t, tm, s⟩ ≠ 0 }

def exprFootprint {A : Obj.{0}} (x : GExpr A) : GRegion :=
  GermKit.G.map (fun p : Σ a : Type, font.Expr a => rawExprFootprint p.2) x.1

def exprHome {A : Obj.{0}} (x : GExpr A) : GBoard := regionHome (exprFootprint x)

def rawGuardFootprint (g : font.Guard) : Set font.Store :=
  { s | ∃ c ∈ g, ∃ (t : font.Tag) (tm : ℝ), c.expr ⟨t, tm, s⟩ ≠ 0 }

def guardFootprint (g : GGuard) : GRegion := GermKit.G.map rawGuardFootprint g

def guardHome (g : GGuard) : GBoard := regionHome (guardFootprint g)

theorem regionHome_spec {D : Scale} {B : GBudget D} {M : GMarket B} {o : Obs D}
    {E : GBoard} {U : GRegion} (p : M.Valid' o E) (h : U ⊆ boardArea E) :
    M.Valid' o (regionHome U) ∧ U ⊆ boardArea (regionHome U) := by
  obtain ⟨k, Ev, Uv, rfl, rfl⟩ := GermKit.pair_surj E U
  have hcl : ∀ᶠ s in base k, ∀ o' ∈ Ev s, rawParents o' ⊆ Ev s := by
    by_contra hn
    have hex : ∀ᶠ s in base k, ∃ o' ∈ Ev s, ¬ rawParents o' ⊆ Ev s := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
        (Eventually.of_forall fun s => Classical.em (∀ o' ∈ Ev s, rawParents o' ⊆ Ev s))
      refine (hor.resolve_left hn).mono fun s hs => by push Not at hs; exact hs
    let ov : Sample → font.Owner := fun s =>
      if hs : ∃ o' ∈ Ev s, ¬ rawParents o' ⊆ Ev s then hs.choose else default
    have hm : GermKit.g k ov ∈ GermKit.g k Ev :=
      (gPred₂_g ..).mpr (hex.mono fun s hs => by dsimp only [ov]; rw [dite_eq_left hs]; exact hs.choose_spec.1)
    have hpar := p.closed _ hm
    unfold ownerParents at hpar; rw [GermKit.G.map_g] at hpar
    obtain ⟨s, hs1, hs2⟩ := (hex.and ((gPred₂_g ..).mp hpar)).exists
    have ho : ov s = hs1.choose := dite_eq_left hs1
    exact hs1.choose_spec.2 (by rwa [ho] at hs2)
  have hsub : ∀ᶠ s in base k, ∀ x ∈ Uv s, x.owner ∈ Ev s := by
    unfold boardArea at h; rw [GermKit.G.map_g] at h
    exact (gPred₂_g ..).mp h
  have hfin : ∀ᶠ s in base k, rawMust (Uv s) ⊆ (Ev s : Set font.Owner) :=
    (hcl.and hsub).mono fun s ⟨hc, hs⟩ j hj => hj (Ev s) hc hs
  have hhome_sub : GPred₂ (· ⊆ ·) (regionHome (GermKit.g k Uv)) (GermKit.g k Ev) := by
    unfold regionHome; rw [GermKit.G.map_g]
    refine (gPred₂_g ..).mpr (hfin.mono fun s hs j hj => ?_)
    have hf : Set.Finite (rawMust (Uv s)) := (Ev s).finite_toSet.subset hs
    rw [rawRegionHome, dite_eq_left hf, Set.Finite.mem_toFinset] at hj
    exact hs hj
  have hhome_cl : boardClosed (regionHome (GermKit.g k Uv)) := by
    intro j hj
    obtain ⟨k2, jv, rfl⟩ := GermKit.g_surj _ j
    let m := k.joint k2
    let r1 := Reidx.grow (Stage.le_joint_left k k2); let r2 := Reidx.grow (Stage.le_joint_right k k2)
    unfold regionHome at hj ⊢
    unfold ownerParents
    rw [GermKit.G.map_g, ← GermKit.g_reidx r1 _, ← GermKit.g_reidx r2 jv] at hj
    rw [GermKit.G.map_g, GermKit.G.map_g, ← GermKit.g_reidx r2 _, ← GermKit.g_reidx r1 _]
    have hfin_m : ∀ᶠ s in base m, rawMust (Uv (r1 s)) ⊆ (Ev (r1 s) : Set font.Owner) := by
      change ∀ᶠ w in full, rawMust (Uv (trim k w)) ⊆ (Ev (trim k w) : Set font.Owner) at hfin
      change ∀ᶠ w in full, rawMust (Uv (r1 (trim m w))) ⊆ (Ev (r1 (trim m w)) : Set font.Owner)
      filter_upwards [hfin, r1.eqv] with w hw ew
      rw [show r1 (trim m w) = trim k w from ew]; exact hw
    refine (gPred₂_g ..).mpr ((((gPred₂_g ..).mp hj).and hfin_m).mono fun s ⟨hjm, hfs⟩ i hi => ?_)
    have hf : Set.Finite (rawMust (Uv (r1 s))) := (Ev (r1 s)).finite_toSet.subset hfs
    rw [rawRegionHome, dite_eq_left hf, Set.Finite.mem_toFinset] at hjm ⊢
    intro E' hE' hU'
    exact hE' (jv (r2 s)) (hjm E' hE' hU') hi
  refine ⟨p.down hhome_cl hhome_sub, ?_⟩
  unfold regionHome boardArea; rw [GermKit.G.map_g, GermKit.G.map_g]
  refine (gPred₂_g ..).mpr (hfin.mono fun s hs x hx => ?_)
  have hf : Set.Finite (rawMust (Uv s)) := (Ev s).finite_toSet.subset hs
  change x.owner ∈ rawRegionHome (Uv s)
  rw [rawRegionHome, dite_eq_left hf, Set.Finite.mem_toFinset]
  exact fun _ _ hU' => hU' x hx

theorem exprFootprint_sub {A : Obj.{0}} {x : GExpr A} {U : GRegion} :
    exprFootprint x ⊆ U ↔ x.On U := by
  obtain ⟨k, α, xv, _, hx⟩ := GExpr.exists_rep x
  obtain ⟨k2, Uv, hU⟩ := GermKit.g_surj _ U
  let m := k.joint k2
  let r1 := Reidx.grow (Stage.le_joint_left k k2); let r2 := Reidx.grow (Stage.le_joint_right k k2)
  have hx' : x.1 = GermKit.g m (fun s => ⟨α (r1 s), xv (r1 s)⟩) :=
    hx.trans (GermKit.g_reidx r1 _).symm
  have hU' : U = GermKit.g m (fun s => Uv (r2 s)) := hU.symm.trans (GermKit.g_reidx r2 _).symm
  rw [hU', gexpr_on_iff hx' rfl]
  unfold exprFootprint; rw [hx', GermKit.G.map_g]
  change GPred₂ (fun S T : Set font.Store => S ⊆ T) _ _ ↔ _
  rw [gPred₂_g]
  refine eventually_congr (Eventually.of_forall fun s => ?_)
  constructor
  · intro h key hk
    by_contra hne
    exact hk (h ⟨key.tag, key.time, hne⟩)
  · rintro h s' ⟨t, tm, hne⟩
    by_contra hn
    exact hne (h ⟨t, tm, s'⟩ hn)

theorem guardFootprint_sub {g : GGuard} {U : GRegion} :
    guardFootprint g ⊆ U ↔ g.On U := by
  obtain ⟨k, gv, Uv, rfl, rfl⟩ := GermKit.pair_surj g U
  rw [gguard_on_iff rfl rfl]
  unfold guardFootprint; rw [GermKit.G.map_g]
  change GPred₂ (fun S T : Set font.Store => S ⊆ T) _ _ ↔ _
  rw [gPred₂_g]
  refine eventually_congr (Eventually.of_forall fun s => ?_)
  constructor
  · intro h c hc key hk
    by_contra hne
    exact hk (h ⟨c, hc, key.tag, key.time, hne⟩)
  · rintro h s' ⟨c, hc, t, tm, hne⟩
    by_contra hn
    exact hne (h c hc ⟨t, tm, s'⟩ hn)

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F06c2EngineOps
-- ===== end Conjectures.Bsd.OraclePlateProof.F06c2EngineOps =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.P01a1PlateBuildCast =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim `PlateV` (`OAI/EllipticRank/HX/Plate.lean` over 5-field fixed `HXSysFixed`)
and `PlateBuild/Cast.lean` (`issueText`, `text`, `body`, `Printed`, `Valid`,
`eye`, `body_eye`, `valid_eye`, `encode`) over `std font`.

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/HX/Plate.lean
- OAI/NumberTheory/EllipticRank/PlateBuild/Cast.lean
-/

noncomputable section P01a1PlateBuildCast

namespace Conjectures.Bsd.OraclePlateProof.PlateBuild

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.HXFixed
open Conjectures.Bsd.OraclePlateProof.HX.Little
open Conjectures.Bsd.OraclePlateProof.StdEngine
open Conjectures.Bsd.OraclePlateProof.StdEngine.GMarket
open scoped Classical

/-! ## 1. Verbatim `PlateV` over 5-field Fixed `HXSysFixed` (`HX/Plate.lean`) -/

/-- Exact `OAI` `Plate` interface over 5-field fixed `HXSysFixed`. -/
structure PlateV {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx}
    (h : D ≤ G) (X : HObjFixed C) where
  Tight : ∀ {A : Wire D}, (onFixed h X A).HSub → Prop
  length : ∀ {A : Wire D}, (onFixed h X A).HSub → D.R
  tight_bot : ∀ (A : Wire D), Tight (A := A) ⊥
  tight_top : ∀ (A : Wire D), Tight (A := A) ⊤
  tight_inf : ∀ {A : Wire D} {U V : (onFixed h X A).HSub}, Tight U → Tight V → Tight (U ⊓ V)
  tight_sup : ∀ {A : Wire D} {U V : (onFixed h X A).HSub}, Tight U → Tight V → Tight (U ⊔ V)
  run : ∀ {A B : Wire D}, LArr A B → HObjFixed.HHom (onFixed h X A) (onFixed h X B)
  run_zero : ∀ {A B : Wire D}, run (0 : LArr A B) = HObjFixed.HHom.zero _ _
  run_id : ∀ {A : Wire D}, run (lid A) = HObjFixed.HHom.id _
  run_comp : ∀ {A B F : Wire D} (g : LArr B F) (f : LArr A B),
    run (g.comp f) = (run g).comp (run f)
  run_sub : ∀ {A B : Wire D} (f g : LArr A B) {s : Obs G} (x : (onFixed h X A).El s),
    run (f - g) x = run f x - run g x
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
    Tight (piSub hID hIG W hW U)
  length_bot : ∀ (A : Wire D), @length A ⊥ = 0
  length_mono : ∀ {A : Wire D} {U V : (onFixed h X A).HSub},
    Tight U → Tight V → U ≤ V → length U ≤ length V
  length_modular : ∀ {A : Wire D} {U V : (onFixed h X A).HSub},
    Tight U → Tight V → length (U ⊓ V) + length (U ⊔ V) = length U + length V
  length_split : ∀ {A B : Wire D} (f : LArr A B) {U} (_t : Tight U),
    length (U ⊓ (run f).ker) + length ((run f).image U) = length U
  browse : ℕ → ∀ (A : Wire D), Hy ℕ → (onFixed h X A).HSub
  /-- Stage form of HX.Plate.legal_length on a finite internal index.
  A single internal browse code witnesses legality of the tight family.
  The lift to real representatives may enlarge the common stage. -/
  legal_length : ∀ {P : Probe} {k : Stage} {N : Sample → ℕ}
    (_hP : P.obj.token = GermKit.g k (fun s => Fin (N s)))
    {A : P → Wire D} {U : ∀ q, (onFixed h X (A q)).HSub},
    @Plot P (fun _ => Wire D) wireSpace (fun _ => wireLaw D) A →
    (∃ n : ℕ, ∃ i : Arr P.obj (fixed ℕ), ∀ q, browse n (A q) (ieval i q) = U q) →
    (∀ q, Tight (U q)) →
    ∃ (r : Reidx k) (fv : Sample → ℕ → ℝ),
      ∀ (v : ∀ s, Fin (N (r s))) (q : P), payload q = GermKit.pay r.stage v →
        ∃ hm : D.Mod (germ r.stage fun s => fv s (v s).val),
          D.mkR (germ r.stage fun s => fv s (v s).val) hm = length (U q)
  enum_all : ∀ {P : Probe} {A : P → Wire D} {U : ∀ q, (onFixed h X (A q)).HSub},
    (∀ q, Tight (U q)) →
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : Arr P.obj (fixed ℕ), ∀ q, browse n (A q) (ieval i q) = U q

namespace PlateV

/-- Strict `HXSysFixed` realization of a `PlateV` (`OAI` `HX.Plate.Strict`). -/
structure Strict {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
    (p : PlateV h X) where
  K : HXSysFixed D (Little.sig D)
  pass : ∀ {A : Wire D}, (onFixed h X A).HSub → K.Zone A
  dim_pass : ∀ {A : Wire D} {U : (onFixed h X A).HSub} (_t : p.Tight U),
    K.length (pass U) = p.length U
  pass_inf : ∀ {A : Wire D} {U V : (onFixed h X A).HSub} (_t : p.Tight U) (_v : p.Tight V),
    pass (U ⊓ V) = K.zoneInf (pass U) (pass V)
  pass_image : ∀ {A B : Wire D} (f : LArr A B) {U} (_t : p.Tight U),
    pass ((p.run f).image U) = K.imageZone (pass U) f
  onto : ∀ {A : Wire D} (V : K.Zone A),
    ∃ U : (onFixed h X A).HSub, p.Tight U ∧ pass U = V

/-- Unconditional strictification theorem (`Plate.Theorem`). -/
def Theorem : Prop :=
  ∀ {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
    (p : PlateV h X), Nonempty p.Strict

end PlateV

/-! ## 2. `PlateBuild.Cast`: Sensor Decoding & `eye` -/

section Cast

variable {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
variable (p : PlateV h X)

def issueText : ℕ → ∀ A : Wire D, Hy ℕ → (onFixed h X A).HSub
  | 0, _, _ => ⊥
  | n + 1, A, x => p.browse n A x

def text (A : Wire D) (n x : Hy ℕ) : (onFixed h X A).HSub :=
  issueText p (Function.invFun std n) A x

private theorem std_nat_injective : Function.Injective (std : ℕ → Hy ℕ) := by
  intro a b hab
  have h1 : GermKit.g Stage.first (fun _ => a) = GermKit.g Stage.first (fun _ => b) := by
    have := congrArg (germEquiv ℕ) hab
    have ha : germEquiv ℕ (std a) = GermKit.g Stage.first (fun _ => a) := by
      rw [show (std a : Hy ℕ) = germ Stage.first (fun _ => a) from (germ_const Stage.first a).symm]
      exact (germEquiv ℕ).apply_symm_apply _
    have hb : germEquiv ℕ (std b) = GermKit.g Stage.first (fun _ => b) := by
      rw [show (std b : Hy ℕ) = germ Stage.first (fun _ => b) from (germ_const Stage.first b).symm]
      exact (germEquiv ℕ).apply_symm_apply _
    rwa [ha, hb] at this
  exact (GermKit.geq.mp h1).exists.choose_spec

theorem text_std (A : Wire D) (n : ℕ) (x : Hy ℕ) :
    text p A (std n) x = issueText p n A x := by
  rw [text, Function.leftInverse_invFun std_nat_injective]

def body (A : Wire D) (r : GSensor A.ix) : (onFixed h X A).HSub :=
  text p A r.serial r.handle

theorem body_issue (A : Wire D) (n : ℕ) (x : Hy ℕ) :
    body p A (issue A.ix (std n) x) = issueText p n A x := by
  simp [body, text_std]

def Printed (I : Obj.{0}) (n x : Hy ℕ) : Prop :=
  (∃ k : ℕ, n = std k) ∧ ∃ hI : D.Small I, p.Tight (text p ⟨I, hI⟩ n x)

def Valid {I : Obj.{0}} (r : GSensor I) : Prop :=
  Printed p I r.serial r.handle

theorem valid_small {I : Obj.{0}} {r : GSensor I} (hr : Valid p r) : D.Small I :=
  hr.2.choose

theorem valid_iff {A : Wire D} {r : GSensor A.ix} :
    Valid p r ↔ (∃ k : ℕ, r.serial = std k) ∧ p.Tight (body p A r) := by
  unfold Valid Printed body
  exact and_congr_right fun _ =>
    ⟨fun ⟨_, ht⟩ => ht, fun ht => ⟨A.small, ht⟩⟩

def eye (A : Wire D) : GSensor A.ix := issue A.ix (std (0 : ℕ)) 0

theorem body_eye (A : Wire D) : body p A (eye A) = ⊥ := body_issue p A 0 0

theorem valid_eye (A : Wire D) : Valid p (eye A) :=
  (valid_iff p).mpr ⟨⟨0, rfl⟩, by rw [body_eye]; exact p.tight_bot A⟩

theorem encode {A : Wire D} {U : (onFixed h X A).HSub} (t : p.Tight U) :
    ∃ r : GSensor A.ix, Valid p r ∧ body p A r = U := by
  obtain ⟨N, hN⟩ := p.enum_all (P := Probe.solo) (A := fun _ => A) (U := fun _ => U) (fun _ => t)
  obtain ⟨i, hi⟩ := hN N le_rfl
  let r : GSensor A.ix := issue A.ix (std (N + 1)) (ieval i solo)
  have he : body p A r = U := (body_issue p A (N + 1) _).trans (hi solo)
  exact ⟨r, (valid_iff p).mpr ⟨⟨N + 1, rfl⟩, by rw [he]; exact t⟩, he⟩

end Cast

end Conjectures.Bsd.OraclePlateProof.PlateBuild

end P01a1PlateBuildCast
-- ===== end Conjectures.Bsd.OraclePlateProof.P01a1PlateBuildCast =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.P01a2PlateBuildGood =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-universal `GGood`, `GSafe`, and closure under `0`, `-`, `+`, `cut`.
Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/PlateBuild/Ink.lean
-/

noncomputable section P01a2PlateBuildGood

namespace Conjectures.Bsd.OraclePlateProof.PlateBuild

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.HXFixed
open Conjectures.Bsd.OraclePlateProof.HX.Little
open Conjectures.Bsd.OraclePlateProof.StdEngine
open Conjectures.Bsd.OraclePlateProof.StdEngine.GMarket
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

/-- Stage-universal goodness: `D`-light support, `D`-moderate key times,
and `D`-moderate integer entries (`PlateBuild.budget.Good`). -/
def GGood (D : Scale) {A : Obj.{0}} (x : GExpr A) : Prop :=
  ∀ (k : Stage) (α : Sample → Type) (xv : ∀ s, font.Expr (α s)),
    x.1 = GermKit.g k (fun s => ⟨α s, xv s⟩) →
    D.Mod (hnatToReal (germ k fun s => (xv s).support.card)) ∧
    (∀ kv : Sample → font.Key, (∀ᶠ s in base k, kv s ∈ (xv s).support) →
      D.Mod (germ k fun s => (kv s).time)) ∧
    (∀ (kv : Sample → font.Key) (iv : ∀ s, α s),
      D.Mod (germ k fun s => ((xv s (kv s) (iv s) : ℤ) : ℝ)))

/-- Safe claim predicate (`PlateBuild.budget.Safe`). -/
def GSafe {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
    (p : PlateV h X) (c : GClaim) : Prop :=
  ∃ (A : Obj.{0}) (r : GSensor A) (d : Hy ℝ) (x : GExpr A),
    see r d x = c ∧ Valid p r ∧ D.Mod d ∧ GGood D x

private theorem germ_reidx {α : Type} {k m : Stage} (r : Reidx k) (hm : r.stage = m) (f : Sample → α) :
    germ m (fun s => f (r.run s)) = germ k f := by
  subst hm
  apply (germEquiv α).injective
  rw [show germEquiv α (germ r.stage _) = GermKit.g r.stage _ from (germEquiv α).apply_symm_apply _,
      show germEquiv α (germ k f) = GermKit.g k f from (germEquiv α).apply_symm_apply _]
  exact GermKit.g_reidx r f

private theorem expr_zero_apply {a : Type} (k : font.Key) (i : a) :
    (0 : font.Expr a) k i = 0 := rfl

private theorem expr_neg_apply {a : Type} (e : font.Expr a) (k : font.Key) (i : a) :
    (-e) k i = -e k i := rfl

private theorem expr_add_apply {a : Type} (e1 e2 : font.Expr a) (k : font.Key) (i : a) :
    (e1 + e2) k i = e1 k i + e2 k i := rfl

private theorem expr_cut_apply {a : Type} (U : Set font.Store) (e : font.Expr a) (k : font.Key) :
    Alphabet.Expr.cut U e k = if k.store ∈ U then e k else 0 := rfl

private theorem expr_support_neg {a : Type} (e : font.Expr a) :
    (-e).support = e.support := by
  ext key; simp only [DFinsupp.mem_support_toFun]
  change (-e key) ≠ 0 ↔ e key ≠ 0; simp

private theorem expr_support_add_sub {a : Type} (e1 e2 : font.Expr a) :
    (e1 + e2).support ⊆ e1.support ∪ e2.support := DFinsupp.support_add

private theorem expr_support_cut_sub {a : Type} (U : Set font.Store) (e : font.Expr a) :
    (Alphabet.Expr.cut U e).support ⊆ e.support := fun key hk => by
  rw [DFinsupp.mem_support_toFun] at hk ⊢
  rw [expr_cut_apply] at hk
  split at hk
  · exact hk
  · exact (hk rfl).elim

private theorem ev_reidx_g {P : Sample → Prop} {k : Stage} (r : Reidx k)
    (h : ∀ᶠ s in base k, P s) : ∀ᶠ s in base r.stage, P (r.run s) := by
  change ∀ᶠ w in full, P (r.run (trim r.stage w))
  filter_upwards [h, r.eqv] with w hw ew
  rw [show r.run (trim r.stage w) = trim k w from ew]; exact hw

private theorem mod_card_of_supp_sub {D : Scale} {k : Stage} {α : Sample → Type}
    {xv yv : ∀ s, font.Expr (α s)}
    (hsub : ∀ᶠ s in base k, (xv s).support ⊆ (yv s).support)
    (hy : D.Mod (hnatToReal (germ k fun s => (yv s).support.card))) :
    D.Mod (hnatToReal (germ k fun s => (xv s).support.card)) :=
  mod_hnat_of_ev_le (hsub.mono fun _ h => Finset.card_le_card h) hy

private theorem expr_pair_at {A : Obj.{0}} {x y : GExpr A}
    {k : Stage} {α : Sample → Type} {xv : ∀ s, font.Expr (α s)}
    (hx : x.1 = GermKit.g k (fun s => ⟨α s, xv s⟩)) :
    ∃ (m : Stage) (r : Reidx k) (yv : ∀ s, font.Expr (α (r s))),
      r.stage = m ∧
      x.1 = GermKit.g m (fun s => ⟨α (r s), xv (r s)⟩) ∧
      y.1 = GermKit.g m (fun s => ⟨α (r s), yv s⟩) := by
  obtain ⟨k2, α2, yv2, _, hy2⟩ := GExpr.exists_rep y
  let m := k.joint k2
  let r1 := Reidx.grow (Stage.le_joint_left k k2)
  let r2 := Reidx.grow (Stage.le_joint_right k k2)
  have hfst : (fun s => α2 (r2 s)) =ᶠ[base m] (fun s => α (r1 s)) :=
    GermKit.geq.mp (by
      have e1 : GermKit.g m (fun s => α (r1 s)) = A.token := by
        change GermKit.g r1.stage (fun s => α (r1 s)) = A.token
        rw [GermKit.g_reidx r1 α, ← x.2, hx]; rfl
      have e2 : GermKit.g m (fun s => α2 (r2 s)) = A.token := by
        change GermKit.g r2.stage (fun s => α2 (r2 s)) = A.token
        rw [GermKit.g_reidx r2 α2, ← y.2, hy2]; rfl
      exact e2.trans e1.symm)
  let yv : ∀ s, font.Expr (α (r1 s)) := fun s =>
    if he : α2 (r2 s) = α (r1 s) then cast (congrArg font.Expr he) (yv2 (r2 s)) else 0
  refine ⟨m, r1, yv, rfl, hx.trans (GermKit.g_reidx r1 _).symm, ?_⟩
  rw [hy2, ← GermKit.g_reidx r2 _]
  exact GermKit.geq.mpr (hfst.mono fun s hs => by
    dsimp only [yv]; rw [dite_eq_left hs]; exact Sigma.ext hs (cast_heq ..).symm)

theorem gGood_zero (D : Scale) {A : Obj.{0}} : GGood D (0 : GExpr A) := by
  intro k α xv hx
  have h0 : (GExpr.zero (A := A)).1 = GermKit.g k (fun s => ⟨α s, (0 : font.Expr (α s))⟩) :=
    GExpr.zero_spec (by
      have ht : (0 : GExpr A).1 = GermKit.g k (fun s => ⟨α s, xv s⟩) := hx
      rw [← (0 : GExpr A).2, ht]; rfl)
  have heq : (fun s => (⟨α s, xv s⟩ : Σ a : Type, font.Expr a)) =ᶠ[base k]
      (fun s => ⟨α s, (0 : font.Expr (α s))⟩) := GermKit.geq.mp (hx.symm.trans h0)
  have hxv : ∀ᶠ s in base k, xv s = 0 :=
    heq.mono fun _ hs => eq_of_heq (Sigma.mk.injEq .. |>.mp hs).2
  refine ⟨?_, ?_, ?_⟩
  · rw [hnatToReal_germ]
    have h0r : germ k (fun s => ((xv s).support.card : ℝ)) = germ k (fun _ => (0 : ℝ)) :=
      germ_eq_of_ev' k (hxv.mono fun _ hs => by rw [hs]; exact by simp)
    rw [h0r, germ_const]; exact D.mod_zero
  · intro kv hkv
    obtain ⟨_, h1, h2⟩ := (hxv.and hkv).exists
    rw [h1] at h2; simp at h2
  · intro kv iv
    have h0r : germ k (fun s => ((xv s (kv s) (iv s) : ℤ) : ℝ)) = germ k (fun _ => (0 : ℝ)) :=
      germ_eq_of_ev' k (hxv.mono fun _ hs => by rw [hs, expr_zero_apply]; exact Int.cast_zero)
    rw [h0r, germ_const]; exact D.mod_zero

theorem gGood_neg (D : Scale) {A : Obj.{0}} {x : GExpr A} (hx : GGood D x) :
    GGood D (-x) := by
  intro k α yv hy
  obtain ⟨k0, α0, xv0, _, h0⟩ := GExpr.exists_rep x
  let m := k.joint k0
  let r1 := Reidx.grow (Stage.le_joint_left k k0)
  let r2 := Reidx.grow (Stage.le_joint_right k k0)
  have hfst : (fun s => α0 (r2 s)) =ᶠ[base m] (fun s => α (r1 s)) :=
    GermKit.geq.mp (by
      have e1 : GermKit.g m (fun s => α (r1 s)) = A.token := by
        change GermKit.g r1.stage (fun s => α (r1 s)) = A.token
        rw [GermKit.g_reidx r1 α, ← (-x).2, hy]; rfl
      have e2 : GermKit.g m (fun s => α0 (r2 s)) = A.token := by
        change GermKit.g r2.stage (fun s => α0 (r2 s)) = A.token
        rw [GermKit.g_reidx r2 α0, ← x.2, h0]; rfl
      exact e2.trans e1.symm)
  let xv : ∀ s, font.Expr (α (r1 s)) := fun s =>
    if he : α0 (r2 s) = α (r1 s) then cast (congrArg font.Expr he) (xv0 (r2 s)) else 0
  have hx_m : x.1 = GermKit.g m (fun s => ⟨α (r1 s), xv s⟩) := by
    rw [h0, ← GermKit.g_reidx r2 _]
    exact GermKit.geq.mpr (hfst.mono fun s hs => by
      dsimp only [xv]; rw [dite_eq_left hs]; exact Sigma.ext hs (cast_heq ..).symm)
  have hneg_m : (-x).1 = GermKit.g m (fun s => ⟨α (r1 s), -xv s⟩) := GExpr.neg_spec hx_m
  have heq : (fun s => (⟨α (r1 s), yv (r1 s)⟩ : Σ a : Type, font.Expr a)) =ᶠ[base m]
      (fun s => ⟨α (r1 s), -xv s⟩) :=
    GermKit.geq.mp ((GermKit.g_reidx r1 _).trans (hy.symm.trans hneg_m))
  have hyv : ∀ᶠ s in base m, yv (r1 s) = -xv s :=
    heq.mono fun _ hs => eq_of_heq (Sigma.mk.injEq .. |>.mp hs).2
  have ⟨hc, ht, he⟩ := hx m (fun s => α (r1 s)) xv hx_m
  refine ⟨?_, ?_, ?_⟩
  · have heq_r : hnatToReal (germ k fun s => (yv s).support.card) =
        hnatToReal (germ m fun s => (xv s).support.card) := by
      rw [hnatToReal_germ, hnatToReal_germ, ← germ_reidx r1 rfl]
      exact germ_eq_of_ev' m (hyv.mono fun _ hs => by rw [hs, expr_support_neg])
    rwa [heq_r]
  · intro kv hkv
    have hkv' : ∀ᶠ s in base m, kv (r1 s) ∈ (xv s).support := by
      filter_upwards [ev_reidx_g r1 hkv, hyv] with _ hmem hs
      rwa [hs, expr_support_neg] at hmem
    have htm := ht (fun s => kv (r1 s)) hkv'
    have htr : germ m (fun s => (kv (r1 s)).time) = germ k (fun s => (kv s).time) :=
      germ_reidx r1 rfl (fun s => (kv s).time)
    rwa [htr] at htm
  · intro kv iv
    have hem := he (fun s => kv (r1 s)) (fun s => iv (r1 s))
    have heq' : germ k (fun s => ((yv s (kv s) (iv s) : ℤ) : ℝ)) =
        -(germ m fun s => ((xv s (kv (r1 s)) (iv (r1 s)) : ℤ) : ℝ)) := by
      rw [← germ_reidx r1 rfl]
      calc germ m (fun s => ((yv (r1 s) (kv (r1 s)) (iv (r1 s)) : ℤ) : ℝ))
          = germ m (fun s => (0 : ℝ) - ((xv s (kv (r1 s)) (iv (r1 s)) : ℤ) : ℝ)) :=
            germ_eq_of_ev' m (hyv.mono fun _ hs => by
              rw [hs, expr_neg_apply, Int.cast_neg, zero_sub])
        _ = germ m (fun _ => (0 : ℝ)) - germ m (fun s => ((xv s (kv (r1 s)) (iv (r1 s)) : ℤ) : ℝ)) :=
            (hyMap₂_germ (· - ·) m _ _).symm
        _ = -(germ m fun s => ((xv s (kv (r1 s)) (iv (r1 s)) : ℤ) : ℝ)) := by
            rw [germ_const, show std (0 : ℝ) = (0 : Hy ℝ) from rfl, zero_sub]
    rw [heq']; exact D.mod_neg hem

theorem gGood_add (D : Scale) {A : Obj.{0}} {x y : GExpr A}
    (hx : GGood D x) (hy : GGood D y) : GGood D (x + y) := by
  intro k α zv hz
  obtain ⟨m1, r1, xv1, hm1, _, hx1⟩ := expr_pair_at (x := x + y) (y := x) hz
  obtain ⟨m2, r2, yv2, hm2, hx2, hy2⟩ := expr_pair_at (x := x) (y := y) hx1
  subst hm1; subst hm2
  let r : Reidx k := r1.comp r2
  have hr_st : r.stage = r2.stage := rfl
  let xv : ∀ s, font.Expr (α (r1 (r2 s))) := fun s => xv1 (r2 s)
  have hadd : (x + y).1 = GermKit.g r2.stage (fun s => ⟨α (r1 (r2 s)), xv s + yv2 s⟩) := GExpr.add_spec hx2 hy2
  have heq : (fun s => (⟨α (r1 (r2 s)), zv (r1 (r2 s))⟩ : Σ a : Type, font.Expr a)) =ᶠ[base r2.stage]
      (fun s => ⟨α (r1 (r2 s)), xv s + yv2 s⟩) :=
    GermKit.geq.mp ((GermKit.g_reidx r _).trans (hz.symm.trans hadd))
  have hzv : ∀ᶠ s in base r2.stage, zv (r1 (r2 s)) = xv s + yv2 s :=
    heq.mono fun _ hs => eq_of_heq (Sigma.mk.injEq .. |>.mp hs).2
  have ⟨hcx, htx, hex⟩ := hx r2.stage (fun s => α (r1 (r2 s))) xv hx2
  have ⟨hcy, hty, hey⟩ := hy r2.stage (fun s => α (r1 (r2 s))) yv2 hy2
  refine ⟨?_, ?_, ?_⟩
  · have hmod_m : D.Mod (hnatToReal (germ r2.stage fun s => (zv (r1 (r2 s))).support.card)) := by
      have hcard_le : ∀ᶠ s in base r2.stage,
          (zv (r1 (r2 s))).support.card ≤ (xv s).support.card + (yv2 s).support.card :=
        hzv.mono fun _ hs => by
          rw [hs]; exact (Finset.card_le_card DFinsupp.support_add).trans (Finset.card_union_le ..)
      have hsum : D.Mod (hnatToReal (germ r2.stage fun s => (xv s).support.card + (yv2 s).support.card)) := by
        rw [hnatToReal_germ] at hcx hcy ⊢
        have he_sum : germ r2.stage (fun s => (((xv s).support.card + (yv2 s).support.card : ℕ) : ℝ)) =
            germ r2.stage (fun s => ((xv s).support.card : ℝ)) + germ r2.stage (fun s => ((yv2 s).support.card : ℝ)) := by
          rw [germ_add_real']
          exact germ_eq_of_ev' r2.stage (Eventually.of_forall fun _ => Nat.cast_add _ _)
        rw [he_sum]; exact D.mod_add hcx hcy
      exact mod_hnat_of_ev_le hcard_le hsum
    have hre_c : hnatToReal (germ r2.stage fun s => (zv (r1 (r2 s))).support.card) =
        hnatToReal (germ k fun s => (zv s).support.card) := by
      rw [hnatToReal_germ, hnatToReal_germ]
      exact germ_reidx r hr_st (fun s => ((zv s).support.card : ℝ))
    rwa [hre_c] at hmod_m
  · intro kv hkv
    have hre : ∀ᶠ s in base r2.stage, kv (r1 (r2 s)) ∈ (xv s).support ∪ (yv2 s).support := by
      filter_upwards [ev_reidx_g r hkv, hzv] with _ hm hs
      have hm' : kv (r1 (r2 _)) ∈ (xv _ + yv2 _).support := hs ▸ hm
      exact expr_support_add_sub _ _ hm'
    have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim r2.stage))).mp
      (hre.mono fun _ h => Finset.mem_union.mp h)
    have hmod_m : D.Mod (germ r2.stage fun s => (kv (r1 (r2 s))).time) :=
      hor.elim (fun h => htx (fun s => kv (r1 (r2 s))) h) (fun h => hty (fun s => kv (r1 (r2 s))) h)
    have hre_t : germ r2.stage (fun s => (kv (r1 (r2 s))).time) = germ k (fun s => (kv s).time) :=
      germ_reidx r hr_st (fun s => (kv s).time)
    rwa [hre_t] at hmod_m
  · intro kv iv
    have hmod_m : D.Mod (germ r2.stage fun s => ((zv (r1 (r2 s)) (kv (r1 (r2 s))) (iv (r1 (r2 s))) : ℤ) : ℝ)) := by
      have hsum_eq : germ r2.stage (fun s => ((zv (r1 (r2 s)) (kv (r1 (r2 s))) (iv (r1 (r2 s))) : ℤ) : ℝ)) =
          germ r2.stage (fun s => ((xv s (kv (r1 (r2 s))) (iv (r1 (r2 s))) : ℤ) : ℝ)) +
          germ r2.stage (fun s => ((yv2 s (kv (r1 (r2 s))) (iv (r1 (r2 s))) : ℤ) : ℝ)) := by
        rw [germ_add_real']
        exact germ_eq_of_ev' r2.stage (hzv.mono fun _ hs => by
          rw [hs, expr_add_apply, Int.cast_add])
      rw [hsum_eq]
      exact D.mod_add (hex (fun s => kv (r1 (r2 s))) (fun s => iv (r1 (r2 s))))
        (hey (fun s => kv (r1 (r2 s))) (fun s => iv (r1 (r2 s))))
    have hrg : germ r2.stage (fun s => ((zv (r1 (r2 s)) (kv (r1 (r2 s))) (iv (r1 (r2 s))) : ℤ) : ℝ)) =
        germ k (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ)) :=
      germ_reidx r hr_st (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ))
    rwa [hrg] at hmod_m

theorem gGood_cut (D : Scale) {A : Obj.{0}} {x : GExpr A} (U : GRegion) (hx : GGood D x) :
    GGood D (opAct (opCut U) x) := by
  intro k α zv hz
  obtain ⟨k1, α1, xv1, _, hx1⟩ := GExpr.exists_rep x
  obtain ⟨k2, Uv2, hU2⟩ := GermKit.g_surj _ U
  let m12 := k1.joint k2; let m := m12.joint k
  let q12 := Reidx.grow (Stage.le_joint_left m12 k); let rk := Reidx.grow (Stage.le_joint_right m12 k)
  let r1 := (Reidx.grow (Stage.le_joint_left k1 k2)).comp q12
  let r2 := (Reidx.grow (Stage.le_joint_right k1 k2)).comp q12
  have hx_m : x.1 = GermKit.g m (fun s => ⟨α1 (r1 s), xv1 (r1 s)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hU_m : U = GermKit.g m (fun s => Uv2 (r2 s)) := hU2.symm.trans (GermKit.g_reidx r2 _).symm
  have hcut : (opAct (opCut U) x).1 =
      GermKit.g m (fun s => ⟨α1 (r1 s), Alphabet.Expr.cut (Uv2 (r2 s)) (xv1 (r1 s))⟩) := by
    change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
      (GermKit.G.map (fun U' => Alphabet.cut U') U) x.1 = _
    rw [hU_m, hx_m, GermKit.G.map_g, GermKit.G.map₂_g]; rfl
  have heq : (fun s => (⟨α (rk s), zv (rk s)⟩ : Σ a : Type, font.Expr a)) =ᶠ[base m]
      (fun s => ⟨α1 (r1 s), Alphabet.Expr.cut (Uv2 (r2 s)) (xv1 (r1 s))⟩) :=
    GermKit.geq.mp ((GermKit.g_reidx rk _).trans (hz.symm.trans hcut))
  have ⟨hc, ht, _⟩ := hx m (fun s => α1 (r1 s)) (fun s => xv1 (r1 s)) hx_m
  have hsupp_sub : ∀ᶠ s in base m, (zv (rk s)).support ⊆ (xv1 (r1 s)).support :=
    heq.mono fun _ hs => by
      have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {U' : Set font.Store},
          (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.cut U' e2⟩ →
          e1.support ⊆ e2.support := by
        rintro a1 _ e1 e2 U' h
        obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. |>.mp h
        rw [eq_of_heq h']; exact expr_support_cut_sub U' e2
      exact hfn hs
  refine ⟨?_, ?_, ?_⟩
  · have hm : D.Mod (hnatToReal (germ m fun s => (zv (rk s)).support.card)) :=
      mod_hnat_of_ev_le (hsupp_sub.mono fun _ hs => Finset.card_le_card hs) hc
    have hre_c : hnatToReal (germ m fun s => (zv (rk s)).support.card) =
        hnatToReal (germ k fun s => (zv s).support.card) := by
      rw [hnatToReal_germ, hnatToReal_germ]
      exact germ_reidx rk rfl (fun s => ((zv s).support.card : ℝ))
    rwa [hre_c] at hm
  · intro kv hkv
    have hkv' : ∀ᶠ s in base m, kv (rk s) ∈ (xv1 (r1 s)).support :=
      ((ev_reidx_g rk hkv).and hsupp_sub).mono fun _ ⟨hm, hs⟩ => hs hm
    have hm := ht (fun s => kv (rk s)) hkv'
    have htr : germ m (fun s => (kv (rk s)).time) = germ k (fun s => (kv s).time) :=
      germ_reidx rk rfl (fun s => (kv s).time)
    rwa [htr] at hm
  · intro kv iv
    have hαe : ∀ᶠ s in base m, α (rk s) = α1 (r1 s) :=
      heq.mono fun _ hs => (Sigma.mk.injEq .. |>.mp hs).1
    have hne_ev : ∀ᶠ s in base m, Nonempty (α1 (r1 s)) :=
      hαe.mono fun s hα => ⟨cast hα (iv (rk s))⟩
    obtain ⟨r', _, hr'⟩ := reindex_of_eventually hne_ev
    have heq' := ev_reidx_g r' heq
    have hαe' := ev_reidx_g r' hαe
    have hmem : ∀ᶠ s in base r'.stage,
        ((kv (rk (r' s))).store ∈ Uv2 (r2 (r' s))) ∨ ((kv (rk (r' s))).store ∉ Uv2 (r2 (r' s))) :=
      Eventually.of_forall fun _ => Classical.em _
    rcases (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim r'.stage))).mp hmem with hin | hout
    · let iv1' : ∀ s, α1 (r1 (r' s)) := fun s =>
        if hα : α (rk (r' s)) = α1 (r1 (r' s)) then cast hα (iv (rk (r' s))) else (hr' s).some
      have hx_r' : x.1 = GermKit.g r'.stage (fun s => ⟨α1 (r1 (r' s)), xv1 (r1 (r' s))⟩) :=
        hx_m.trans (GermKit.g_reidx r' _).symm
      have hm := (hx r'.stage _ _ hx_r').2.2 (fun s => kv (rk (r' s))) iv1'
      have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {U' : Set font.Store}
          {key : font.Key} {i1 : a1},
          (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.cut U' e2⟩ →
          key.store ∈ U' → (hα : a1 = a2) → e1 key i1 = e2 key (cast hα i1) := by
        rintro a1 _ e1 e2 U' key i1 h hin' rfl
        obtain ⟨_, h'⟩ := Sigma.mk.injEq .. |>.mp h
        rw [eq_of_heq h', expr_cut_apply, ite_eq_left hin']; rfl
      have hg_eq : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ r'.stage (fun s => ((xv1 (r1 (r' s)) (kv (rk (r' s))) (iv1' s) : ℤ) : ℝ)) :=
        germ_eq_of_ev' r'.stage ((heq'.and (hin.and hαe')).mono fun _ ⟨hs, hk', hα'⟩ => by
          dsimp only [iv1']; rw [dite_eq_left hα']; exact congrArg Int.cast (hfn hs hk' hα'))
      have hrg1 : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) :=
        germ_reidx r' rfl (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ))
      have hrg2 : germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) =
          germ k (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ)) :=
        germ_reidx rk rfl (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ))
      have : germ k (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ)) =
          germ r'.stage (fun s => ((xv1 (r1 (r' s)) (kv (rk (r' s))) (iv1' s) : ℤ) : ℝ)) :=
        hrg2.symm.trans (hrg1.symm.trans hg_eq)
      rw [this]; exact hm
    · have hz0 : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ r'.stage (fun _ => (0 : ℝ)) := by
        refine germ_eq_of_ev' r'.stage ((heq'.and hout).mono fun _ ⟨hs, hn⟩ => ?_)
        have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {U' : Set font.Store}
            {key : font.Key} {i1 : a1},
            (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.cut U' e2⟩ →
            key.store ∉ U' → e1 key i1 = 0 := by
          rintro a1 _ e1 e2 U' key i1 h hn'
          obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. |>.mp h
          rw [eq_of_heq h', expr_cut_apply, ite_eq_right hn']; rfl
        rw [hfn hs hn, Int.cast_zero]
      have hrg1 : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) :=
        germ_reidx r' rfl (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ))
      have hrg2 : germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) =
          germ k (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ)) :=
        germ_reidx rk rfl (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ))
      rw [hrg2.symm.trans (hrg1.symm.trans hz0), germ_const]
      exact D.mod_zero

end Conjectures.Bsd.OraclePlateProof.PlateBuild

end P01a2PlateBuildGood
-- ===== end Conjectures.Bsd.OraclePlateProof.P01a2PlateBuildGood =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.P01bPlateBuildInk =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `gGood_post`, `gGood_peek`, `budget p : GBudget D`, `budget_hSplice`,
`route`, `route_faithful`, and `pipes p : GLayout D (budget p)` (`PlateBuild/Ink.lean`).

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/PlateBuild/Ink.lean
-/

noncomputable section P01bPlateBuildInk

namespace Conjectures.Bsd.OraclePlateProof.PlateBuild

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.HXFixed
open Conjectures.Bsd.OraclePlateProof.HX.Little
open Conjectures.Bsd.OraclePlateProof.StdEngine
open Conjectures.Bsd.OraclePlateProof.StdEngine.GMarket
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

private theorem germ_reidx_P01bPlateBuildInk {α : Type} {k m : Stage} (r : Reidx k) (hm : r.stage = m) (f : Sample → α) :
    germ m (fun s => f (r.run s)) = germ k f := by
  subst hm
  apply (germEquiv α).injective
  rw [show germEquiv α (germ r.stage _) = GermKit.g r.stage _ from (germEquiv α).apply_symm_apply _,
      show germEquiv α (germ k f) = GermKit.g k f from (germEquiv α).apply_symm_apply _]
  exact GermKit.g_reidx r f

private theorem expr_post_apply {a : Type} (f : font.Socket) (d : ℝ) (e : font.Expr a) (k : font.Key) :
    Alphabet.Expr.post f d e (Alphabet.Key.rename f d k) = e k :=
  Alphabet.Expr.post_apply f d e k

private theorem expr_peek_apply {a : Type} (f : font.Socket) (e : font.Expr a) (k : font.Key) :
    Alphabet.Expr.peek f e k = e (Alphabet.Key.rename f 0 k) := rfl

private theorem ev_reidx_b {P : Sample → Prop} {k : Stage} (r : Reidx k)
    (h : ∀ᶠ s in base k, P s) : ∀ᶠ s in base r.stage, P (r.run s) := by
  change ∀ᶠ w in full, P (r.run (trim r.stage w))
  filter_upwards [h, r.eqv] with w hw ew
  rw [show r.run (trim r.stage w) = trim k w from ew]; exact hw

/-! ## 1. `gGood_post` and `gGood_peek` -/

private theorem post_support_sub {a : Type} (f : font.Socket) (d : ℝ) (e : font.Expr a)
    {key : font.Key} (hk : key ∈ (Alphabet.Expr.post f d e).support) :
    ∃ k0 ∈ e.support, Alphabet.Key.rename f d k0 = key := by
  rw [DFinsupp.mem_support_toFun] at hk
  by_contra h
  push Not at h
  apply hk
  by_cases hr : key.store ∈ Set.range f
  · obtain ⟨k0, rfl⟩ := Alphabet.Key.mem_range f d key hr
    rw [expr_post_apply]
    by_contra hne
    exact h k0 (DFinsupp.mem_support_toFun .. |>.mpr hne) rfl
  · exact Alphabet.Expr.post_off f d e key hr

private theorem post_card_le {a : Type} (f : font.Socket) (d : ℝ) (e : font.Expr a) :
    (Alphabet.Expr.post f d e).support.card ≤ e.support.card := by
  calc (Alphabet.Expr.post f d e).support.card
      ≤ (e.support.image (Alphabet.Key.rename f d)).card :=
        Finset.card_le_card fun key hk => by
          obtain ⟨k0, hk0, rfl⟩ := post_support_sub f d e hk
          exact Finset.mem_image_of_mem _ hk0
    _ ≤ e.support.card := Finset.card_image_le

private theorem peek_support_sub {a : Type} (f : font.Socket) (e : font.Expr a)
    {key : font.Key} (hk : key ∈ (Alphabet.Expr.peek f e).support) :
    Alphabet.Key.rename f 0 key ∈ e.support := by
  rw [DFinsupp.mem_support_toFun] at hk ⊢
  rwa [expr_peek_apply] at hk

private theorem peek_card_le {a : Type} (f : font.Socket) (e : font.Expr a) :
    (Alphabet.Expr.peek f e).support.card ≤ e.support.card := by
  calc (Alphabet.Expr.peek f e).support.card
      = ((Alphabet.Expr.peek f e).support.image (Alphabet.Key.rename f 0)).card :=
        (Finset.card_image_of_injective _ (Alphabet.Key.rename_inj f 0)).symm
    _ ≤ e.support.card :=
        Finset.card_le_card fun key hk => by
          obtain ⟨k0, hk0, rfl⟩ := Finset.mem_image.mp hk
          exact peek_support_sub f e hk0

theorem gGood_post (D : Scale) {A : Obj.{0}} {x : GExpr A} (f : GSocket) {d : Hy ℝ}
    (md : D.Mod d) (hx : GGood D x) : GGood D (opAct (opPost f d) x) := by
  intro k α zv hz
  obtain ⟨k1, α1, xv1, _, hx1⟩ := GExpr.exists_rep x
  obtain ⟨k2, fv2, hf2⟩ := GermKit.g_surj _ f
  obtain ⟨k3, dv3, hd3⟩ := hy_to_g d
  let m12 := k1.joint k2; let m123 := m12.joint k3; let m := m123.joint k
  let q123 := Reidx.grow (Stage.le_joint_left m123 k); let rk := Reidx.grow (Stage.le_joint_right m123 k)
  let q12 := (Reidx.grow (Stage.le_joint_left m12 k3)).comp q123
  let r3 := (Reidx.grow (Stage.le_joint_right m12 k3)).comp q123
  let r1 := (Reidx.grow (Stage.le_joint_left k1 k2)).comp q12
  let r2 := (Reidx.grow (Stage.le_joint_right k1 k2)).comp q12
  have hx_m : x.1 = GermKit.g m (fun s => ⟨α1 (r1 s), xv1 (r1 s)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hf_m : f = GermKit.g m (fun s => fv2 (r2 s)) := hf2.symm.trans (GermKit.g_reidx r2 _).symm
  have hd_m : germEquiv ℝ d = GermKit.g m (fun s => dv3 (r3 s)) := hd3.trans (GermKit.g_reidx r3 _).symm
  have hpost : (opAct (opPost f d) x).1 =
      GermKit.g m (fun s => ⟨α1 (r1 s), Alphabet.Expr.post (fv2 (r2 s)) (dv3 (r3 s)) (xv1 (r1 s))⟩) := by
    change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
      (GermKit.G.map₂ (fun fv dv => Alphabet.post fv dv) f (germEquiv ℝ d)) x.1 = _
    rw [hf_m, hd_m, hx_m, GermKit.G.map₂_g, GermKit.G.map₂_g]; rfl
  have heq : (fun s => (⟨α (rk s), zv (rk s)⟩ : Σ a : Type, font.Expr a)) =ᶠ[base m]
      (fun s => ⟨α1 (r1 s), Alphabet.Expr.post (fv2 (r2 s)) (dv3 (r3 s)) (xv1 (r1 s))⟩) :=
    GermKit.geq.mp ((GermKit.g_reidx rk _).trans (hz.symm.trans hpost))
  have ⟨hc, ht, he⟩ := hx m (fun s => α1 (r1 s)) (fun s => xv1 (r1 s)) hx_m
  have hdg : d = germ m (fun s => dv3 (r3 s)) := by
    apply (germEquiv ℝ).injective
    rw [hd_m, show germEquiv ℝ (germ m _) = GermKit.g m _ from (germEquiv ℝ).apply_symm_apply _]
  refine ⟨?_, ?_, ?_⟩
  · have hle : ∀ᶠ s in base m, (zv (rk s)).support.card ≤ (xv1 (r1 s)).support.card :=
      heq.mono fun s hs => by
        have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {f' : font.Socket} {d' : ℝ},
            (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.post f' d' e2⟩ →
            e1.support.card ≤ e2.support.card := by
          rintro a1 _ e1 e2 f' d' h
          obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. |>.mp h
          rw [eq_of_heq h']; exact post_card_le f' d' e2
        exact hfn hs
    have hm : D.Mod (hnatToReal (germ m fun s => (zv (rk s)).support.card)) :=
      mod_hnat_of_ev_le hle hc
    have hre_c : hnatToReal (germ m fun s => (zv (rk s)).support.card) =
        hnatToReal (germ k fun s => (zv s).support.card) := by
      rw [hnatToReal_germ, hnatToReal_germ]
      exact germ_reidx_P01bPlateBuildInk rk rfl (fun s => ((zv s).support.card : ℝ))
    rwa [hre_c] at hm
  · intro kv hkv
    have hre : ∀ᶠ s in base m, kv (rk s) ∈ (zv (rk s)).support := ev_reidx_b rk hkv
    have hex : ∀ᶠ s in base m, ∃ k0 ∈ (xv1 (r1 s)).support,
        Alphabet.Key.rename (fv2 (r2 s)) (dv3 (r3 s)) k0 = kv (rk s) :=
      (heq.and hre).mono fun s ⟨hs, hk'⟩ => by
        have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {f' : font.Socket} {d' : ℝ}
            {key : font.Key},
            (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.post f' d' e2⟩ →
            key ∈ e1.support → ∃ k0 ∈ e2.support, Alphabet.Key.rename f' d' k0 = key := by
          rintro a1 _ e1 e2 f' d' key h hm'
          obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. |>.mp h
          rw [eq_of_heq h'] at hm'; exact post_support_sub f' d' e2 hm'
        exact hfn hs hk'
    let k0v : Sample → font.Key := fun s =>
      if hs : ∃ k0 ∈ (xv1 (r1 s)).support, Alphabet.Key.rename (fv2 (r2 s)) (dv3 (r3 s)) k0 = kv (rk s)
      then hs.choose else ⟨PUnit.unit, 0, ⟨default, Sum.inl 0⟩⟩
    have hm0 : D.Mod (germ m fun s => (k0v s).time) :=
      ht k0v (hex.mono fun s hs => by dsimp only [k0v]; rw [dite_eq_left hs]; exact hs.choose_spec.1)
    have htm : germ m (fun s => (kv (rk s)).time) = germ m (fun s => (k0v s).time) + d := by
      rw [hdg, germ_add_real']
      exact germ_eq_of_ev' m (hex.mono fun s hs => by
        dsimp only [k0v]; rw [dite_eq_left hs]
        have := congrArg Alphabet.Key.time hs.choose_spec.2
        simpa [Alphabet.Key.rename] using this.symm)
    have htr : germ m (fun s => (kv (rk s)).time) = germ k (fun s => (kv s).time) :=
      germ_reidx_P01bPlateBuildInk rk rfl (fun s => (kv s).time)
    rw [← htr, htm]
    exact D.mod_add hm0 md
  · intro kv iv
    have hαe : ∀ᶠ s in base m, α (rk s) = α1 (r1 s) :=
      heq.mono fun s hs => (Sigma.mk.injEq .. |>.mp hs).1
    have hne_ev : ∀ᶠ s in base m, Nonempty (α1 (r1 s)) :=
      hαe.mono fun s hα => ⟨cast hα (iv (rk s))⟩
    obtain ⟨r', _, hr'⟩ := reindex_of_eventually hne_ev
    have heq' := ev_reidx_b r' heq
    have hαe' := ev_reidx_b r' hαe
    have hmem : ∀ᶠ s in base r'.stage,
        ((kv (rk (r' s))).store ∈ Set.range (fv2 (r2 (r' s)))) ∨
        ((kv (rk (r' s))).store ∉ Set.range (fv2 (r2 (r' s)))) :=
      Eventually.of_forall fun _ => Classical.em _
    rcases (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim r'.stage))).mp hmem with hin | hout
    · let k0v : Sample → font.Key := fun s =>
        ⟨(kv (rk (r' s))).tag, (kv (rk (r' s))).time - dv3 (r3 (r' s)),
          if hs : (kv (rk (r' s))).store ∈ Set.range (fv2 (r2 (r' s))) then hs.choose else ⟨default, Sum.inl 0⟩⟩
      let iv1' : ∀ s, α1 (r1 (r' s)) := fun s =>
        if hα : α (rk (r' s)) = α1 (r1 (r' s)) then cast hα (iv (rk (r' s))) else (hr' s).some
      have hx_r' : x.1 = GermKit.g r'.stage (fun s => ⟨α1 (r1 (r' s)), xv1 (r1 (r' s))⟩) :=
        hx_m.trans (GermKit.g_reidx r' _).symm
      have hm := (hx r'.stage _ _ hx_r').2.2 k0v iv1'
      have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {f' : font.Socket} {d' : ℝ}
          {key k0 : font.Key} {i1 : a1},
          (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.post f' d' e2⟩ →
          Alphabet.Key.rename f' d' k0 = key → (hα : a1 = a2) →
          e1 key i1 = e2 k0 (cast hα i1) := by
        rintro a1 _ e1 e2 f' d' key k0 i1 h hren rfl
        obtain ⟨_, h'⟩ := Sigma.mk.injEq .. |>.mp h
        rw [eq_of_heq h', ← hren, expr_post_apply]; rfl
      have hg_eq : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ r'.stage (fun s => ((xv1 (r1 (r' s)) (k0v s) (iv1' s) : ℤ) : ℝ)) :=
        germ_eq_of_ev' r'.stage ((heq'.and (hin.and hαe')).mono fun s ⟨hs, hk', hα'⟩ => by
          dsimp only [iv1', k0v]; rw [dite_eq_left hα', dite_eq_left hk']
          exact congrArg Int.cast (hfn hs (by simp [Alphabet.Key.rename, hk'.choose_spec]) hα'))
      have hrg1 : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) :=
        germ_reidx_P01bPlateBuildInk r' rfl (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ))
      have hrg2 : germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) =
          germ k (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ)) :=
        germ_reidx_P01bPlateBuildInk rk rfl (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ))
      rw [hrg2.symm.trans (hrg1.symm.trans hg_eq)]
      exact hm
    · have hz0 : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ r'.stage (fun _ => (0 : ℝ)) := by
        refine germ_eq_of_ev' r'.stage ((heq'.and hout).mono fun s ⟨hs, hn⟩ => ?_)
        have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {f' : font.Socket} {d' : ℝ}
            {key : font.Key} {i1 : a1},
            (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.post f' d' e2⟩ →
            key.store ∉ Set.range f' → e1 key i1 = 0 := by
          rintro a1 _ e1 e2 f' d' key i1 h hn'
          obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. |>.mp h
          rw [eq_of_heq h', Alphabet.Expr.post_off f' d' e2 key hn']; rfl
        rw [hfn hs hn, Int.cast_zero]
      have hrg1 : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
          germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) :=
        germ_reidx_P01bPlateBuildInk r' rfl (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ))
      have hrg2 : germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) =
          germ k (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ)) :=
        germ_reidx_P01bPlateBuildInk rk rfl (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ))
      rw [hrg2.symm.trans (hrg1.symm.trans hz0), germ_const]
      exact D.mod_zero

theorem gGood_peek (D : Scale) {A : Obj.{0}} {x : GExpr A} (f : GSocket)
    (hx : GGood D x) : GGood D (opAct (opPeek f) x) := by
  intro k α zv hz
  obtain ⟨k1, α1, xv1, _, hx1⟩ := GExpr.exists_rep x
  obtain ⟨k2, fv2, hf2⟩ := GermKit.g_surj _ f
  let m12 := k1.joint k2; let m := m12.joint k
  let q12 := Reidx.grow (Stage.le_joint_left m12 k); let rk := Reidx.grow (Stage.le_joint_right m12 k)
  let r1 := (Reidx.grow (Stage.le_joint_left k1 k2)).comp q12
  let r2 := (Reidx.grow (Stage.le_joint_right k1 k2)).comp q12
  have hx_m : x.1 = GermKit.g m (fun s => ⟨α1 (r1 s), xv1 (r1 s)⟩) := hx1.trans (GermKit.g_reidx r1 _).symm
  have hf_m : f = GermKit.g m (fun s => fv2 (r2 s)) := hf2.symm.trans (GermKit.g_reidx r2 _).symm
  have hpk : (opAct (opPeek f) x).1 =
      GermKit.g m (fun s => ⟨α1 (r1 s), Alphabet.Expr.peek (fv2 (r2 s)) (xv1 (r1 s))⟩) := by
    change GermKit.G.map₂ (fun (u : font.Op) (p : Σ a : Type, font.Expr a) => (⟨p.1, u p.1 p.2⟩ : Σ a : Type, font.Expr a))
      (GermKit.G.map (fun f' => Alphabet.peek f') f) x.1 = _
    rw [hf_m, hx_m, GermKit.G.map_g, GermKit.G.map₂_g]; rfl
  have heq : (fun s => (⟨α (rk s), zv (rk s)⟩ : Σ a : Type, font.Expr a)) =ᶠ[base m]
      (fun s => ⟨α1 (r1 s), Alphabet.Expr.peek (fv2 (r2 s)) (xv1 (r1 s))⟩) :=
    GermKit.geq.mp ((GermKit.g_reidx rk _).trans (hz.symm.trans hpk))
  have ⟨hc, ht, _⟩ := hx m (fun s => α1 (r1 s)) (fun s => xv1 (r1 s)) hx_m
  refine ⟨?_, ?_, ?_⟩
  · have hle : ∀ᶠ s in base m, (zv (rk s)).support.card ≤ (xv1 (r1 s)).support.card :=
      heq.mono fun s hs => by
        have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {f' : font.Socket},
            (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.peek f' e2⟩ →
            e1.support.card ≤ e2.support.card := by
          rintro a1 _ e1 e2 f' h
          obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. |>.mp h
          rw [eq_of_heq h']; exact peek_card_le f' e2
        exact hfn hs
    have hm : D.Mod (hnatToReal (germ m fun s => (zv (rk s)).support.card)) :=
      mod_hnat_of_ev_le hle hc
    have hre_c : hnatToReal (germ m fun s => (zv (rk s)).support.card) =
        hnatToReal (germ k fun s => (zv s).support.card) := by
      rw [hnatToReal_germ, hnatToReal_germ]
      exact germ_reidx_P01bPlateBuildInk rk rfl (fun s => ((zv s).support.card : ℝ))
    rwa [hre_c] at hm
  · intro kv hkv
    have hre := ev_reidx_b rk hkv
    let k0v : Sample → font.Key := fun s => Alphabet.Key.rename (fv2 (r2 s)) 0 (kv (rk s))
    have hm0 := ht k0v ((heq.and hre).mono fun s ⟨hs, hk'⟩ => by
      have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {f' : font.Socket}
          {key : font.Key},
          (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.peek f' e2⟩ →
          key ∈ e1.support → Alphabet.Key.rename f' 0 key ∈ e2.support := by
        rintro a1 _ e1 e2 f' key h hm'
        obtain ⟨rfl, h'⟩ := Sigma.mk.injEq .. |>.mp h
        rw [eq_of_heq h'] at hm'; exact peek_support_sub f' e2 hm'
      exact hfn hs hk')
    have htm : germ m (fun s => (kv (rk s)).time) = germ m (fun s => (k0v s).time) :=
      germ_eq_of_ev' m (Eventually.of_forall fun _ => by simp [k0v])
    have htr : germ m (fun s => (kv (rk s)).time) = germ k (fun s => (kv s).time) :=
      germ_reidx_P01bPlateBuildInk rk rfl (fun s => (kv s).time)
    rw [← htr, htm]; exact hm0
  · intro kv iv
    have hαe : ∀ᶠ s in base m, α (rk s) = α1 (r1 s) :=
      heq.mono fun s hs => (Sigma.mk.injEq .. |>.mp hs).1
    have hne_ev : ∀ᶠ s in base m, Nonempty (α1 (r1 s)) :=
      hαe.mono fun s hα => ⟨cast hα (iv (rk s))⟩
    obtain ⟨r', _, hr'⟩ := reindex_of_eventually hne_ev
    let k0v : Sample → font.Key := fun s => Alphabet.Key.rename (fv2 (r2 (r' s))) 0 (kv (rk (r' s)))
    let iv1' : ∀ s, α1 (r1 (r' s)) := fun s =>
      if hα : α (rk (r' s)) = α1 (r1 (r' s)) then cast hα (iv (rk (r' s))) else (hr' s).some
    have hx_r' : x.1 = GermKit.g r'.stage (fun s => ⟨α1 (r1 (r' s)), xv1 (r1 (r' s))⟩) :=
      hx_m.trans (GermKit.g_reidx r' _).symm
    have hm := (hx r'.stage _ _ hx_r').2.2 k0v iv1'
    have hfn : ∀ {a1 a2 : Type} {e1 : font.Expr a1} {e2 : font.Expr a2} {f' : font.Socket}
        {key : font.Key} {i1 : a1},
        (⟨a1, e1⟩ : Σ a : Type, font.Expr a) = ⟨a2, Alphabet.Expr.peek f' e2⟩ →
        (hα : a1 = a2) → e1 key i1 = e2 (Alphabet.Key.rename f' 0 key) (cast hα i1) := by
      rintro a1 _ e1 e2 f' key i1 h rfl
      obtain ⟨_, h'⟩ := Sigma.mk.injEq .. |>.mp h
      rw [eq_of_heq h', expr_peek_apply]; rfl
    have hg_eq : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
        germ r'.stage (fun s => ((xv1 (r1 (r' s)) (k0v s) (iv1' s) : ℤ) : ℝ)) :=
      germ_eq_of_ev' r'.stage (((ev_reidx_b r' heq).and (ev_reidx_b r' hαe)).mono fun s ⟨hs, hα'⟩ => by
        dsimp only [iv1', k0v]; rw [dite_eq_left hα']; exact congrArg Int.cast (hfn hs hα'))
    have hrg1 : germ r'.stage (fun s => ((zv (rk (r' s)) (kv (rk (r' s))) (iv (rk (r' s))) : ℤ) : ℝ)) =
        germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) :=
      germ_reidx_P01bPlateBuildInk r' rfl (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ))
    have hrg2 : germ m (fun s => ((zv (rk s) (kv (rk s)) (iv (rk s)) : ℤ) : ℝ)) =
        germ k (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ)) :=
      germ_reidx_P01bPlateBuildInk rk rfl (fun s => ((zv s (kv s) (iv s) : ℤ) : ℝ))
    rw [hrg2.symm.trans (hrg1.symm.trans hg_eq)]
    exact hm

end Conjectures.Bsd.OraclePlateProof.PlateBuild

end P01bPlateBuildInk
-- ===== end Conjectures.Bsd.OraclePlateProof.P01bPlateBuildInk =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.P01cPlateBuildBudgetAndPipes =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `gCard_eq_gFinCard`, `budget p : GBudget D`, and `budget_hSplice`
(`PlateBuild/Ink.lean`).

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/PlateBuild/Ink.lean
-/

noncomputable section P01cPlateBuildBudgetAndPipes

namespace Conjectures.Bsd.OraclePlateProof.PlateBuild

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.HXFixed
open Conjectures.Bsd.OraclePlateProof.HX.Little
open Conjectures.Bsd.OraclePlateProof.StdEngine
open Conjectures.Bsd.OraclePlateProof.StdEngine.GMarket
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

/-! ## 1. `gCard = gFinCard` & `GLight` Closure -/

theorem gCard_eq_gFinCard {α : Type 1} (s : GFinset α) : gCard s = gFinCard s := by
  obtain ⟨k, sv, rfl⟩ := GermKit.g_surj _ s
  rw [gCard_g]; unfold gFinCard; rw [gNatMap_g]

theorem gLight_iff_gFinLight {α : Type 1} {D : Scale} {s : GFinset α} :
    GLight D s ↔ gFinLight D s := by
  unfold GLight gFinLight; rw [gCard_eq_gFinCard]

theorem gLight_guard_sup {D : Scale} {g h : GGuard}
    (hg : GLight D g) (hh : GLight D h) : GLight D (g ⊔ h) := by
  obtain ⟨k, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
  unfold GLight at hg hh ⊢
  change D.Mod (hnatToReal (gCard (GermKit.g k fun s => gv s ∪ hv s)))
  rw [gCard_g] at hg hh ⊢
  have hsum : D.Mod (hnatToReal (germ k fun s => (gv s).card + (hv s).card)) := by
    rw [hnatToReal_germ] at hg hh ⊢
    have : germ k (fun s => (((gv s).card + (hv s).card : ℕ) : ℝ)) =
        germ k (fun s => ((gv s).card : ℝ)) + germ k (fun s => ((hv s).card : ℝ)) := by
      rw [germ_add_real']; exact germ_eq_of_ev' k (Eventually.of_forall fun _ => Nat.cast_add _ _)
    rw [this]; exact D.mod_add hg hh
  exact mod_hnat_of_ev_le (Eventually.of_forall fun _ => Finset.card_union_le ..) hsum

theorem gLight_guard_mono {D : Scale} {g h : GGuard}
    (hh : GLight D h) (hle : g ≤ h) : GLight D g := by
  obtain ⟨k, gv, hv, rfl, rfl⟩ := GermKit.pair_surj g h
  unfold GLight at hh ⊢
  rw [gCard_g] at hh ⊢
  exact mod_hnat_of_ev_le (((gPred₂_g ..).mp hle).mono fun _ hs => Finset.card_le_card hs) hh

theorem gLight_guard_bot (D : Scale) : GLight D (⊥ : GGuard) := by
  unfold GLight
  have hb : (⊥ : GGuard) = GermKit.g Stage.first (fun _ => (∅ : font.Guard)) := gc_eq_g _ _
  rw [hb, gCard_g, hnatToReal_germ]
  have h0 : germ Stage.first (fun _ => ((∅ : font.Guard).card : ℝ)) = germ Stage.first (fun _ => (0 : ℝ)) :=
    germ_eq_of_ev' Stage.first (Eventually.of_forall fun _ => by simp)
  rw [h0, germ_const]; exact D.mod_zero

theorem gLight_guard_only (D : Scale) (c : GClaim) : GLight D ({c} : GGuard) := by
  obtain ⟨k, cv, rfl⟩ := GermKit.g_surj _ c
  unfold GLight
  change D.Mod (hnatToReal (gCard (GermKit.G.map ({·}) (GermKit.g k cv))))
  rw [GermKit.G.map_g, gCard_g, hnatToReal_germ]
  have h1 : germ k (fun s => (({cv s} : font.Guard).card : ℝ)) = germ k (fun _ => (1 : ℝ)) :=
    germ_eq_of_ev' k (Eventually.of_forall fun _ => by simp)
  rw [h1, germ_const]; exact D.mod_one

private theorem gGood_of_see_eq {D : Scale} {A B : Obj.{0}}
    {r1 : GSensor A} {d1 : Hy ℝ} {x1 : GExpr A}
    {r2 : GSensor B} {d2 : Hy ℝ} {x2 : GExpr B}
    (heq : see r1 d1 x1 = see r2 d2 x2)
    (hr2 : ∀ {I : Obj.{0}}, GSensor I → Prop)
    (h1 : hr2 r2) (hd2 : D.Mod d2) (hx2 : GGood D x2) :
    hr2 r1 ∧ D.Mod d1 ∧ GGood D x1 := by
  have hAB : A = B := by
    obtain ⟨j1, α1, ns1, hh1, d1', x1', hA1, _, _, _, _, he1⟩ := see_rep r1 d1 x1
    obtain ⟨j2, α2, ns2, hh2, d2', x2', hA2, _, _, _, _, he2⟩ := see_rep r2 d2 x2
    apply Obj.token_injective
    rw [hA1, hA2]
    have hmap := congrArg (GermKit.G.map Alphabet.Claim.target) (he1.symm.trans (heq.trans he2))
    rw [GermKit.G.map_g, GermKit.G.map_g] at hmap
    exact hmap
  subst hAB
  obtain ⟨hr, hd, hx⟩ := see_injective heq
  subst hr; subst hd; subst hx
  exact ⟨h1, hd2, hx2⟩

/-! ## 2. `budget p : GBudget D` and `budget_hSplice` -/

/-- The `PlateBuild` budget over `std font` (`PlateBuild.budget`). -/
def budget {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
    (p : PlateV h X) : GBudget D where
  sense := Valid p
  Good := GGood D
  good_zero := gGood_zero D
  good_add := gGood_add D
  good_neg := gGood_neg D
  good_cut := gGood_cut D
  good_post := fun f _ md hx => gGood_post D f md hx
  good_peek := gGood_peek D
  Ok := fun g => GLight D g ∧ ∀ c : GClaim, c ∈ g → GSafe p c
  ok_light := fun h => h.1
  ok_bot := ⟨gLight_guard_bot D, fun c hc => by
    obtain ⟨k, cv, rfl⟩ := GermKit.g_surj _ c
    change GPred₂ (fun gg cc => cc ∈ gg) (GermKit.gc font.Guard ∅) _ at hc
    rw [gc_eq_g (∅ : font.Guard) k, gPred₂_g] at hc
    obtain ⟨_, ht⟩ := hc.exists; exact (Finset.notMem_empty _ ht).elim⟩
  ok_sup := fun {g1 g2} hg hh => ⟨gLight_guard_sup hg.1 hh.1, fun c hc => by
    obtain ⟨k, cv, gv, hv, hcv, hgv, hhv⟩ := triple_surj c g1 g2
    rw [← hcv, ← hgv, ← hhv] at hc
    change GPred₂ (fun (gg : font.Guard) (cc : font.Claim) => cc ∈ gg) (GermKit.G.map₂ (· ∪ ·) _ _) _ at hc
    rw [GermKit.G.map₂_g, gPred₂_g] at hc
    have hmem_or : ∀ᶠ s in base k, cv s ∈ gv s ∨ cv s ∈ hv s :=
      hc.mono fun _ ht => Finset.mem_union.mp ht
    rcases (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp hmem_or with h1 | h2
    · exact hg.2 c (by
        rw [← hcv, ← hgv]
        change GPred₂ (fun (gg : font.Guard) (cc : font.Claim) => cc ∈ gg) _ _
        exact (gPred₂_g ..).mpr h1)
    · exact hh.2 c (by
        rw [← hcv, ← hhv]
        change GPred₂ (fun (gg : font.Guard) (cc : font.Claim) => cc ∈ gg) _ _
        exact (gPred₂_g ..).mpr h2)⟩
  ok_down := fun {g1 g2} hh hle => ⟨gLight_guard_mono hh.1 hle, fun c hc => by
    obtain ⟨k, cv, gv, hv, hcv, hgv, hhv⟩ := triple_surj c g1 g2
    rw [← hcv, ← hhv] at hc
    rw [← hhv, ← hgv] at hle
    exact hh.2 c (by
      rw [← hcv, ← hgv]
      change GPred₂ (fun (gg : font.Guard) (cc : font.Claim) => cc ∈ gg) _ _
      exact (gPred₂_g ..).mpr ((((gPred₂_g ..).mp hc).and ((gPred₂_g ..).mp hle)).mono fun _ ⟨a, b⟩ => b a))⟩
  ok_see := by
    intro A r d x
    constructor
    · intro hg
      have hmem : see r d x ∈ ({see r d x} : GGuard) := only_le_iff.mp le_rfl
      obtain ⟨A', r', d', x', heq, hr', hd', hx'⟩ := hg.2 _ hmem
      exact gGood_of_see_eq heq.symm (fun r'' => Valid p r'') hr' hd' hx'
    · rintro ⟨hr, hd, hx⟩
      refine ⟨gLight_guard_only D _, fun c hc => ?_⟩
      obtain ⟨k, cv, sv, hcv, hsv⟩ := GermKit.pair_surj c (see r d x)
      rw [← hcv, ← hsv] at hc
      change GPred₂ (fun gg cc => cc ∈ gg) (GermKit.G.map ({·}) _) _ at hc
      rw [GermKit.G.map_g, gPred₂_g] at hc
      have : c = see r d x := by
        rw [← hcv, ← hsv]
        exact GermKit.geq.mpr (hc.mono fun _ ht => Finset.mem_singleton.mp ht)
      rw [this]; exact ⟨A, r, d, x, rfl, hr, hd, hx⟩
  ok_load := by
    intro g u hg hstab
    refine ⟨?_, ?_⟩
    · obtain ⟨k, uv, gv, rfl, rfl⟩ := GermKit.pair_surj u g
      unfold GLight at hg ⊢
      unfold opLoad
      rw [GermKit.G.map₂_g, gCard_g]
      have hg1 : D.Mod (hnatToReal (germ k fun s => (gv s).card)) := by
        have := hg.1; unfold GLight at this; rwa [gCard_g] at this
      exact mod_hnat_of_ev_le (Eventually.of_forall fun _ => Finset.card_image_le) hg1
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := mem_load.mp hc
      obtain ⟨A, r, d, x, rfl, hr, hd, hx⟩ := hg.2 b hb
      exact ⟨A, r, d, opAct u x, (opRun_see u r d x).symm, hr, hd, hstab hx⟩
  ok_shift := by
    intro g d hg md
    refine ⟨?_, ?_⟩
    · obtain ⟨k, gv, rfl⟩ := GermKit.g_surj _ g
      obtain ⟨k2, dv, hd⟩ := hy_to_g d
      let m := k.joint k2
      let r1 := Reidx.grow (Stage.le_joint_left k k2); let r2 := Reidx.grow (Stage.le_joint_right k k2)
      have hgm : GermKit.g k gv = GermKit.g m (fun s => gv (r1 s)) := (GermKit.g_reidx r1 gv).symm
      have hdm : germEquiv ℝ d = GermKit.g m (fun s => dv (r2 s)) := hd.trans (GermKit.g_reidx r2 dv).symm
      unfold GLight at hg ⊢
      unfold guardShift
      rw [hgm, hdm, GermKit.G.map₂_g, gCard_g]
      have hg1 : D.Mod (hnatToReal (germ m fun s => (gv (r1 s)).card)) := by
        have := hg.1; unfold GLight at this; rwa [hgm, gCard_g] at this
      exact mod_hnat_of_ev_le (Eventually.of_forall fun _ => Finset.card_image_le) hg1
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := mem_shift.mp hc
      obtain ⟨A, r, d', x, rfl, hr, hd', hx⟩ := hg.2 b hb
      exact ⟨A, r, d' + d, x, (shift_see d r d' x).symm, hr, D.mod_add hd' md, hx⟩
  ok_mem_see := fun hg hc => hg.2 _ hc

/-- `budget p` satisfies `hSplice` via `gFinLight_biUnion`! -/
theorem budget_hSplice {D G : Scale} {kx : Sig G} {C : HXSysFixed G kx} {h : D ≤ G} {X : HObjFixed C}
    (p : PlateV h X) {D' : GBoard}
    (hlight : gFinLight D D')
    (hok : ∀ j : GOwner, j ∈ D' → (budget p).Ok (ownerJob j)) :
    (budget p).Ok (boardJobs D') := by
  let rawJob : font.Owner → font.Guard := fun jv =>
    let m := Function.invFun font.messageCode jv.handle
    let base := m.job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩)
    Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time) base)
  refine ⟨?_, ?_⟩
  · rw [gLight_iff_gFinLight]
    have hbj : boardJobs D' = GermKit.G.map (fun Dv : font.Board => Dv.biUnion rawJob) D' := rfl
    rw [hbj]
    exact gFinLight_biUnion D' rawJob hlight (fun j hj => by
      have h1 := gLight_iff_gFinLight.mp (hok j hj).1
      exact h1)
  · intro c hc
    obtain ⟨k, cv, Dv, hcv, hDv⟩ := GermKit.pair_surj c D'
    rw [← hcv, ← hDv] at hc
    have hbj : boardJobs (GermKit.g k Dv) = GermKit.g k (fun s => (Dv s).biUnion rawJob) := by
      unfold boardJobs; rw [GermKit.G.map_g]
    rw [hbj] at hc
    have hex : ∀ᶠ s in base k, ∃ jv ∈ Dv s, cv s ∈ rawJob jv :=
      ((gPred₂_g ..).mp hc).mono fun _ hs => Finset.mem_biUnion.mp hs
    let jv : Sample → font.Owner := fun s =>
      if hs : ∃ jv ∈ Dv s, cv s ∈ rawJob jv then hs.choose else default
    have hj_mem : GermKit.g k jv ∈ D' := by
      rw [← hDv]
      exact (gPred₂_g ..).mpr (hex.mono fun _ hs => by dsimp only [jv]; rw [dite_eq_left hs]; exact hs.choose_spec.1)
    have hc_mem : c ∈ ownerJob (GermKit.g k jv) := by
      rw [← hcv]
      have hoj : ownerJob (GermKit.g k jv) = GermKit.g k (fun s => rawJob (jv s)) := by
        unfold ownerJob; rw [GermKit.G.map_g]
      rw [hoj]
      exact (gPred₂_g ..).mpr (hex.mono fun _ hs => by dsimp only [jv]; rw [dite_eq_left hs]; exact hs.choose_spec.2)
    exact (hok _ hj_mem).2 _ hc_mem

end Conjectures.Bsd.OraclePlateProof.PlateBuild

end P01cPlateBuildBudgetAndPipes
-- ===== end Conjectures.Bsd.OraclePlateProof.P01cPlateBuildBudgetAndPipes =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.P01c2PlateBuildPipes =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `mv`, `rawWireMap`, `sendMat`, all `sendMat_*` laws, `sendMat_faithful`,
and `pipes p : GLayout D (budget p)` (`PlateBuild/Ink.lean`).

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/PlateBuild/Ink.lean
-/

noncomputable section P01c2PlateBuildPipes

namespace Conjectures.Bsd.OraclePlateProof.PlateBuild

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open Conjectures.Bsd.OraclePlateProof.Bridge
open Conjectures.Bsd.OraclePlateProof.HX
open Conjectures.Bsd.OraclePlateProof.HXFixed
open Conjectures.Bsd.OraclePlateProof.HX.Little
open Conjectures.Bsd.OraclePlateProof.StdEngine
open Conjectures.Bsd.OraclePlateProof.StdEngine.GMarket
open Conjectures.Bsd.OraclePlateProof.Engine
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

/-! ## 1. `mv`, `rawWireMap`, and `larr_rep` -/

/-- Matrix-vector multiplication on integer vectors (`PlateBuild.mv`). -/
def mv {I J : Type} (M : I → J → ℤ) : (J → ℤ) →+ (I → ℤ) :=
  if h : Finite J then
    letI := Fintype.ofFinite J
    { toFun := fun v i => ∑ j, M i j * v j
      map_zero' := funext fun _ => by simp
      map_add' := fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib] }
  else 0

theorem mv_apply {I J : Type} [Finite J] (M : I → J → ℤ) (v : J → ℤ) (i : I) :
    mv M v i = ∑ j ∈ (Fintype.ofFinite J).elems, M i j * v j := by
  rw [mv, dite_eq_left (inferInstance : Finite J)]; rfl

def rawWireMap {I J : Type} (M : I → J → ℤ) : font.WireMap J I := fun _ => mv M

private theorem raw_expr_map_apply {I J : Type} (M : I → J → ℤ) (e : font.Expr J) (k : font.Key) :
    Alphabet.Expr.map (rawWireMap M) e k = mv M (e k) := rfl

private theorem arr_int_tok {A B : Obj.{0}} {k : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g k α) (hB : B.token = GermKit.g k β) :
    (Arr B (Arr A (fixed ℤ))).token = GermKit.g k (fun s => β s → α s → ℤ) := by
  rw [Arr, obj₂, Obj.token_ofToken, hB, Arr, obj₂, Obj.token_ofToken, hA, fixed_token ℤ k]
  rfl

theorem larr_rep_eq {D : Scale} {A B : Wire D} (f : LArr A B) :
    ∃ (k : Stage) (α β : Sample → Type) (Mv : ∀ s, β s → α s → ℤ),
      A.ix.token = GermKit.g k α ∧
      B.ix.token = GermKit.g k β ∧
      (∀ s, Finite (α s) ∧ Finite (β s)) ∧
      (∀ {r : Reidx k} {iv : ∀ s, α (r s)} {jv : ∀ s, β (r s)}
        (i : A.ix) (j : B.ix),
        payload i = GermKit.pay r.stage iv →
        payload j = GermKit.pay r.stage jv →
        (f j i).1 = germ r.stage (fun s => Mv (r s) (jv s) (iv s))) := by
  obtain ⟨k0, α0, β0, hA0, hB0⟩ := obj_pair_tok A.ix B.ix
  have hAB := arr_int_tok hA0 hB0
  let pf := GermKit.exists_pay ((tok_payload f.internal.choose).trans hAB)
  let rf := pf.choose; let Mv0 := pf.choose_spec.choose
  have hf_pay : payload f.internal.choose = GermKit.pay rf.stage Mv0 :=
    pf.choose_spec.choose_spec.symm
  have hA1 : A.ix.token = GermKit.g rf.stage (fun s => α0 (rf s)) :=
    hA0.trans (GermKit.g_reidx rf α0).symm
  have hB1 : B.ix.token = GermKit.g rf.stage (fun s => β0 (rf s)) :=
    hB0.trans (GermKit.g_reidx rf β0).symm
  have hfinA : ∀ᶠ s in base rf.stage, Finite (α0 (rf s)) := by
    have h := A.small.finite
    change (GermKit.G.map Finite A.ix.token).1 = (GermKit.gc Prop True).1 at h
    rw [hA1, GermKit.G.map_g] at h
    have he := GermKit.geq.mp (show GermKit.g rf.stage (fun s => Finite (α0 (rf s))) =
      GermKit.g rf.stage (fun _ => True) from
      (Subtype.ext h).trans (by rw [show GermKit.gc Prop True = GermKit.g rf.stage (fun _ => True) from
        (GermKit.g_reidx (Reidx.grow (show Stage.first ≤ rf.stage from
          ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
            Eventually.of_forall fun w => by
              change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim rf.stage.horizon w.head)) 0 =
                Sample.mk (Plane.trim Plane.Stage.first w.head) 0
              rw [Plane.trim_trim (Nat.zero_le _)]⟩)) _).symm]))
    exact he.mono fun _ hk => Eq.mp hk.symm trivial
  have hfinB : ∀ᶠ s in base rf.stage, Finite (β0 (rf s)) := by
    have h := B.small.finite
    change (GermKit.G.map Finite B.ix.token).1 = (GermKit.gc Prop True).1 at h
    rw [hB1, GermKit.G.map_g] at h
    have he := GermKit.geq.mp (show GermKit.g rf.stage (fun s => Finite (β0 (rf s))) =
      GermKit.g rf.stage (fun _ => True) from
      (Subtype.ext h).trans (by rw [show GermKit.gc Prop True = GermKit.g rf.stage (fun _ => True) from
        (GermKit.g_reidx (Reidx.grow (show Stage.first ≤ rf.stage from
          ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
            Eventually.of_forall fun w => by
              change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim rf.stage.horizon w.head)) 0 =
                Sample.mk (Plane.trim Plane.Stage.first w.head) 0
              rw [Plane.trim_trim (Nat.zero_le _)]⟩)) _).symm]))
    exact he.mono fun _ hk => Eq.mp hk.symm trivial
  obtain ⟨r', _, hr'⟩ := reindex_of_eventually (hfinA.and hfinB)
  have hAr : A.ix.token = GermKit.g r'.stage (fun s => α0 (rf (r' s))) :=
    hA1.trans (GermKit.g_reidx r' (fun s => α0 (rf s))).symm
  have hBr : B.ix.token = GermKit.g r'.stage (fun s => β0 (rf (r' s))) :=
    hB1.trans (GermKit.g_reidx r' (fun s => β0 (rf s))).symm
  refine ⟨r'.stage, fun s => α0 (rf (r' s)), fun s => β0 (rf (r' s)),
    fun s => Mv0 (r' s), hAr, hBr, hr', ?_⟩
  intro r iv jv i j hi hj
  have hAf : (Arr A.ix (fixed ℤ)).token = GermKit.g rf.stage (fun s => α0 (rf s) → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA1, fixed_token ℤ rf.stage]; rfl
  have hfj : payload (ieval f.internal.choose j) =
      GermKit.pay r.stage (fun s => Mv0 (r' (r s)) (jv s)) :=
    ieval_spec f.internal.choose j hB1 hAf
      (rf := ⟨rf.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
      hf_pay (rx := r'.comp r) hj
  have hfji := ieval_spec (ieval f.internal.choose j) i hAr (fixed_token ℤ r'.stage)
    (rf := r) hfj (rx := ⟨r.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hi
  exact (f.internal.choose_spec j i).trans (germ_eq_of_pay_fixed hfji)

theorem ev_eq_of_larr_rep {D : Scale} {A B : Wire D} {f : LArr A B}
    {k : Stage} {α β : Sample → Type}
    {M1 M2 : ∀ s, β s → α s → ℤ}
    (hA : A.ix.token = GermKit.g k α) (hB : B.ix.token = GermKit.g k β)
    (h1 : ∀ {r : Reidx k} {iv : ∀ s, α (r s)} {jv : ∀ s, β (r s)} (i : A.ix) (j : B.ix),
      payload i = GermKit.pay r.stage iv → payload j = GermKit.pay r.stage jv →
      (f j i).1 = germ r.stage (fun s => M1 (r s) (jv s) (iv s)))
    (h2 : ∀ {r : Reidx k} {iv : ∀ s, α (r s)} {jv : ∀ s, β (r s)} (i : A.ix) (j : B.ix),
      payload i = GermKit.pay r.stage iv → payload j = GermKit.pay r.stage jv →
      (f j i).1 = germ r.stage (fun s => M2 (r s) (jv s) (iv s))) :
    ∀ᶠ s in base k, M1 s = M2 s := by
  by_contra hn
  have hex : ∀ᶠ s in base k, ∃ (j : β s) (i : α s), M1 s j i ≠ M2 s j i := by
    have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
      (Eventually.of_forall fun s => Classical.em (M1 s = M2 s))
    refine (hor.resolve_left hn).mono fun s hs => ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
    exact ⟨j, i, hi⟩
  obtain ⟨r, _, hr⟩ := reindex_of_eventually hex
  let jv : ∀ s, β (r s) := fun s => (hr s).choose
  let iv : ∀ s, α (r s) := fun s => (hr s).choose_spec.choose
  have hne : ∀ s, M1 (r s) (jv s) (iv s) ≠ M2 (r s) (jv s) (iv s) :=
    fun s => (hr s).choose_spec.choose_spec
  let i : A.ix := fromPayload A.ix (GermKit.pay r.stage iv)
    ((GermKit.tok_pay r.stage iv).trans ((GermKit.g_reidx r α).trans hA.symm))
  let j : B.ix := fromPayload B.ix (GermKit.pay r.stage jv)
    ((GermKit.tok_pay r.stage jv).trans ((GermKit.g_reidx r β).trans hB.symm))
  have he : germ r.stage (fun s => M1 (r s) (jv s) (iv s)) =
      germ r.stage (fun s => M2 (r s) (jv s) (iv s)) :=
    (h1 i j (payload_fromPayload _ _) (payload_fromPayload _ _)).symm.trans
      (h2 i j (payload_fromPayload _ _) (payload_fromPayload _ _))
  have he' : GermKit.g r.stage (fun s => M1 (r s) (jv s) (iv s)) =
      GermKit.g r.stage (fun s => M2 (r s) (jv s) (iv s)) := by
    have := congrArg (germEquiv ℤ) he
    rwa [show germEquiv ℤ (germ r.stage _) = GermKit.g r.stage _ from (germEquiv ℤ).apply_symm_apply _,
         show germEquiv ℤ (germ r.stage _) = GermKit.g r.stage _ from (germEquiv ℤ).apply_symm_apply _] at this
  obtain ⟨s, hs⟩ := (GermKit.geq.mp he').exists
  exact hne s hs

/-- Action of a `Little.LArr A B` on `GExpr A.ix` (`PlateBuild.pipes.send`). -/
def sendMat {D : Scale} {A B : Wire D} (f : LArr A B) (x : GExpr A.ix) : GExpr B.ix :=
  let pf := larr_rep_eq f
  let k1 := pf.choose
  let α1 := pf.choose_spec.choose
  let β1 := pf.choose_spec.choose_spec.choose
  let Mv := pf.choose_spec.choose_spec.choose_spec.choose
  let hB1 := pf.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let px := GExpr.exists_rep x
  let k2 := px.choose
  let α2 := px.choose_spec.choose
  let xv2 := px.choose_spec.choose_spec.choose
  let r1 := Reidx.grow (Stage.le_joint_left k1 k2)
  let r2 := Reidx.grow (Stage.le_joint_right k1 k2)
  let xv : ∀ s, font.Expr (α1 (r1 s)) := fun s =>
    if he : α2 (r2 s) = α1 (r1 s) then cast (congrArg font.Expr he) (xv2 (r2 s)) else 0
  GExpr.mkOf (hB1.trans (GermKit.g_reidx r1 β1).symm)
    (fun s => Alphabet.Expr.map (rawWireMap (Mv (r1 s))) (xv s))

end Conjectures.Bsd.OraclePlateProof.PlateBuild

end P01c2PlateBuildPipes
-- ===== end Conjectures.Bsd.OraclePlateProof.P01c2PlateBuildPipes =====
