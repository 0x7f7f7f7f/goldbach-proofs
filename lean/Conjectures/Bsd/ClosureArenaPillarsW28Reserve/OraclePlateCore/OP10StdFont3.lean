import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP09StdFont2

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP10StdFont3

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.F06StdFontEngine`
- `Conjectures.Bsd.OraclePlateProof.F06bEngineValid`
- `Conjectures.Bsd.OraclePlateProof.F06b2EngineLive`
- `Conjectures.Bsd.OraclePlateProof.F06b3EngineHit`
- `Conjectures.Bsd.OraclePlateProof.F06b4MintAndHit`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.F06StdFontEngine =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Clean verbatim `GMarket.{Certified,Valid,Live,Ready,Plays,Silent,Hit}`,
`GBoard` (`jobs`, `Closed`, `nextLevel`, `outside`, `fresh`), `seed`/`sample`/`mint`,
`GLayout`, and `GMotor` over `std font` (`F01..F05`).
Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Decode,Board,Validity,Persist,Home,Live,Generic,Hit,Market}.lean
-/

noncomputable section F06StdFontEngine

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
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

/-! ## 1. `GBoard` / `GOwner` / `GMessage` Helpers (`Decode`, `Board`, `Generic`) -/

def ownerParents (j : GOwner) : GBoard :=
  GermKit.G.map (fun jv : font.Owner =>
    (Function.invFun font.messageCode jv.handle).parents.image
      (fun o : font.Owner => ⟨o.time + jv.time, o.level, o.nonce, o.handle⟩)) j

def ownerJob (j : GOwner) : GGuard :=
  GermKit.G.map (fun jv : font.Owner =>
    let m := Function.invFun font.messageCode jv.handle
    let base := m.job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩)
    Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time) base)) j

def ownerLocalJob (j : GOwner) : GGuard :=
  opLoad (opCut (ownerArea j)) (ownerJob j)

def ownerCluster (j : GOwner) : GBoard :=
  GermKit.G.map₂ (· ∪ ·) (ownerParents j) (GermKit.G.map ({·}) j)

def boardJobs (D : GBoard) : GGuard :=
  GermKit.G.map (fun Dv : font.Board =>
    Dv.biUnion fun jv : font.Owner =>
      let m := Function.invFun font.messageCode jv.handle
      let base := m.job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩)
      Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time) base)) D

def boardClosed (D : GBoard) : Prop :=
  ∀ j : GOwner, j ∈ D → GPred₂ (· ⊆ ·) (ownerParents j) D

def boardNextLevel (D : GBoard) : Hy ℕ :=
  let p := GermKit.g_surj _ D
  (germEquiv ℕ).symm (GermKit.g p.choose fun k =>
    ((p.choose_spec.choose k).sup Alphabet.Owner.level) + 1)

def boardSup (D E : GBoard) : GBoard := GermKit.G.map₂ (· ∪ ·) D E

def boardBot : GBoard := GermKit.gc font.Board ∅

theorem board_mem_sup {j : GOwner} {D E : GBoard} :
    j ∈ boardSup D E ↔ j ∈ D ∨ j ∈ E := by
  obtain ⟨k, jv, Dv, Ev, rfl, rfl, rfl⟩ := triple_surj j D E
  change GPred₂ (fun d o => o ∈ d) (GermKit.g k fun t => Dv t ∪ Ev t) (GermKit.g k jv) ↔ _
  rw [gPred₂_g]
  change (∀ᶠ t in base k, jv t ∈ Dv t ∪ Ev t) ↔
    GPred₂ (fun d o => o ∈ d) (GermKit.g k Dv) (GermKit.g k jv) ∨
    GPred₂ (fun d o => o ∈ d) (GermKit.g k Ev) (GermKit.g k jv)
  rw [gPred₂_g, gPred₂_g]
  simp_rw [Finset.mem_union]
  exact Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))

theorem board_notMem_bot {j : GOwner} : j ∉ boardBot := by
  obtain ⟨k, jv, rfl⟩ := GermKit.g_surj _ j
  change ¬ GPred₂ (fun d o => o ∈ d) (GermKit.gc font.Board ∅) (GermKit.g k jv)
  rw [gc_eq_g (∅ : font.Board) k, gPred₂_g]
  intro h; obtain ⟨_, ht⟩ := h.exists; exact Finset.notMem_empty _ ht

theorem board_jobs_bot : boardJobs boardBot = ⊥ := by
  unfold boardJobs boardBot
  change GermKit.G.map _ (GermKit.gc font.Board ∅) = GermKit.gc font.Guard ∅
  rw [gc_eq_g (∅ : font.Board) Stage.first, gc_eq_g (∅ : font.Guard) Stage.first, GermKit.G.map_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => Finset.biUnion_empty)

theorem board_jobs_only (j : GOwner) : boardJobs {j} = ownerJob j := by
  obtain ⟨k, jv, rfl⟩ := GermKit.g_surj _ j
  unfold boardJobs ownerJob
  change GermKit.G.map _ (GermKit.G.map ({·}) (GermKit.g k jv)) = _
  rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => Finset.singleton_biUnion ..)

theorem board_jobs_sup (D E : GBoard) :
    boardJobs (boardSup D E) = boardJobs D ⊔ boardJobs E := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold boardJobs boardSup
  change GermKit.G.map _ (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _) =
    GermKit.G.map₂ (fun a b : font.Guard => a ∪ b) (GermKit.G.map _ _) (GermKit.G.map _ _)
  rw [GermKit.G.map₂_g, GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => Finset.union_biUnion)

theorem board_jobs_mono {D E : GBoard} (l : GPred₂ (· ⊆ ·) D E) :
    boardJobs D ≤ boardJobs E := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold boardJobs; rw [GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp l).mono fun _ h => Finset.biUnion_subset_biUnion_of_subset_left _ h)

theorem board_closed_bot : boardClosed boardBot := fun _ h => (board_notMem_bot h).elim

theorem board_closed_sup {D E : GBoard} (hD : boardClosed D) (hE : boardClosed E) :
    boardClosed (boardSup D E) := by
  intro j hj
  rcases board_mem_sup.mp hj with h1 | h2
  · have := hD j h1
    obtain ⟨k, pv, Dv, Ev, hp, hDm, hEm⟩ := triple_surj (ownerParents j) D E
    rw [← hp, ← hDm] at this
    rw [← hp, ← hDm, ← hEm]
    change GPred₂ (· ⊆ ·) _ (GermKit.g k fun t => Dv t ∪ Ev t)
    exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp this).mono fun _ h => h.trans Finset.subset_union_left)
  · have := hE j h2
    obtain ⟨k, pv, Dv, Ev, hp, hDm, hEm⟩ := triple_surj (ownerParents j) D E
    rw [← hp, ← hEm] at this
    rw [← hp, ← hDm, ← hEm]
    change GPred₂ (· ⊆ ·) _ (GermKit.g k fun t => Dv t ∪ Ev t)
    exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp this).mono fun _ h => h.trans Finset.subset_union_right)

theorem board_outside (D : GBoard) : ∃ j : GOwner, j ∉ D := by
  obtain ⟨k, Dv, rfl⟩ := GermKit.g_surj _ D
  let jv : Sample → font.Owner := fun t => ⟨0, ((Dv t).sup Alphabet.Owner.level) + 1, 0, Sum.inl 0⟩
  refine ⟨GermKit.g k jv, ?_⟩
  change ¬ GPred₂ (fun d o => o ∈ d) (GermKit.g k Dv) (GermKit.g k jv)
  rw [gPred₂_g]
  intro h
  obtain ⟨t, ht⟩ := h.exists
  have hle : ((Dv t).sup Alphabet.Owner.level) + 1 ≤ (Dv t).sup Alphabet.Owner.level :=
    Finset.le_sup (f := Alphabet.Owner.level) ht
  omega

theorem board_area_miss {D : GBoard} {j : GOwner} (hn : j ∉ D) :
    boardArea D ⊆ (ownerArea j)ᶜ := by
  obtain ⟨k, Dv, jv, rfl, rfl⟩ := GermKit.pair_surj D j
  have hne : ∀ᶠ t in base k, jv t ∉ Dv t := by
    by_contra h
    have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
      (Eventually.of_forall fun t => Classical.em (jv t ∈ Dv t))
    exact hn ((gPred₂_g ..).mpr (hor.resolve_right h))
  unfold boardArea ownerArea
  change GPred₂ (fun U' V' : Set font.Store => U' ⊆ V')
    (GermKit.G.map (fun Dv' : font.Board => {x : font.Store | x.owner ∈ Dv'}) (GermKit.g k Dv))
    (GermKit.G.map (fun U' : Set font.Store => U'ᶜ)
      (GermKit.G.map (fun jv' : font.Owner => {x : font.Store | x.owner = jv'}) (GermKit.g k jv)))
  rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr (hne.mono fun t ht x hx he => ht (he ▸ hx))

theorem board_miss_socket {D : GBoard} {j : GOwner} (hn : j ∉ D) :
    boardArea D ⊆ (sockRange (ownerSocket j))ᶜ :=
  region_subset_trans (board_area_miss hn) (by
    obtain ⟨k, jv, rfl⟩ := GermKit.g_surj _ j
    unfold ownerArea sockRange ownerSocket
    change GPred₂ (fun U' V' : Set font.Store => U' ⊆ V')
      (GermKit.G.map (fun U' : Set font.Store => U'ᶜ)
        (GermKit.G.map (fun jv' : font.Owner => {x : font.Store | x.owner = jv'}) (GermKit.g k jv)))
      (GermKit.G.map (fun U' : Set font.Store => U'ᶜ)
        (GermKit.G.map (fun fv' : font.Socket => Set.range fv')
          (GermKit.G.map Alphabet.Owner.socket (GermKit.g k jv))))
    rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g]
    exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ x hx ⟨y, hy⟩ => hx (by rw [← hy]; rfl)))

theorem board_fresh (D : GBoard) : ∃ i : GSocket, boardArea D ⊆ (sockRange i)ᶜ :=
  let ⟨j, hn⟩ := board_outside D; ⟨ownerSocket j, board_miss_socket hn⟩

/-! ## 2. `GMarket.{Certified,Valid,Live,Ready,Plays,Silent,Hit}` -/

namespace GMarket

variable {G : Scale} {B : GBudget G} {M : GMarket B} {o : Obs G}

/-- Local owner requirements (`Market.Certified`). -/
structure Certified (M : GMarket B) (o : Obs G) (j : GOwner) : Prop where
  closed : boardClosed (ownerParents j)
  lower : ∀ i : GOwner, i ∈ ownerParents j → ownerLevel i < ownerLevel j
  ok : B.Ok (ownerJob j)
  place : (ownerJob j).On (boardArea (ownerCluster j))
  fee : o.Vanish (M.delta (boardJobs (ownerParents j)) (ownerJob j) - M.cost (ownerLocalJob j))

/-- Valid board (`Market.Valid`). -/
structure Valid (M : GMarket B) (o : Obs G) (D : GBoard) : Prop where
  light : GLight o.q D
  closed : boardClosed D
  cert : ∀ {j : GOwner}, j ∈ D → M.Certified o j

/-- Live expression (`Market.Live`). -/
structure Live (M : GMarket B) (o : Obs G) {A : Obj.{0}} (x : GExpr A) : Prop where
  good : B.Good x
  cover : ∃ D : GBoard, M.Valid o D ∧ x.On (boardArea D)

/-- Ready socket (`Market.Ready`). -/
def Ready (M : GMarket B) (o : Obs G) (f : GSocket) : Prop :=
  ∃ D : GBoard, M.Valid o D ∧ sockRange f ⊆ boardArea D

/-- Live action (`Market.Plays`). -/
def Plays (M : GMarket B) (o : Obs G) (u : GOp) : Prop :=
  ∃ D : GBoard, M.Valid o D ∧ M.Action (boardArea D) u

/-- Silence over some valid board (`Market.Silent`). -/
def Silent (M : GMarket B) (o : Obs G) (g : GGuard) : Prop :=
  ∃ D : GBoard, M.Valid o D ∧ M.Knows o (boardJobs D) g

/-- Witnessed membership in card `F` (`Market.Hit`). -/
def Hit (M : GMarket B) (o : Obs G) {A : Obj.{0}} (r : GSensor A) (F : GCard B A)
    (x : GExpr A) : Prop :=
  ∃ u : GOp, M.Plays o u ∧ M.Silent o (opLoad u F.g) ∧ M.Silent o {see r 0 (opAct u F.x - x)}

/-! ## 3. `GLayout` & `GMotor` Interface (`Engine/Market.lean`) -/

/-- Wire layout interface over `std font` (`Engine.Layout`) specialized to `Little.Wire D`. -/
structure GLayout (D : Scale) (B : GBudget D) where
  eye : ∀ (A : Little.Wire D), GSensor A.ix
  sense_eye : ∀ (A : Little.Wire D), B.sense (eye A)
  send : ∀ {A B' : Little.Wire D}, Little.LArr A B' → GExpr A.ix → GExpr B'.ix
  safe_send : ∀ {A B' : Little.Wire D} (f : Little.LArr A B') {x : GExpr A.ix},
    B.Good x → B.Good (send f x)
  send_zero : ∀ {A B' : Little.Wire D} (f : Little.LArr A B'), send f 0 = 0
  send_add : ∀ {A B' : Little.Wire D} (f : Little.LArr A B') (x y : GExpr A.ix),
    send f (x + y) = send f x + send f y
  send_sub : ∀ {A B' : Little.Wire D} (f : Little.LArr A B') (x y : GExpr A.ix),
    send f (x - y) = send f x - send f y
  send_id : ∀ {A : Little.Wire D} (x : GExpr A.ix), send (Little.lid A) x = x
  send_comp : ∀ {A B' C : Little.Wire D} (g : Little.LArr B' C) (f : Little.LArr A B') (x : GExpr A.ix),
    send (g.comp f) x = send g (send f x)
  send_plus : ∀ {A B' : Little.Wire D} (f g : Little.LArr A B') (x : GExpr A.ix),
    send (f + g) x = send f x + send g x
  send_on : ∀ {A B' : Little.Wire D} (f : Little.LArr A B') {x : GExpr A.ix} {U : GRegion},
    x.On U → (send f x).On U
  post_send : ∀ {A B' : Little.Wire D} (f : Little.LArr A B') (i : GSocket) (d : Hy ℝ) (x : GExpr A.ix),
    opAct (opPost i d) (send f x) = send f (opAct (opPost i d) x)

/-- Motor over `std font` (`Engine.Motor`). -/
structure GMotor (D : Scale) (B : GBudget D) extends GMarket B, GLayout D B where
  wire : ∀ {A B' : Little.Wire D} (f : Little.LArr A B') {g : GGuard}, B.Ok g →
    ∀ {x : GExpr A.ix}, see (eye A) 0 x ∈ g →
      cost (g ⊔ {see (eye B') 0 (send f x)}) ≤ cost g

/-- Socket case of the upstream post law (Engine/Signals.lean). -/
theorem GMotor.plug_send {D : Scale} {B : GBudget D} (H : GMotor D B)
    {A C : Little.Wire D} (f : Little.LArr A C) (i : GSocket) (x : GExpr A.ix) :
    opAct (plug i) (H.send f x) = H.send f (opAct (plug i) x) :=
  H.post_send f i 0 x

end GMarket

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F06StdFontEngine
-- ===== end Conjectures.Bsd.OraclePlateProof.F06StdFontEngine =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F06bEngineValid =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-independent `gNatMap`, `gFinLight` (`bot`, `mono`, `sup`, `biUnion`),
`birth`, `seed`/`sample`, `request`, and `GMarket.GCard.mint` over `std font`.

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Decode,Board,Generic,Hit}.lean
-/

noncomputable section F06bEngineValid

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
open scoped Classical

local instance (t : font.Tag) (a : Type) : AddCommGroup (font.Coef t a) :=
  inferInstanceAs (AddCommGroup (a → ℤ))

/-! ## 1. Stage-Independent `gNatMap`, `gFinLight`, and `hnatToReal` Helpers -/

theorem germ_eq_of_ev' {α : Type} (k : Stage) {f g : Sample → α}
    (h : ∀ᶠ t in base k, f t = g t) : germ k f = germ k g := by
  apply (germEquiv α).injective
  rw [show germEquiv α (germ k f) = GermKit.g k f from (germEquiv α).apply_symm_apply _,
      show germEquiv α (germ k g) = GermKit.g k g from (germEquiv α).apply_symm_apply _]
  exact GermKit.geq.mpr h

theorem germ_le_of_ev' (k : Stage) {f g : Sample → ℝ}
    (h : ∀ᶠ t in base k, f t ≤ g t) : germ k f ≤ germ k g :=
  (hyPred₂_iff (· ≤ ·)).mpr h

theorem germ_add_real' (k : Stage) (f g : Sample → ℝ) :
    germ k f + germ k g = germ k (fun t => f t + g t) :=
  hyMap₂_germ (· + ·) k f g

theorem germ_mul_real' (k : Stage) (f g : Sample → ℝ) :
    germ k f * germ k g = germ k (fun t => f t * g t) :=
  hyMap₂_germ (· * ·) k f g

theorem hnatToReal_germ (k : Stage) (f : Sample → ℕ) :
    hnatToReal (germ k f) = germ k (fun t => (f t : ℝ)) := by
  change hyMap Nat.cast (germ k f) = _
  exact hyMap_germ Nat.cast k f

theorem mod_hnat_of_ev_le {G : Scale} {k : Stage} {f g : Sample → ℕ}
    (hle : ∀ᶠ t in base k, f t ≤ g t)
    (hg : G.Mod (hnatToReal (germ k g))) :
    G.Mod (hnatToReal (germ k f)) := by
  rw [hnatToReal_germ] at hg ⊢
  have h0f : (0 : Hy ℝ) ≤ germ k (fun t => (f t : ℝ)) := by
    rw [show (0 : Hy ℝ) = germ k (fun _ => (0 : ℝ)) from (germ_const k 0).symm]
    exact germ_le_of_ev' k (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hfg : germ k (fun t => (f t : ℝ)) ≤ germ k (fun t => (g t : ℝ)) :=
    germ_le_of_ev' k (hle.mono fun _ h => by exact_mod_cast h)
  exact Scale.mod_of_abs_le (by rw [abs_of_nonneg h0f, abs_of_nonneg (h0f.trans hfg)]; exact hfg) hg

/-- Stage-independent natural-number projection from `GermKit.G α`. -/
def gNatMap {α : Type 1} (f : α → ℕ) (x : GermKit.G α) : Hy ℕ :=
  let p := GermKit.g_surj _ x
  (germEquiv ℕ).symm (GermKit.g p.choose (fun k => f (p.choose_spec.choose k)))

theorem gNatMap_g {α : Type 1} (f : α → ℕ) (j : Stage) (v : Sample → α) :
    gNatMap f (GermKit.g j v) = germ j (fun k => f (v k)) := by
  dsimp only [gNatMap]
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
  rw [← GermKit.g_reidx r0 (fun k => f (v0 k)), ← GermKit.g_reidx r1 (fun k => f (v k))]
  exact GermKit.geq.mpr (he.mono fun _ hk => congrArg f hk)

def gBoardCard (D : GBoard) : Hy ℕ := gNatMap Finset.card D
def gFinCard {α : Type 1} (s : GFinset α) : Hy ℕ := gNatMap Finset.card s
def gFinLight {α : Type 1} (G : Scale) (s : GFinset α) : Prop := G.Mod (hnatToReal (gFinCard s))
def gLevel (j : GOwner) : Hy ℕ := gNatMap Alphabet.Owner.level j
def gNonce (j : GOwner) : Hy ℕ := gNatMap Alphabet.Owner.nonce j
def gNextLevel (D : GBoard) : Hy ℕ :=
  gNatMap (fun Dv : font.Board => (Dv.sup Alphabet.Owner.level) + 1) D

theorem gFinLight_bot {α : Type 1} {G : Scale} : gFinLight G (GermKit.gc (Finset α) ∅) := by
  unfold gFinLight gFinCard
  rw [gc_eq_g (∅ : Finset α) Stage.first, gNatMap_g, hnatToReal_germ]
  have h0 : germ Stage.first (fun _ => ((∅ : Finset α).card : ℝ)) = (0 : Hy ℝ) := by
    rw [show (0 : Hy ℝ) = germ Stage.first (fun _ => (0 : ℝ)) from (germ_const Stage.first 0).symm]
    exact germ_eq_of_ev' Stage.first (Eventually.of_forall fun _ => by simp)
  rw [h0]; exact G.mod_zero

theorem gFinLight_mono {α : Type 1} {G : Scale} {D E : GFinset α}
    (hE : gFinLight G E) (l : GPred₂ (· ⊆ ·) D E) : gFinLight G D := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold gFinLight gFinCard at hE ⊢
  rw [gNatMap_g] at hE ⊢
  exact mod_hnat_of_ev_le (((gPred₂_g ..).mp l).mono fun _ h => Finset.card_le_card h) hE

theorem gFinLight_sup {α : Type 1} {G : Scale} {D E : GFinset α}
    (hD : gFinLight G D) (hE : gFinLight G E) :
    gFinLight G (GermKit.G.map₂ (fun a b : Finset α => a ∪ b) D E) := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold gFinLight gFinCard at hD hE ⊢
  rw [gNatMap_g, hnatToReal_germ] at hD hE
  rw [GermKit.G.map₂_g, gNatMap_g, hnatToReal_germ]
  have h0U : (0 : Hy ℝ) ≤ germ k (fun t => ((Dv t ∪ Ev t).card : ℝ)) := by
    rw [show (0 : Hy ℝ) = germ k (fun _ => (0 : ℝ)) from (germ_const k 0).symm]
    exact germ_le_of_ev' k (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hle : germ k (fun t => ((Dv t ∪ Ev t).card : ℝ)) ≤
      germ k (fun t => ((Dv t).card : ℝ)) + germ k (fun t => ((Ev t).card : ℝ)) := by
    rw [germ_add_real']
    exact germ_le_of_ev' k (Eventually.of_forall fun _ => by
      exact_mod_cast Finset.card_union_le ..)
  exact Scale.mod_of_abs_le
    (by rw [abs_of_nonneg h0U, abs_of_nonneg (h0U.trans hle)]; exact hle)
    (G.mod_add hD hE)

/-- Hyperfinite `biUnion` preserves `gFinLight` (by `Finset.exists_max_image`). -/
theorem gFinLight_biUnion {α β : Type 1} [Inhabited α] {G : Scale} (D : GFinset α) (f : α → Finset β)
    (hD : gFinLight G D)
    (hf : ∀ x : GermKit.G α, GPred₂ (fun d o => o ∈ d) D x → gFinLight G (GermKit.G.map f x)) :
    gFinLight G (GermKit.G.map (fun s : Finset α => s.biUnion f) D) := by
  obtain ⟨k, Dv, rfl⟩ := GermKit.g_surj _ D
  unfold gFinLight gFinCard at hD ⊢
  rw [GermKit.G.map_g, gNatMap_g]
  rw [gNatMap_g, hnatToReal_germ] at hD
  by_cases hne : ∀ᶠ t in base k, (Dv t).Nonempty
  · let mx : Sample → α := fun t =>
      if ht : (Dv t).Nonempty then
        (Finset.exists_max_image (Dv t) (fun a => (f a).card) ht).choose
      else default
    have hmem : GPred₂ (fun d o => o ∈ d) (GermKit.g k Dv) (GermKit.g k mx) :=
      (gPred₂_g ..).mpr (hne.mono fun t ht => by
        dsimp only [mx]; rw [dite_eq_left ht]
        exact (Finset.exists_max_image (Dv t) (fun a => (f a).card) ht).choose_spec.1)
    have hfm := hf (GermKit.g k mx) hmem
    unfold gFinLight gFinCard at hfm
    rw [GermKit.G.map_g, gNatMap_g, hnatToReal_germ] at hfm
    have hmul : G.Mod (hnatToReal (germ k fun t => (Dv t).card * (f (mx t)).card)) := by
      rw [hnatToReal_germ]
      have heq : germ k (fun t => (((Dv t).card * (f (mx t)).card : ℕ) : ℝ)) =
          germ k (fun t => ((Dv t).card : ℝ)) * germ k (fun t => ((f (mx t)).card : ℝ)) := by
        rw [germ_mul_real']
        exact germ_eq_of_ev' k (Eventually.of_forall fun _ => by push_cast; rfl)
      rw [heq]; exact G.mod_mul hD hfm
    refine mod_hnat_of_ev_le (hne.mono fun t ht => ?_) hmul
    have hmax := (Finset.exists_max_image (Dv t) (fun a => (f a).card) ht).choose_spec.2
    calc ((Dv t).biUnion f).card
        ≤ ∑ a ∈ Dv t, (f a).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Dv t, (f (mx t)).card := Finset.sum_le_sum fun a ha => by
          dsimp only [mx]; rw [dite_eq_left ht]; exact hmax a ha
      _ = (Dv t).card * (f (mx t)).card := by rw [Finset.sum_const, smul_eq_mul]
  · have hem : ∀ᶠ t in base k, Dv t = ∅ := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
        (Eventually.of_forall fun t => Finset.eq_empty_or_nonempty (Dv t))
      exact hor.resolve_right hne
    rw [hnatToReal_germ]
    have h0 : germ k (fun t => (((Dv t).biUnion f).card : ℝ)) = (0 : Hy ℝ) := by
      rw [show (0 : Hy ℝ) = germ k (fun _ => (0 : ℝ)) from (germ_const k 0).symm]
      exact germ_eq_of_ev' k (hem.mono fun _ ht => by rw [ht]; simp)
    rw [h0]; exact G.mod_zero

/-! ## 2. `birth`, `blank`, `seed`, `sample`, `request`, `GCard.mint` -/

/-- Clean `birth` of an owner encoding message `m` with nonce `n` (`Engine/Decode.lean`). -/
def birth (m : GMessage) (n : Hy ℕ) : GOwner :=
  let p := GermKit.pair_surj m (germEquiv ℕ n)
  let j := p.choose
  let mv := p.choose_spec.choose
  let nv := p.choose_spec.choose_spec.choose
  GermKit.g j (fun k => ⟨0, ((mv k).parents.sup Alphabet.Owner.level) + 1, nv k, font.messageCode (mv k)⟩)

private theorem mk_owner_eq {m1 m2 : font.Message} {n1 n2 : ℕ} (hm : m1 = m2) (hn : n1 = n2) :
    (⟨0, (m1.parents.sup Alphabet.Owner.level) + 1, n1, font.messageCode m1⟩ : font.Owner) =
    ⟨0, (m2.parents.sup Alphabet.Owner.level) + 1, n2, font.messageCode m2⟩ := by
  subst hm; subst hn; rfl

theorem birth_spec {m : GMessage} {n : Hy ℕ} {j : Stage} {mv : Sample → font.Message}
    {nv : Sample → ℕ} (hm : m = GermKit.g j mv) (hn : germEquiv ℕ n = GermKit.g j nv) :
    birth m n = GermKit.g j (fun k => ⟨0, ((mv k).parents.sup Alphabet.Owner.level) + 1, nv k, font.messageCode (mv k)⟩) := by
  dsimp only [birth]
  generalize_proofs p
  let j0 := p.choose; let mv0 := p.choose_spec.choose; let nv0 := p.choose_spec.choose_spec.choose
  have h1 : GermKit.g j0 mv0 = m := p.choose_spec.choose_spec.choose_spec.1
  have h2 : GermKit.g j0 nv0 = germEquiv ℕ n := p.choose_spec.choose_spec.choose_spec.2
  let mm := j0.joint j
  let r0 := Reidx.grow (Stage.le_joint_left j0 j); let r1 := Reidx.grow (Stage.le_joint_right j0 j)
  have e1 := GermKit.geq.mp ((GermKit.g_reidx r0 mv0).trans ((h1.trans hm).trans (GermKit.g_reidx r1 mv).symm))
  have e2 := GermKit.geq.mp ((GermKit.g_reidx r0 nv0).trans ((h2.trans hn).trans (GermKit.g_reidx r1 nv).symm))
  rw [← GermKit.g_reidx r0 _, ← GermKit.g_reidx r1 _]
  exact GermKit.geq.mpr ((e1.and e2).mono fun _ ⟨a, b⟩ => mk_owner_eq a b)

theorem birth_parents (m : GMessage) (n : Hy ℕ) :
    ownerParents (birth m n) = GermKit.G.map Alphabet.Message.parents m := by
  obtain ⟨j1, mv, rfl⟩ := GermKit.g_surj _ m
  obtain ⟨j2, nv, hn⟩ := hy_to_g n
  let mm := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hmm : GermKit.g j1 mv = GermKit.g mm (fun k => mv (r1 k)) := (GermKit.g_reidx r1 mv).symm
  have hnm : germEquiv ℕ n = GermKit.g mm (fun k => nv (r2 k)) := hn.trans (GermKit.g_reidx r2 nv).symm
  rw [birth_spec hmm hnm, hmm]
  unfold ownerParents
  rw [GermKit.G.map_g, GermKit.G.map_g]
  refine GermKit.geq.mpr (Eventually.of_forall fun _ => ?_)
  dsimp only
  rw [Function.leftInverse_invFun font.messageCode.injective]
  simp only [add_zero, Finset.image_id']

theorem birth_level (m : GMessage) (n : Hy ℕ) :
    gLevel (birth m n) = gNextLevel (GermKit.G.map Alphabet.Message.parents m) := by
  obtain ⟨j1, mv, rfl⟩ := GermKit.g_surj _ m
  obtain ⟨j2, nv, hn⟩ := hy_to_g n
  let mm := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hmm : GermKit.g j1 mv = GermKit.g mm (fun k => mv (r1 k)) := (GermKit.g_reidx r1 mv).symm
  have hnm : germEquiv ℕ n = GermKit.g mm (fun k => nv (r2 k)) := hn.trans (GermKit.g_reidx r2 nv).symm
  rw [birth_spec hmm hnm, hmm]
  unfold gLevel gNextLevel
  rw [GermKit.G.map_g, gNatMap_g, gNatMap_g]

theorem birth_nonce (m : GMessage) (n : Hy ℕ) : gNonce (birth m n) = n := by
  obtain ⟨j1, mv, rfl⟩ := GermKit.g_surj _ m
  obtain ⟨j2, nv, hn⟩ := hy_to_g n
  let mm := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hmm : GermKit.g j1 mv = GermKit.g mm (fun k => mv (r1 k)) := (GermKit.g_reidx r1 mv).symm
  have hnm : germEquiv ℕ n = GermKit.g mm (fun k => nv (r2 k)) := hn.trans (GermKit.g_reidx r2 nv).symm
  rw [birth_spec hmm hnm]
  unfold gNonce; rw [gNatMap_g]
  apply (germEquiv ℕ).injective
  rw [show germEquiv ℕ (germ mm _) = GermKit.g mm _ from (germEquiv ℕ).apply_symm_apply _, hnm]

private theorem post_refl_zero_apply (a : font.Target) (x : font.Expr a) :
    Alphabet.post (Function.Embedding.refl font.Store) (0 : ℝ) a x = x := by
  induction x using DFinsupp.induction with
  | h0 => rw [map_zero]
  | ha key' b x _ _ ih =>
    rw [map_add, ih]
    change Alphabet.Expr.post (Function.Embedding.refl font.Store) (0 : ℝ) (DFinsupp.single key' b) + x = _
    rw [Alphabet.Expr.post_single]
    cases key' with | mk tg tm st =>
    simp only [Alphabet.Key.rename]
    exact congrArg (fun t => DFinsupp.single (β := fun k : font.Key => font.Coef k.tag a) ⟨tg, t, st⟩ b + x)
      (add_zero tm)

theorem birth_job (m : GMessage) (n : Hy ℕ) :
    ownerJob (birth m n) =
      GermKit.G.map₂ (fun (mv : font.Message) (fv : font.Socket) => mv.job fv) m (ownerSocket (birth m n)) := by
  obtain ⟨j1, mv, rfl⟩ := GermKit.g_surj _ m
  obtain ⟨j2, nv, hn⟩ := hy_to_g n
  let mm := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hmm : GermKit.g j1 mv = GermKit.g mm (fun k => mv (r1 k)) := (GermKit.g_reidx r1 mv).symm
  have hnm : germEquiv ℕ n = GermKit.g mm (fun k => nv (r2 k)) := hn.trans (GermKit.g_reidx r2 nv).symm
  rw [birth_spec hmm hnm, hmm]
  unfold ownerJob ownerSocket
  rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map₂_g]
  refine GermKit.geq.mpr (Eventually.of_forall fun _ => ?_)
  dsimp only
  rw [Function.leftInverse_invFun font.messageCode.injective]
  apply Finset.ext; intro c
  simp only [Alphabet.Guard.shift, Alphabet.Op.load, Finset.mem_image]
  constructor
  · rintro ⟨c1, ⟨c2, hc2, rfl⟩, rfl⟩
    cases c2 with | mk t s off ex =>
    simpa [Alphabet.Claim.shift, Alphabet.Op.claim, post_refl_zero_apply] using hc2
  · intro hc
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    cases c with | mk t s off ex =>
    simp [Alphabet.Claim.shift, Alphabet.Op.claim, post_refl_zero_apply]

def blank (g : GGuard) : GMessage :=
  GermKit.G.map (fun gv : font.Guard => (⟨∅, gv, none⟩ : font.Message)) g

def seed (g : GGuard) : GOwner := birth (blank g) 0
def sample (g : GGuard) : GSocket := ownerSocket (seed g)

theorem seed_parents (g : GGuard) : ownerParents (seed g) = boardBot := by
  obtain ⟨k, gv, rfl⟩ := GermKit.g_surj _ g
  unfold seed blank boardBot
  have hb := birth_parents (GermKit.G.map (fun gv' : font.Guard => (⟨∅, gv', none⟩ : font.Message)) (GermKit.g k gv)) 0
  rw [hb, GermKit.G.map_g, GermKit.G.map_g, gc_eq_g (∅ : font.Board) k]

theorem seed_job (g : GGuard) : ownerJob (seed g) = opLoad (plug (sample g)) g := by
  obtain ⟨k, gv, rfl⟩ := GermKit.g_surj _ g
  unfold seed blank sample
  have hb := birth_job (GermKit.G.map (fun gv' : font.Guard => (⟨∅, gv', none⟩ : font.Message)) (GermKit.g k gv)) 0
  rw [hb]
  obtain ⟨k2, fv, hf⟩ := GermKit.g_surj _ (ownerSocket (birth (GermKit.G.map (fun gv' : font.Guard => (⟨∅, gv', none⟩ : font.Message)) (GermKit.g k gv)) 0))
  let m := k.joint k2
  let r1 := Reidx.grow (Stage.le_joint_left k k2); let r2 := Reidx.grow (Stage.le_joint_right k k2)
  have hgm : GermKit.g k gv = GermKit.g m (fun t => gv (r1 t)) := (GermKit.g_reidx r1 gv).symm
  have hfm : ownerSocket (birth (GermKit.G.map (fun gv' : font.Guard => (⟨∅, gv', none⟩ : font.Message)) (GermKit.g k gv)) 0) =
      GermKit.g m (fun t => fv (r2 t)) := hf.symm.trans (GermKit.g_reidx r2 fv).symm
  have h0m : germEquiv ℝ (0 : Hy ℝ) = GermKit.g m (fun _ => (0 : ℝ)) := by
    rw [show (0 : Hy ℝ) = std 0 from rfl, germEquiv_std]; exact gc_zero_eq_g m
  have hLHS : GermKit.G.map₂ (fun (mv : font.Message) (fv : font.Socket) => mv.job fv)
      (GermKit.G.map (fun gv' : font.Guard => (⟨∅, gv', none⟩ : font.Message)) (GermKit.g k gv))
      (ownerSocket (birth (GermKit.G.map (fun gv' : font.Guard => (⟨∅, gv', none⟩ : font.Message)) (GermKit.g k gv)) 0)) =
      GermKit.g m (fun i => (⟨∅, gv (r1 i), none⟩ : font.Message).job (fv (r2 i))) := by
    rw [hfm, hgm, GermKit.G.map_g, GermKit.G.map₂_g]
  rw [hLHS, show ownerSocket (seed (GermKit.g k gv)) = GermKit.g m (fun t => fv (r2 t)) from hfm]
  unfold opLoad plug opPost; rw [h0m, hgm, GermKit.G.map₂_g, GermKit.G.map₂_g]; rfl

/-- Request message asking a fresh owner to lock `y` against `x` under guard `g`. -/
def request {A : Obj.{0}} (D : GBoard) (g : GGuard) (r : GSensor A) (y x : GExpr A) : GMessage :=
  let sn : GermKit.G (ULift.{1} ℕ) := GermKit.G.map ULift.up (germEquiv ℕ r.serial)
  let hn : GermKit.G (ULift.{1} ℕ) := GermKit.G.map ULift.up (germEquiv ℕ r.handle)
  let p1 := GermKit.pair_surj D g
  let p2 := quad_surj sn hn y.1 x.1
  let m := p1.choose.joint p2.choose
  let r1 := Reidx.grow (Stage.le_joint_left p1.choose p2.choose)
  let r2 := Reidx.grow (Stage.le_joint_right p1.choose p2.choose)
  GermKit.g m fun k =>
    let yk := p2.choose_spec.choose_spec.choose_spec.choose (r2 k)
    let xk := p2.choose_spec.choose_spec.choose_spec.choose_spec.choose (r2 k)
    let tie : Option (Σ a : font.Target, font.Sensor a × font.Expr a × font.Expr a) :=
      if he : xk.1 = yk.1 then
        some ⟨yk.1, ⟨((p2.choose_spec.choose (r2 k)).down, (p2.choose_spec.choose_spec.choose (r2 k)).down)⟩,
          yk.2, cast (congrArg font.Expr he) xk.2⟩
      else none
    ⟨p1.choose_spec.choose (r1 k), p1.choose_spec.choose_spec.choose (r1 k), tie⟩

private theorem mk_req_msg_eq {D1 D2 : font.Board} {g1 g2 : font.Guard} {n1 n2 h1 h2 : ℕ}
    {p1 p2 : Σ t : font.Target, font.Expr t} {a : font.Target} {u v : font.Expr a}
    (hD : D1 = D2) (hg : g1 = g2) (hn : n1 = n2) (hh : h1 = h2)
    (hp1 : p1 = ⟨a, u⟩) (hp2 : p2 = ⟨a, v⟩) (he : p2.1 = p1.1) :
    (⟨D1, g1, some ⟨p1.1, ⟨(n1, h1)⟩, p1.2, cast (congrArg font.Expr he) p2.2⟩⟩ : font.Message) =
    ⟨D2, g2, some ⟨a, ⟨(n2, h2)⟩, u, v⟩⟩ := by
  subst hD; subst hg; subst hn; subst hh
  cases p1; cases p2
  dsimp only at he hp1 hp2
  obtain ⟨rfl, rfl⟩ := (Sigma.mk.injEq ..).mp hp1
  obtain ⟨rfl, rfl⟩ := (Sigma.mk.injEq ..).mp hp2
  rfl

theorem request_spec {A : Obj.{0}} {D : GBoard} {g : GGuard} {r : GSensor A} {y x : GExpr A}
    {j : Stage} {α : Sample → font.Target} {Dv : Sample → font.Board} {gv : Sample → font.Guard}
    {nsv hnv : Sample → ℕ} {yv xv : ∀ k, font.Expr (α k)}
    (hD : D = GermKit.g j Dv) (hg : g = GermKit.g j gv)
    (hs : germEquiv ℕ r.serial = GermKit.g j nsv)
    (hh : germEquiv ℕ r.handle = GermKit.g j hnv)
    (hy : y.1 = GermKit.g j (fun k => (⟨α k, yv k⟩ : Σ t : font.Target, font.Expr t)))
    (hx : x.1 = GermKit.g j (fun k => (⟨α k, xv k⟩ : Σ t : font.Target, font.Expr t))) :
    request D g r y x =
      GermKit.g j fun k => ⟨Dv k, gv k, some ⟨α k, ⟨(nsv k, hnv k)⟩, yv k, xv k⟩⟩ := by
  dsimp only [request]
  generalize_proofs p1 p2
  let j1 := p1.choose; let j2 := p2.choose
  let m0 := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2); let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have h1D : GermKit.g j1 p1.choose_spec.choose = D := p1.choose_spec.choose_spec.choose_spec.1
  have h1g : GermKit.g j1 p1.choose_spec.choose_spec.choose = g := p1.choose_spec.choose_spec.choose_spec.2
  have h2s : GermKit.g j2 p2.choose_spec.choose = GermKit.G.map ULift.up (germEquiv ℕ r.serial) :=
    p2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have h2h : GermKit.g j2 p2.choose_spec.choose_spec.choose = GermKit.G.map ULift.up (germEquiv ℕ r.handle) :=
    p2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have h2y : GermKit.g j2 p2.choose_spec.choose_spec.choose_spec.choose = y.1 :=
    p2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have h2x : GermKit.g j2 p2.choose_spec.choose_spec.choose_spec.choose_spec.choose = x.1 :=
    p2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
  let mm := m0.joint j
  let q0 := Reidx.grow (Stage.le_joint_left m0 j); let q1 := Reidx.grow (Stage.le_joint_right m0 j)
  have eqD := GermKit.geq.mp ((GermKit.g_reidx q0 _).trans ((GermKit.g_reidx r1 _).trans ((h1D.trans hD).trans (GermKit.g_reidx q1 Dv).symm)))
  have eqg := GermKit.geq.mp ((GermKit.g_reidx q0 _).trans ((GermKit.g_reidx r1 _).trans ((h1g.trans hg).trans (GermKit.g_reidx q1 gv).symm)))
  have eqs := GermKit.geq.mp ((GermKit.g_reidx q0 _).trans ((GermKit.g_reidx r2 _).trans
    ((h2s.trans (by rw [hs, GermKit.G.map_g])).trans (GermKit.g_reidx q1 (fun k => ULift.up (nsv k))).symm)))
  have eqh := GermKit.geq.mp ((GermKit.g_reidx q0 _).trans ((GermKit.g_reidx r2 _).trans
    ((h2h.trans (by rw [hh, GermKit.G.map_g])).trans (GermKit.g_reidx q1 (fun k => ULift.up (hnv k))).symm)))
  have eqy := GermKit.geq.mp ((GermKit.g_reidx q0 _).trans ((GermKit.g_reidx r2 _).trans
    ((h2y.trans hy).trans (GermKit.g_reidx q1 (fun k => (⟨α k, yv k⟩ : Σ t : font.Target, font.Expr t))).symm)))
  have eqx := GermKit.geq.mp ((GermKit.g_reidx q0 _).trans ((GermKit.g_reidx r2 _).trans
    ((h2x.trans hx).trans (GermKit.g_reidx q1 (fun k => (⟨α k, xv k⟩ : Σ t : font.Target, font.Expr t))).symm)))
  rw [← GermKit.g_reidx q0 _, ← GermKit.g_reidx q1 _]
  refine GermKit.geq.mpr ((((eqD.and eqg).and (eqs.and eqh)).and (eqy.and eqx)).mono
    fun k ⟨⟨⟨eD, eg⟩, ⟨es, eh⟩⟩, ⟨ey, ex⟩⟩ => ?_)
  dsimp only
  have he : (p2.choose_spec.choose_spec.choose_spec.choose_spec.choose (r2 (q0 k))).1 =
      (p2.choose_spec.choose_spec.choose_spec.choose (r2 (q0 k))).1 :=
    (congrArg Sigma.fst ex).trans (congrArg Sigma.fst ey).symm
  rw [dite_eq_left he]
  exact mk_req_msg_eq eD eg (congrArg ULift.down es) (congrArg ULift.down eh) ey ex he

private theorem request_rep {A : Obj.{0}} (D : GBoard) (g : GGuard) (r : GSensor A) (y x : GExpr A) :
    ∃ (j : Stage) (α : Sample → font.Target) (Dv : Sample → font.Board) (gv : Sample → font.Guard)
      (nsv hnv : Sample → ℕ) (yv xv : ∀ k, font.Expr (α k)),
      D = GermKit.g j Dv ∧ g = GermKit.g j gv ∧
      germEquiv ℕ r.serial = GermKit.g j nsv ∧
      germEquiv ℕ r.handle = GermKit.g j hnv ∧
      y.1 = GermKit.g j (fun k => (⟨α k, yv k⟩ : Σ t : font.Target, font.Expr t)) ∧
      x.1 = GermKit.g j (fun k => (⟨α k, xv k⟩ : Σ t : font.Target, font.Expr t)) := by
  obtain ⟨j1, α1, yv1, xv1, _, hy1, hx1⟩ := GExpr.pair_rep y x
  obtain ⟨j2, Dv2, gv2, hD2, hg2⟩ := GermKit.pair_surj D g
  obtain ⟨j3, ns3, hn3, hs3, hh3⟩ := GermKit.pair_surj (germEquiv ℕ r.serial) (germEquiv ℕ r.handle)
  let j12 := j1.joint j2
  let m := j12.joint j3
  let q12 := Reidx.grow (Stage.le_joint_left j12 j3)
  let q3 := Reidx.grow (Stage.le_joint_right j12 j3)
  let q1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let q2 := Reidx.grow (Stage.le_joint_right j1 j2)
  refine ⟨m, fun k => α1 (q1 (q12 k)), fun k => Dv2 (q2 (q12 k)), fun k => gv2 (q2 (q12 k)),
    fun k => ns3 (q3 k), fun k => hn3 (q3 k),
    fun k => yv1 (q1 (q12 k)), fun k => xv1 (q1 (q12 k)),
    hD2.symm.trans ((GermKit.g_reidx q2 Dv2).symm.trans (GermKit.g_reidx q12 _).symm),
    hg2.symm.trans ((GermKit.g_reidx q2 gv2).symm.trans (GermKit.g_reidx q12 _).symm),
    hs3.symm.trans (GermKit.g_reidx q3 ns3).symm,
    hh3.symm.trans (GermKit.g_reidx q3 hn3).symm,
    hy1.trans ((GermKit.g_reidx q1 _).symm.trans (GermKit.g_reidx q12 _).symm),
    hx1.trans ((GermKit.g_reidx q1 _).symm.trans (GermKit.g_reidx q12 _).symm)⟩

theorem request_parents {A : Obj.{0}} (D : GBoard) (g : GGuard) (r : GSensor A) (y x : GExpr A) :
    GermKit.G.map Alphabet.Message.parents (request D g r y x) = D := by
  obtain ⟨j, α, Dv, gv, nsv, hnv, yv, xv, hD, hg, hs, hh, hy, hx⟩ := request_rep D g r y x
  rw [request_spec hD hg hs hh hy hx, GermKit.G.map_g, hD]

/-- Mint a new owner tasked with delivering `x` against card `F` (`Engine/Hit.lean`). -/
def GMarket.GCard.mint {G : Scale} {B : GBudget G} {A : Obj.{0}} (F : GMarket.GCard B A)
    (D : GBoard) (r : GSensor A) (x : GExpr A) (n : Hy ℕ) : GOwner :=
  birth (request D F.g r F.x x) n

theorem mint_parents {G : Scale} {B : GBudget G} {A : Obj.{0}} (F : GMarket.GCard B A)
    (D : GBoard) (r : GSensor A) (x : GExpr A) (n : Hy ℕ) :
    ownerParents (F.mint D r x n) = D := by
  unfold GMarket.GCard.mint; rw [birth_parents, request_parents]

theorem mint_level {G : Scale} {B : GBudget G} {A : Obj.{0}} (F : GMarket.GCard B A)
    (D : GBoard) (r : GSensor A) (x : GExpr A) (n : Hy ℕ) :
    gLevel (F.mint D r x n) = gNextLevel D := by
  unfold GMarket.GCard.mint; rw [birth_level, request_parents]

theorem mint_nonce {G : Scale} {B : GBudget G} {A : Obj.{0}} (F : GMarket.GCard B A)
    (D : GBoard) (r : GSensor A) (x : GExpr A) (n : Hy ℕ) :
    gNonce (F.mint D r x n) = n := birth_nonce ..

theorem mint_job {G : Scale} {B : GBudget G} {A : Obj.{0}} (F : GMarket.GCard B A)
    (D : GBoard) (r : GSensor A) (x : GExpr A) (n : Hy ℕ) :
    ownerJob (F.mint D r x n) = (F.into (ownerSocket (F.mint D r x n))).lock r x := by
  obtain ⟨j, α, Dv, gv, nsv, hnv, yv, xv, hD, hg, hs, hh, hy, hx⟩ := request_rep D F.g r F.x x
  have hreq := request_spec hD hg hs hh hy hx
  unfold GMarket.GCard.mint
  rw [birth_job, hreq]
  obtain ⟨j2, fv, hf⟩ := GermKit.g_surj _ (ownerSocket (birth (GermKit.g j fun k =>
    (⟨Dv k, gv k, some ⟨α k, ⟨(nsv k, hnv k)⟩, yv k, xv k⟩⟩ : font.Message)) n))
  let m := j.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j j2); let r2 := Reidx.grow (Stage.le_joint_right j j2)
  have hrm : GermKit.g j (fun k => (⟨Dv k, gv k, some ⟨α k, ⟨(nsv k, hnv k)⟩, yv k, xv k⟩⟩ : font.Message)) =
      GermKit.g m (fun k => ⟨Dv (r1 k), gv (r1 k), some ⟨α (r1 k), ⟨(nsv (r1 k), hnv (r1 k))⟩, yv (r1 k), xv (r1 k)⟩⟩) :=
    (GermKit.g_reidx r1 _).symm
  have hfm : ownerSocket (birth (GermKit.g j fun k =>
      (⟨Dv k, gv k, some ⟨α k, ⟨(nsv k, hnv k)⟩, yv k, xv k⟩⟩ : font.Message)) n) =
      GermKit.g m (fun k => fv (r2 k)) := hf.symm.trans (GermKit.g_reidx r2 fv).symm
  have hgm : F.g = GermKit.g m (fun k => gv (r1 k)) := hg.trans (GermKit.g_reidx r1 gv).symm
  have hsm : germEquiv ℕ r.serial = GermKit.g m (fun k => nsv (r1 k)) := hs.trans (GermKit.g_reidx r1 nsv).symm
  have hhm : germEquiv ℕ r.handle = GermKit.g m (fun k => hnv (r1 k)) := hh.trans (GermKit.g_reidx r1 hnv).symm
  have hym : F.x.1 = GermKit.g m (fun k => (⟨α (r1 k), yv (r1 k)⟩ : Σ t : font.Target, font.Expr t)) :=
    hy.trans (GermKit.g_reidx r1 _).symm
  have hxm : x.1 = GermKit.g m (fun k => (⟨α (r1 k), xv (r1 k)⟩ : Σ t : font.Target, font.Expr t)) :=
    hx.trans (GermKit.g_reidx r1 _).symm
  have h0m : germEquiv ℝ (0 : Hy ℝ) = GermKit.g m (fun _ => (0 : ℝ)) := by
    rw [show (0 : Hy ℝ) = std 0 from rfl, germEquiv_std]; exact gc_zero_eq_g m
  have hpm : plug (GermKit.g m (fun k => fv (r2 k))) = GermKit.g m (fun k => Alphabet.post (fv (r2 k)) 0) := by
    unfold plug opPost; rw [h0m, GermKit.G.map₂_g]
  have hpFx : (opAct (plug (GermKit.g m (fun k => fv (r2 k)))) F.x).1 =
      GermKit.g m (fun k => (⟨α (r1 k), Alphabet.post (fv (r2 k)) 0 (α (r1 k)) (yv (r1 k))⟩ : Σ t : font.Target, font.Expr t)) := by
    change GermKit.G.map₂ (fun (u : font.Op) (p : Σ t : font.Target, font.Expr t) => (⟨p.1, u p.1 p.2⟩ : Σ t : font.Target, font.Expr t)) _ _ = _
    rw [hpm, hym, GermKit.G.map₂_g]
  have hsub : (opAct (plug (GermKit.g m (fun k => fv (r2 k)))) F.x - x).1 =
      GermKit.g m (fun k => (⟨α (r1 k), Alphabet.post (fv (r2 k)) 0 (α (r1 k)) (yv (r1 k)) - xv (r1 k)⟩ : Σ t : font.Target, font.Expr t)) :=
    (GExpr.add_spec hpFx (GExpr.neg_spec hxm)).trans (GermKit.geq.mpr (Eventually.of_forall fun k =>
      congrArg (Sigma.mk (α (r1 k))) (sub_eq_add_neg _ _).symm))
  rw [hfm, hrm, GermKit.G.map₂_g]
  unfold GMarket.GCard.lock GMarket.GCard.into
  rw [see_eq_g hsm hhm h0m hsub]
  change _ = GermKit.G.map₂ (fun a b : font.Guard => a ∪ b)
    (GermKit.G.map₂ Alphabet.Op.load (plug (GermKit.g m (fun k => fv (r2 k)))) F.g)
    (GermKit.G.map ({·}) _)
  rw [hpm, hgm, GermKit.G.map₂_g, GermKit.G.map_g, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => by
    simp [Alphabet.Message.job, Alphabet.Op.load])

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F06bEngineValid
-- ===== end Conjectures.Bsd.OraclePlateProof.F06bEngineValid =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F06b2EngineLive =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-independent `Certified'`, `Valid'`, `Live'`, `Ready'`, `Plays'`, `Silent'`,
`Hit'`, `Valid'.persist` (via `Finset.exists_max_image` telescoping), `valid'_seed`,
`Valid'.mint`, `Valid'.hit_iff`, `Ready'.pair`, and `Ready'.glue` over `std font`.

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Validity,Persist,Home,Live,Generic,Hit,Glue}.lean
-/

noncomputable section F06b2EngineLive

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
open scoped Classical

/-! ## 1. Additional `GBoard` & `GFinset` Helpers -/

theorem gFinLight_only {α : Type 1} {G : Scale} (x : GermKit.G α) :
    gFinLight G (GermKit.G.map ({·} : α → Finset α) x) := by
  obtain ⟨k, xv, rfl⟩ := GermKit.g_surj _ x
  unfold gFinLight gFinCard
  rw [GermKit.G.map_g, gNatMap_g, hnatToReal_germ]
  have h1 : germ k (fun t => (({xv t} : Finset α).card : ℝ)) = (1 : Hy ℝ) := by
    rw [show (1 : Hy ℝ) = germ k (fun _ => (1 : ℝ)) from (germ_const k 1).symm]
    exact germ_eq_of_ev' k (Eventually.of_forall fun _ => by simp)
  rw [h1]; exact G.mod_one

theorem gBoardLight_bot {G : Scale} : gFinLight G boardBot := gFinLight_bot
theorem gBoardLight_only {G : Scale} (j : GOwner) : gFinLight G ({j} : GBoard) := gFinLight_only j

theorem gBoard_le_refl (D : GBoard) : GPred₂ (· ⊆ ·) D D := by
  obtain ⟨k, Dv, rfl⟩ := GermKit.g_surj _ D
  exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Subset.rfl)

theorem gBoard_le_trans {D E F : GBoard} (h1 : GPred₂ (· ⊆ ·) D E) (h2 : GPred₂ (· ⊆ ·) E F) :
    GPred₂ (· ⊆ ·) D F := by
  obtain ⟨k, Dv, Ev, Fv, rfl, rfl, rfl⟩ := triple_surj D E F
  exact (gPred₂_g ..).mpr ((((gPred₂_g ..).mp h1).and ((gPred₂_g ..).mp h2)).mono fun _ ⟨a, b⟩ => a.trans b)

theorem gBoard_le_sup_left (D E : GBoard) : GPred₂ (· ⊆ ·) D (boardSup D E) := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold boardSup
  change GPred₂ (· ⊆ ·) _ (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _)
  rw [GermKit.G.map₂_g]
  exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.subset_union_left)

theorem gBoard_le_sup_right (D E : GBoard) : GPred₂ (· ⊆ ·) E (boardSup D E) := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold boardSup
  change GPred₂ (· ⊆ ·) _ (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _)
  rw [GermKit.G.map₂_g]
  exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.subset_union_right)

theorem gBoard_sup_le {D E F : GBoard} (h1 : GPred₂ (· ⊆ ·) D F) (h2 : GPred₂ (· ⊆ ·) E F) :
    GPred₂ (· ⊆ ·) (boardSup D E) F := by
  obtain ⟨k, Dv, Ev, Fv, rfl, rfl, rfl⟩ := triple_surj D E F
  unfold boardSup
  change GPred₂ (· ⊆ ·) (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _) _
  rw [GermKit.G.map₂_g]
  exact (gPred₂_g ..).mpr ((((gPred₂_g ..).mp h1).and ((gPred₂_g ..).mp h2)).mono
    fun _ ⟨a, b⟩ => Finset.union_subset a b)

theorem gBoard_only_le_iff {j : GOwner} {D : GBoard} :
    GPred₂ (· ⊆ ·) {j} D ↔ j ∈ D := by
  obtain ⟨k, jv, Dv, rfl, rfl⟩ := GermKit.pair_surj j D
  change GPred₂ (· ⊆ ·) (GermKit.G.map ({·}) (GermKit.g k jv)) (GermKit.g k Dv) ↔
    GPred₂ (fun d o => o ∈ d) (GermKit.g k Dv) (GermKit.g k jv)
  rw [GermKit.G.map_g, gPred₂_g, gPred₂_g]
  exact eventually_congr (Eventually.of_forall fun _ => Finset.singleton_subset_iff)

theorem gBoard_sup_eq_left {D E : GBoard} (h : GPred₂ (· ⊆ ·) E D) : boardSup D E = D := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold boardSup
  change GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _ = _
  rw [GermKit.G.map₂_g]
  exact GermKit.geq.mpr (((gPred₂_g ..).mp h).mono fun _ h => Finset.union_eq_left.mpr h)

theorem gBoard_sup_eq_right {D E : GBoard} (h : GPred₂ (· ⊆ ·) D E) : boardSup D E = E := by
  obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
  unfold boardSup
  change GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _ = _
  rw [GermKit.G.map₂_g]
  exact GermKit.geq.mpr (((gPred₂_g ..).mp h).mono fun _ h => Finset.union_eq_right.mpr h)

theorem gBoard_mem_jobs {c : GClaim} {D : GBoard} :
    c ∈ boardJobs D ↔ ∃ j : GOwner, j ∈ D ∧ c ∈ ownerJob j := by
  constructor
  · obtain ⟨k, cv, Dv, rfl, rfl⟩ := GermKit.pair_surj c D
    intro hc
    unfold boardJobs at hc; rw [GermKit.G.map_g] at hc
    have hex : ∀ᶠ t in base k, ∃ jv ∈ Dv t, cv t ∈
        Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time)
          ((Function.invFun font.messageCode jv.handle).job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩))) :=
      ((gPred₂_g ..).mp hc).mono fun t ht => Finset.mem_biUnion.mp ht
    let jv : Sample → font.Owner := fun t =>
      if ht : ∃ jv ∈ Dv t, cv t ∈
          Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time)
            ((Function.invFun font.messageCode jv.handle).job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩)))
      then ht.choose else default
    refine ⟨GermKit.g k jv,
      (gPred₂_g ..).mpr (hex.mono fun t ht => by dsimp only [jv]; rw [dite_eq_left ht]; exact ht.choose_spec.1), ?_⟩
    unfold ownerJob; rw [GermKit.G.map_g]
    exact (gPred₂_g ..).mpr (hex.mono fun t ht => by dsimp only [jv]; rw [dite_eq_left ht]; exact ht.choose_spec.2)
  · rintro ⟨j, hj, hc⟩
    obtain ⟨k2, cv2, Dv2, jv2, hc_eq, hD_eq, hj_eq⟩ := triple_surj c D j
    rw [← hD_eq, ← hj_eq] at hj
    rw [← hc_eq, ← hj_eq] at hc
    rw [← hc_eq, ← hD_eq]
    unfold ownerJob at hc
    unfold boardJobs
    rw [GermKit.G.map_g] at hc ⊢
    exact (gPred₂_g ..).mpr ((((gPred₂_g ..).mp hj).and ((gPred₂_g ..).mp hc)).mono
      fun _ ⟨h1, h2⟩ => Finset.mem_biUnion.mpr ⟨_, h1, h2⟩)

theorem gBoard_le_jobs {j : GOwner} {D : GBoard} (h : j ∈ D) : ownerJob j ≤ boardJobs D := by
  rw [← board_jobs_only j]; exact board_jobs_mono (gBoard_only_le_iff.mpr h)

theorem gBoard_level_lt {j : GOwner} {D : GBoard} (h : j ∈ D) : gLevel j < gNextLevel D := by
  obtain ⟨k, jv, Dv, rfl, rfl⟩ := GermKit.pair_surj j D
  unfold gLevel gNextLevel
  rw [gNatMap_g, gNatMap_g]
  exact (hyPred₂_iff (· < ·)).mpr (((gPred₂_g ..).mp h).mono fun _ hm =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Alphabet.Owner.level) hm))

theorem owner_self_mem (j : GOwner) : j ∈ ownerCluster j := by
  obtain ⟨k, jv, rfl⟩ := GermKit.g_surj _ j
  unfold ownerCluster ownerParents
  change GPred₂ (fun d o => o ∈ d) (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _) _
  rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map₂_g]
  exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ =>
    Finset.mem_union_right _ (Finset.mem_singleton_self _))

theorem owner_area_in {j : GOwner} {D : GBoard} (h : j ∈ D) : ownerArea j ⊆ boardArea D := by
  obtain ⟨k, jv, Dv, rfl, rfl⟩ := GermKit.pair_surj j D
  unfold ownerArea boardArea
  rw [GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h).mono fun _ hm x hx => by
    change x.owner ∈ Dv _; rw [show x.owner = jv _ from hx]; exact hm)

theorem owner_socket_sub {j : GOwner} {D : GBoard} (h : j ∈ D) :
    sockRange (ownerSocket j) ⊆ boardArea D :=
  region_subset_trans (owner_socket_in j) (owner_area_in h)

theorem owner_cluster_closed {j : GOwner} (h : boardClosed (ownerParents j)) :
    boardClosed (ownerCluster j) := by
  intro i hi
  obtain ⟨k, iv, jv, rfl, rfl⟩ := GermKit.pair_surj i j
  have hmem : iv =ᶠ[base k] jv ∨ ∀ᶠ t in base k, iv t ∈
      (Function.invFun font.messageCode (jv t).handle).parents.image
        (fun o : font.Owner => ⟨o.time + (jv t).time, o.level, o.nonce, o.handle⟩) := by
    unfold ownerCluster ownerParents at hi
    change GPred₂ (fun d o => o ∈ d) (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _) _ at hi
    rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map₂_g] at hi
    have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
      (((gPred₂_g ..).mp hi).mono fun t ht => (Finset.mem_union.mp ht).symm)
    exact hor.imp (fun h1 => h1.mono fun _ ht => Finset.mem_singleton.mp ht) id
  rcases hmem with heq | hpar
  · rw [GermKit.geq.mpr heq]; exact gBoard_le_sup_left _ _
  · have hp : GermKit.g k iv ∈ ownerParents (GermKit.g k jv) := by
      unfold ownerParents; rw [GermKit.G.map_g]; exact (gPred₂_g ..).mpr hpar
    exact gBoard_le_trans (h _ hp) (gBoard_le_sup_left _ _)

theorem board_closed_sub {D : GBoard} (h : boardClosed D) {j : GOwner} (hj : j ∈ D) :
    GPred₂ (· ⊆ ·) (ownerCluster j) D :=
  gBoard_sup_le (h j hj) (gBoard_only_le_iff.mpr hj)

theorem board_area_bot : boardArea boardBot = GermKit.gc (Set font.Store) ∅ := by
  unfold boardArea boardBot
  rw [gc_eq_g (∅ : font.Board) Stage.first, gc_eq_g (∅ : Set font.Store) Stage.first, GermKit.G.map_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => Set.ext fun _ => by simp)

theorem expr_on_zero_bot {A : Obj.{0}} : (0 : GExpr A).On (boardArea boardBot) := by
  obtain ⟨j, α, hA⟩ := obj_single_tok A
  change GExpr.On (GExpr.zero (A := A)) (boardArea boardBot)
  rw [gexpr_on_iff (GExpr.zero_spec hA) (by rw [board_area_bot]; exact gc_eq_g _ j)]
  exact Eventually.of_forall fun _ _ _ => rfl

/-! ## 2. Stage-Independent `Certified'`, `Valid'`, `Live'`, `Ready'`, `Plays'`, `Silent'`, `Hit'` -/

namespace GMarket

variable {G : Scale} {B : GBudget G} {M : GMarket B} {o : Obs G}

/-- Local owner requirements using stage-independent `gLevel`. -/
structure Certified' (M : GMarket B) (o : Obs G) (j : GOwner) : Prop where
  closed : boardClosed (ownerParents j)
  lower : ∀ i : GOwner, i ∈ ownerParents j → gLevel i < gLevel j
  ok : B.Ok (ownerJob j)
  place : (ownerJob j).On (boardArea (ownerCluster j))
  fee : o.Vanish (M.delta (boardJobs (ownerParents j)) (ownerJob j) - M.cost (ownerLocalJob j))

/-- Valid board using stage-independent `gFinLight`. -/
structure Valid' (M : GMarket B) (o : Obs G) (D : GBoard) : Prop where
  light : gFinLight o.q D
  closed : boardClosed D
  cert : ∀ {j : GOwner}, j ∈ D → M.Certified' o j

/-- Live expression (`Market.Live`). -/
structure Live' (M : GMarket B) (o : Obs G) {A : Obj.{0}} (x : GExpr A) : Prop where
  good : B.Good x
  cover : ∃ D : GBoard, M.Valid' o D ∧ x.On (boardArea D)

/-- Ready socket (`Market.Ready`). -/
def Ready' (M : GMarket B) (o : Obs G) (f : GSocket) : Prop :=
  ∃ D : GBoard, M.Valid' o D ∧ sockRange f ⊆ boardArea D

/-- Live action (`Market.Plays`). -/
def Plays' (M : GMarket B) (o : Obs G) (u : GOp) : Prop :=
  ∃ D : GBoard, M.Valid' o D ∧ M.Action (boardArea D) u

/-- Silence over some valid board (`Market.Silent`). -/
def Silent' (M : GMarket B) (o : Obs G) (g : GGuard) : Prop :=
  ∃ D : GBoard, M.Valid' o D ∧ M.Knows o (boardJobs D) g

/-- Witnessed membership in card `F` (`Market.Hit`). -/
def Hit' (M : GMarket B) (o : Obs G) {A : Obj.{0}} (r : GSensor A) (F : GCard B A)
    (x : GExpr A) : Prop :=
  ∃ u : GOp, M.Plays' o u ∧ M.Silent' o (opLoad u F.g) ∧ M.Silent' o {see r 0 (opAct u F.x - x)}

namespace Valid'

theorem bot : M.Valid' o boardBot :=
  ⟨gBoardLight_bot, board_closed_bot, fun h => (board_notMem_bot h).elim⟩

theorem sup {D E : GBoard} (p : M.Valid' o D) (q : M.Valid' o E) :
    M.Valid' o (boardSup D E) :=
  ⟨gFinLight_sup p.light q.light, board_closed_sup p.closed q.closed,
   fun m => (board_mem_sup.mp m).elim (fun v => p.cert v) (fun v => q.cert v)⟩

theorem down {D E : GBoard} (p : M.Valid' o D) (closed : boardClosed E)
    (l : GPred₂ (· ⊆ ·) E D) : M.Valid' o E :=
  ⟨gFinLight_mono p.light l, closed,
   fun m => p.cert ((gBoard_only_le_iff.mp (gBoard_le_trans (gBoard_only_le_iff.mpr m) l)))⟩

theorem extend {j : GOwner} (p : M.Valid' o (ownerParents j)) (cj : M.Certified' o j) :
    M.Valid' o (ownerCluster j) := by
  refine ⟨gFinLight_sup p.light (gBoardLight_only j), owner_cluster_closed p.closed, ?_⟩
  intro i m
  rcases board_mem_sup.mp m with v | v
  · exact p.cert v
  · obtain rfl : i = j := by
      obtain ⟨k, iv, jv, rfl, rfl⟩ := GermKit.pair_surj i j
      change GPred₂ (fun d o => o ∈ d) (GermKit.G.map ({·}) (GermKit.g k jv)) (GermKit.g k iv) at v
      rw [GermKit.G.map_g, gPred₂_g] at v
      exact GermKit.geq.mpr (v.mono fun _ ht => Finset.mem_singleton.mp ht)
    exact cj

theorem place {D : GBoard} (p : M.Valid' o D) : (boardJobs D).On (boardArea D) := by
  obtain ⟨k, Dv, rfl⟩ := GermKit.g_surj _ D
  unfold boardJobs boardArea
  rw [GermKit.G.map_g, GermKit.G.map_g]
  rw [gguard_on_iff rfl rfl]
  by_contra hn
  have hex : ∀ᶠ t in base k, ∃ jv ∈ Dv t, ∃ c ∈
      Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time)
        ((Function.invFun font.messageCode jv.handle).job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩))),
      ∃ key : font.Key, key.store.owner ∉ Dv t ∧ c.expr key ≠ 0 := by
    have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
      (Eventually.of_forall fun t => Classical.em (∀ c ∈ (Dv t).biUnion (fun jv =>
        Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time)
          ((Function.invFun font.messageCode jv.handle).job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩)))),
        ∀ key : font.Key, key.store ∉ {x : font.Store | x.owner ∈ Dv t} → c.expr key = 0))
    refine (hor.resolve_left hn).mono fun t ht => ?_
    push Not at ht
    obtain ⟨c, hc, key, hk, hne⟩ := ht
    obtain ⟨jv, hjv, hcj⟩ := Finset.mem_biUnion.mp hc
    exact ⟨jv, hjv, c, hcj, key, hk, hne⟩
  let jv : Sample → font.Owner := fun t =>
    if ht : ∃ jv ∈ Dv t, ∃ c ∈
        Alphabet.Guard.shift jv.time (Alphabet.Op.load (Alphabet.post (Function.Embedding.refl _) jv.time)
          ((Function.invFun font.messageCode jv.handle).job (Alphabet.Owner.socket ⟨0, jv.level, jv.nonce, jv.handle⟩))),
        ∃ key : font.Key, key.store.owner ∉ Dv t ∧ c.expr key ≠ 0
    then ht.choose else default
  have hmem : GermKit.g k jv ∈ GermKit.g k Dv :=
    (gPred₂_g ..).mpr (hex.mono fun t ht => by dsimp only [jv]; rw [dite_eq_left ht]; exact ht.choose_spec.1)
  have hpl := guard_on_mono (p.cert hmem).place (board_area_mono (board_closed_sub p.closed hmem))
  unfold ownerJob boardArea at hpl
  rw [GermKit.G.map_g, GermKit.G.map_g] at hpl
  have hpl' := (gguard_on_iff rfl rfl).mp hpl
  obtain ⟨t, ht1, ht2⟩ := (hex.and hpl').exists
  obtain ⟨c, hc, key, hk, hne⟩ := ht1.choose_spec.2
  have hjt : jv t = ht1.choose := dite_eq_left ht1
  apply hne
  exact ht2 c (by rwa [hjt]) key hk

theorem ok (hSplice : ∀ {D : GBoard}, gFinLight G D →
      (∀ j : GOwner, j ∈ D → B.Ok (ownerJob j)) → B.Ok (boardJobs D))
    {D : GBoard} (p : M.Valid' o D) : B.Ok (boardJobs D) :=
  hSplice (Scale.mod_mono o.le p.light) (fun _ hm => (p.cert hm).ok)

end Valid'

/-! ## 3. `Live'`, `Ready'`, `Plays'`, `Silent'` Closure -/

namespace Live'

variable {A : Obj.{0}}

theorem zero : M.Live' o (0 : GExpr A) :=
  ⟨B.good_zero, boardBot, Valid'.bot, expr_on_zero_bot⟩

theorem add {x y : GExpr A} (p : M.Live' o x) (q : M.Live' o y) : M.Live' o (x + y) := by
  obtain ⟨D, v, h⟩ := p.cover
  obtain ⟨E, w, k⟩ := q.cover
  exact ⟨B.good_add p.good q.good, boardSup D E, v.sup w,
    expr_on_add (expr_on_mono h (board_area_mono (gBoard_le_sup_left D E)))
      (expr_on_mono k (board_area_mono (gBoard_le_sup_right D E)))⟩

theorem neg {x : GExpr A} (p : M.Live' o x) : M.Live' o (-x) :=
  let ⟨D, v, h⟩ := p.cover; ⟨B.good_neg p.good, D, v, expr_on_neg h⟩

theorem sub {x y : GExpr A} (p : M.Live' o x) (q : M.Live' o y) : M.Live' o (x - y) := by
  rw [sub_eq_add_neg]; exact p.add q.neg

end Live'

namespace Ready'

theorem comp {f : GSocket} (p : M.Ready' o f) (i : GSocket) : M.Ready' o (sockComp f i) := by
  obtain ⟨D, v, h⟩ := p
  refine ⟨D, v, ?_⟩
  obtain ⟨k, fv, iv, Dv, rfl, rfl, rfl⟩ := triple_surj f i D
  unfold sockRange boardArea at h ⊢
  unfold sockComp
  rw [GermKit.G.map_g, GermKit.G.map_g] at h
  rw [GermKit.G.map₂_g, GermKit.G.map_g, GermKit.G.map_g]
  exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp h).mono fun _ hk _ ⟨x, hx⟩ => hk ⟨iv _ x, hx⟩)

theorem post {f : GSocket} (p : M.Ready' o f) {d : Hy ℝ} (md : G.Mod d) (hd : 0 ≤ d) :
    M.Plays' o (opPost f d) :=
  let ⟨D, v, h⟩ := p; ⟨D, v, Action.mono (Action.posted f md hd) h⟩

theorem plays {f : GSocket} (p : M.Ready' o f) : M.Plays' o (plug f) :=
  p.post G.mod_zero le_rfl

end Ready'

namespace Plays'

theorem zero : M.Plays' o 0 := ⟨boardBot, Valid'.bot, Action.zero⟩

theorem sub {u v : GOp} (p : M.Plays' o u) (q : M.Plays' o v) : M.Plays' o (u - v) :=
  let ⟨D, d, h⟩ := p; let ⟨E, e, k⟩ := q
  ⟨boardSup D E, d.sup e,
   Action.sub (Action.mono h (board_area_mono (gBoard_le_sup_left D E)))
     (Action.mono k (board_area_mono (gBoard_le_sup_right D E)))⟩

theorem stable {u : GOp} (p : M.Plays' o u) : GStable B u :=
  let ⟨_, _, a⟩ := p; a.stable

theorem live {u : GOp} (p : M.Plays' o u) {A : Obj.{0}} {x : GExpr A} (hx : B.Good x) :
    M.Live' o (opAct u x) :=
  let ⟨D, d, a⟩ := p; ⟨a.stable hx, D, d, a.inside x⟩

end Plays'

theorem Certified'.persist {j : GOwner} (cj : M.Certified' o j) {g h : GGuard}
    (hg : B.Ok g) (hh : B.Ok h)
    (paid : boardJobs (ownerParents j) ≤ g)
    (pg : g.On (ownerArea j)ᶜ) (ph : h.On (ownerArea j)ᶜ) :
    o.Vanish (M.delta (g ⊔ ownerJob j) h - M.delta g h) := by
  have l := M.shrink (B.ok_sup hg cj.ok) hh le_sup_left
  have cap : M.cost (ownerLocalJob j) ≤ M.delta (g ⊔ h) (ownerJob j) :=
    le_sub_iff_add_le'.mpr (M.triangle (B.ok_sup hg hh) cj.ok (guard_on_sup.mpr ⟨pg, ph⟩))
  have u := M.shrink hg cj.ok paid
  have e : M.delta (g ⊔ h) (ownerJob j) - M.delta g (ownerJob j) =
      M.delta (g ⊔ ownerJob j) h - M.delta g h := by
    unfold delta; rw [sup_right_comm]; ring
  have hneg := vanish_of_le (by linarith : 0 ≤ M.delta g h - M.delta (g ⊔ ownerJob j) h)
    (by linarith : M.delta g h - M.delta (g ⊔ ownerJob j) h ≤
      M.delta (boardJobs (ownerParents j)) (ownerJob j) - M.cost (ownerLocalJob j)) cj.fee
  have heq : M.delta (g ⊔ ownerJob j) h - M.delta g h =
      -(M.delta g h - M.delta (g ⊔ ownerJob j) h) := by ring
  rw [heq]; exact vanish_neg hneg

end GMarket

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F06b2EngineLive
-- ===== end Conjectures.Bsd.OraclePlateProof.F06b2EngineLive =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F06b3EngineHit =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Valid'.persist` (via hyperfinite `Finset.exists_max_image` telescoping
along a level-sorted `List font.Owner`), `Valid'.descend`, `Silent'` closure,
`valid'_seed`, `ready'_sample`, `silent'_sample`, and `Ready'.pair` over `std font`.

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Persist,Live,Generic,Hit,Product}.lean
-/

noncomputable section F06b3EngineHit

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
open scoped Classical

namespace GMarket

variable {G : Scale} {B : GBudget G} {M : GMarket B} {o : Obs G}

private theorem gBoard_mem_iff_le {D E : GBoard} :
    GPred₂ (· ⊆ ·) D E ↔ ∀ j : GOwner, j ∈ D → j ∈ E := by
  constructor
  · intro h j hj
    exact gBoard_only_le_iff.mp (gBoard_le_trans (gBoard_only_le_iff.mpr hj) h)
  · intro h
    obtain ⟨k, Dv, Ev, rfl, rfl⟩ := GermKit.pair_surj D E
    by_contra hn
    have hex : ∀ᶠ t in base k, ∃ j : font.Owner, j ∈ Dv t ∧ j ∉ Ev t := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
        (Eventually.of_forall fun t => Classical.em (Dv t ⊆ Ev t))
      refine (hor.resolve_left ((gPred₂_g ..).not.mp hn)).mono fun t ht => ?_
      rw [Finset.not_subset] at ht; exact ht
    let jv : Sample → font.Owner := fun t =>
      if ht : ∃ j : font.Owner, j ∈ Dv t ∧ j ∉ Ev t then ht.choose else default
    have hm : GermKit.g k jv ∈ GermKit.g k Dv :=
      (gPred₂_g ..).mpr (hex.mono fun t ht => by dsimp only [jv]; rw [dite_eq_left ht]; exact ht.choose_spec.1)
    have hme := (gPred₂_g ..).mp (h (GermKit.g k jv) hm)
    obtain ⟨t, ht1, ht2⟩ := (hex.and hme).exists
    dsimp only [jv] at ht2; rw [dite_eq_left ht1] at ht2
    exact ht1.choose_spec.2 ht2

private theorem gBoard_sup_assoc (D E F : GBoard) :
    boardSup (boardSup D E) F = boardSup D (boardSup E F) := by
  obtain ⟨k, Dv, Ev, Fv, rfl, rfl, rfl⟩ := triple_surj D E F
  unfold boardSup
  change GermKit.G.map₂ (fun a b : font.Board => a ∪ b) (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _) _ =
    GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ (GermKit.G.map₂ (fun a b : font.Board => a ∪ b) _ _)
  rw [GermKit.G.map₂_g, GermKit.G.map₂_g, GermKit.G.map₂_g, GermKit.G.map₂_g]
  exact GermKit.geq.mpr (Eventually.of_forall fun _ => Finset.union_assoc ..)

private theorem germ_abs_real (k : Stage) (f : Sample → ℝ) :
    |germ k f| = germ k (fun s => |f s|) := by
  rcases le_or_gt (0 : Hy ℝ) (germ k f) with h | h
  · rw [abs_of_nonneg h]
    have hf : ∀ᶠ s in base k, 0 ≤ f s := by
      have h' : germ k (fun _ => (0 : ℝ)) ≤ germ k f := by rwa [germ_const]
      exact (hyPred₂_iff (· ≤ ·)).mp h'
    exact germ_eq_of_ev' k (hf.mono fun s hs => (abs_of_nonneg hs).symm)
  · rw [abs_of_neg h]
    have hf : ∀ᶠ s in base k, f s < 0 := by
      have h' : germ k f < germ k (fun _ => (0 : ℝ)) := by rwa [germ_const]
      exact (hyPred₂_iff (· < ·)).mp h'
    have hneg : -germ k f = germ k (fun s => -f s) := by
      have h0 : germ k (fun _ => (0 : ℝ)) = (0 : Hy ℝ) := germ_const k 0
      calc -germ k f = (0 : Hy ℝ) - germ k f := (zero_sub _).symm
        _ = germ k (fun _ => (0 : ℝ)) - germ k f := by rw [← h0]
        _ = germ k (fun s => (0 : ℝ) - f s) := hyMap₂_germ (· - ·) k _ _
        _ = germ k (fun s => -f s) := germ_eq_of_ev' k (Eventually.of_forall fun s => zero_sub (f s))
    rw [hneg]
    exact germ_eq_of_ev' k (hf.mono fun s hs => (abs_of_neg hs).symm)

private theorem gLevel_lt_ev {k1 k2 : Stage} {av bv : Sample → font.Owner}
    (h : gLevel (GermKit.g k1 av) < gLevel (GermKit.g k2 bv)) :
    ∀ᶠ w in full, (av (trim k1 w)).level < (bv (trim k2 w)).level := by
  let m := k1.joint k2
  let r1 := Reidx.grow (Stage.le_joint_left k1 k2)
  let r2 := Reidx.grow (Stage.le_joint_right k1 k2)
  rw [← GermKit.g_reidx r1 av, ← GermKit.g_reidx r2 bv] at h
  unfold gLevel at h; rw [gNatMap_g, gNatMap_g] at h
  have hraw : ∀ᶠ w in full, (av (r1.run (trim m w))).level < (bv (r2.run (trim m w))).level :=
    (hyPred₂_iff (· < ·)).mp h
  filter_upwards [hraw, r1.eqv, r2.eqv] with w hw e1 e2
  rw [show r1.run (trim m w) = trim k1 w from e1,
      show r2.run (trim m w) = trim k2 w from e2] at hw
  exact hw

/-! ## 1. Hyperfinite `o.Vanish` Telescoping & Genuine `Valid'.persist` -/

private theorem rVal_unit_pos (o : Obs G) : (0 : Hy ℝ) < rVal o.unit := by
  have h0' : G.mkR 0 G.mod_zero < G.mkR (rVal o.unit) (rVal_mod o.unit) := by
    rw [mkR_rVal]; exact o.pos
  by_contra hn
  have hle' : rVal o.unit ≤ 0 := le_of_not_gt hn
  have : G.mkR (rVal o.unit) (rVal_mod o.unit) ≤ G.mkR 0 G.mod_zero := by
    change G.Negligible (max (rVal o.unit - 0) 0)
    rw [sub_zero, max_eq_right hle']; exact G.negligible_zero
  exact not_lt_of_ge this h0'

/-- If `f : ℕ → ℝ` has `o`-vanishing step differences for all `t < N` with `o.q.Mod N`,
then `f N - f 0` is `o`-vanishing (via `Finset.exists_max_image`). -/
theorem vanish_telescope {k : Stage} (N : Sample → ℕ) (fv : Sample → ℕ → ℝ)
    (hN : o.q.Mod (hnatToReal (germ k N)))
    (hstep : ∀ t : Sample → ℕ, (∀ᶠ s in base k, t s < N s) →
      Much o.q.v (germ k fun s => fv s (t s + 1) - fv s (t s)) (rVal o.unit)) :
    Much o.q.v (germ k fun s => fv s (N s) - fv s 0) (rVal o.unit) := by
  by_cases hpos : ∀ᶠ s in base k, 0 < N s
  · let tmax : Sample → ℕ := fun s =>
      if hs : 0 < N s then
        (Finset.exists_max_image (Finset.range (N s))
          (fun t => |fv s (t + 1) - fv s t|) (Finset.nonempty_range_iff.mpr hs.ne')).choose
      else 0
    have hlt : ∀ᶠ s in base k, tmax s < N s :=
      hpos.mono fun s hs => by
        dsimp only [tmax]; rw [dite_eq_left hs]
        exact Finset.mem_range.mp
          (Finset.exists_max_image (Finset.range (N s))
            (fun t => |fv s (t + 1) - fv s t|) (Finset.nonempty_range_iff.mpr hs.ne')).choose_spec.1
    have hmx := hstep tmax hlt
    have hle : |germ k fun s => fv s (N s) - fv s 0| ≤
        hnatToReal (germ k N) * |germ k fun s => fv s (tmax s + 1) - fv s (tmax s)| := by
      rw [hnatToReal_germ]
      have h1 : |germ k fun s => fv s (N s) - fv s 0| = germ k (fun s => |fv s (N s) - fv s 0|) :=
        germ_abs_real k _
      have h2 : |germ k fun s => fv s (tmax s + 1) - fv s (tmax s)| =
          germ k (fun s => |fv s (tmax s + 1) - fv s (tmax s)|) :=
        germ_abs_real k _
      rw [h1, h2, germ_mul_real']
      refine germ_le_of_ev' k (hpos.mono fun s hs => ?_)
      have hspec := (Finset.exists_max_image (Finset.range (N s))
        (fun t => |fv s (t + 1) - fv s t|) (Finset.nonempty_range_iff.mpr hs.ne')).choose_spec.2
      have hsum : fv s (N s) - fv s 0 = ∑ t ∈ Finset.range (N s), (fv s (t + 1) - fv s t) :=
        (Finset.sum_range_sub (fv s) (N s)).symm
      rw [hsum]
      calc |∑ t ∈ Finset.range (N s), (fv s (t + 1) - fv s t)|
          ≤ ∑ t ∈ Finset.range (N s), |fv s (t + 1) - fv s t| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _ ∈ Finset.range (N s), |fv s (tmax s + 1) - fv s (tmax s)| :=
            Finset.sum_le_sum fun t ht => by
              dsimp only [tmax]; rw [dite_eq_left hs]; exact hspec t ht
        _ = (N s : ℝ) * |fv s (tmax s + 1) - fv s (tmax s)| := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hnatToReal_germ] at hN hle
    obtain ⟨c, hc⟩ := hN
    intro ⟨m, hm⟩
    have hB : 0 ≤ max 2 |o.q.v| := le_trans (by norm_num) (le_max_left _ _)
    refine hmx ⟨m + c, ?_⟩
    calc |rVal o.unit|
        ≤ max 2 |o.q.v| ^ m * |germ k fun s => fv s (N s) - fv s 0| := hm
      _ ≤ max 2 |o.q.v| ^ m *
            (germ k (fun s => (N s : ℝ)) * |germ k fun s => fv s (tmax s + 1) - fv s (tmax s)|) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hB m)
      _ ≤ max 2 |o.q.v| ^ m *
            ((max 2 |o.q.v| ^ c * |1|) * |germ k fun s => fv s (tmax s + 1) - fv s (tmax s)|) := by
          have : |germ k fun s => (N s : ℝ)| ≤ max 2 |o.q.v| ^ c * |1| := by
            simpa only [mul_one] using hc
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans this) (abs_nonneg _))
            (pow_nonneg hB m)
      _ = max 2 |o.q.v| ^ (m + c) * |germ k fun s => fv s (tmax s + 1) - fv s (tmax s)| := by
          rw [abs_one, mul_one, pow_add]; ring
  · have hz : ∀ᶠ s in base k, N s = 0 := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim k))).mp
        (Eventually.of_forall fun s => Nat.eq_zero_or_pos (N s))
      exact hor.resolve_right hpos
    have h0 : germ k (fun s => fv s (N s) - fv s 0) = (0 : Hy ℝ) := by
      rw [show (0 : Hy ℝ) = germ k (fun _ => (0 : ℝ)) from (germ_const k 0).symm]
      exact germ_eq_of_ev' k (hz.mono fun s hs => by rw [hs, sub_self])
    rw [h0]
    intro ⟨m, hm⟩
    rw [abs_zero, mul_zero] at hm
    exact not_lt_of_ge hm (abs_pos.mpr (rVal_unit_pos o).ne')

theorem list_sort_level (S : Finset font.Owner) :
    ∃ L : List font.Owner, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
      L.Pairwise (fun a b => a.level ≤ b.level) := by
  refine ⟨S.toList.mergeSort (fun a b => decide (a.level ≤ b.level)), ?_, ?_, ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr S.nodup_toList
  · intro x; rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  · have hpw := List.pairwise_mergeSort
      (le := fun a b : font.Owner => decide (a.level ≤ b.level))
      (fun a b c h1 h2 => by
        have h1' : a.level ≤ b.level := by exact of_decide_eq_true h1
        have h2' : b.level ≤ c.level := by exact of_decide_eq_true h2
        exact decide_eq_true (le_trans h1' h2'))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total a.level b.level with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      S.toList
    exact hpw.imp (fun h => by simpa only [decide_eq_true_eq] using h)

private theorem ev_reidx {P : Sample → Prop} {k : Stage} (r : Reidx k)
    (h : ∀ᶠ s in base k, P s) : ∀ᶠ s in base r.stage, P (r.run s) := by
  change ∀ᶠ w in full, P (r.run (trim r.stage w))
  filter_upwards [h, r.eqv] with w hw ew
  rw [show r.run (trim r.stage w) = trim k w from ew]; exact hw

private theorem take_prefix_closed {k : Stage} {Ev : Sample → font.Board}
    {L : Sample → List font.Owner} {t : Sample → ℕ}
    (hsort : ∀ s, (∀ x, x ∈ L s ↔ x ∈ Ev s) ∧ (L s).Pairwise (fun a b => a.level ≤ b.level))
    (q : M.Valid' o (GermKit.g k Ev)) :
    boardClosed (GermKit.g k fun s => ((L s).take (t s)).toFinset) := by
  intro i hi
  obtain ⟨k2, iv, rfl⟩ := GermKit.g_surj _ i
  let m := k.joint k2
  let r1 := Reidx.grow (Stage.le_joint_left k k2); let r2 := Reidx.grow (Stage.le_joint_right k k2)
  have hi_m : ∀ᶠ s in base m, iv (r2 s) ∈ ((L (r1 s)).take (t (r1 s))).toFinset := by
    rw [← GermKit.g_reidx r2 iv, ← GermKit.g_reidx r1 (fun s => ((L s).take (t s)).toFinset)] at hi
    exact (gPred₂_g ..).mp hi
  have him : GermKit.g k2 iv ∈ GermKit.g k Ev := by
    rw [← GermKit.g_reidx r2 iv, ← GermKit.g_reidx r1 Ev]
    exact (gPred₂_g ..).mpr (hi_m.mono fun s hs =>
      (hsort (r1 s)).1 _ |>.mp (List.mem_of_mem_take (List.mem_toFinset.mp hs)))
  have hpar_sub := q.closed _ him
  refine gBoard_mem_iff_le.mpr fun a ha => ?_
  have hlt := (q.cert him).lower a ha
  have hmem_E := gBoard_only_le_iff.mp (gBoard_le_trans (gBoard_only_le_iff.mpr ha) hpar_sub)
  obtain ⟨k3, av, rfl⟩ := GermKit.g_surj _ a
  let m2 := m.joint k3
  let q1 := Reidx.grow (Stage.le_joint_left m k3); let q2 := Reidx.grow (Stage.le_joint_right m k3)
  have hlt' : ∀ᶠ s in base m2, (av (q2 s)).level < (iv (r2 (q1 s))).level := by
    have hraw := gLevel_lt_ev hlt
    change ∀ᶠ w in full, (av (q2 (trim m2 w))).level < (iv (r2 (q1 (trim m2 w)))).level
    filter_upwards [hraw, q2.eqv, q1.eqv, r2.eqv] with w hw ew1 ew2 ew3
    rw [show q2 (trim m2 w) = trim k3 w from ew1,
        show q1 (trim m2 w) = trim m w from ew2,
        show r2 (trim m w) = trim k2 w from ew3]
    exact hw
  have hi_take : ∀ᶠ s in base m2, iv (r2 (q1 s)) ∈ (L (r1 (q1 s))).take (t (r1 (q1 s))) :=
    (ev_reidx q1 hi_m).mono fun _ hs => List.mem_toFinset.mp hs
  have ha_E : ∀ᶠ s in base m2, av (q2 s) ∈ L (r1 (q1 s)) := by
    rw [← GermKit.g_reidx q2 av, ← GermKit.g_reidx (r1.comp q1) Ev] at hmem_E
    exact ((gPred₂_g ..).mp hmem_E).mono fun s hs => (hsort (r1 (q1 s))).1 _ |>.mpr hs
  rw [← GermKit.g_reidx q2 av, ← GermKit.g_reidx (r1.comp q1) (fun s => ((L s).take (t s)).toFinset)]
  refine (gPred₂_g ..).mpr (((hlt'.and hi_take).and ha_E).mono fun s ⟨⟨h_lt, h_i⟩, h_a⟩ => ?_)
  rw [List.mem_toFinset]
  have hpw := (hsort (r1 (q1 s))).2
  rw [← List.take_append_drop (t (r1 (q1 s))) (L (r1 (q1 s)))] at h_a hpw
  rcases List.mem_append.mp h_a with h1 | h2
  · exact h1
  · exact (not_lt_of_ge ((List.pairwise_append.mp hpw).2.2 _ h_i _ h2) h_lt).elim

/-- Joint representatives of marginal prices on a bounded chain of boards.
The choice of stage includes the data of both guards and the enumeration. -/
def PrefixPrices (M : GMarket B) : Prop :=
  ∀ {D E : GBoard} {g : GGuard}, gFinLight G E → B.Ok (boardJobs E) → B.Ok g →
    GPred₂ (· ⊆ ·) D E →
    ∃ (k : Stage) (Ev : Sample → font.Board), GermKit.g k Ev = E ∧
      let L : Sample → List font.Owner := fun s => (list_sort_level (Ev s)).choose
      ∃ fv : Sample → ℕ → ℝ,
        ∀ t : Sample → ℕ, (∀ᶠ s in base k, t s ≤ (L s).length) →
          ∃ hmod : G.Mod (germ k fun s => fv s (t s)),
            G.mkR (germ k fun s => fv s (t s)) hmod =
              M.delta (boardJobs (boardSup D (GermKit.g k fun s => ((L s).take (t s)).toFinset))) g

/-- Genuine persistence of `M.delta` across a valid board extension `D ≤ E`
using a level-sorted list representative and `vanish_telescope`. -/
theorem Valid'.persist
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {D E : GBoard} (p : M.Valid' o D) (q : M.Valid' o E) (l : GPred₂ (· ⊆ ·) D E)
    {g : GGuard} (hg : B.Ok g)
    (pg : ∀ j : GOwner, j ∈ E → j ∉ D → g.On (ownerArea j)ᶜ)
    (hcostRep : M.PrefixPrices) :
    o.Vanish (M.delta (boardJobs E) g - M.delta (boardJobs D) g) := by
  obtain ⟨k, Ev, hE, fv, hfv⟩ := hcostRep (D := D) (E := E) (g := g)
    (Scale.mod_mono o.le q.light) (q.ok hSplice) hg l
  subst hE
  let L : Sample → List font.Owner := fun s => (list_sort_level (Ev s)).choose
  have hsort : ∀ s, (∀ x, x ∈ L s ↔ x ∈ Ev s) ∧ (L s).Pairwise (fun a b => a.level ≤ b.level) :=
    fun s => ⟨(list_sort_level (Ev s)).choose_spec.2.1, (list_sort_level (Ev s)).choose_spec.2.2⟩
  let N : Sample → ℕ := fun s => (L s).length
  have hN_eq : hnatToReal (germ k N) = hnatToReal (gFinCard (GermKit.g k Ev)) := by
    unfold gFinCard; rw [gNatMap_g, hnatToReal_germ, hnatToReal_germ]
    refine germ_eq_of_ev' k (Eventually.of_forall fun s => ?_)
    have hnd := (list_sort_level (Ev s)).choose_spec.1
    have hc : (L s).length = (Ev s).card := by
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; apply Finset.ext; intro x; rw [List.mem_toFinset]; exact (hsort s).1 x
    exact congrArg Nat.cast hc
  have hN_mod : o.q.Mod (hnatToReal (germ k N)) := by rw [hN_eq]; exact q.light
  have hv_tele := vanish_telescope (o := o) N fv hN_mod fun t hlt => by
    obtain ⟨hm0, heq0⟩ := hfv t (hlt.mono fun _ h => h.le)
    obtain ⟨hm1, heq1⟩ := hfv (fun s => t s + 1) hlt
    let Rt : GBoard := GermKit.g k fun s => ((L s).take (t s)).toFinset
    let Rt1 : GBoard := GermKit.g k fun s => ((L s).take (t s + 1)).toFinset
    let jv : Sample → font.Owner := fun s => (L s).getD (t s) default
    let j : GOwner := GermKit.g k jv
    have hstep_eq : Rt1 = boardSup Rt {j} := by
      unfold boardSup
      change Rt1 = GermKit.G.map₂ (fun a b : font.Board => a ∪ b) Rt (GermKit.G.map ({·}) j)
      rw [GermKit.G.map_g, GermKit.G.map₂_g]
      refine GermKit.geq.mpr (hlt.mono fun s hs => ?_)
      apply Finset.ext; intro x
      rw [List.mem_toFinset, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
      have htake : (L s).take (t s + 1) = (L s).take (t s) ++ [(L s)[t s]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hs]; simp
      rw [htake, List.mem_append, List.mem_singleton]
      have hgd : jv s = (L s)[t s] := List.getD_eq_getElem _ _ hs
      rw [hgd]
    have hdiff_eq : G.mkR (germ k fun s => fv s (t s + 1) - fv s (t s))
        (by rw [← hyMap₂_germ (· - ·) k]; exact G.mod_sub hm1 hm0) =
        M.delta (boardJobs (boardSup D Rt1)) g - M.delta (boardJobs (boardSup D Rt)) g := by
      have hsub : germ k (fun s => fv s (t s + 1) - fv s (t s)) =
          germ k (fun s => fv s (t s + 1)) - germ k (fun s => fv s (t s)) :=
        (hyMap₂_germ (· - ·) k _ _).symm
      rw [← heq1, ← heq0]
      exact (Scale.mkR_eq_iff _ _).mpr (by rw [hsub, sub_self]; exact G.negligible_zero)
    have hv_step : o.Vanish (M.delta (boardJobs (boardSup D Rt1)) g - M.delta (boardJobs (boardSup D Rt)) g) := by
      by_cases hmem : j ∈ boardSup D Rt
      · have hsup : boardSup D Rt1 = boardSup D Rt := by
          rw [hstep_eq, ← gBoard_sup_assoc, gBoard_sup_eq_left (gBoard_only_le_iff.mpr hmem)]
        rw [hsup, sub_self]; exact vanish_zero o
      · have hRt_cl : boardClosed Rt := take_prefix_closed hsort q
        have hRt_le : GPred₂ (· ⊆ ·) Rt (GermKit.g k Ev) :=
          (gPred₂_g ..).mpr (Eventually.of_forall fun s x hx =>
            (hsort s).1 x |>.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
        have hprior : M.Valid' o (boardSup D Rt) := p.sup (q.down hRt_cl hRt_le)
        have hj_E : j ∈ GermKit.g k Ev :=
          (gPred₂_g ..).mpr (hlt.mono fun s hs =>
            (hsort s).1 _ |>.mp (by
              have hgd : jv s = (L s)[t s] := List.getD_eq_getElem _ _ hs
              rw [hgd]; exact List.getElem_mem hs))
        have hpar_le : GPred₂ (· ⊆ ·) (ownerParents j) Rt := by
          refine gBoard_mem_iff_le.mpr fun a ha => ?_
          have ha_lt := (q.cert hj_E).lower a ha
          have ha_E := gBoard_only_le_iff.mp (gBoard_le_trans (gBoard_only_le_iff.mpr ha) (q.closed _ hj_E))
          obtain ⟨k3, av, rfl⟩ := GermKit.g_surj _ a
          let m2 := k.joint k3
          let q1 := Reidx.grow (Stage.le_joint_left k k3); let q2 := Reidx.grow (Stage.le_joint_right k k3)
          have hlt_a : ∀ᶠ s in base m2, (av (q2 s)).level < (jv (q1 s)).level := by
            have hraw := gLevel_lt_ev ha_lt
            change ∀ᶠ w in full, (av (q2 (trim m2 w))).level < (jv (q1 (trim m2 w))).level
            filter_upwards [hraw, q2.eqv, q1.eqv] with w hw ew1 ew2
            rw [show q2 (trim m2 w) = trim k3 w from ew1,
                show q1 (trim m2 w) = trim k w from ew2]
            exact hw
          have hE_a : ∀ᶠ s in base m2, av (q2 s) ∈ L (q1 s) := by
            rw [← GermKit.g_reidx q2 av, ← GermKit.g_reidx q1 Ev] at ha_E
            exact ((gPred₂_g ..).mp ha_E).mono fun s hs => (hsort (q1 s)).1 _ |>.mpr hs
          have ht_a : ∀ᶠ s in base m2, t (q1 s) < (L (q1 s)).length := ev_reidx q1 hlt
          dsimp only [Rt]
          rw [← GermKit.g_reidx q2 av, ← GermKit.g_reidx q1 (fun s => ((L s).take (t s)).toFinset)]
          refine (gPred₂_g ..).mpr (((hlt_a.and hE_a).and ht_a).mono fun s ⟨⟨h_lt, h_a⟩, h_t⟩ => ?_)
          rw [List.mem_toFinset]
          have hpw := (hsort (q1 s)).2
          rw [← List.take_append_drop (t (q1 s)) (L (q1 s))] at h_a hpw
          rcases List.mem_append.mp h_a with h1 | h2
          · exact h1
          · have hpw_d := (List.pairwise_append.mp hpw).2.1
            have hd : (L (q1 s)).drop (t (q1 s)) = (L (q1 s))[t (q1 s)] :: (L (q1 s)).drop (t (q1 s) + 1) :=
              List.drop_eq_getElem_cons h_t
            have hgd : jv (q1 s) = (L (q1 s))[t (q1 s)] := List.getD_eq_getElem _ _ h_t
            rw [hd] at h2 hpw_d
            have hle_j : (jv (q1 s)).level ≤ (av (q2 s)).level := by
              rw [hgd]
              rcases List.mem_cons.mp h2 with he | hrest
              · rw [he]
              · exact (List.pairwise_cons.mp hpw_d).1 _ hrest
            exact (not_lt_of_ge hle_j h_lt).elim
        have hj_not_D : j ∉ D := fun hd => hmem (board_mem_sup.mpr (Or.inl hd))
        have hsup_eq : boardSup D Rt1 = boardSup (boardSup D Rt) {j} := by
          rw [hstep_eq, gBoard_sup_assoc]
        rw [hsup_eq, board_jobs_sup, board_jobs_only]
        exact (q.cert hj_E).persist (hprior.ok hSplice) hg
          (board_jobs_mono (gBoard_le_trans hpar_le (gBoard_le_sup_right D Rt)))
          (guard_on_mono hprior.place (board_area_miss hmem))
          (pg j hj_E hj_not_D)
    have hdiff_neg : G.Negligible (rVal (M.delta (boardJobs (boardSup D Rt1)) g - M.delta (boardJobs (boardSup D Rt)) g) -
        germ k fun s => fv s (t s + 1) - fv s (t s)) := by
      have : G.mkR (rVal (M.delta (boardJobs (boardSup D Rt1)) g - M.delta (boardJobs (boardSup D Rt)) g))
          (rVal_mod _) = G.mkR (germ k fun s => fv s (t s + 1) - fv s (t s))
          (by rw [← hyMap₂_germ (· - ·) k]; exact G.mod_sub hm1 hm0) := by
        rw [mkR_rVal, hdiff_eq]
      exact (Scale.mkR_eq_iff _ _).mp this
    have hh := much_add hv_step (neg_to_much o (Scale.negligible_neg hdiff_neg))
    have hs : rVal (M.delta (boardJobs (boardSup D Rt1)) g - M.delta (boardJobs (boardSup D Rt)) g) +
        -(rVal (M.delta (boardJobs (boardSup D Rt1)) g - M.delta (boardJobs (boardSup D Rt)) g) -
          germ k fun s => fv s (t s + 1) - fv s (t s)) =
        germ k fun s => fv s (t s + 1) - fv s (t s) := by ring
    rwa [hs] at hh
  obtain ⟨hm0, heq0⟩ := hfv (fun _ => 0) (Eventually.of_forall fun _ => Nat.zero_le _)
  obtain ⟨hmN, heqN⟩ := hfv N (Eventually.of_forall fun _ => le_rfl)
  have hR0 : boardSup D (GermKit.g k fun s => ((L s).take 0).toFinset) = D := by
    refine gBoard_sup_eq_left ?_
    obtain ⟨k2, Dv, hD⟩ := GermKit.g_surj _ D
    let m := k.joint k2
    let r1 := Reidx.grow (Stage.le_joint_left k k2); let r2 := Reidx.grow (Stage.le_joint_right k k2)
    rw [← hD, ← GermKit.g_reidx r1 _, ← GermKit.g_reidx r2 Dv]
    exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ _ hx => by simp at hx)
  have hRN : boardSup D (GermKit.g k fun s => ((L s).take (N s)).toFinset) = GermKit.g k Ev := by
    have hev : (GermKit.g k fun s => ((L s).take (N s)).toFinset) = GermKit.g k Ev :=
      GermKit.geq.mpr (Eventually.of_forall fun s => by
        apply Finset.ext; intro x
        rw [List.mem_toFinset, show (L s).take (N s) = L s from List.take_length]
        exact (hsort s).1 x)
    rw [hev]; exact gBoard_sup_eq_right l
  have hdiff_end : G.mkR (germ k fun s => fv s (N s) - fv s 0)
      (by rw [← hyMap₂_germ (· - ·) k]; exact G.mod_sub hmN hm0) =
      M.delta (boardJobs (GermKit.g k Ev)) g - M.delta (boardJobs D) g := by
    have hsub : germ k (fun s => fv s (N s) - fv s 0) =
        germ k (fun s => fv s (N s)) - germ k (fun s => fv s 0) :=
      (hyMap₂_germ (· - ·) k _ _).symm
    have hL : M.delta (boardJobs (GermKit.g k Ev)) g = G.mkR (germ k fun s => fv s (N s)) hmN := by
      rw [← hRN, heqN]
    have hR : M.delta (boardJobs D) g = G.mkR (germ k fun s => fv s 0) hm0 := by
      rw [← hR0, heq0]
    rw [hL, hR]
    exact (Scale.mkR_eq_iff _ _).mpr (by rw [hsub, sub_self]; exact G.negligible_zero)
  have hneg_end : G.Negligible (germ k (fun s => fv s (N s) - fv s 0) -
      rVal (M.delta (boardJobs (GermKit.g k Ev)) g - M.delta (boardJobs D) g)) := by
    have : G.mkR (germ k fun s => fv s (N s) - fv s 0)
        (by rw [← hyMap₂_germ (· - ·) k]; exact G.mod_sub hmN hm0) =
        G.mkR (rVal (M.delta (boardJobs (GermKit.g k Ev)) g - M.delta (boardJobs D) g)) (rVal_mod _) := by
      rw [hdiff_end, mkR_rVal]
    exact (Scale.mkR_eq_iff _ _).mp this
  have hres := much_add hv_tele (neg_to_much o (Scale.negligible_neg hneg_end))
  have hs : (germ k fun s => fv s (N s) - fv s 0) +
      -(germ k (fun s => fv s (N s) - fv s 0) -
        rVal (M.delta (boardJobs (GermKit.g k Ev)) g - M.delta (boardJobs D) g)) =
      rVal (M.delta (boardJobs (GermKit.g k Ev)) g - M.delta (boardJobs D) g) := by ring
  rwa [hs] at hres

theorem Valid'.descend
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    (hcostRep : M.PrefixPrices)
    {D E : GBoard} (p : M.Valid' o D) (q : M.Valid' o E) (l : GPred₂ (· ⊆ ·) D E)
    {g : GGuard} (pg : g.On (boardArea D)) (k : M.Knows o (boardJobs E) g) :
    M.Knows o (boardJobs D) g :=
  ⟨p.ok hSplice, k.right, by
    have hv := p.persist hSplice q l k.right
      (fun j _ hj => guard_on_mono pg (board_area_miss hj)) hcostRep
    have heq : M.delta (boardJobs D) g =
        M.delta (boardJobs E) g - (M.delta (boardJobs E) g - M.delta (boardJobs D) g) := by ring
    rw [heq]; exact vanish_sub k.bill hv⟩

/-! ## 2. `Silent'` Closure -/

namespace Silent'

theorem ok {g : GGuard} (p : M.Silent' o g) : B.Ok g :=
  let ⟨_, _, k⟩ := p; k.right

theorem bot
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D')) :
    M.Silent' o ⊥ :=
  ⟨boardBot, Valid'.bot, Knows.of_le ((Valid'.bot (M := M) (o := o)).ok hSplice) bot_le⟩

theorem trans {g h : GGuard} (p : M.Silent' o g) (k : M.Knows o g h) : M.Silent' o h :=
  let ⟨D, d, l⟩ := p; ⟨D, d, l.trans k⟩

theorem down {g h : GGuard} (p : M.Silent' o g) (l : h ≤ g) : M.Silent' o h :=
  p.trans (Knows.of_le p.ok l)

theorem fst {g h : GGuard} (p : M.Silent' o (g ⊔ h)) : M.Silent' o g := p.down le_sup_left
theorem snd {g h : GGuard} (p : M.Silent' o (g ⊔ h)) : M.Silent' o h := p.down le_sup_right

theorem both
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {g h : GGuard} (p : M.Silent' o g) (q : M.Silent' o h) : M.Silent' o (g ⊔ h) :=
  let ⟨D, d, l⟩ := p; let ⟨E, e, m⟩ := q
  ⟨boardSup D E, d.sup e,
   (l.up ((d.sup e).ok hSplice) (board_jobs_mono (gBoard_le_sup_left D E))).both
     (m.up ((d.sup e).ok hSplice) (board_jobs_mono (gBoard_le_sup_right D E)))⟩

theorem null
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} (hr : B.sense r) (md : G.Mod d) :
    M.Silent' o {see r d 0} :=
  (bot hSplice).trans (Knows.null ((Valid'.bot (M := M) (o := o)).ok hSplice) hr md)

theorem neg {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} {x : GExpr A}
    (p : M.Silent' o {see r d x}) : M.Silent' o {see r d (-x)} :=
  p.trans (Knows.neg (Knows.refl p.ok))

theorem sub
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} {x y : GExpr A}
    (p : M.Silent' o {see r d x}) (q : M.Silent' o {see r d y}) :
    M.Silent' o {see r d (x - y)} :=
  let ⟨D, v, h⟩ := both hSplice p q; ⟨D, v, h.fst.sub h.snd⟩

theorem add
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {A : Obj.{0}} {r : GSensor A} {d : Hy ℝ} {x y : GExpr A}
    (p : M.Silent' o {see r d x}) (q : M.Silent' o {see r d y}) :
    M.Silent' o {see r d (x + y)} := by
  simpa using sub hSplice p q.neg

theorem load_zero
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {g : GGuard} (hg : B.Ok g) : M.Silent' o (opLoad 0 g) :=
  (bot hSplice).trans (Knows.load_zero ((Valid'.bot (M := M) (o := o)).ok hSplice) hg)

theorem load_sub
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {u v : GOp} {g : GGuard}
    (p : M.Silent' o (opLoad u g)) (q : M.Silent' o (opLoad v g))
    (hg : B.Ok g) (su : GStable B u) (sv : GStable B v) :
    M.Silent' o (opLoad (u - v) g) :=
  let ⟨D, d, h⟩ := both hSplice p q; ⟨D, d, h.fst.load_sub h.snd hg su sv⟩

theorem knows
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    (hcostRep : M.PrefixPrices)
    {D : GBoard} {g : GGuard} (p : M.Silent' o g) (v : M.Valid' o D) (l : g.On (boardArea D)) :
    M.Knows o (boardJobs D) g :=
  let ⟨E, w, k⟩ := p
  v.descend hSplice hcostRep (v.sup w) (gBoard_le_sup_left D E) l
    (k.up ((v.sup w).ok hSplice) (board_jobs_mono (gBoard_le_sup_right D E)))

end Silent'

/-! ## 3. `seed`/`sample` and `Ready'.pair` -/

theorem valid'_seed {g : GGuard} (hg : B.Ok g) : M.Valid' o {seed g} := by
  have hc : ownerCluster (seed g) = {seed g} := by
    unfold ownerCluster; rw [seed_parents]
    exact gBoard_sup_eq_right (gBoard_mem_iff_le.mpr fun _ h => (board_notMem_bot h).elim)
  rw [← hc]
  refine Valid'.extend (by rw [seed_parents]; exact Valid'.bot) ?_
  have place : (ownerJob (seed g)).On (ownerArea (seed g)) := by
    rw [seed_job]; exact guard_on_mono (guard_on_post g (sample g) 0) (owner_socket_in (seed g))
  have hself : seed g ∈ ({seed g} : GBoard) := by
    obtain ⟨k, jv, hjv⟩ := GermKit.g_surj _ (seed g)
    rw [← hjv]
    change GPred₂ (fun d o => o ∈ d) (GermKit.G.map ({·}) (GermKit.g k jv)) (GermKit.g k jv)
    rw [GermKit.G.map_g]; exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.mem_singleton_self _)
  refine ⟨by rw [seed_parents]; exact board_closed_bot,
          by rw [seed_parents]; intro _ h; exact (board_notMem_bot h).elim,
          by rw [seed_job]; exact GBudget.ok_inPlug hg _,
          by rw [hc]; exact guard_on_mono place (owner_area_in hself),
          ?_⟩
  rw [ownerLocalJob, guard_on_cut_eq place, seed_parents, board_jobs_bot]
  simp only [delta, bot_sup_eq, M.cost_empty, sub_zero, sub_self]
  exact vanish_zero o

theorem ready'_sample {g : GGuard} (hg : B.Ok g) : M.Ready' o (sample g) :=
  ⟨{seed g}, valid'_seed hg, owner_socket_sub (by
    obtain ⟨k, jv, hjv⟩ := GermKit.g_surj _ (seed g)
    rw [← hjv]
    change GPred₂ (fun d o => o ∈ d) (GermKit.G.map ({·}) (GermKit.g k jv)) (GermKit.g k jv)
    rw [GermKit.G.map_g]; exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.mem_singleton_self _))⟩

theorem exists_ready' : ∃ f : GSocket, M.Ready' o f :=
  ⟨sample ⊥, ready'_sample B.ok_bot⟩

theorem silent'_sample {g : GGuard} (hg : B.Ok g) : M.Silent' o (opLoad (plug (sample g)) g) :=
  ⟨{seed g}, valid'_seed hg,
   Knows.of_le (by rw [board_jobs_only, seed_job]; exact GBudget.ok_inPlug hg _)
     (by rw [board_jobs_only, seed_job])⟩

theorem Ready'.pair {f i : GSocket} (r : M.Ready' o f) (t : M.Ready' o i) (a : sockApart f i) :
    ∃ k : GSocket, M.Ready' o k ∧ sockComp k sockL = f ∧ sockComp k sockR = i := by
  obtain ⟨k, rfl, rfl⟩ := sock_from_pair a
  obtain ⟨D, d, hl⟩ := r
  obtain ⟨E, e, hr⟩ := t
  refine ⟨k, ⟨boardSup D E, d.sup e, ?_⟩, rfl, rfl⟩
  obtain ⟨j, kv, Dv, Ev, rfl, rfl, rfl⟩ := triple_surj k D E
  unfold sockRange boardArea at hl hr ⊢
  unfold sockComp at hl hr
  unfold sockL at hl
  unfold sockR at hr
  change GPred₂ (fun U V : Set font.Store => U ⊆ V) _ _ at hl hr ⊢
  rw [gc_eq_g (Alphabet.channel font Bool false) j, GermKit.G.map₂_g, GermKit.G.map_g, GermKit.G.map_g] at hl
  rw [gc_eq_g (Alphabet.channel font Bool true) j, GermKit.G.map₂_g, GermKit.G.map_g, GermKit.G.map_g] at hr
  rw [GermKit.G.map_g, show boardSup (GermKit.g j Dv) (GermKit.g j Ev) =
    GermKit.g j (fun s => Dv s ∪ Ev s) from by
      unfold boardSup; exact GermKit.G.map₂_g .., GermKit.G.map_g]
  refine (gPred₂_g ..).mpr ((((gPred₂_g ..).mp hl).and ((gPred₂_g ..).mp hr)).mono
    fun s ⟨h1, h2⟩ x hx => ?_)
  obtain ⟨y, rfl⟩ := hx
  have hsurj : (∃ z, Alphabet.channel font Bool false z = y) ∨ (∃ z, Alphabet.channel font Bool true z = y) := by
    obtain ⟨b, z, hz⟩ := Alphabet.channel_surj (s := font) (I := Bool) y
    cases b
    · exact Or.inl ⟨z, hz⟩
    · exact Or.inr ⟨z, hz⟩
  rcases hsurj with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact Finset.mem_union_left _ (h1 ⟨z, rfl⟩)
  · exact Finset.mem_union_right _ (h2 ⟨z, rfl⟩)

end GMarket

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F06b3EngineHit
-- ===== end Conjectures.Bsd.OraclePlateProof.F06b3EngineHit =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.F06b4MintAndHit =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Valid'.tag`, `Valid'.mint`, `Valid'.toll_persist`, `Valid'.hit_iff`,
and `sample'_iff` over `std font` (`F01..F06b3`).

Zero holes, zero custom tactics, zero p283/tainted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Engine/{Generic,Hit}.lean
-/

noncomputable section F06b4MintAndHit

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
open scoped Classical

namespace GMarket

variable {G : Scale} {B : GBudget G} {M : GMarket B} {o : Obs G}

/-- Tag a valid board `D` with expression `x` (`Valid.tag`). -/
def Valid'.tag
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {D : GBoard} (p : M.Valid' o D) {A : Obj.{0}} {x : GExpr A} (hx : B.Good x) : GCard B A :=
  ⟨boardJobs D, x, p.ok hSplice, hx⟩

private theorem mem_board_of_level_eq_next {D : GBoard} {j : GOwner}
    (hl : gLevel j = gNextLevel D) : j ∉ D :=
  fun hm => (gBoard_level_lt hm).ne hl

/-- Minting witness (`Valid.mint`): a vanishing toll pays to mint a fresh owner
delivering `x` against card `F`. -/
theorem Valid'.mint
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    {D : GBoard} (p : M.Valid' o D) {A : Obj.{0}} {r : GSensor A} {F : GCard B A}
    {x : GExpr A} (hr : B.sense r) (hx : B.Good x) (loc : x.On (boardArea D))
    (z : o.Vanish (M.toll r (p.tag hSplice hx) F)) (n : Hy ℕ) :
    M.Ready' o (ownerSocket (F.mint D r x n)) ∧
    M.Silent' o ((F.into (ownerSocket (F.mint D r x n))).lock r x) := by
  let j := F.mint D r x n
  have par : ownerParents j = D := mint_parents F D r x n
  have lvl : gLevel j = gNextLevel D := mint_level F D r x n
  have job : ownerJob j = (F.into (ownerSocket j)).lock r x := mint_job F D r x n
  have miss : j ∉ D := mem_board_of_level_eq_next lvl
  have privateOn : (F.into (ownerSocket j)).On (ownerArea j) :=
    GCard.On.mono (F.on_into (ownerSocket j)) (owner_socket_in j)
  have hD_sub : GPred₂ (· ⊆ ·) D (ownerCluster j) := by
    unfold ownerCluster; rw [par]; exact gBoard_le_sup_left D {j}
  have v : M.Valid' o (ownerCluster j) := by
    refine Valid'.extend (by rw [par]; exact p) ?_
    refine ⟨by rw [par]; exact p.closed,
            by rw [lvl, par]; exact fun _ hm => gBoard_level_lt hm,
            by rw [job]; exact (F.into _).ok_lock hr hx,
            ?_, ?_⟩
    · rw [job]
      exact guard_on_sup.mpr
        ⟨guard_on_mono privateOn.1 (owner_area_in (owner_self_mem j)),
         (guard_expr_see_on r 0 _).mpr (expr_on_sub
           (expr_on_mono privateOn.2 (owner_area_in (owner_self_mem j)))
           (expr_on_mono loc (board_area_mono hD_sub)))⟩
    · rw [par, ownerLocalJob, job,
          privateOn.cut_lock r (expr_on_mono loc (board_area_miss miss)), M.full_into hr]
      have l : (p.tag hSplice hx).On (boardArea D) := ⟨p.place, loc⟩
      rw [M.toll_at hr _ _ (l.mono (board_miss_socket miss))] at z
      exact z
  refine ⟨⟨ownerCluster j, v, owner_socket_sub (owner_self_mem j)⟩,
          ownerCluster j, v, Knows.of_le (v.ok hSplice) ?_⟩
  rw [← job]; exact gBoard_le_jobs (owner_self_mem j)

theorem Valid'.toll_persist
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    (hcostRep : M.PrefixPrices)
    {D E : GBoard} (p : M.Valid' o D) (q : M.Valid' o E) (l : GPred₂ (· ⊆ ·) D E)
    {A : Obj.{0}} {r : GSensor A} {x : GExpr A}
    (hr : B.sense r) (hx : B.Good x) (loc : x.On (boardArea D)) (F : GCard B A) :
    o.Vanish (M.toll r (q.tag hSplice hx) F - M.toll r (p.tag hSplice hx) F) := by
  obtain ⟨i, fresh⟩ := board_fresh E
  have d : (p.tag hSplice hx).On (boardArea D) := ⟨p.place, loc⟩
  have e : (q.tag hSplice hx).On (boardArea E) := ⟨q.place, expr_on_mono loc (board_area_mono l)⟩
  rw [M.toll_at hr _ _ (e.mono fresh),
      M.toll_at hr _ _ ((d.mono (board_area_mono l)).mono fresh),
      sub_sub_sub_cancel_right]
  refine p.persist hSplice q l ((F.into i).ok_lock hr hx) (fun j hj n => ?_) hcostRep
  have hdisj : sockRange i ⊆ (ownerArea j)ᶜ := by
    have hsub := region_subset_trans (owner_area_in hj) fresh
    obtain ⟨k, iv, jv, rfl, rfl⟩ := GermKit.pair_surj i j
    unfold sockRange ownerArea at hsub ⊢
    change GPred₂ (fun U V : Set font.Store => U ⊆ V)
      (GermKit.G.map (fun jv' : font.Owner => {x : font.Store | x.owner = jv'}) (GermKit.g k jv))
      (GermKit.G.map (fun U' : Set font.Store => U'ᶜ)
        (GermKit.G.map (fun fv' : font.Socket => Set.range fv') (GermKit.g k iv))) at hsub
    change GPred₂ (fun U V : Set font.Store => U ⊆ V)
      (GermKit.G.map (fun fv' : font.Socket => Set.range fv') (GermKit.g k iv))
      (GermKit.G.map (fun U' : Set font.Store => U'ᶜ)
        (GermKit.G.map (fun jv' : font.Owner => {x : font.Store | x.owner = jv'}) (GermKit.g k jv)))
    rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g] at hsub
    rw [GermKit.G.map_g, GermKit.G.map_g, GermKit.G.map_g]
    exact (gPred₂_g ..).mpr (((gPred₂_g ..).mp hsub).mono fun _ hk _ hx he => hk he hx)
  exact guard_on_sup.mpr
    ⟨guard_on_mono (F.on_into i).1 hdisj,
     (guard_expr_see_on r 0 _).mpr (expr_on_sub
       (expr_on_mono (F.on_into i).2 hdisj)
       (expr_on_mono loc (board_area_miss n)))⟩

/-- Toll criterion for solvability (`Valid.hit_iff`). -/
theorem Valid'.hit_iff
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    (hcostRep : M.PrefixPrices)
    {D : GBoard} (p : M.Valid' o D) {A : Obj.{0}} {r : GSensor A} {F : GCard B A}
    {x : GExpr A} (hr : B.sense r) (hx : B.Good x) (loc : x.On (boardArea D)) :
    M.Hit' o r F x ↔ o.Vanish (M.toll r (p.tag hSplice hx) F) := by
  constructor
  · rintro ⟨u, ⟨E, t, a⟩, g, e⟩
    have q := p.sup t
    have hA : M.Action (boardArea (boardSup D E)) u :=
      Action.mono a (board_area_mono (gBoard_le_sup_right D E))
    have hl : x.On (boardArea (boardSup D E)) :=
      expr_on_mono loc (board_area_mono (gBoard_le_sup_left D E))
    have z : o.Vanish (M.toll r (q.tag hSplice hx) F) := by
      obtain ⟨i, fresh⟩ := board_fresh (boardSup D E)
      have inside : (q.tag hSplice hx).On (boardArea (boardSup D E)) := ⟨q.place, hl⟩
      exact toll_free (inside.mono fresh) (Action.mono hA fresh)
        (g.knows hSplice hcostRep q (hA.on_load F.g))
        (e.knows hSplice hcostRep q ((guard_expr_see_on r 0 _).mpr (expr_on_sub (hA.inside F.x) hl)))
    have hper := p.toll_persist hSplice hcostRep q (gBoard_le_sup_left D E) hr hx loc F
    have heq : M.toll r (p.tag hSplice hx) F =
        M.toll r (q.tag hSplice hx) F - (M.toll r (q.tag hSplice hx) F - M.toll r (p.tag hSplice hx) F) := by ring
    rw [heq]; exact vanish_sub z hper
  · intro z
    obtain ⟨f, h⟩ := p.mint hSplice hr hx loc z 0
    exact ⟨plug (ownerSocket (F.mint D r x 0)), f.plays, h.fst, h.snd⟩

theorem sample'_iff
    (hSplice : ∀ {D' : GBoard}, gFinLight G D' →
      (∀ j : GOwner, j ∈ D' → B.Ok (ownerJob j)) → B.Ok (boardJobs D'))
    (hcostRep : M.PrefixPrices)
    {g h : GGuard} (hg : B.Ok g) (hh : B.Ok h) :
    M.Silent' o (opLoad (plug (sample g)) h) ↔ M.Knows o g h := by
  refine ⟨fun p => ⟨hg, hh, ?_⟩, fun p => (silent'_sample hg).trans (p.inPlug (sample g))⟩
  have e := (p.knows hSplice hcostRep (valid'_seed hg)
    (guard_on_mono (guard_on_post h (sample g) 0) (owner_socket_sub (by
      obtain ⟨k, jv, hjv⟩ := GermKit.g_surj _ (seed g)
      rw [← hjv]
      change GPred₂ (fun d o => o ∈ d) (GermKit.G.map ({·}) (GermKit.g k jv)) (GermKit.g k jv)
      rw [GermKit.G.map_g]; exact (gPred₂_g ..).mpr (Eventually.of_forall fun _ => Finset.mem_singleton_self _))))).approx
  rw [board_jobs_only, seed_job, ← opLoad_sup, M.inPlug (B.ok_sup hg hh), M.inPlug hg] at e
  exact e

end GMarket

end Conjectures.Bsd.OraclePlateProof.StdEngine

end F06b4MintAndHit
-- ===== end Conjectures.Bsd.OraclePlateProof.F06b4MintAndHit =====
