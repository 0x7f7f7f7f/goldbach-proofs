import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC04FixedDefs
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC05FuseCore
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC00ShowTheoryParts
import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed

section FsCharged

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Charged plate, local clearance, evaluation pass, and cumulative bite estimates
for `ShowCurtain` (`AreaDense`), anchored directly on `CoreFixed`, `PlateFullFixed`,
and `scriptGFixed`.

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/TapeFull/Bridge.lean
- OAI/NumberTheory/ShaFiniteness/Fs/{Flow,Tilt,Width,Quote,Charge,Guard,RedSplit,Adjust,Step,Pass,PassEv,Charged,Paid,Bite}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Stage Stage.Obj Tower WC

/-! ## Charging, Guard, Pass & Cumulative Bite -/

section ChargedSquare
variable {D : Script} [TapeTheoryFull]

def scGuard (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) (s : S.menu)
    (m : Move D.K S.tape.Cut) (u : FinPlace D.K) : (S.slot s).obj.Cut :=
  view s m.X ⊔ ((S.slot s).pr {σ | scHere D u σ ≠ m.v}).range

def scAdjust (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) (u : FinPlace D.K)
    (L : ((S.slot s).loc u).Lat) : ((S.slot s).loc u).Lat :=
  List.foldr (fun m M => if u.1 = m.v.1
    then TapeFull.subPart ((S.slot s).red u (scGuard S view s m u)) M
      (boardShift (S.slot s).toBoard u m.d M)
    else M) L B

@[simp] theorem scAdjust_nil (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (s : S.menu) (u : FinPlace D.K) (L : ((S.slot s).loc u).Lat) :
    scAdjust S view [] s u L = L := rfl

theorem scAdjust_cons (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) (m : Move D.K S.tape.Cut) (u : FinPlace D.K)
    (L : ((S.slot s).loc u).Lat) :
    scAdjust S view (m :: B) s u L =
      if u.1 = m.v.1 then
        TapeFull.subPart ((S.slot s).red u (scGuard S view s m u))
          (scAdjust S view B s u L)
          (boardShift (S.slot s).toBoard u m.d (scAdjust S view B s u L))
      else scAdjust S view B s u L := rfl

theorem scAdjust_fin (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) :
    ∀ᶠ u in cofinite, ∀ L, scAdjust S view B s u L = L := by
  induction B with
  | nil => simp
  | cons m B ih =>
    filter_upwards [eventually_fst_ne D m.v.1, ih] with u hu he L
    rw [scAdjust_cons, ite_eq_right hu, he]

def scBases (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) : (S.slot s).Bases :=
  fun u => scAdjust S view B s u ((S.slot s).base u)

theorem scBases_fin (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) :
    ∀ᶠ u in cofinite, scBases S view B s u = (S.slot s).base u :=
  (scAdjust_fin S view B s).mono fun _ h => h _

def scCharged (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) (w : ℝ) : S.W.Bundle :=
  ((S.slot s).can w).modify (scBases S view B s) (scBases_fin S view B s)

theorem scAdjust_eq (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) (u : FinPlace D.K)
    (h : B.At (fun v => v.1 ≠ u.1)) (L) :
    scAdjust S view B s u L = L := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    rw [scAdjust_cons, ite_eq_right (Ne.symm (h m (List.mem_cons_self ..))),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem scBases_cons (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) (m : Move D.K S.tape.Cut) (u : FinPlace D.K) :
    scBases S view (m :: B) s u =
      if u.1 = m.v.1 then
        TapeFull.subPart ((S.slot s).red u (scGuard S view s m u))
          (scBases S view B s u)
          (boardShift (S.slot s).toBoard u m.d (scBases S view B s u))
      else scBases S view B s u := rfl

theorem scBases_cons_mem (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) (m : Move D.K S.tape.Cut) (u : FinPlace D.K) {x}
    (hx : x ∈ scBases S view B s u)
    (hx' : x ∈ (S.slot s).red u (scGuard S view s m u)) :
    x ∈ scBases S view (m :: B) s u := by
  rw [scBases_cons]
  split_ifs
  · exact fsChargedAux_subPart_mem_of_mem hx hx'
  · exact hx

structure ScCurrent (S : SquareFull D)
    (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) : Prop where
  core : CoreFixed S Good view
  active : B.Active
  good : B.On Good

structure ScReady (S : SquareFull D)
    (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) : Prop extends ScCurrent S Good view B where
  small : B.On S.tape.Small
  cover : B.On fun X => ∀ s w, (S.ev s w).map (S.tape.sat X w) ≤ view s X

theorem sc_good_charged (S : SquareFull D) (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
    (B : S.tape.Hist) (s : S.menu) (w : ℝ) {X} :
    (scCharged S view B s w).Good X ↔ ((S.slot s).can 0).Good X :=
  (Bundle.good_modify _).trans (plate_good_can (S.slot s) w)

private theorem sc_ortho_pr (S : SquareFull D) (s : S.menu) :
    Ortho (fun σ : D.Br => (S.slot s).pr {σ}) ∧
      ∑ σ : D.Br, (S.slot s).pr {σ} = (S.slot s).obj.id := by
  constructor
  · refine ⟨fun σ => ?_, fun {σ τ} hne => ?_⟩
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = _
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {σ}), sc_proj_sq]
    · change ((S.slot s).act (scriptProj D {σ})).comp _ = 0
      rw [← (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ}),
        sc_proj_mul_singleton,
        ite_eq_right (show τ ∉ ({σ} : Set D.Br) from Ne.symm hne)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
  · classical
    have a : ∀ F : Finset D.Br, scriptBopRat D (∑ σ ∈ F, scriptProj D {σ}) ∧
        (S.slot s).act (∑ σ ∈ F, scriptProj D {σ}) = ∑ σ ∈ F, (S.slot s).pr {σ} := fun F => by
      induction F using Finset.induction_on with
      | empty =>
        exact ⟨by simp; exact fun _ => op_rat_zero, by
          simp; have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
          exact left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])⟩
      | @insert a F ha ihF =>
        have hr : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          simp only [Pi.add_apply, Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ = a
          · have hz : ∑ σ ∈ F, (if τ = σ then (1 : D.R) else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => ite_eq_right fun e => ha (by rw [← hτ, e]; exact hb)
            rw [ite_eq_left hτ, hz, add_zero]; exact op_rat_one
          · rw [ite_eq_right hτ, zero_add]
            simpa only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff] using ihF.1 τ
        refine ⟨by rw [Finset.sum_insert ha]; exact hr, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          (S.slot s).act_add (sc_rat_proj D {a}) ihF.1, ihF.2]
    have h := (a Finset.univ).2
    rw [sc_sum_proj, (S.slot s).act_one] at h; exact h.symm

private theorem sc_view_eq_iSup_branch {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X) :
    view s X = ⨆ σ : D.Br, (S.slot s).branch σ (view s X) := by
  classical
  obtain ⟨hortho, hsum⟩ := sc_ortho_pr S s
  have hle : (⨆ σ : D.Br, (S.slot s).branch σ (view s X)) ≤ view s X :=
    iSup_le (H.split s hx)
  refine (eq_of_len_eq hle ?_).symm
  have hsum_len := hortho.len_eq_sum hsum (H.split s hx)
  have hge : ∑ σ : D.Br, len ((S.slot s).branch σ (view s X)) ≤
      len (⨆ σ : D.Br, (S.slot s).branch σ (view s X)) := by
    let F := (Finset.univ : Finset D.Br)
    suffices ∀ (A : Finset D.Br),
        ∑ σ ∈ A, len ((S.slot s).branch σ (view s X)) ≤
          len (⨆ σ ∈ A, (S.slot s).branch σ (view s X)) by
      have h := this F
      have hsup : (⨆ σ ∈ F, (S.slot s).branch σ (view s X)) = ⨆ σ : D.Br, (S.slot s).branch σ (view s X) :=
        le_antisymm (iSup₂_le fun σ _ => le_iSup (fun τ => (S.slot s).branch τ (view s X)) σ)
          (iSup_le fun σ => le_iSup₂ (f := fun τ _ => (S.slot s).branch τ (view s X)) σ (Finset.mem_univ σ))
      rwa [hsup] at h
    intro A
    induction A using Finset.induction_on with
    | empty => simp [Cut.len_bot]
    | @insert a A ha ihA =>
      rw [Finset.sum_insert ha, Finset.iSup_insert]
      have hdisj : (S.slot s).branch a (view s X) ⊓
          (⨆ σ ∈ A, (S.slot s).branch σ (view s X)) = ⊥ := by
        refine le_bot_iff.mp fun z hz => ?_
        have h1 : z ∈ ((S.slot s).pr {a}).range := ((S.slot s).pr {a}).map_le_range _ hz.1
        obtain ⟨x, _, hx⟩ := h1
        have hpa : (S.slot s).pr {a} z = z := by
          rw [← hx]; exact DFunLike.congr_fun (hortho.sq a) x
        have h2 : (S.slot s).pr {a} z = 0 := by
          have hsub : (⨆ σ ∈ A, (S.slot s).branch σ (view s X)) ≤ ((S.slot s).pr {a}).ker :=
            iSup₂_le fun σ hσ => fun w hw => by
              obtain ⟨y, _, hy⟩ := ((S.slot s).pr {σ}).map_le_range _ hw
              have hne : a ≠ σ := fun e => ha (e ▸ hσ)
              exact Hom.mem_ker.mpr (by rw [← hy]; exact DFunLike.congr_fun (hortho.mul hne) y)
          exact Hom.mem_ker.mp (hsub hz.2)
        rw [← hpa, h2]; rfl
      have hmod := len_val ((S.slot s).branch a (view s X))
        (⨆ σ ∈ A, (S.slot s).branch σ (view s X))
      rw [hdisj, Cut.len_bot, zero_add] at hmod
      linarith
  exact le_antisymm (len_mono hle) (hsum_len.le.trans hge)

private theorem sc_view_stable_pow {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    (q : Nat.Primes) (d : ℝ) :
    ((S.slot s).vert (scriptPow D q d)).Stable (view s X) := by
  change ((S.slot s).vert (scriptPow D q d)).map (view s X) ≤ view s X
  rw [sc_view_eq_iSup_branch H s hx, Hom.map_iSup]
  refine iSup_le fun σ => ?_
  have hst := (H.cal_branch s σ hx).stable q d
  exact hst.trans (le_iSup (fun τ => (S.slot s).branch τ (view s X)) σ)

private theorem sc_view_stable_good_scalar {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {X : S.tape.Cut} (hx : Good X)
    {f : D.R} (hf : Op.Good D.n f) (hs : OpScalar f) :
    ((S.slot s).vert f).Stable (view s X) := by
  have hst := S.tape_valid.stable_scalar (op_good_rat hf) hs (H.adm hx)
  have hsg := (H.show_grade s hx hx hf).2
  rw [sup_eq_right.mpr hst] at hsg
  exact le_sup_left.trans_eq hsg.symm

private theorem scCurrent_hot_adjust_bop {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : FinPlace D.K) {T : D.Bop}
    (ht : scriptBopRat D T)
    (hcomm_pow : ∀ d : ℝ, ((S.slot s).hot u T).comp ((S.slot s).power u d) =
      ((S.slot s).power u d).comp ((S.slot s).hot u T))
    (hstab_view : ∀ m ∈ B, ((S.slot s).act T).map (view s m.X) ≤ view s m.X)
    {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u T).Sends L K) :
    ((S.slot s).hot u T).Sends (scAdjust S view B s u L) (scAdjust S view B s u K) := by
  induction B with
  | nil => exact hL
  | cons m B ih =>
    have ih' := ih ⟨H.core, fun a ha => H.active a (List.mem_cons_of_mem _ ha),
        fun a ha => H.good a (List.mem_cons_of_mem _ ha)⟩
      (fun a ha => hstab_view a (List.mem_cons_of_mem _ ha))
    rw [scAdjust_cons, scAdjust_cons]
    split_ifs
    · intro x hx
      have hstab : ((S.slot s).act T).map (scGuard S view s m u) ≤ scGuard S view s m u := by
        rw [scGuard, Hom.map_sup]
        refine sup_le ((hstab_view m (List.mem_cons_self ..)).trans le_sup_left) ?_
        change ((S.slot s).act T).map (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range) ≤ _
        rw [Hom.range, ← Hom.comp_map]
        have hm1 := (S.slot s).act_mul ht (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
        have hm2 := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v}) ht
        have hce : T * scriptProj D {τ | scHere D u τ ≠ m.v} =
            scriptProj D {τ | scHere D u τ ≠ m.v} * T := by
          funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
        rw [← hm1, hce, hm2, Hom.comp_map]
        exact (((S.slot s).pr _).map_mono le_top).trans le_sup_right
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine AddSubgroup.mem_sup.mpr ⟨_, ⟨ih' ha.1,
        ((S.slot s).sync ht 0 0 u).carries hstab ha.2⟩, _, ?_, by rw [map_add]⟩
      change (S.slot s).power u (-m.d) ((S.slot s).hot u T b) ∈ scAdjust S view B s u K
      have hc := DFunLike.congr_fun (hcomm_pow (-m.d)) b
      dsimp only [Tower.Hom.comp_apply] at hc
      rw [← hc]
      exact ih' hb
    · exact ih'

private theorem scCurrent_hot_adjust_pow {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : FinPlace D.K)
    (q : Nat.Primes) (d : ℝ) {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u (scriptLift D (scriptPow D q d))).Sends L K) :
    ((S.slot s).hot u (scriptLift D (scriptPow D q d))).Sends
      (scAdjust S view B s u L) (scAdjust S view B s u K) :=
  scCurrent_hot_adjust_bop H s u (sc_rat_lift D (sc_rat_pow D q d))
    (fun e => by
      rw [Board.power,
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D q d))
            (sc_rat_lift D (sc_rat_pow D u.1 e)),
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 e))
            (sc_rat_lift D (sc_rat_pow D q d))]
      congr 1; funext σ; exact (sc_scalar_commute D (sc_scalar_pow D q d) _).eq)
    (fun m hm => sc_view_stable_pow H.core s (H.good m hm) q d) hL

private theorem scCurrent_hot_adjust_good_scalar {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : FinPlace D.K)
    {f : D.R} (hf : Op.Good D.n f) (hs : OpScalar f)
    {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u (scriptLift D f)).Sends L K) :
    ((S.slot s).hot u (scriptLift D f)).Sends
      (scAdjust S view B s u L) (scAdjust S view B s u K) :=
  scCurrent_hot_adjust_bop H s u (sc_rat_lift D (op_good_rat hf))
    (fun e => by
      rw [Board.power,
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (op_good_rat hf))
            (sc_rat_lift D (sc_rat_pow D u.1 e)),
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 e))
            (sc_rat_lift D (op_good_rat hf))]
      congr 1; funext σ; exact (sc_scalar_commute D hs _).eq)
    (fun m hm => by
      have hst := S.tape_valid.stable_scalar (op_good_rat hf) hs (H.core.adm (H.good m hm))
      have hsg := (H.core.show_grade s (H.good m hm) (H.good m hm) hf).2
      rw [sup_eq_right.mpr hst] at hsg
      exact le_sup_left.trans_eq hsg.symm) hL

private theorem scCurrent_hot_adjust_proj {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : FinPlace D.K) (σ : D.Br)
    {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u (scriptProj D {σ})).Sends L K) :
    ((S.slot s).hot u (scriptProj D {σ})).Sends
      (scAdjust S view B s u L) (scAdjust S view B s u K) :=
  scCurrent_hot_adjust_bop H s u (sc_rat_proj D {σ})
    (fun e => by
      rw [Board.power,
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ})
            (sc_rat_lift D (sc_rat_pow D u.1 e)),
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 e))
            (sc_rat_proj D {σ})]
      congr 1; funext τ; exact (sc_scalar_commute D (sc_scalar_pow D u.1 e) _).eq.symm)
    (fun m hm => H.core.split s (H.good m hm) σ) hL

private theorem scCurrent_hot_adjust_proj_pow_f {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (u : FinPlace D.K) (σ : D.Br)
    {d : ℝ} {f : D.R} (hf : Op.Good D.n f) (hs : OpScalar f)
    {L K : ((S.slot s).loc u).Lat}
    (hL : ((S.slot s).hot u (scriptProj D {σ} * scriptLift D (scriptPow D u.1 (-d) * f))).Sends L K) :
    ((S.slot s).hot u (scriptProj D {σ} * scriptLift D (scriptPow D u.1 (-d) * f))).Sends
      (scAdjust S view B s u L) (scAdjust S view B s u K) := by
  let T : D.Bop := scriptProj D {σ} * scriptLift D (scriptPow D u.1 (-d) * f)
  have ht : scriptBopRat D T := fun τ =>
    op_rat_mul (sc_rat_proj D {σ} τ) (op_rat_mul (sc_rat_pow D u.1 (-d)) (op_good_rat hf))
  refine scCurrent_hot_adjust_bop H s u ht (fun e => ?_) (fun m hm => ?_) hL
  · rw [Board.power,
      ← board_hot_mul (S.slot s).toBoard u ht (sc_rat_lift D (sc_rat_pow D u.1 e)),
      ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 e)) ht]
    congr 1; funext τ; exact (sc_scalar_commute D (sc_scalar_pow D u.1 e) _).eq.symm
  · change ((S.slot s).act (scriptProj D {σ} *
        (scriptLift D (scriptPow D u.1 (-d)) * scriptLift D f))).map (view s m.X) ≤ view s m.X
    have hmul_bop := (S.slot s).act_mul (sc_rat_proj D {σ})
      (fun _ => op_rat_mul (sc_rat_pow D u.1 (-d)) (op_good_rat hf))
    have hmul_lif := (S.slot s).act_mul (sc_rat_lift D (sc_rat_pow D u.1 (-d)))
      (sc_rat_lift D (op_good_rat hf))
    have heq_bop : scriptProj D {σ} * (scriptLift D (scriptPow D u.1 (-d)) * scriptLift D f) =
        scriptProj D {σ} * fun _ => scriptPow D u.1 (-d) * f := rfl
    have heq_lif : ((S.slot s).act fun _ => scriptPow D u.1 (-d) * f) =
        ((S.slot s).act (scriptLift D (scriptPow D u.1 (-d)))).comp
          ((S.slot s).act (scriptLift D f)) := hmul_lif
    rw [heq_bop, hmul_bop, heq_lif, Hom.comp_map, Hom.comp_map]
    have h1 : ((S.slot s).vert f).map (view s m.X) ≤ view s m.X := by
      have hst := S.tape_valid.stable_scalar (op_good_rat hf) hs (H.core.adm (H.good m hm))
      have hsg := (H.core.show_grade s (H.good m hm) (H.good m hm) hf).2
      rw [sup_eq_right.mpr hst] at hsg
      exact le_sup_left.trans_eq hsg.symm
    have h2 := sc_view_stable_pow H.core s (H.good m hm) u.1 (-d)
    exact ((S.slot s).pr {σ}).map_mono (((S.slot s).vert _).map_mono h1 |>.trans h2)
      |>.trans (H.core.split s (H.good m hm) σ)

/-! ### Pass predicate (`Fs/Pass.lean`) -/

def wcPass {V : Type} {wt : V → ℝ} {W : WC wt} (A : W.Bundle) (v : V)
    {T : Tower (W.motion v)} (g : Tower.Hom (A.loc v) T) (L : T.Lat)
    (X : A.obj.Cut) : Prop :=
  ∀ ⦃x⦄, x ∈ A.base v → x ∈ A.red v X → g x ∈ L

theorem wc_pass_iff {V : Type} {wt : V → ℝ} {W : WC wt} (A : W.Bundle) (v : V)
    {T : Tower (W.motion v)} (g : Tower.Hom (A.loc v) T) (L : T.Lat)
    {d : ℝ} {M : T.Lat} (ha : g.Sends (A.base v) M) (hb : g.Sends ((A.base v).down d) L)
    (X : A.obj.Cut) :
    wcPass A v g L X ↔ A.trace v d X ≤ (g.win ha hb).ker := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hy
    change (g.win ha hb) ((A.base v).cls ((A.base v).down d) x) = 0
    rw [Tower.Hom.win_cls, Lat.cls_eq_zero]
    exact h x.property hx
  · intro h x hx hX
    have k := h (Sub.mem_cut.mpr ⟨⟨x, hx⟩, hX, rfl⟩)
    change (g.win ha hb) ((A.base v).cls ((A.base v).down d) ⟨x, hx⟩) = 0 at k
    rw [Tower.Hom.win_cls, Lat.cls_eq_zero] at k
    exact k

theorem wc_isClosed_pass {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    (A : W.Bundle) (v : V) {T : Tower (W.motion v)} (g : Tower.Hom (A.loc v) T) (L : T.Lat) :
    IsClosed {X | wcPass A v g L X} := by
  obtain ⟨b, hb⟩ := g.sends_tail (A.base v)
  obtain ⟨d, _, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((T.tail b).ev_down_le L)).exists
  have hb' : g.Sends ((A.base v).down d) L := (hb.down d).mono le_rfl h
  have heq : {X | wcPass A v g L X} = {X | gap (A.trace v d X) (g.win hb hb').ker = 0} := by
    ext X
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, wc_pass_iff A v g L hb hb']
    exact gap_eq_zero.symm
  rw [heq]
  exact isClosed_eq ((continuous_gap.comp ((wc_continuous_cut_red A v ..).prodMk continuous_const))) continuous_const

theorem wc_pass_grade {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {v : V} {T : Tower (W.motion v)} {L : T.Lat}
    {g : Tower.Hom (B.loc v) T} {f : Obj.Hom A.obj B.obj} {k : Tower.Hom (A.loc v) (B.loc v)}
    {X : A.obj.Cut} {Y : B.obj.Cut}
    (a : A.Semistable) (b : B.Semistable) (i : A.Integral B f) (p : A.Spec B f v k)
    (hx : A.Neutral X) (hy : B.Neutral Y)
    (h : wcPass A v (g.comp k) L X) (h' : wcPass B v g L Y) :
    wcPass B v g L (f.map X ⊔ Y) := by
  obtain ⟨c, hc⟩ := g.sends_tail (B.base v)
  obtain ⟨d, hd, hle⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((T.tail c).ev_down_le L)).exists
  have hb' : g.Sends ((B.base v).down d) L := (hc.down d).mono le_rfl hle
  rw [wc_pass_iff B v g L hc hb', (wc_neutral_trace_grade a b i p hx hy hd).2]
  refine sup_le ?_ ((wc_pass_iff B v g L hc hb' Y).mp h')
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hy
  change (g.win hc hb') ((p.bar d) ((A.base v).cls ((A.base v).down d) x)) = 0
  rw [show (p.bar d) ((A.base v).cls ((A.base v).down d) x) =
      (B.base v).cls ((B.base v).down d) ⟨k x.1, p.sends x.2⟩ from k.win_cls ..,
    Tower.Hom.win_cls, Lat.cls_eq_zero]
  exact h x.property hx

/-! ### `scCurrent_mass_charged` (`Fs/Paid.lean` + `Fs/Bite.lean`) -/

private theorem core_sum_gap_guard {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {m : Move D.K S.tape.Cut}
    (hm : Good m.X) {X : (S.slot s).obj.Cut} (hx : (S.slot s).Split X) (c : ℝ) :
    ∑ u ∈ sc_fiber D m.v.1, scriptWt D u * (c * gap X (scGuard S view s m u)) =
      VPlaceWeight m.v.2 * (c * gap X (view s m.X)) := by
  classical
  obtain ⟨hortho, hsum_pr⟩ := sc_ortho_pr S s
  have hbr_guard : ∀ u σ, (S.slot s).branch σ (scGuard S view s m u) =
      if scHere D u σ = m.v then (S.slot s).branch σ (view s m.X)
      else (S.slot s).branch σ ⊤ := fun u σ => by
    rw [scGuard, BAction.branch, Hom.map_sup, Hom.range,
      ← Hom.comp_map ((S.slot s).pr {σ}) ((S.slot s).pr {τ | scHere D u τ ≠ m.v})]
    have hm' := (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
    have hcomm_p : scriptProj D {σ} * scriptProj D {τ | scHere D u τ ≠ m.v} =
        scriptProj D {τ | scHere D u τ ≠ m.v} * scriptProj D {σ} := by
      funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
    rw [← hm', hcomm_p, sc_proj_mul_singleton]
    by_cases h : scHere D u σ = m.v
    · rw [ite_eq_right (show σ ∉ {τ | scHere D u τ ≠ m.v} from not_not.mpr h)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      have hz : (S.slot s).act 0 = 0 :=
        left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
      rw [hz, Hom.zero_map, sup_bot_eq, ite_eq_left h]; rfl
    · rw [ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h), ite_eq_right h]
      exact sup_eq_right.mpr (((S.slot s).pr {σ}).map_mono le_top)
  have hgap_v : gap X (view s m.X) =
      ∑ σ : D.Br, gap ((S.slot s).branch σ X) ((S.slot s).branch σ (view s m.X)) :=
    hortho.gap_eq_sum hsum_pr hx (H.split s hm)
  have hgap_g : ∀ u, gap X (scGuard S view s m u) =
      ∑ σ : D.Br, gap ((S.slot s).branch σ X) ((S.slot s).branch σ (scGuard S view s m u)) :=
    fun u => hortho.gap_eq_sum hsum_pr hx fun σ => by
      change (S.slot s).branch σ (scGuard S view s m u) ≤ scGuard S view s m u
      rw [hbr_guard]; split_ifs with h
      · exact (H.split s hm σ).trans le_sup_left
      · have hle : ((S.slot s).pr {σ}).range ≤
            ((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range := by
          rw [Hom.range, Hom.range,
            show ((S.slot s).pr {σ}).map ⊤ =
              (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).comp ((S.slot s).pr {σ})).map ⊤ by
              have hm' := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
                (sc_rat_proj D {σ})
              rw [← hm', sc_proj_mul_singleton,
                ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h)]]
          exact (Hom.comp_map _ _ _).le.trans (((S.slot s).pr _).map_mono le_top)
        exact (((S.slot s).pr {σ}).map_mono le_top).trans (hle.trans le_sup_right)
  rw [hgap_v]
  simp only [hgap_g, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← sum_sc_here D σ m.v (c * gap ((S.slot s).branch σ X) ((S.slot s).branch σ (view s m.X)))]
  refine Finset.sum_congr rfl fun u _ => congrArg (scriptWt D u * ·) ?_
  rw [hbr_guard]
  split_ifs
  · rfl
  · rw [BAction.branch, BAction.branch,
      gap_eq_zero.mpr (((S.slot s).pr {σ}).map_mono le_top), mul_zero]

private theorem sc_guard_idx_shift {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {m : Move D.K S.tape.Cut}
    (hm : Good m.X) (u : FinPlace D.K) (hu : Unram D.K u.1)
    {L : ((S.slot s).loc u).Lat}
    (hL : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends L L) (d : ℝ) :
    ((S.slot s).red u (scGuard S view s m u)).idx L (boardShift (S.slot s).toBoard u d L) =
      s.val.rate * len (scGuard S view s m u) * d := by
  classical
  let K := boardShift (S.slot s).toBoard u d L
  have hK : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends K K := fun σ x hx => by
    change (S.slot s).power u (-d) ((S.slot s).hot u (scriptProj D {σ}) x) ∈ L
    have hc : ((S.slot s).power u (-d)).comp ((S.slot s).hot u (scriptProj D {σ})) =
        ((S.slot s).hot u (scriptProj D {σ})).comp ((S.slot s).power u (-d)) := by
      rw [Board.power,
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 (-d))) (sc_rat_proj D {σ}),
        ← board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_lift D (sc_rat_pow D u.1 (-d)))]
      congr 1; funext τ; exact (sc_scalar_commute D (sc_scalar_pow D u.1 (-d)) _).eq
    rw [show ((S.slot s).power u (-d)) (((S.slot s).hot u (scriptProj D {σ})) x) =
      ((S.slot s).hot u (scriptProj D {σ})) (((S.slot s).power u (-d)) x) from DFunLike.congr_fun hc x]
    exact hL σ hx
  have hbr_guard : ∀ σ, (S.slot s).branch σ (scGuard S view s m u) =
      if scHere D u σ = m.v then (S.slot s).branch σ (view s m.X)
      else (S.slot s).branch σ ⊤ := fun σ => by
    rw [scGuard, BAction.branch, Hom.map_sup, Hom.range,
      ← Hom.comp_map ((S.slot s).pr {σ}) ((S.slot s).pr {τ | scHere D u τ ≠ m.v})]
    have hm' := (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
    have hcomm_p : scriptProj D {σ} * scriptProj D {τ | scHere D u τ ≠ m.v} =
        scriptProj D {τ | scHere D u τ ≠ m.v} * scriptProj D {σ} := by
      funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
    rw [← hm', hcomm_p, sc_proj_mul_singleton]
    by_cases h : scHere D u σ = m.v
    · rw [ite_eq_right (show σ ∉ {τ | scHere D u τ ≠ m.v} from not_not.mpr h)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      have hz : (S.slot s).act 0 = 0 :=
        left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
      rw [hz, Hom.zero_map, sup_bot_eq, ite_eq_left h]; rfl
    · rw [ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h), ite_eq_right h]
      exact sup_eq_right.mpr (((S.slot s).pr {σ}).map_mono le_top)
  obtain ⟨hortho, hsum_pr⟩ := sc_ortho_pr S s
  have hview_top : view s ⊤ = ⊤ := by
    have hlen_vt : len (view s ⊤) = (S.slot s).obj.vol := by
      rw [hortho.len_eq_sum hsum_pr (H.split s H.top),
        show (∑ σ : D.Br, len (((S.slot s).pr {σ}).map (view s ⊤))) =
            ∑ _ : D.Br, s.val.width / scriptGFixed D * len (⊤ : S.tape.Cut) from
          Finset.sum_congr rfl fun σ _ => H.len_branch s σ H.top,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_br_eq_scriptGFixed,
        tape_len_top S.tape S.tape_valid, mul_one, S.slot_vol]
      field_simp [(scriptGFixed_pos D).ne']
    have hgap0 : gap ⊤ (view s ⊤) = 0 := by rw [gap, top_inf_eq, Obj.len_top, hlen_vt, sub_self]
    exact le_antisymm le_top (gap_eq_zero.mp hgap0)
  have hsplit_g : (S.slot s).Split (scGuard S view s m u) := fun σ => by
    change (S.slot s).branch σ (scGuard S view s m u) ≤ scGuard S view s m u
    rw [hbr_guard]; split_ifs with h
    · exact (H.split s hm σ).trans le_sup_left
    · have hle : ((S.slot s).pr {σ}).range ≤
          ((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range := by
        rw [Hom.range, Hom.range,
          show ((S.slot s).pr {σ}).map ⊤ =
            (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).comp ((S.slot s).pr {σ})).map ⊤ by
            have hm' := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
              (sc_rat_proj D {σ})
            rw [← hm', sc_proj_mul_singleton D {τ | scHere D u τ ≠ m.v} σ,
              ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h)]]
        exact (Hom.comp_map _ _ _).le.trans (((S.slot s).pr _).map_mono le_top)
      exact (((S.slot s).pr {σ}).map_mono le_top).trans (hle.trans le_sup_right)
  have hbr_cal : ∀ σ, (S.slot s).Cal ((S.slot s).branch σ (scGuard S view s m u)) := fun σ => by
    rw [hbr_guard]; split_ifs
    · exact H.cal_branch s σ hm
    · simpa only [hview_top] using H.cal_branch s σ H.top
  have hlen_split : ∀ (A B : ((S.slot s).loc u).Lat)
      (hA : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends A A)
      (hB : ∀ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})).Sends B B),
      len (((S.slot s).red u (scGuard S view s m u)).cut A B) =
        ∑ σ : D.Br, len (((S.slot s).red u ((S.slot s).branch σ (scGuard S view s m u))).cut A B) := by
    intro A B hA hB
    let p : D.Br → Obj.Hom (A.window B) (A.window B) := fun σ =>
      ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
    have hmul_p : ∀ σ τ, ((S.slot s).hot u (scriptProj D {σ})).comp
        ((S.slot s).hot u (scriptProj D {τ})) =
        (S.slot s).hot u (scriptProj D {σ} * scriptProj D {τ}) := fun σ τ =>
      (board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_proj D {τ})).symm
    have hsum_hot : ∀ (F : Finset D.Br) (z : ((S.slot s).loc u).α),
        (S.slot s).hot u (∑ σ ∈ F, scriptProj D {σ}) z =
          ∑ σ ∈ F, (S.slot s).hot u (scriptProj D {σ}) z := fun F z => by
      induction F using Finset.induction_on with
      | empty =>
        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
        rw [Finset.sum_empty, Finset.sum_empty]
        exact DFunLike.congr_fun (left_eq_add.mp (by rw [← board_hot_add (S.slot s).toBoard u h0 h0 (by simpa only [add_zero] using h0), add_zero])) z
      | @insert a F ha ihF =>
        have hrat_F : scriptBopRat D (∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ ∈ F
          · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
          · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
        have hrat_ins : scriptBopRat D (scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ}) := fun τ => by
          have heq_ins : scriptProj D {a} + ∑ σ ∈ F, scriptProj D {σ} =
              ∑ σ ∈ insert a F, scriptProj D {σ} := (Finset.sum_insert ha).symm
          rw [heq_ins]
          simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hτ : τ ∈ insert a F
          · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb)) (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
          · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          board_hot_add (S.slot s).toBoard u (sc_rat_proj D {a}) hrat_F hrat_ins]
        change (S.slot s).hot u (scriptProj D {a}) z + (S.slot s).hot u (∑ σ ∈ F, scriptProj D {σ}) z = _
        rw [ihF]
    have hsum_hot_apply : ∀ z : ((S.slot s).loc u).α,
        ∑ σ : D.Br, ((S.slot s).hot u (scriptProj D {σ})) z = z := fun z => by
      have h1 := hsum_hot Finset.univ z
      rw [sc_sum_proj] at h1
      have hhot_one : (S.slot s).hot u 1 = ((S.slot s).loc u).id := by
        have hsync := (S.slot s).sync (fun _ => op_rat_one) 0 0 u
        rw [show (S.slot s).act (fun _ => 1) = (S.slot s).obj.id from (S.slot s).act_one] at hsync
        exact DFunLike.ext _ _ fun a =>
          ((board_sync_id (S.slot s).toBoard u 0 0 a ((S.slot s).hot u 1 a)).mp
            ((hsync a ((S.slot s).hot u 1 a)).mpr rfl)).symm
      rw [hhot_one] at h1
      exact h1.symm
    have hpo : Ortho p :=
      ⟨fun σ => DFunLike.ext _ _ fun y => by
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
          (((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x)) = _
        rw [Tower.Hom.win_cls, Tower.Hom.win_cls]
        refine congrArg (A.cls B) (Subtype.ext ?_)
        have hsq : scriptProj D {σ} * scriptProj D {σ} = scriptProj D {σ} := by
          funext ρ; simp only [Pi.mul_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hρ : ρ = σ <;> simp [hρ]
        exact DFunLike.congr_fun ((hmul_p σ σ).trans (congrArg ((S.slot s).hot u) hsq)) x.1,
       fun {σ τ} hne => DFunLike.ext _ _ fun y => by
        obtain ⟨x, rfl⟩ := A.cls_surj B y
        change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ)
          (((S.slot s).hot u (scriptProj D {τ})).win (hA τ) (hB τ) (A.cls B x)) = 0
        rw [Tower.Hom.win_cls, Tower.Hom.win_cls, ← map_zero (A.cls B)]
        refine congrArg (A.cls B) (Subtype.ext ?_)
        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
        have hz : (S.slot s).hot u 0 = 0 :=
          left_eq_add.mp (by rw [← board_hot_add (S.slot s).toBoard u h0 h0 (by simpa only [add_zero] using h0), add_zero])
        have hmul0 : scriptProj D {σ} * scriptProj D {τ} = 0 := by
          funext ρ; simp only [Pi.mul_apply, Pi.zero_apply, sc_proj_apply, Set.mem_singleton_iff]
          by_cases hρ : ρ = σ
          · subst ρ; simp [hne]
          · simp [hρ]
        have heq := DFunLike.congr_fun ((hmul_p σ τ).trans (congrArg ((S.slot s).hot u) hmul0)) x.1
        rw [hz] at heq; exact heq⟩
    have hps : ∑ σ : D.Br, p σ = (A.window B).id := DFunLike.ext _ _ fun y => by
      obtain ⟨x, rfl⟩ := A.cls_surj B y
      have hsum_apply : ∀ (F : Finset D.Br) (z : A.window B),
          (∑ σ ∈ F, p σ) z = ∑ σ ∈ F, p σ z := fun F z => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihF]; rfl
      rw [hsum_apply]
      have hwin_eq : ∀ σ, p σ (A.cls B x) = A.cls B ⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ :=
        fun σ => Tower.Hom.win_cls ..
      simp only [hwin_eq, ← map_sum]
      refine congrArg (A.cls B) (Subtype.ext ?_)
      have hcoe_sum : ∀ (F : Finset D.Br),
          (∑ σ ∈ F, (⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩ : A.sg)).val =
            ∑ σ ∈ F, ((S.slot s).hot u (scriptProj D {σ})) x.1 := fun F => by
        induction F using Finset.induction_on with
        | empty => rfl
        | @insert a F ha ihF =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add, ihF]
      exact (hcoe_sum Finset.univ).trans (hsum_hot_apply x.1)
    have hpmap : ∀ σ : D.Br, (p σ).map (((S.slot s).red u (scGuard S view s m u)).cut A B) =
        ((S.slot s).red u ((S.slot s).branch σ (scGuard S view s m u))).cut A B := fun σ =>
      fsChargedAux_cut_ext_fg fun z => by
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hw
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) ∈ _
          rw [Tower.Hom.win_cls]
          exact Sub.mem_cut.mpr ⟨⟨((S.slot s).hot u (scriptProj D {σ})) x.1, hA σ x.2⟩,
            ((S.slot s).sync (sc_rat_proj D {σ}) 0 0 u).carries le_rfl hx, rfl⟩
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Sub.mem_cut.mp hz
          refine ⟨A.cls B ⟨x.1, x.2⟩,
            Sub.mem_cut.mpr ⟨x, ((S.slot s).can 0).red_mono u (hsplit_g σ) hx, rfl⟩, ?_⟩
          change ((S.slot s).hot u (scriptProj D {σ})).win (hA σ) (hB σ) (A.cls B x) = A.cls B x
          rw [Tower.Hom.win_cls]
          refine congrArg (A.cls B) (Subtype.ext ?_)
          have hself : ((S.slot s).hot u (scriptProj D {σ})) x.1 = x.1 := by
            calc ((S.slot s).hot u (scriptProj D {σ})) x.1
                = ∑ τ : D.Br, ((S.slot s).hot u (scriptProj D {τ})) x.1 :=
                  (Finset.sum_eq_single (f := fun τ => ((S.slot s).hot u (scriptProj D {τ})) x.1)
                    σ (fun τ _ hne => by
                      have hcar : ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈
                          (S.slot s).red u ((S.slot s).branch τ ((S.slot s).branch σ (scGuard S view s m u))) :=
                        ((S.slot s).sync (sc_rat_proj D {τ}) 0 0 u).carries le_rfl hx
                      have hzero_br : (S.slot s).branch τ ((S.slot s).branch σ (scGuard S view s m u)) = ⊥ := by
                        rw [BAction.branch, BAction.branch, ← Hom.comp_map]
                        have hm' := (S.slot s).act_mul (sc_rat_proj D {τ}) (sc_rat_proj D {σ})
                        have hpr0 : scriptProj D {τ} * scriptProj D {σ} = 0 := by
                          funext ρ; simp only [Pi.mul_apply, Pi.zero_apply, sc_proj_apply, Set.mem_singleton_iff]
                          by_cases hρ : ρ = τ
                          · subst ρ; simp [hne]
                          · simp [hρ]
                        have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
                        have hz : (S.slot s).act 0 = 0 :=
                          left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
                        rw [← hm', hpr0, hz, Hom.zero_map]
                      rw [hzero_br] at hcar
                      change ((S.slot s).hot u (scriptProj D {τ})) x.1 ∈ ((S.slot s).can 0).red u ⊥ at hcar
                      rw [((S.slot s).can 0).red_bot] at hcar
                      exact hcar) (fun h => (h (Finset.mem_univ σ)).elim)).symm
              _ = x.1 := hsum_hot_apply x.1
          exact hself
    rw [hpo.len_eq_sum hps fun σ => by
      change (p σ).map (((S.slot s).red u (scGuard S view s m u)).cut A B) ≤ _
      rw [hpmap σ]; exact Sub.cut_mono (((S.slot s).can 0).red_mono u (hsplit_g σ)) ..]
    exact Finset.sum_congr rfl fun σ _ => congrArg len (hpmap σ)
  have hidx_split : ((S.slot s).red u (scGuard S view s m u)).idx L K =
      ∑ σ : D.Br, ((S.slot s).red u ((S.slot s).branch σ (scGuard S view s m u))).idx L K := by
    simp only [Tower.Sub.idx, ← Finset.sum_div]
    rw [hlen_split L K hL hK, hlen_split K L hK hL, ← Finset.sum_sub_distrib]
  rw [hidx_split,
    show (∑ σ : D.Br, ((S.slot s).red u ((S.slot s).branch σ (scGuard S view s m u))).idx L K) =
      ∑ σ : D.Br, s.val.rate * len ((S.slot s).branch σ (scGuard S view s m u)) * d from
      Finset.sum_congr rfl fun σ _ => fsChargedAux_board_cal_idx_shift (S.slot s).toBoard (hbr_cal σ) u d L,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [BAction.branch]
  rw [← hortho.len_eq_sum hsum_pr hsplit_g]

theorem scCurrent_mass_charged {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) (w : ℝ) :
    (scCharged S view B s w).mass =
      ((S.slot s).can w).mass + s.val.nu * S.tape.deg B ⊤ := by
  have hpaid_w : ∀ (B' : S.tape.Hist) (w' : ℝ), ScCurrent S Good view B' →
      ((S.slot s).can w').deg ⊤ =
        (scCharged S view B' s w').deg ⊤ + ↑(-(s.val.nu * S.tape.deg B' ⊤)) := by
    intro B' w' HB
    induction B' with
    | nil =>
      rw [tape_deg_nil, show S.tape.ht ⊤ = 0 from
        (ciSup_le fun v => by
          rw [tape_len_top S.tape S.tape_valid, mul_one, tape_sat_top S.tape, Pi.top_apply,
            Obj.len_top, S.V_vol v]; linarith [le_max_left v 0]).antisymm
          (tape_ht_nonneg S.tape S.tape_valid (tape_small_top S.tape S.tape_valid))]
      rw [show (scCharged S view [] s w').deg ⊤ = ((S.slot s).can w').deg ⊤ from by
        have hm := wc_deg_modify ((S.slot s).can w') (scBases S view [] s) (scBases_fin S view [] s) ⊤
        refine hm.trans ?_
        have hzero : ∀ v : FinPlace D.K,
            scriptWt D v * (((S.slot s).can w').red v ⊤).idx (scBases S view [] s v)
              (((S.slot s).can w').base v) = 0 := fun v => by
          have heq : scBases S view [] s v = ((S.slot s).can w').base v := rfl
          rw [heq, Tower.Sub.idx_self, mul_zero]
        simp only [hzero, finsum_zero, WithBot.coe_zero, add_zero]]
      simp
    | cons m B' ih =>
      have HB' : ScCurrent S Good view B' :=
        ⟨HB.core, fun a ha => HB.active a (List.mem_cons_of_mem _ ha),
         fun a ha => HB.good a (List.mem_cons_of_mem _ ha)⟩
      have hm_good : Good m.X := HB.good m (List.mem_cons_self ..)
      have hdrop := wc_deg_modify_sum (scCharged S view B' s w') (scBases S view (m :: B') s)
        ((scBases_fin S view (m :: B') s).and (scBases_fin S view B' s) |>.mono fun _ h => h.1.trans h.2.symm)
        (sc_fiber D m.v.1)
        (fun u hu => by
          rw [scBases_cons, ite_eq_right ((mem_sc_fiber D m.v.1 u).not.mp hu)]; rfl) ⊤
      have hbite : ∑ u ∈ sc_fiber D m.v.1, scriptWt D u *
          ((S.slot s).red u ⊤).idx (scBases S view B' s u) (scBases S view (m :: B') s u) =
          (VPlaceWeight m.v.2 * m.d) * s.val.nu * (1 - len m.X) := by
        rw [mul_assoc _ m.d, mul_assoc (VPlaceWeight m.v.2), ← stamp_rate_mul s.val]
        have hgap : 1 - len m.X = gap ⊤ (view s m.X) / s.val.width := by
          have hlen_v : len (view s m.X) = s.val.width * len m.X := by
            obtain ⟨hortho, hsum_pr⟩ := sc_ortho_pr S s
            have heq_sum := hortho.len_eq_sum hsum_pr (HB.core.split s hm_good)
            rw [heq_sum]
            rw [show (∑ σ : D.Br, len (((S.slot s).pr {σ}).map (view s m.X))) =
                ∑ _ : D.Br, s.val.width / scriptGFixed D * len m.X from
              Finset.sum_congr rfl fun σ _ => HB.core.len_branch s σ hm_good]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_br_eq_scriptGFixed]
            field_simp [(scriptGFixed_pos D).ne']
          rw [gap, top_inf_eq, Obj.len_top, S.slot_vol, hlen_v]
          field_simp [(stamp_width_pos s.val).ne']
        have hsum_g := core_sum_gap_guard HB.core s hm_good
          (fun σ => le_top) (m.d * s.val.rate)
        rw [show m.d * (s.val.rate * s.val.width) * (1 - len m.X) =
          m.d * s.val.rate * (s.val.width * (gap ⊤ (view s m.X) / s.val.width)) by
            rw [hgap]; ring,
          mul_div_cancel₀ _ (stamp_width_pos s.val).ne', ← hsum_g]
        refine Finset.sum_congr rfl fun u hu => congrArg (scriptWt D u * ·) ?_
        have hu_unram : Unram D.K u.1 :=
          ((mem_sc_fiber D m.v.1 u).mp hu).symm ▸ HB.active m (List.mem_cons_self ..)
        rw [scBases_cons, ite_eq_left ((mem_sc_fiber D m.v.1 u).mp hu)]
        have htop_red : (S.slot s).red u ⊤ = ⊤ := ((S.slot s).can 0).red_top u
        have hsh_le : boardShift (S.slot s).toBoard u m.d (scBases S view B' s u) ≤
            scBases S view B' s u :=
          (fsChargedAux_flow_shift_le (boardFlow (S.slot s).toBoard u)).mpr
            (scCurrent_hot_adjust_pow HB' s u u.1 m.d ((S.slot s).pow_pos u m.nonneg))
        rw [htop_red, fsChargedAux_idx_part_eq_idx_of_le ((S.slot s).red u (scGuard S view s m u))
          (scBases S view B' s u) (boardShift (S.slot s).toBoard u m.d (scBases S view B' s u)) hsh_le]
        have hcal := fsChargedAux_board_cal_idx_shift (S.slot s).toBoard (S.slot s).calibrated u m.d
          (scBases S view B' s u)
        rw [htop_red] at hcal
        have hcal_g := sc_guard_idx_shift HB.core s hm_good u hu_unram
          (fun σ => scCurrent_hot_adjust_proj HB' s u σ (plate_sends_proj (S.full s) {σ} hu_unram))
          m.d
        change ((S.slot s).red u (scGuard S view s m u)).idx (scBases S view B' s u)
          (boardShift (S.slot s).toBoard u m.d (scBases S view B' s u)) = _ at hcal_g
        rw [hcal, hcal_g, gap, top_inf_eq, Obj.len_top, S.slot_vol]
        ring
      have hdeg_step := tape_deg_cons_top S.tape S.tape_valid (HB.core.adm hm_good) B'
      have ih' := ih HB'
      rw [hdeg_step]
      have hbite' : ∑ v ∈ sc_fiber D m.v.1, scriptWt D v *
          ((scCharged S view B' s w').red v ⊤).idx (scBases S view (m :: B') s v)
            ((scCharged S view B' s w').base v) =
          -((VPlaceWeight m.v.2 * m.d) * s.val.nu * (1 - len m.X)) := by
        rw [← hbite, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcomm := Tower.Sub.idx_comm ((S.slot s).red v ⊤) (scBases S view (m :: B') s v)
          (scBases S view B' s v)
        exact (congrArg (scriptWt D v * ·) hcomm).trans (mul_neg ..)
      have hdrop' : (scCharged S view (m :: B') s w').deg ⊤ =
          (scCharged S view B' s w').deg ⊤ +
            ↑(∑ v ∈ sc_fiber D m.v.1, scriptWt D v *
              ((scCharged S view B' s w').red v ⊤).idx (scBases S view (m :: B') s v)
                ((scCharged S view B' s w').base v)) := hdrop
      have hmod : (scCharged S view B' s w').deg ⊤ =
          (scCharged S view (m :: B') s w').deg ⊤ +
            ↑((VPlaceWeight m.v.2 * m.d) * s.val.nu * (1 - len m.X)) := by
        rw [hdrop', hbite', add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]
      rw [ih', hmod, add_assoc, ← WithBot.coe_add]
      exact congrArg ((scCharged S view (m :: B') s w').deg ⊤ + ·)
        (congrArg WithBot.some (by ring))
  have hdeg_w := hpaid_w B w H
  have h1 : ((S.slot s).can w).mass = (scCharged S view B s w).mass - s.val.nu * S.tape.deg B ⊤ := by
    apply Bundle.price_eq
    rw [hdeg_w, wc_deg_top, ← WithBot.coe_add]
    exact congrArg WithBot.some (sub_eq_add_neg ..).symm
  linarith

theorem scCurrent_bases_le {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) :
    scBases S view B s ≤ (S.slot s).base := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih =>
    have Htail : ScCurrent S Good view B :=
      ⟨H.core, fun a ha => H.active a (List.mem_cons_of_mem _ ha),
       fun a ha => H.good a (List.mem_cons_of_mem _ ha)⟩
    intro u
    rw [scBases_cons]
    split_ifs
    · have hsh : boardShift (S.slot s).toBoard u m.d (scBases S view B s u) ≤
          scBases S view B s u :=
        (board_shift_le (S.slot s).toBoard u).mpr
          (scCurrent_hot_adjust_pow Htail s u u.1 m.d
            ((S.slot s).pow_pos u m.nonneg))
      exact (fsChargedAux_subPart_le _ hsh).trans (ih Htail u)
    · exact ih Htail u

/-- Charged plate instance (`Fs/Charged.lean:119`). -/
def scCurrent_plate {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) : Plate D S.W s.val where
  toFace := (S.slot s).toFace.reset (scBases S view B s)
  act := (S.slot s).act
  act_one := (S.slot s).act_one
  act_add := (S.slot s).act_add
  act_mul := (S.slot s).act_mul
  coat w := ⟨((S.slot s).coat w).origin,
    ((scBases_fin S view B s).and ((S.slot s).coat w).near).mono fun _ h => h.1.trans h.2,
    ((S.slot s).coat w).label⟩
  enf := fun u => scAdjust S view B s u ((S.slot s).enf u)
  enf_fin := by
    filter_upwards [scAdjust_fin S view B s, (S.slot s).enf_fin] with u ha he
    change scAdjust S view B s u ((S.slot s).enf u) = scAdjust S view B s u ((S.slot s).base u)
    rw [he]
  hot := (S.slot s).hot
  sync ht w w' u := (S.slot s).sync ht w w' u
  pow_pos u {d} hd :=
    scCurrent_hot_adjust_pow H s u u.1 d ((S.slot s).pow_pos u hd)
  pow_lo u d := by
    have h1 := scCurrent_hot_adjust_pow H s u u.1 d ((S.slot s).pow_lo u d)
    have hdown : ∀ (B' : S.tape.Hist) (L : ((S.slot s).loc u).Lat),
        scAdjust S view B' s u (L.down (s.val.lo u.1 d)) =
          (scAdjust S view B' s u L).down (s.val.lo u.1 d) := fun B' L => by
      induction B' with
      | nil => rfl
      | cons m B' ih' =>
        rw [scAdjust_cons, scAdjust_cons, ih']
        split_ifs
        · dsimp only [boardShift]
          rw [fsChargedAux_flow_shift_down (boardFlow (S.slot s).toBoard u), fsChargedAux_subPart_down]
        · rfl
    rwa [hdown B ((S.slot s).base u)] at h1
  calibrated := ⟨(S.slot s).calibrated.stable, (S.slot s).calibrated.eq⟩
  fee_id w w' :=
    wc_fee_modify (hl := scBases_fin S view B s) (hk := scBases_fin S view B s)
      (S.slot s |>.fee_id w w')
      fun u => ⟨_, ⟨board_sync_id (S.slot s).toBoard u w w', fun _ h => h⟩, fun _ h => h⟩
  fee_pow q w w' d hd hw :=
    (wc_fee_modify_iff (hl := scBases_fin S view B s) (hk := scBases_fin S view B s) fun u => by
        by_cases hu : Unram D.K u.1
        · refine .inr ⟨_, ⟨(S.slot s).sync (sc_rat_lift D (sc_rat_pow D q d)) w w' u,
            plate_sends_base_lift_good (S.full s) (sc_good_pow D q hd) u⟩,
            scCurrent_hot_adjust_pow H s u q d
              (plate_sends_base_lift_good (S.full s) (sc_good_pow D q hd) u)⟩
        · have hav : B.At (fun v => v.1 ≠ u.1) := fun m' hm' he => hu (he ▸ H.active m' hm')
          exact .inl ⟨scAdjust_eq S view B s u hav _, scAdjust_eq S view B s u hav _⟩).mpr
      ((S.slot s).fee_pow q w w' d hd hw)
  pow_other u {_} hq d :=
    scCurrent_hot_adjust_pow H s u _ d ((S.slot s).pow_other u hq d)
  le_enf u := by
    have hmono : ∀ B' : S.tape.Hist, Monotone (scAdjust S view B' s u) := fun B' L K hLK => by
      induction B' with
      | nil => exact hLK
      | cons m B' ih =>
        rw [scAdjust_cons, scAdjust_cons]
        split_ifs
        · exact fsChargedAux_subPart_mono le_rfl ih (fun _ hx => ih hx)
        · exact ih
    exact hmono B ((S.slot s).le_enf u)
  ram u := by
    have hdown : ∀ (B' : S.tape.Hist) (L : ((S.slot s).loc u).Lat),
        scAdjust S view B' s u (L.down (s.val.ram D u.1)) =
          (scAdjust S view B' s u L).down (s.val.ram D u.1) := fun B' L => by
      induction B' with
      | nil => rfl
      | cons m B' ih' =>
        rw [scAdjust_cons, scAdjust_cons, ih']
        split_ifs
        · dsimp only [boardShift]
          rw [fsChargedAux_flow_shift_down (boardFlow (S.slot s).toBoard u), fsChargedAux_subPart_down]
        · rfl
    have hmono : ∀ B' : S.tape.Hist, Monotone (scAdjust S view B' s u) := fun B' L K hLK => by
      induction B' with
      | nil => exact hLK
      | cons m B' ih =>
        rw [scAdjust_cons, scAdjust_cons]
        split_ifs
        · exact fsChargedAux_subPart_mono le_rfl ih (fun _ hx => ih hx)
        · exact ih
    change (scAdjust S view B s u ((S.slot s).enf u)).down (s.val.ram D u.1) ≤
      scAdjust S view B s u ((S.slot s).base u)
    rw [← hdown B ((S.slot s).enf u)]
    exact hmono B ((S.slot s).ram u)

theorem scCurrent_quote_pow {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (H : ScCurrent S Good view B) (s : S.menu) {w c e : ℝ} {X : (S.slot s).obj.Cut}
    (hq : Quote (scCharged S view B s w) X c e) (q : Nat.Primes) (x : ℝ) :
    Quote (scCharged S view B s (w + x)) (((S.slot s).vert (scriptPow D q x)).map X)
      (c + s.val.lo q x) e := by
  exact plate_quote_pow (scCurrent_plate H s)
    (by
      dsimp only [scCurrent_plate, Board.can, WC.Coat.bundle, scCharged, WC.Bundle.modify]
      exact hq) q x

theorem scReady_pass_ev {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (hfull : ∀ s, PlateFullFixed D (S.slot s))
    (H : ScReady S Good view B) (s : S.menu) (u : FinPlace D.K) (w : ℝ) :
    wcPass (S.V w) u (cabHotEv S.toCabinetFull s w u) (scBases S view B s u) (S.tape.sol B w) := by
  induction B generalizing w with
  | nil => exact fun _ hx _ => (cab_ev_spec S.toCabinetFull s w u).sends hx
  | cons m B ih =>
    obtain ⟨f, hf⟩ := exists_clears D m.v m.nonneg
    refine (wc_isClosed_pass (S.V w) u _ _).mem_of_tendsto
      (tape_prefix_tendsto_comap (S.tape_valid.prefixClosed_sol _)
        (tape_dist_bridge S.tape S.tape_valid B (H.small m (List.mem_cons_self ..)) hf) w)
      ((eventually_ge_atTop w).mono fun w' hw => ?_)
    have Htail : ScReady S Good view B :=
      ⟨⟨H.core, fun a ha => H.active a (List.mem_cons_of_mem _ ha),
        fun a ha => H.good a (List.mem_cons_of_mem _ ha)⟩,
       fun a ha => H.small a (List.mem_cons_of_mem _ ha),
       fun a ha => H.cover a (List.mem_cons_of_mem _ ha)⟩
    have hpass_br : wcPass (S.V w') u (cabHotEv S.toCabinetFull s w' u)
        (scBases S view (m :: B) s u) (tapeBridge S.tape B m f w') := by
      rw [tapeBridge, sup_comm]
      have hw' := tape_wc_bridge S.tape hf w'
      refine wc_pass_grade (S.neutral _) (S.neutral _) (S.send_integral hf.good hw')
        (cab_send_spec S.toCabinetFull hf.good hw' u)
        (S.tape_valid.deg_sol B _)
        (by
          have hgr := (wc_neutral_grade (S.neutral w') (S.neutral w') (S.V w').integral_id
            (S.tape_valid.deg_sol B w') (S.tape_valid.deg_sat m.X w')).1
          exact (by simpa only [Obj.Hom.id_comap] using hgr :
            (S.V w').Neutral (S.tape.sol B w' ⊓ S.tape.sat m.X w')))
        ?_ ?_
      · rw [cab_hotEv_send S.toCabinetFull s hf.good hw']
        intro x hx hx'
        have hx_base := ih Htail (w' - VPlaceWeight m.v.2 * m.d) hx hx'
        rw [scBases_cons]
        split_ifs with hprime
        · have hu_unram : Unram D.K u.1 := hprime.symm ▸ H.active m (List.mem_cons_self ..)
          have hsum_pr : (S.slot s).hot u (scriptLift D f) =
              ∑ σ : D.Br, (S.slot s).hot u (scriptProj D {σ} * scriptLift D f) := by
            have haux : ∀ F : Finset D.Br,
                (S.slot s).hot u (∑ σ ∈ F, scriptProj D {σ} * scriptLift D f) =
                  ∑ σ ∈ F, (S.slot s).hot u (scriptProj D {σ} * scriptLift D f) := fun F => by
              classical
              induction F using Finset.induction_on with
              | empty =>
                have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
                have h00 : scriptBopRat D ((0 : D.Bop) + 0) := by simpa only [add_zero] using h0
                rw [Finset.sum_empty, Finset.sum_empty]
                exact left_eq_add.mp (by rw [← board_hot_add (S.slot s).toBoard u h0 h0 h00, add_zero])
              | @insert a F ha ihF =>
                have hrat_a : scriptBopRat D (scriptProj D {a} * scriptLift D f) := fun τ =>
                  op_rat_mul (sc_rat_proj D {a} τ) (op_good_rat hf.good)
                have hrat_F : scriptBopRat D (∑ σ ∈ F, scriptProj D {σ} * scriptLift D f) := by
                  rw [← Finset.sum_mul]
                  intro τ; refine op_rat_mul ?_ (op_good_rat hf.good)
                  simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
                  by_cases hτ : τ ∈ F
                  · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb))
                      (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
                  · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
                have hrat_ins : scriptBopRat D
                    (scriptProj D {a} * scriptLift D f + ∑ σ ∈ F, scriptProj D {σ} * scriptLift D f) := by
                  have hins_eq : scriptProj D {a} * scriptLift D f + ∑ σ ∈ F, scriptProj D {σ} * scriptLift D f =
                      (∑ σ ∈ insert a F, scriptProj D {σ}) * scriptLift D f := by
                    rw [Finset.sum_insert ha, add_mul, Finset.sum_mul]
                  rw [hins_eq]
                  intro τ; refine op_rat_mul ?_ (op_good_rat hf.good)
                  simp only [Finset.sum_apply, sc_proj_apply, Set.mem_singleton_iff]
                  by_cases hτ : τ ∈ insert a F
                  · rw [Finset.sum_eq_single τ (fun b _ hb => ite_eq_right (Ne.symm hb))
                      (fun h => (h hτ).elim), ite_eq_left rfl]; exact op_rat_one
                  · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right fun (e : τ = b) => hτ (e ▸ hb))]; exact op_rat_zero
                rw [Finset.sum_insert ha, Finset.sum_insert ha,
                  board_hot_add (S.slot s).toBoard u hrat_a hrat_F hrat_ins, ihF]
            have huniv := haux Finset.univ
            rwa [← Finset.sum_mul, sc_sum_proj, one_mul] at huniv
          change (S.slot s).hot u (scriptLift D f) (cabHotEv S.toCabinetFull s (w' - VPlaceWeight m.v.2 * m.d) u x) ∈ _
          rw [hsum_pr]
          have hsum_apply : ∀ (F : Finset D.Br) (y : ((S.slot s).loc u).α),
              (∑ σ ∈ F, (S.slot s).hot u (scriptProj D {σ} * scriptLift D f)) y =
                ∑ σ ∈ F, (S.slot s).hot u (scriptProj D {σ} * scriptLift D f) y := fun F y => by
            classical
            induction F using Finset.induction_on with
            | empty => rfl
            | @insert a F ha ihF =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihF]; rfl
          rw [hsum_apply]
          refine AddSubgroup.sum_mem _ fun σ _ => ?_
          by_cases hhere : scHere D u σ = m.v
          · -- Lands in boardShift u m.d (scBases B)
            have hT_rat : scriptBopRat D (scriptProj D {σ} * scriptLift D (scriptPow D u.1 (-m.d) * f)) :=
              fun τ => op_rat_mul (sc_rat_proj D {σ} τ)
                (op_rat_mul (sc_rat_pow D u.1 (-m.d)) (op_good_rat hf.good))
            have hT_int : scriptBopIntegralAtFixed D
                (scriptProj D {σ} * scriptLift D (scriptPow D u.1 (-m.d) * f)) (VPlaceRep u.2) := by
              intro τ
              simp only [Pi.mul_apply, sc_proj_apply, Set.mem_singleton_iff, scriptLift]
              by_cases hτ : τ = σ
              · subst τ
                simp only [Set.mem_singleton_iff, ↓reduceIte, one_mul]
                have hdiv_u : Op.DivAt D.n (D.emb (VPlaceRep u.2) σ) m.d f := by
                  have htw : (⟨u.1, vplaceTwist D u.2 σ⟩ : AllVPlace D.K) = m.v := hhere
                  have he_emb : ∀ (v₁ v₂ : AllVPlace D.K), v₁ = v₂ →
                      Op.DivAt D.n (VPlaceRep v₂.2) m.d f →
                      Op.DivAt D.n (VPlaceRep v₁.2) m.d f := by
                    rintro _ _ rfl h; exact h
                  have hdiv_tw := he_emb _ _ htw hf.divAt
                  exact op_divAt_congr hdiv_tw (by
                    rw [vplace_mk_rep, ← vplaceTwist_mk, vplace_mk_rep])
                exact hdiv_u
              · simp only [Set.mem_singleton_iff, hτ, ↓reduceIte, zero_mul]
                exact op_integralAt_zero _
            have hbase_s := plate_sends_base_unram_fixed (hfull s) hT_rat hu_unram hT_int
            have hadj := scCurrent_hot_adjust_proj_pow_f Htail.toScCurrent s u σ hf.good hf.scalar hbase_s hx_base
            refine fsChargedAux_subPart_mem_of_right ?_
            have hmul : (S.slot s).hot u (scriptProj D {σ} * scriptLift D (scriptPow D u.1 (-m.d) * f)) =
                ((S.slot s).power u (-m.d)).comp ((S.slot s).hot u (scriptProj D {σ} * scriptLift D f)) := by
              rw [Board.power]
              have hrat_pf : scriptBopRat D (scriptProj D {σ} * scriptLift D f) := fun τ =>
                op_rat_mul (sc_rat_proj D {σ} τ) (op_good_rat hf.good)
              have heq_op : scriptProj D {σ} * scriptLift D (scriptPow D u.1 (-m.d) * f) =
                  scriptLift D (scriptPow D u.1 (-m.d)) * (scriptProj D {σ} * scriptLift D f) := by
                funext τ
                simp only [Pi.mul_apply, sc_proj_apply, scriptLift]
                split_ifs <;> simp
              rw [heq_op, board_hot_mul (S.slot s).toBoard u (sc_rat_lift D (sc_rat_pow D u.1 (-m.d))) hrat_pf]
            rw [DFunLike.congr_fun hmul (cabHotEv S.toCabinetFull s (w' - VPlaceWeight m.v.2 * m.d) u x)] at hadj
            exact hadj
          · -- Lands in scBases B ⊓ red (scGuard)
            have hpr_mul : (S.slot s).hot u (scriptProj D {σ} * scriptLift D f) =
                ((S.slot s).hot u (scriptProj D {σ})).comp ((S.slot s).hot u (scriptLift D f)) :=
              board_hot_mul (S.slot s).toBoard u (sc_rat_proj D {σ}) (sc_rat_lift D (op_good_rat hf.good))
            rw [DFunLike.congr_fun hpr_mul (cabHotEv S.toCabinetFull s (w' - VPlaceWeight m.v.2 * m.d) u x)]
            have h1 := scCurrent_hot_adjust_good_scalar Htail.toScCurrent s u hf.good hf.scalar
              (plate_sends_base_lift_good (S.full s) hf.good u) hx_base
            have h2 := scCurrent_hot_adjust_proj Htail.toScCurrent s u σ
              (plate_sends_proj (S.full s) {σ} hu_unram) h1
            refine fsChargedAux_subPart_mem_of_mem h2 ?_
            have hle : ((S.slot s).pr {σ}).range ≤
                ((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range := by
              rw [Hom.range, Hom.range]
              have hm' := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
                (sc_rat_proj D {σ})
              rw [sc_proj_mul_singleton D {τ | scHere D u τ ≠ m.v} σ,
                ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from hhere)] at hm'
              have hmap : ((S.slot s).pr {σ}).map ⊤ =
                  ((S.slot s).pr {τ | scHere D u τ ≠ m.v}).map (((S.slot s).pr {σ}).map ⊤) := by
                rw [← Hom.comp_map, ← hm']
              rw [hmap]
              exact ((S.slot s).pr _).map_mono le_top
            exact ((S.slot s).sync (sc_rat_proj D {σ}) 0 0 u).carries (X := ⊤)
              (le_trans ((S.slot s).pr {σ} |>.map_le_range _) (hle.trans le_sup_right))
              (by change _ ∈ ((S.slot s).can 0).red u ⊤; rw [((S.slot s).can 0).red_top]; trivial)
        · exact scCurrent_hot_adjust_good_scalar Htail.toScCurrent s u hf.good hf.scalar
            (plate_sends_base_lift_good (S.full s) hf.good u) hx_base
      · intro x hx hx'
        refine scBases_cons_mem S view B s m u
          (ih Htail w' hx ((S.V w').red_mono u (tape_sec_le_sol S.tape B _ w') hx')) ?_
        refine (cab_ev_spec S.toCabinetFull s w' u).sync.carries ?_ hx'
        exact ((S.ev s w').map_mono (tape_sec_le_sat S.tape B _ w')).trans
          ((H.cover m (List.mem_cons_self ..) s w').trans le_sup_left)
    intro x hx hx'
    have hcomp := hpass_br ((cab_send_spec S.toCabinetFull (op_is_good_one D) (sc_wc_one D hw) u).sends hx)
      ((cab_send_spec S.toCabinetFull (op_is_good_one D) (sc_wc_one D hw) u).sync.carries
        ((Hom.gc ..).mpr le_rfl) hx')
    rwa [show cabHotEv S.toCabinetFull s w' u (cabHotSend S.toCabinetFull 1 w w' u x) =
      cabHotEv S.toCabinetFull s w u x from DFunLike.congr_fun (cab_hotEv_send_one S.toCabinetFull s hw u) x] at hcomp

theorem scReady_quote_sol {S : SquareFull D} {Good : S.tape.Cut → Prop} {view B}
    (hfull : ∀ s, PlateFullFixed D (S.slot s))
    (H : ScReady S Good view B) (s : S.menu) (w : ℝ) :
    Quote (scCharged S view B s w) ((S.ev s w).map (S.tape.sol B w)) 0 0 := by
  have hsol_good : (S.V w).Good (S.tape.sol B w) := by
    change (S.V w).deg (S.tape.sol B w) ≠ ⊥
    rw [S.tape_valid.deg_sol B w]; exact WithBot.coe_ne_bot
  let incl : Obj.Hom ((S.V w).sub (S.tape.sol B w) hsol_good).obj (S.V w).obj :=
    (S.tape.sol B w).incl
  let compEv : Obj.Hom ((S.V w).sub (S.tape.sol B w) hsol_good).obj ((S.slot s).can w).obj :=
    (S.ev s w).comp incl
  have hInt0 : ((S.V w).sub (S.tape.sol B w) hsol_good).Integral ((S.slot s).can w) compEv := by
    show ((S.V w).sub (S.tape.sol B w) hsol_good).Fee ((S.slot s).can w) compEv 0
    have h1 := Bundle.Fee.comp (S.ev_integral s w) ((S.V w).integral_incl (S.tape.sol B w) hsol_good)
    rwa [add_zero] at h1
  have hInt : ((S.V w).sub (S.tape.sol B w) hsol_good).Integral (scCharged S view B s w) compEv :=
    wc_integral_modify_right hInt0 fun u => by
      have hs : ((S.V w).sub (S.tape.sol B w) hsol_good).Sync ((S.slot s).can w) compEv u _ :=
        ((WC.Bundle.Fee.specialize (S.ev_integral s w) u).sync).comp
          (((S.V w).spec_incl (S.tape.sol B w) hsol_good u).sync)
      rw [hs.hot]
      exact fun x hx => scReady_pass_ev hfull H s u w hx x.property
  have hsub_top : ((S.V w).sub (S.tape.sol B w) hsol_good).Neutral ⊤ :=
    (Sound.deg_sub (S.V w) (S.tape.sol B w) hsol_good ⊤).trans
      (by rw [Hom.map_top, Cut.range_incl]; exact S.tape_valid.deg_sol B w)
  have hsub_neut : ((S.V w).sub (S.tape.sol B w) hsol_good).Semistable :=
    ⟨hsub_top, fun X =>
      (Sound.deg_sub (S.V w) (S.tape.sol B w) hsol_good X).trans_le
        ((S.neutral w).le (incl.map X))⟩
  have hq := (wc_semistable_quote hsub_neut hsub_top).map hInt
  have hmap_eq : compEv.map ⊤ = (S.ev s w).map (S.tape.sol B w) := by
    change ((S.ev s w).comp incl).map ⊤ = _
    rw [Hom.comp_map, Hom.map_top]
    congr 1
    exact Cut.range_incl _
  exact hmap_eq ▸ hq

end ChargedSquare

end Conjectures.Bsd.ShowCurtain

end
end FsCharged

section AreaDense

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete port of `OAI/NumberTheory/ShaFiniteness/Initial/Area/`
(`Trial`, `Boost`, `Lift`, `Step`, `Book`, `Cap`, `Translate`, `Restrict`, `Dense`)
anchored directly on `ShowUpstreamFull S`, `CoreFixed`, and `DenseFixed`
(with `scriptGFixed D = Module.finrank ℚ D.K`), reusing
`ShowTheoryParts.{AreaCoupon,AreaNeedle,AreaPath,PntBasic}`.
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology Function
open Conjectures.Bsd.ShaAvCoarseV1 (Cp FinEmb Unram IsInertia diffLog)
open Conjectures.Bsd.ShaAvArenaV2 (VPlace)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.W6
open Stage Stage.Obj Tower WC
open Conjectures.Bsd.ShowTheoryParts.Area

section AreaDenseSection
variable {D : Script} {S : SquareFull D} [TapeTheoryFull]

/-! ## `len_ev_sat_le` & `ev_sol_top` (`Initial/Area/Trial.lean`) -/

theorem len_ev_sat_le (B : S.tape.Hist) (X : S.tape.Cut) (s : S.menu)
    {w v : ℝ} (hv : w + scHistCost S.tape B ≤ v) :
    len ((S.ev s w).map (S.tape.sat X w)) ≤
      len ((S.ev s v).map (S.tape.sec B X v)) := by
  obtain ⟨f, hf, hs, hn, hc, h⟩ := tape_clearing S.tape S.tape_valid B
  have hc' : w + Op.cost D.n f ≤ v := by linarith
  have hi := (plate_vert_scalar_bijective (S.slot s).toBAction (op_good_rat hf) hs hn).1
  rw [← Hom.len_map_of_injective hi, ← Hom.comp_map, ← S.ev_send s hf hc', Hom.comp_map]
  exact len_mono ((S.ev s v).map_mono (le_inf
    (((S.send f w v).map_le_range _).trans (h hv))
    (S.tape_valid.module_sat X hf hs hc')))

theorem ev_sol_top (B : S.tape.Hist) (s : S.menu) {w : ℝ}
    (hw : s.val.width + scHistCost S.tape B ≤ w) :
    (S.ev s w).map (S.tape.sol B w) = ⊤ := by
  apply eq_of_len_eq le_top
  have h := len_ev_sat_le B ⊤ s hw
  rw [tape_sat_top S.tape, Pi.top_apply, Hom.map_top,
    Hom.range_eq_top.mpr (sq_ev_bijective S s).2, tape_sec_top] at h
  exact le_antisymm (len_mono le_top) h

/-! ## Trial structure (`Initial/Area/Trial.lean`) -/

structure AreaTrial (S : SquareFull D) [TapeTheoryFull] where
  pnt : ShowTheoryParts.PNT.Basic
  showData : ShowUpstreamFull S
  fullFixed : ∀ s, PlateFullFixed D (S.slot s)
  good : S.tape.Cut → Prop
  view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut
  B : S.tape.Hist
  test : S.menu
  ready : ScReady S good view B

namespace AreaTrial
variable (T : AreaTrial S)

abbrev mu : ℝ := T.test.val.width
abbrev solutions : S.Sections := S.tape.sol T.B
def zeroes : S.Sections := T.solutions ⊓ fun w => (S.ev T.test w).ker
abbrev charged (s : S.menu) (w : ℝ) := scCharged S T.view T.B s w
abbrev partsMenu : ShowTheoryParts.Menu := menuToParts S.menu T.showData.all
abbrev low (W : ℝ) : Filter T.partsMenu := needle (menuToParts_all S.menu T.showData.all) W
def toMenu (s : T.partsMenu) : S.menu := ⟨partsToStamp s.val, T.showData.all _⟩

lemma sigma_module : S.Module T.solutions := S.tape_valid.module_sol _
lemma sigma_prefix : S.PrefixClosed T.solutions := S.tape_valid.prefixClosed_sol _
lemma zeroes_le_sol (w : ℝ) : T.zeroes w ≤ T.solutions w := inf_le_left
lemma zeroes_le_ker (w : ℝ) : T.zeroes w ≤ (S.ev T.test w).ker := inf_le_right

lemma zeroes_good (w : ℝ) : (S.V w).Good (T.zeroes w) := by
  have hsol : (S.V w).Good (T.solutions w) := by
    change (S.V w).deg (S.tape.sol T.B w) ≠ ⊥
    rw [S.tape_valid.deg_sol T.B w]; exact WithBot.coe_ne_bot
  have hker : (S.V w).Good (S.ev T.test w).ker := by
    let f : Obj.Hom (S.V w).obj ((S.slot T.test).can w).obj := S.ev T.test w
    have hgr := (wc_fee_grade_good (f := f) (S.ev_integral T.test w)
      (by
        change (S.V w).deg ⊤ ≠ ⊥
        rw [wc_deg_top]; exact WithBot.coe_ne_bot)
      (wc_good_bot ((S.slot T.test).can w))).1
    have heq : (⊤ : (S.V w).obj.Cut) ⊓ f.comap ⊥ = (S.ev T.test w).ker :=
      top_inf_eq _
    rw [heq] at hgr
    exact hgr
  exact wc_good_inf hsol hker

lemma zeroes_module : S.Module T.zeroes := fun f hf hs w w' hw => by
  have h1 : (S.send f w w').map (T.zeroes w) ≤ T.solutions w' :=
    ((S.send f w w').map_mono (T.zeroes_le_sol w)).trans (T.sigma_module hf hs hw)
  have h2 : (S.send f w w').map (T.zeroes w) ≤ (S.ev T.test w').ker := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Hom.mem_ker]
    change (S.ev T.test w') ((S.send f w w') x) = 0
    rw [cab_ev_send_apply S.toCabinetFull T.test hf hw,
      Hom.mem_ker.mp (T.zeroes_le_ker w hx), map_zero]
  exact le_inf h1 h2

lemma zeroes_prefix : S.PrefixClosed T.zeroes := fun w w' hw => by
  change (S.send 1 w w').comap (T.solutions w' ⊓ (S.ev T.test w').ker) =
    T.solutions w ⊓ (S.ev T.test w).ker
  rw [Hom.comap_inf, T.sigma_prefix hw]
  congr 1
  change ((S.ev T.test w').comp (S.send 1 w w')).ker = (S.ev T.test w).ker
  rw [cab_ev_send_one S.toCabinetFull T.test hw]

def pool (t : ℝ) : S.Sections := S.gen T.solutions t ⊔ S.gen T.zeroes (t + T.mu)
abbrev bank (t : ℝ) := S.tape.span T.solutions t ⊔ S.tape.span T.zeroes (t + T.mu)

lemma tendsto_bank (t : ℝ) :
    Tendsto (fun W => len (T.pool t W) / W) atTop (𝓝 (len (T.bank t))) := by
  unfold bank TapeFull.span
  rw [← S.tape_valid.generic_sup]
  exact S.tape_valid.tendsto_generic fun f hf hs w w' hw => by
    change (S.send f w w').map (S.gen T.solutions t w ⊔ S.gen T.zeroes (t + T.mu) w) ≤
      S.gen T.solutions t w' ⊔ S.gen T.zeroes (t + T.mu) w'
    rw [Hom.map_sup]
    exact sup_le_sup (S.tape_valid.module_gen _ _ hf hs hw)
      (S.tape_valid.module_gen _ _ hf hs hw)

lemma pool_final {t W : ℝ} (ht : t ≤ W) (s : S.menu)
    (hs : s.val.width + scHistCost S.tape T.B ≤ t) :
    (S.ev s W).map (T.pool t W) = ⊤ := by
  have k : (S.send 1 t W).map (T.solutions t) ≤ S.gen T.solutions t W := by
    have h1 : (S.send 1 t W).map (T.solutions t) ≤
        ⨆ (_ : t + Op.cost D.n 1 ≤ W), (S.send 1 t W).map (T.solutions t) :=
      le_iSup (fun _ : t + Op.cost D.n 1 ≤ W => (S.send 1 t W).map (T.solutions t)) (sc_wc_one D ht)
    have h2 := h1.trans (le_iSup (fun _ : OpScalar (1 : D.R) =>
      ⨆ (_ : t + Op.cost D.n 1 ≤ W), (S.send 1 t W).map (T.solutions t)) (sc_scalar_one D))
    have h3 := h2.trans (le_iSup (fun _ : Op.Good D.n (1 : D.R) =>
      ⨆ (_ : OpScalar (1 : D.R)) (_ : t + Op.cost D.n 1 ≤ W), (S.send 1 t W).map (T.solutions t)) (op_is_good_one D))
    exact h3.trans (le_iSup (fun f : D.R =>
      ⨆ (_ : Op.Good D.n f) (_ : OpScalar f) (_ : t + Op.cost D.n f ≤ W),
        (S.send f t W).map (T.solutions t)) 1)
  have h := (S.ev s W).map_mono (k.trans (le_sup_left (b := S.gen T.zeroes (t + T.mu) W)))
  rw [← Hom.comp_map, cab_ev_send_one S.toCabinetFull s ht, ev_sol_top T.B s hs] at h
  exact top_le_iff.mp h

/-! ## Boost (`Initial/Area/Boost.lean`) -/

lemma avoids (W : ℝ) : ∀ᶠ s in T.low W,
    T.B.At (fun v => v.1 ∉ catches (stampToParts T.test.val) s.val) := by
  have aux : ∀ B' : S.tape.Hist, ∀ᶠ s in T.low W,
      B'.At (fun v => v.1 ∉ catches (stampToParts T.test.val) s.val) := fun B' => by
    induction B' with
    | nil => exact Eventually.of_forall fun _ _ hm => by simp at hm
    | cons m _ ih =>
      filter_upwards [ih, needle_escape (stampToParts T.test.val)
        (menuToParts_all S.menu T.showData.all) W m.v.1] with s hs hm
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hm
      · exact hs a ha'
  exact aux T.B

lemma hot_kill (w : ℝ) (u : FinPlace D.K) {x}
    (h : x ∈ (S.V w).red u (T.zeroes w)) :
    cabHotEv S.toCabinetFull T.test w u x = 0 := by
  have e := (cab_ev_spec S.toCabinetFull T.test w u).sync.carries
    (((S.ev T.test w).gc _ ⊥).mpr (T.zeroes_le_ker w)) h
  change cabHotEv S.toCabinetFull T.test w u x ∈ ((S.slot T.test).can w).red u ⊥ at e
  rw [((S.slot T.test).can w).red_bot] at e
  exact e

lemma hot_gain {w : ℝ} (hw : 0 ≤ w) (s : S.menu) (ht : s.val.t ≤ T.test.val.t)
    (u : FinPlace D.K) (hu : u.1 ∈ catches (stampToParts T.test.val) (stampToParts s.val))
    {x} (hx : x ∈ (S.V w).base u) (h : x ∈ (S.V w).red u (T.zeroes w)) :
    cabHotEv S.toCabinetFull s w u x ∈ ((S.slot s).base u).down
      (depth (stampToParts T.test.val) (stampToParts s.val) u.1) := by
  obtain ⟨ha, hb⟩ := caught (stampToParts T.test.val) hu
  exact T.showData.lens u T.test s ha hb ht hw x hx (T.hot_kill w u h)

abbrev sourceDebt (w : ℝ) := -(S.V w).price (T.zeroes w)

theorem quote_zeroes (W : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∀ᶠ s in T.low W, Quote (T.charged (T.toMenu s) w) ((S.ev (T.toMenu s) w).map (T.zeroes w))
      (coupon (stampToParts T.test.val) s.val) (T.sourceDebt w) := by
  filter_upwards [T.avoids W,
    (needle_t (menuToParts_all S.menu T.showData.all) W).eventually
      (ge_mem_nhds T.test.val.t_pos)] with s avoids ht
  have hz_good := T.zeroes_good w
  let incl : Obj.Hom ((S.V w).sub (T.zeroes w) hz_good).obj (S.V w).obj := (T.zeroes w).incl
  let compEv : Obj.Hom ((S.V w).sub (T.zeroes w) hz_good).obj ((S.slot (T.toMenu s)).can w).obj :=
    (S.ev (T.toMenu s) w).comp incl
  have hi0 : ((S.V w).sub (T.zeroes w) hz_good).Integral ((S.slot (T.toMenu s)).can w) compEv := by
    show ((S.V w).sub (T.zeroes w) hz_good).Fee ((S.slot (T.toMenu s)).can w) compEv 0
    have h1 := Bundle.Fee.comp (S.ev_integral (T.toMenu s) w) ((S.V w).integral_incl (T.zeroes w) hz_good)
    rwa [add_zero] at h1
  have hi : ((S.V w).sub (T.zeroes w) hz_good).Integral (T.charged (T.toMenu s) w) compEv :=
    wc_integral_modify_right hi0 fun u => by
      have hs : ((S.V w).sub (T.zeroes w) hz_good).Sync ((S.slot (T.toMenu s)).can w) compEv u _ :=
        ((WC.Bundle.Fee.specialize (S.ev_integral (T.toMenu s) w) u).sync).comp
          (((S.V w).spec_incl (T.zeroes w) hz_good u).sync)
      rw [hs.hot]
      exact fun x hx => scReady_pass_ev T.fullFixed T.ready (T.toMenu s) u w hx
        ((S.V w).red_mono u (T.zeroes_le_sol w) x.property)
  have hq := (wc_quote_top_sub hz_good _ _).mpr
    (wc_semistable_quote_err (S.neutral w) hz_good)
  have k := quote_gain_primes hq hi (catches (stampToParts T.test.val) s.val)
    (depth (stampToParts T.test.val) s.val) fun u hu => by
      have hb : scBases S T.view T.B (T.toMenu s) u = (S.slot (T.toMenu s)).base u :=
        scAdjust_eq S T.view T.B (T.toMenu s) u
          (fun m hm he => avoids m hm (he.symm ▸ hu)) _
      have hs : ((S.V w).sub (T.zeroes w) hz_good).Sync ((S.slot (T.toMenu s)).can w) compEv u _ :=
        ((WC.Bundle.Fee.specialize (S.ev_integral (T.toMenu s) w) u).sync).comp
          (((S.V w).spec_incl (T.zeroes w) hz_good u).sync)
      rw [show (T.charged (T.toMenu s) w).base u = scBases S T.view T.B (T.toMenu s) u from rfl, hb]
      change (((S.V w).sub (T.zeroes w) hz_good).hot ((S.slot (T.toMenu s)).can w) compEv u).Sends _ _
      rw [hs.hot]
      intro x hx
      exact T.hot_gain hw (T.toMenu s) ht u hu hx x.property
  have hmap_eq : compEv.map ⊤ = (S.ev (T.toMenu s) w).map (T.zeroes w) := by
    change ((S.ev (T.toMenu s) w).comp incl).map ⊤ = _
    rw [Hom.comp_map, Hom.map_top]
    congr 1; exact Cut.range_incl _
  rw [zero_add] at k
  exact hmap_eq ▸ k

/-! ## Lift (`Initial/Area/Lift.lean`) -/

def Lift (W t : ℝ) {w : ℝ} (X : (S.V w).obj.Cut) : Prop :=
  ∀ r, r < w - t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in T.low W, ∃ Y, (S.ev (T.toMenu s) w).map X ≤ Y ∧
      Quote (T.charged (T.toMenu s) w) Y (r / s.val.a) (ε * s.val.width / s.val.a)

lemma lift_bot (W t w : ℝ) : T.Lift W t (⊥ : (S.V w).obj.Cut) :=
  fun _ _ _ h => Eventually.of_forall fun s =>
    ⟨⊥, by rw [Hom.map_bot], (wc_quote_bot (T.charged (T.toMenu s) w) _).mono_err
      (div_nonneg (mul_nonneg h.le s.val.width_pos.le) s.val.pos.le)⟩

lemma lift_solutions (W t : ℝ) : T.Lift W t (T.solutions t) :=
  fun _ hr _ h => Eventually.of_forall fun s =>
    ⟨_, le_rfl, ((scReady_quote_sol T.fullFixed T.ready (T.toMenu s) t).mono
      (div_nonpos_of_nonpos_of_nonneg (by linarith) s.val.pos.le)).mono_err
        (div_nonneg (mul_nonneg h.le s.val.width_pos.le) s.val.pos.le)⟩

lemma lift_zeroes (W w : ℝ) (hw : 0 ≤ w) : T.Lift W (w - T.mu) (T.zeroes w) := by
  intro r hr ε hε
  rw [sub_sub_cancel] at hr
  have he := (needle_scaled (menuToParts_all S.menu T.showData.all) W).const_mul (T.sourceDebt w)
  rw [mul_zero] at he
  filter_upwards [T.quote_zeroes W hw,
    (needle_coupon (stampToParts T.test.val) (menuToParts_all S.menu T.showData.all) W T.pnt).eventually
      (le_mem_nhds hr),
    he.eventually (ge_mem_nhds hε)] with s hq hc he
  refine ⟨_, le_rfl, (hq.mono ((div_le_iff₀' s.val.pos).mpr hc)).mono_err ?_⟩
  rwa [le_div_iff₀ s.val.pos, ← div_le_iff₀ s.val.width_pos, mul_div_assoc]

lemma Lift.down {T : AreaTrial S} {W t w : ℝ} {X Y : (S.V w).obj.Cut}
    (h : T.Lift W t Y) (hle : X ≤ Y) : T.Lift W t X := fun r hr ε hε =>
  (h r hr ε hε).mono fun _ ⟨Z, hz, q⟩ => ⟨Z, ((S.ev _ w).map_mono hle).trans hz, q⟩

lemma Lift.sup {T : AreaTrial S} {W t w : ℝ} {X Y : (S.V w).obj.Cut}
    (h : T.Lift W t X) (k : T.Lift W t Y) : T.Lift W t (X ⊔ Y) := fun r hr ε hε => by
  filter_upwards [h r hr _ (half_pos hε), k r hr _ (half_pos hε)] with s ⟨A, ha, p⟩ ⟨B, hb, q⟩
  rw [Hom.map_sup]
  exact ⟨_, sup_le_sup ha hb, (p.sup_err q).mono_err (le_of_eq (by ring))⟩

lemma Lift.iSup {T : AreaTrial S} {W t w : ℝ} {ι : Type*} [Fintype ι]
    {F : ι → (S.V w).obj.Cut} (h : ∀ i, T.Lift W t (F i)) : T.Lift W t (⨆ i, F i) := by
  classical
  suffices ∀ A : Finset ι, T.Lift W t (⨆ i ∈ A, F i) by simpa using this Finset.univ
  intro A
  induction A using Finset.induction with
  | empty => simpa using T.lift_bot W t w
  | @insert i A _ ih => rw [Finset.iSup_insert]; exact (h i).sup ih

lemma lo_lim (W : ℝ) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : T.partsMenu => s.val.a * (T.toMenu s).val.lo q d) (T.low W) (𝓝 d) := by
  have h := ((needle_ratio (menuToParts_all S.menu T.showData.all) W).mul_const d).sub
    ((needle_t (menuToParts_all S.menu T.showData.all) W).mul_const (Real.log q.val))
  rw [one_mul, zero_mul, sub_zero] at h
  refine h.congr fun s => ?_
  rw [stamp_lo_pos _ q hd, Stamp.err, mul_sub]
  change s.val.a / s.val.b * d - s.val.t * Real.log (q.1 : ℝ) =
    s.val.a * (d / s.val.b) - s.val.a * (s.val.t * Real.log (q.1 : ℝ) / s.val.a)
  field_simp [s.val.pos.ne']

lemma Lift.pow {T : AreaTrial S} {W t w d w' : ℝ} {X : (S.V w).obj.Cut}
    (h : T.Lift W t X) (q : Nat.Primes) (hd : 0 ≤ d) (he : w + d = w') :
    T.Lift W t ((S.send (scriptPow D q d) w w').map X) := by
  subst w'
  intro r hr ε hε
  obtain ⟨z, _, hz'⟩ := exists_between (show r - d < w - t by linarith)
  filter_upwards [h z hz' ε hε, (T.lo_lim W q hd).eventually
    (le_mem_nhds (show r - z < d by linarith))] with s ⟨Y, hy, p⟩ hd'
  rw [← Hom.comp_map, S.ev_send (T.toMenu s) (sc_good_pow D q hd) (sc_wc_pow D q hd le_rfl),
    Hom.comp_map]
  refine ⟨_, ((S.slot (T.toMenu s)).vert _).map_mono hy, ?_⟩
  -- quote_pow on charged plate (reusing plate_quote_pow on T.ready.toScCurrent)
  have hqp := scCurrent_quote_pow T.ready.toScCurrent (T.toMenu s) p q d
  refine hqp.mono ?_
  rw [← sub_le_iff_le_add', ← sub_div]
  exact (div_le_iff₀' s.val.pos).mpr hd'

/-! ## Step & Book (`Initial/Area/{Step,Book}.lean`) -/

lemma lift_gen {W t w : ℝ} {X : S.Sections} (hm : S.Module X) (hw : w ≤ W)
    (h : ∀ δ : ℝ, 0 ≤ δ → T.Lift W (t + δ) (X (w + δ))) :
    T.Lift W t (S.gen X w W) := by
  intro r hr
  have hd : Tendsto (fun n : ℕ => (W - w) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
  let δ := (W - w) / (n + 1 : ℝ)
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hw) (by positivity)
  change δ < W - t - r at hn
  suffices T.Lift W (t + δ) (S.gen X w W) by exact this r (by linarith)
  have e : W = w + (n + 1 : ℝ) * δ := by
    dsimp [δ]; rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel]
  have hpq : (⟨2, Nat.prime_two⟩ : Nat.Primes) ≠ ⟨3, Nat.prime_three⟩ := by decide
  refine Lift.down (Lift.iSup fun i => ?_) (S.tape_valid.gen_cover hm hpq hδ n e)
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have h1 : 0 ≤ (i.val : ℝ) * δ := by positivity
  have h2 : 0 ≤ (n - (i.val : ℝ)) * δ := mul_nonneg (sub_nonneg.mpr hi) hδ
  have hmul : S.send (scriptPow D ⟨2, Nat.prime_two⟩ (i.val * δ) *
      scriptPow D ⟨3, Nat.prime_three⟩ ((n - (i.val : ℝ)) * δ)) (w + δ) W =
      (S.send (scriptPow D ⟨2, Nat.prime_two⟩ (i.val * δ)) (w + δ + (n - (i.val : ℝ)) * δ) W).comp
        (S.send (scriptPow D ⟨3, Nat.prime_three⟩ ((n - (i.val : ℝ)) * δ)) (w + δ)
          (w + δ + (n - (i.val : ℝ)) * δ)) :=
    cab_send_mul S.toCabinetFull (sc_good_pow D _ h1) (sc_good_pow D _ h2)
      (sc_wc_pow D _ h1 (by linarith)) (sc_wc_pow D _ h2 le_rfl)
  rw [hmul, Hom.comp_map]
  exact ((h δ hδ).pow _ h2 rfl).pow _ h1 (by linarith)

lemma lift_pool {W t : ℝ} (ht : 0 ≤ t) (hw : t + T.mu ≤ W) :
    T.Lift W t (T.pool t W) := by
  have : 0 ≤ T.mu := stamp_width_pos T.test.val |>.le
  refine (T.lift_gen T.sigma_module (by linarith) fun δ _ => T.lift_solutions W (t + δ)).sup
    (T.lift_gen T.zeroes_module hw fun δ hδ => ?_)
  have h := T.lift_zeroes W (t + T.mu + δ) (by linarith)
  rwa [show t + T.mu + δ - T.mu = t + δ by ring] at h

def cash (W t : ℝ) (s : S.menu) (X : (S.slot s).obj.Cut) : ℝ :=
  s.val.a * (T.charged s W).price X - (W - t) * len X

theorem update {W t : ℝ} (ht : 0 ≤ t) (hw : t + T.mu ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in T.low W, ∀ X, (T.charged (T.toMenu s) W).Good X →
      ∃ Z, (T.charged (T.toMenu s) W).Good Z ∧ (S.ev (T.toMenu s) W).map (T.pool t W) ≤ Z ∧
        T.cash W t (T.toMenu s) X ≤ T.cash W t (T.toMenu s) Z + ε * s.val.width := by
  filter_upwards [T.lift_pool ht hw _ (sub_lt_self _ (half_pos hε)) _ (half_pos hε)]
    with s ⟨Y, hy, p⟩ X hx
  refine ⟨X ⊔ Y, wc_good_sup hx p.good, hy.trans le_sup_right, ?_⟩
  have h := p.add_le hx
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀' s.val.pos] at h
  have k : len (X ⊔ Y) - len X ≤ s.val.width :=
    (sub_le_self _ (Cut.len_nonneg _)).trans ((len_mono le_top).trans_eq (S.slot_vol _))
  unfold cash
  have he : ε / 2 * s.val.width + (ε / 2) * s.val.width = ε * s.val.width := by ring
  change s.val.a * (T.charged (T.toMenu s) W).price X - (W - t) * len X ≤
    s.val.a * (T.charged (T.toMenu s) W).price (X ⊔ Y) - (W - t) * len (X ⊔ Y) + ε * s.val.width
  linarith [h, mul_le_mul_of_nonneg_left k (half_pos hε).le]

lemma joint_le {W : ℝ} (F : Fleet T.partsMenu W) {X : (S.V W).obj.Cut}
    (Y : ∀ i, (S.slot (T.toMenu (F.tag i))).obj.Cut)
    (k : ∀ i, (S.ev (T.toMenu (F.tag i)) W).map X ≤ Y i) :
    len X ≤ ∑ i, len (Y i) := by
  have hi : Injective (Hom.pi fun i => S.ev (T.toMenu (F.tag i)) W) :=
    (injective_iff_map_eq_zero _).mpr fun x hx =>
      T.showData.joint (fun i => T.toMenu (F.tag i)) F.apart F.width.symm x fun i => congrFun hx i
  rw [← Hom.len_map_of_injective hi X, ← Cut.len_pi Y]
  exact len_mono (Hom.map_le.mpr fun _ hx i => k i ((S.ev _ W).map_mem hx))

def Book (t x : ℝ) : Prop :=
  ∀ r : ℝ, r < x → ∀ᶠ W in atTop, ∃ P : T.partsMenu → Prop,
    (∀ᶠ s in T.low W, P s) ∧
    ∀ F : Fleet T.partsMenu W, (∀ i, P (F.tag i)) →
      ∃ X : ∀ i, (S.slot (T.toMenu (F.tag i))).obj.Cut,
        (∀ i, (T.charged (T.toMenu (F.tag i)) W).Good (X i)) ∧
        r * W ≤ ∑ i, T.cash W t (T.toMenu (F.tag i)) (X i)

lemma close {t x : ℝ} (h : ∀ ε : ℝ, 0 < ε → T.Book t (x - ε)) : T.Book t x :=
  fun r hr => h _ (half_pos (sub_pos.mpr hr)) r (by linarith)

lemma start (t : ℝ) : T.Book t 0 := fun r hr => by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with W hw
  refine ⟨fun _ => True, Eventually.of_forall fun _ => trivial, fun F _ =>
    ⟨fun _ => ⊥, fun i => by
      change (T.charged (T.toMenu (F.tag i)) W).deg ⊥ ≠ ⊥
      rw [Bundle.deg_bot]; exact WithBot.coe_ne_bot, ?_⟩⟩
  have hsum0 : ∑ i, T.cash W t (T.toMenu (F.tag i)) ⊥ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [cash, Cut.len_bot]
    have hp0 : (T.charged (T.toMenu (F.tag i)) W).price ⊥ = 0 := wc_price_bot _
    change (T.toMenu (F.tag i)).val.a * (T.charged (T.toMenu (F.tag i)) W).price ⊥ - (W - t) * 0 = 0
    rw [hp0]; ring
  rw [hsum0]
  exact mul_nonpos_of_nonpos_of_nonneg hr.le hw

lemma cash_next (W t u : ℝ) (s : S.menu) (X : (S.slot s).obj.Cut) :
    T.cash W u s X = T.cash W t s X + (u - t) * len X := by unfold cash; ring

lemma step {t x u y : ℝ} (ht : 0 ≤ t) (h : T.Book t x) (hu : t ≤ u)
    (hy : y ≤ x + (u - t) * len (T.bank t)) : T.Book u y := fun r hr => by
  let ε := (y - r) / 3
  have he : 0 < ε := by unfold ε; linarith
  have hc : r - (x - ε) + ε < (u - t) * len (T.bank t) := by unfold ε; linarith
  filter_upwards [h _ (sub_lt_self x he), eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (t + T.mu),
    ((T.tendsto_bank t).const_mul (u - t)).eventually (le_mem_nhds hc)]
    with W ⟨P, hP, hp⟩ hw hw' hi
  refine ⟨_, hP.and (T.update ht hw' he), fun F hF => ?_⟩
  obtain ⟨X, hX, hx⟩ := hp F fun i => (hF i).1
  choose Y hY hy k using fun i => (hF i).2 (X i) (hX i)
  refine ⟨Y, hY, ?_⟩
  have j := mul_le_mul_of_nonneg_left (T.joint_le F Y hy) (sub_nonneg.mpr hu)
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => k i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, F.width] at b
  rw [← mul_div_assoc, le_div_iff₀ hw] at hi
  have hc_sum : ∑ i, T.cash W u (T.toMenu (F.tag i)) (Y i) =
      ∑ i, T.cash W t (T.toMenu (F.tag i)) (Y i) + (u - t) * ∑ i, len (Y i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => T.cash_next W t u (T.toMenu (F.tag i)) (Y i)
  rw [hc_sum]
  have h1 : (x - ε) * W ≤ ∑ i, T.cash W t (T.toMenu (F.tag i)) (Y i) + ε * W := hx.trans b
  have h2 : (r - (x - ε) + ε) * W ≤ (u - t) * ∑ i, len (Y i) := hi.trans j
  calc r * W = ((x - ε) * W - ε * W) + (r - (x - ε) + ε) * W := by ring
    _ ≤ (∑ i, T.cash W t (T.toMenu (F.tag i)) (Y i)) + (u - t) * ∑ i, len (Y i) := by
        exact add_le_add (by linarith [h1]) h2

/-! ## Cap (`Initial/Area/Cap.lean`) -/

abbrev rebate : ℝ := S.tape.deg T.B ⊤

lemma mass_bound {W : ℝ} (hw : 0 ≤ W + T.rebate) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in T.low W, s.val.a * (T.charged (T.toMenu s) W).mass ≤
      (W + T.rebate + ε) * s.val.width := by
  obtain ⟨C, _, upper⟩ := T.showData.upper
  have h := (needle_t_sq (menuToParts_all S.menu T.showData.all) W).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds hε)] with s hs
  rw [← mul_div_assoc, div_le_iff₀ s.val.width_pos] at hs
  have hν : s.val.a * s.val.nu ≤ s.val.width := by
    have hr := s.val.rate_le_inv_a
    rwa [ShowTheoryParts.Stamp.rate, div_le_iff₀ s.val.width_pos,
      ← div_eq_inv_mul, le_div_iff₀' s.val.pos] at hr
  have hu := mul_le_mul_of_nonneg_left (upper (T.toMenu s) W) s.val.pos.le
  change s.val.a * ((S.slot (T.toMenu s)).can W).mass ≤
    s.val.a * (W * s.val.nu + C * s.val.t ^ 2 / s.val.a) at hu
  rw [mul_add, mul_div_cancel₀ _ s.val.pos.ne'] at hu
  rw [scCurrent_mass_charged T.ready.toScCurrent (T.toMenu s) W]
  change s.val.a * (((S.slot (T.toMenu s)).can W).mass + s.val.nu * T.rebate) ≤ _
  linarith [hu, mul_le_mul_of_nonneg_left hν hw, hs]

lemma cap_cash {t : ℝ} (ht : 0 ≤ t) (hc : scHistCost S.tape T.B < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ W in atTop, ∀ᶠ s in T.low W, ∀ X, (T.charged (T.toMenu s) W).Good X →
      T.cash W t (T.toMenu s) X ≤ (t + T.rebate + ε) * s.val.width := by
  filter_upwards [eventually_ge_atTop (t + T.mu), eventually_ge_atTop (-T.rebate)] with W hw hW
  filter_upwards [T.mass_bound (neg_le_iff_add_nonneg.mp hW) (half_pos hε),
    T.update ht hw (half_pos hε),
    (needle_width (menuToParts_all S.menu T.showData.all) W).eventually (ge_mem_nhds (sub_pos.mpr hc))]
    with s hm hu hs X hx
  obtain ⟨Z, _, hz, k⟩ := hu X hx
  have htW : t ≤ W := le_trans (le_add_of_nonneg_right (stamp_width_pos T.test.val).le) hw
  rw [T.pool_final htW (T.toMenu s) (le_sub_iff_add_le.mp hs)] at hz
  apply k.trans
  rw [top_le_iff.mp hz, cash]
  change s.val.a * (T.charged (T.toMenu s) W).price ⊤ - (W - t) * len ⊤ + ε / 2 * s.val.width ≤ _
  rw [wc_price_top (T.charged (T.toMenu s) W),
    show len (⊤ : (S.slot (T.toMenu s)).obj.Cut) = s.val.width from S.slot_vol _]
  linarith [hm]

lemma cap : ∀ᶠ t in atTop, ∀ x, T.Book t x → x ≤ t + T.rebate := by
  filter_upwards [eventually_gt_atTop (scHistCost S.tape T.B), eventually_ge_atTop (0 : ℝ)]
    with t hc ht x h
  by_contra! hx
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  obtain ⟨r, hr, hrx⟩ := exists_between hyx
  obtain ⟨W, hw, ⟨P, hP, hp⟩, hc'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((h r hrx).and (T.cap_cash ht hc (sub_pos.mpr hy)))).exists
  obtain ⟨F, hF⟩ := exists_fleet (menuToParts_all S.menu T.showData.all) W hw (hP.and hc')
  obtain ⟨X, hX, k⟩ := hp F fun i => (hF i).1
  have u := k.trans (Finset.sum_le_sum fun i _ => (hF i).2 (X i) (hX i))
  rw [add_sub_cancel, ← Finset.mul_sum, F.width, mul_le_mul_iff_left₀ (one_pos.trans_le hw)] at u
  exact hr.not_ge u

/-! ## Translate & Restrict (`Initial/Area/{Translate,Restrict}.lean`) -/

lemma solutions_final {t : ℝ} (ht : scHistCost S.tape T.B ≤ t) :
    len (T.solutions t) = t + T.rebate :=
  (tape_len_sol S.tape S.tape_valid T.B ht).trans (add_comm ..)

lemma zeroes_start {t : ℝ} (ht : t ≤ T.mu) : len (T.zeroes t) = 0 := by
  have h := T.zeroes_le_ker t
  rw [Hom.ker_eq_bot.mpr (S.inj T.test ht)] at h
  rw [le_bot_iff.mp h, Cut.len_bot]

lemma zeroes_final {t : ℝ} (ht : scHistCost S.tape T.B ≤ t) :
    len (T.zeroes (t + T.mu)) = t + T.rebate := by
  have h : len ((S.ev T.test (t + T.mu)).map (T.solutions (t + T.mu))) +
      len (T.zeroes (t + T.mu)) = len (T.solutions (t + T.mu)) := Hom.rank ..
  have hp : 0 ≤ T.mu := (stamp_width_pos T.test.val).le
  rw [T.solutions_final (by linarith), ev_sol_top T.B T.test (by rw [add_comm t]; gcongr),
    show len (⊤ : (S.slot T.test).obj.Cut) = T.mu from S.slot_vol _] at h
  linarith

lemma solutions_book {t x : ℝ} (ht : 0 ≤ t) : T.Book t x ↔ x ≤ len (T.solutions t) := by
  refine path_iff (b := fun s => len (T.solutions s)) T.close ?_ T.step ?_ ?_ ht
  · rw [sq_zero_len_V le_rfl]; exact T.start _
  · intro u v _ huv
    have h := S.tape_valid.len_support T.sigma_module T.sigma_prefix v u
    have k : S.tape.span T.solutions v ≤ T.bank v := le_sup_left
    linarith [h, mul_le_mul_of_nonneg_left (len_mono k) (sub_nonneg.mpr huv)]
  · filter_upwards [eventually_ge_atTop (scHistCost S.tape T.B), T.cap] with s hs hc
    rw [T.solutions_final hs]; exact hc

lemma zeroes_book {t x : ℝ} (ht : 0 ≤ t) :
    T.Book t x ↔ x ≤ len (T.zeroes (t + T.mu)) := by
  refine path_iff (b := fun s => len (T.zeroes (s + T.mu))) T.close ?_ T.step ?_ ?_ ht
  · rw [zero_add, T.zeroes_start le_rfl]; exact T.start _
  · intro u v _ huv
    have h := S.tape_valid.len_support T.zeroes_module T.zeroes_prefix (v + T.mu) (u + T.mu)
    have k : S.tape.span T.zeroes (v + T.mu) ≤ T.bank v := le_sup_right
    linarith [h, mul_le_mul_of_nonneg_left (len_mono k) (sub_nonneg.mpr huv)]
  · filter_upwards [eventually_ge_atTop (scHistCost S.tape T.B), T.cap] with s hs hc
    rw [T.zeroes_final hs]; exact hc

theorem translate (t : ℝ) : len (T.zeroes (t + T.mu)) = len (T.solutions t) := by
  rcases le_total 0 t with h | h
  · exact le_antisymm ((T.solutions_book h).mp ((T.zeroes_book h).mpr le_rfl))
      ((T.zeroes_book h).mp ((T.solutions_book h).mpr le_rfl))
  · rw [T.zeroes_start (by linarith), sq_zero_len_V h]

lemma slope {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    len (T.solutions t) + (u - t) * len (T.bank t) ≤ len (T.solutions u) := by
  rw [← T.solutions_book (ht.trans hu)]
  exact T.step ht ((T.solutions_book ht).mpr le_rfl) hu le_rfl

lemma len_bank_le {t : ℝ} (ht : 0 ≤ t) : len (T.bank t) ≤ len (S.tape.hn T.B t) := by
  refine ge_of_tendsto (continuous_len.continuousAt.tendsto.comp
    (tape_span_tendsto S.tape S.tape_valid T.B t)) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  have h := S.tape_valid.len_support T.sigma_module T.sigma_prefix u t
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  dsimp only [Function.comp_apply]
  linarith [h, T.slope ht hu.le]

lemma span_zeroes_le {t : ℝ} (ht : 0 ≤ t) :
    S.tape.span T.zeroes (t + T.mu) ≤ S.tape.hn T.B t := by
  rw [← sup_eq_left]; symm
  apply eq_of_len_eq le_sup_left
  refine le_antisymm (len_mono le_sup_left)
    (ge_of_tendsto (continuous_len.continuousAt.tendsto.comp
      (tape_hn_right S.tape S.tape_valid T.B t)) ?_)
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  refine le_trans (len_mono (sup_le_sup ?_ ?_)) (T.len_bank_le (ht.trans hu.le))
  · exact tape_opt_hn_le S.tape S.tape_valid (S.tape_valid.opt_span T.B u) hu
  · exact S.tape_valid.span_mono T.zeroes_module (by gcongr)

lemma le_len_span_zeroes {t u : ℝ} (hu : t < u) :
    len (S.tape.hn T.B t) ≤ len (S.tape.span T.zeroes (u + T.mu)) := by
  have opt := tape_opt_hn S.tape S.tape_valid T.B t
  have h := S.tape_valid.len_support T.zeroes_module T.zeroes_prefix (u + T.mu) (t + T.mu)
  rw [T.translate, T.translate] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  linarith [h, opt.2, tape_le_len_sol S.tape S.tape_valid T.B opt.1 u]

abbrev leader (t : ℝ) := S.tape.hn T.B t

lemma contain {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    S.gen T.zeroes (t + T.mu) v ≤ S.tape.sec T.B (T.leader t) v ⊓ (S.ev T.test v).ker := by
  have h := (S.tape_valid.gen_le T.zeroes_module (t + T.mu)) v
  have k := S.tape_valid.le_sat_of_small (S.tape_valid.module_gen _ _)
    (tape_opt_hn S.tape S.tape_valid T.B t).1 (T.span_zeroes_le ht)
  exact le_inf (le_inf (h.trans (T.zeroes_le_sol v)) (k v)) (h.trans (T.zeroes_le_ker v))

lemma sec_bound {t u v : ℝ} (ht : 0 ≤ t) (hu : t < u) (hv : u + T.mu ≤ v) :
    len ((S.ev T.test v).map (S.tape.sec T.B (T.leader t) v)) ≤
      (v - u) * len (T.leader u) - (v - (u + T.mu)) * len (T.leader t) := by
  have le : T.leader t ≤ T.leader u := tape_hn_mono S.tape S.tape_valid T.B hu.le
  apply le_trans (len_mono ((S.ev T.test v).map_mono (tape_sec_mono S.tape T.B le v)))
  have uv : u ≤ v := (le_add_of_nonneg_right (stamp_width_pos T.test.val).le).trans hv
  have opt := tape_opt_hn S.tape S.tape_valid T.B u
  have k := len_mono (T.contain (ht.trans hu.le) v)
  rw [S.tape_valid.len_gen T.zeroes_module T.zeroes_prefix hv, T.translate] at k
  rw [Hom.len_map, gap, tape_len_sec_opt S.tape S.tape_valid T.B opt uv]
  linarith [k, opt.2, mul_le_mul_of_nonneg_left (T.le_len_span_zeroes hu) (sub_nonneg.mpr hv)]

lemma sec_final {t v : ℝ} (ht : 0 ≤ t) (hv : t + T.mu < v) :
    len ((S.ev T.test v).map (S.tape.sec T.B (T.leader t) v)) ≤ T.mu * len (T.leader t) := by
  have i : Tendsto id (𝓝[>] t) (𝓝 t) := tendsto_id'.mpr nhdsWithin_le_nhds
  rw [show T.mu * len (T.leader t) = (v - t) * len (T.leader t) - (v - (t + T.mu)) * len (T.leader t) by ring]
  refine ge_of_tendsto (((i.const_sub v).mul (continuous_len.continuousAt.tendsto.comp
    (tape_hn_right S.tape S.tape_valid T.B t))).sub
    (((i.add_const T.mu).const_sub v).mul_const (len (T.leader t)))) ?_
  filter_upwards [self_mem_nhdsWithin, (i.add_const T.mu).eventually (ge_mem_nhds hv)]
    with u hu hv' using T.sec_bound ht hu hv'

lemma final {t : ℝ} (ht : 0 ≤ t) :
    len (pic S T.test (T.leader t)) ≤ T.mu * len (T.leader t) := by
  refine le_of_tendsto' (continuous_len.continuousAt.tendsto.comp (tendsto_pic S T.test (T.leader t))) fun w => ?_
  obtain ⟨v, hv⟩ := exists_gt (max (w + scHistCost S.tape T.B) (t + T.mu))
  obtain ⟨hw, hv⟩ := max_lt_iff.mp hv
  exact (len_ev_sat_le T.B _ _ hw.le).trans (T.sec_final ht hv)

end AreaTrial

/-! ## Main theorems of `Area.Dense` (`Initial/Area/Dense.lean`) -/

/-- `PNT.Basic` + `ShowUpstreamFull S` + `PlateFullFixed` yields `DenseFixed` on `Frugal` cuts! -/
theorem area_dense (pnt : ShowTheoryParts.PNT.Basic)
    (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S)
    (c : CoreFixed S (SquareFull.Frugal S S.tape) (fun s X => SquareFull.scene S (S.tape.sat X) s)) :
    DenseFixed S (SquareFull.Frugal S S.tape) (fun s X => SquareFull.scene S (S.tape.sat X) s) := by
  have ready : ∀ (B : S.tape.Hist), B.Active → B.On (SquareFull.Frugal S S.tape) →
      ScReady S (SquareFull.Frugal S S.tape) (fun s X => SquareFull.scene S (S.tape.sat X) s) B :=
    fun B ha hb => ⟨⟨c, ha, hb⟩, fun m hm => (hb m hm).1, fun _ _ s w => ev_le_pic S s w _⟩
  let T (B ha hb s) : AreaTrial S := ⟨pnt, h, hfull, _, _, B, s, ready B ha hb⟩
  refine
    { toCoreFixed := c
      ev_kernel := fun {B} ha hb s w => by
        let z := T B ha hb s
        have k := z.translate (w - z.mu)
        rw [sub_add_cancel] at k
        exact k
      small := fun hx => hx.1
      hits := fun {B} ha hb t ht => by
        have o := tape_opt_hn S.tape S.tape_valid B t
        exact ⟨_, ⟨o.1, fun s => (T B ha hb s).final ht⟩, o, fun s =>
          ((S.ev s t).map_mono (tape_opt_sol_le_sat S.tape S.tape_valid o le_rfl)).trans
            (ev_le_pic S s t _)⟩ }

/-- Corollary taking `PNT.Effective` via `ShowTheoryParts.PNT.basic_of_effective`
(eliminating `3,706 L` of `Analytic.Zeta`!). -/
theorem area_dense_of_effective (heff : ShowTheoryParts.PNT.Effective)
    (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) :
    DenseFixed S (SquareFull.Frugal S S.tape) (fun s X => SquareFull.scene S (S.tape.sat X) s) :=
  area_dense (ShowTheoryParts.PNT.basic_of_effective heff) hfull h (show_core hfull h)

end AreaDenseSection

end Conjectures.Bsd.ShowCurtain

end
end AreaDense

section ShowCurtainBridge

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Bridge from `ShowCurtain` to `ClosureShaInitialV2.W2eScriptFixed`

Maps `ShowCurtain.{CoreFixed, DenseFixed}` directly to the canonical mirror types
`Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.{CoreFixed, DenseFixed}`, and exports
`area_dense_w2e_of_effective` plus `plateFullFixed_of_dress` (carrying the fixed
`scriptBopIntegralAtFixed` with `D.emb u σ` across slot recoating).

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.W6 (ShowUpstreamFull)

/-- Field-by-field bridge: `ShowCurtain.CoreFixed` → `W2eScriptFixed.SquareFull.CoreFixed`. -/
theorem coreFixed_toW2e {D : Script} [TapeTheoryFull] {S : SquareFull D}
    {Good : S.tape.Cut → Prop} {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (h : CoreFixed S Good view) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.CoreFixed S Good view where
  adm := h.adm
  bot := h.bot
  top := h.top
  grade := h.grade
  show_grade := h.show_grade
  split := h.split
  len_branch := h.len_branch
  cal_branch := h.cal_branch

/-- Field-by-field bridge: `ShowCurtain.DenseFixed` → `W2eScriptFixed.SquareFull.DenseFixed`. -/
theorem denseFixed_toW2e {D : Script} [TapeTheoryFull] {S : SquareFull D}
    {Good : S.tape.Cut → Prop} {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}
    (h : DenseFixed S Good view) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed S Good view where
  toCoreFixed := coreFixed_toW2e h.toCoreFixed
  toKernel := h.toKernel
  small := h.small
  hits := h.hits

/-- `show_core` landing directly in `W2eScriptFixed.SquareFull.CoreFixed`. -/
theorem show_core_w2e {D : Script} {S : SquareFull D} [TapeTheoryFull]
    (hfull : ∀ s, PlateFullFixed D (S.slot s)) (h : ShowUpstreamFull S) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.CoreFixed S
      (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s) :=
  coreFixed_toW2e (show_core hfull h)

/-- `area_dense` landing directly in `W2eScriptFixed.SquareFull.DenseFixed`. -/
theorem area_dense_w2e {D : Script} {S : SquareFull D} [TapeTheoryFull]
    (pnt : ShowTheoryParts.PNT.Basic)
    (hfull : ∀ s, PlateFullFixed D (S.slot s))
    (h : ShowUpstreamFull S)
    (hc : CoreFixed S (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s)) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed S
      (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s) :=
  denseFixed_toW2e (area_dense pnt hfull h hc)

/-- `area_dense_of_effective` landing directly in `W2eScriptFixed.SquareFull.DenseFixed`. -/
theorem area_dense_w2e_of_effective {D : Script} {S : SquareFull D} [TapeTheoryFull]
    (heff : ShowTheoryParts.PNT.Effective)
    (hfull : ∀ s, PlateFullFixed D (S.slot s))
    (h : ShowUpstreamFull S) :
    Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.DenseFixed S
      (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s) :=
  denseFixed_toW2e (area_dense_of_effective heff hfull h)

/-- Transport `PlateFullFixed` (carrying branch-twisted `scriptBopIntegralAtFixed` with
`D.emb u σ`) across a slot recoating / dress matching `Initial/Rebind/Done.lean:112-117`. -/
theorem plateFullFixed_of_dress {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    {P : Plate D W s}
    (hrank : ∀ {T : D.R}, Op.Pure T → Op.Rat D.n T →
      len (P.vert T).range = P.obj.vol * Op.rank T)
    (hint : ∀ {T : D.R}, Op.Good D.n T → ∀ w w', w + Op.cost D.n T ≤ w' →
      (P.can w).Fee (P.can w') (P.vert T) 0)
    (hpr : ∀ (br : D.Br) (w : ℝ), (P.sep w).Fee (P.sep w) (P.pr {br}) 0)
    (henf : ∀ {T : D.Bop}, scriptBopRat D T → ∀ u,
      scriptBopIntegralAtFixed D T (VPlaceRep u.2) →
      (P.hot u T).Sends (P.enf u) (P.enf u))
    (hbase : ∀ {T : D.Bop}, scriptBopRat D T → ∀ u,
      scriptBopIntegralAtFixed D T (VPlaceRep u.2) →
      Script.Bop.BlockConst T (VPlaceRep u.2) →
      (P.hot u T).Sends (P.base u) (P.base u)) :
    PlateFullFixed D P :=
  ⟨hrank, hint, hpr, henf, hbase⟩

end Conjectures.Bsd.ShowCurtain

end
end ShowCurtainBridge
